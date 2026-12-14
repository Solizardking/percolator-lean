import Percolator.Verify.TypedMarketBookCreateAux

/-!
# `createMarket` Book-Field Readback (Issue #146)

Proves `Core.SimpleOps.handleCreateMarket` initializes a market with `dex = dexKey`,
`marketId = (dexOf oldD).nextMarketId`, `status = STATUS_ACTIVE`, and zero book counters.
-/

namespace Percolator.Verify.TypedMarketBookCreate

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
open TypedChainComposition TypedChainSums TypedMarketSumsTransport Classical TypedSimpleSpecs
open AgaveAuto TxCommitFrame TypedSimpleWire TypedMarketBookBase

open TypedMarketBookCreateAux

/-- `handleCreateMarket` sets `dex = dexKey`, `marketId = oldD.nextMarketId`,
    `status = STATUS_ACTIVE`, and zeroes `rawBasisLong`, `rawBasisShort`, `activeLegs`,
    `totalPosPnl`, and `realizedPool`. -/
theorem create_book_fields {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ (b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p) (d : ChainAcct),
      c.accts b.dexKey = some d ∧
      (Market.read t b.mktData).dex = b.dexKey ∧
      (Market.read t b.mktData).marketId = (dexOf d).nextMarketId ∧
      (Market.read t b.mktData).status = STATUS_ACTIVE ∧
      (Market.read t b.mktData).rawBasisLong = 0 ∧
      (Market.read t b.mktData).rawBasisShort = 0 ∧
      (Market.read t b.mktData).activeLegs = 0 ∧
      (Market.read t b.mktData).totalPosPnl = 0 ∧
      (Market.read t b.mktData).realizedPool = 0 := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (nd 0))
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, _, szD, _, vd⟩, run⟩ :=
    specVia run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _, oldM, hM, _, szM, _, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨_, run⟩ := specDoIfSame (PureM.loadU64 _ _) run
  obtain ⟨_, run⟩ := specDoIfSame (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := specPeelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, _, ⟨rfl, hMid⟩, run⟩ := specVia run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, _⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have hOldD : b.tx.acct 0 = oldD := AgaveAuto.acctOrEmpty_eq_of_lookup hD
  have hDFit : Dex.size.toNat ≤ (b.tx.acct 0).data.size := by
    rw [hOldD, szD]
    exact Nat.le_refl _
  have hDexPre : Dex.read mid b.dexData = dexOf oldD :=
    (Dex.read_eq_of_memStackOr vd hMul.2.2.2.1 (fun _ _ h => h)).trans
      ((Dex.readBytes_eq_read_pre b.tx (nd 0) hDFit).symm.trans (congrArg dexOf hOldD))
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _, _, _, _, _, z64, _⟩, run⟩ :=
    specVia run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  obtain ⟨⟨⟩, s1, hSet1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨r1, w1⟩ := Market.read_after_set_magic _ _ _ _ vm1 hSet1
  obtain ⟨⟨⟩, s2, hSet2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨r2, w2⟩ := Market.read_after_set_status _ _ _ _ vm1 hSet2
  obtain ⟨⟨⟩, s3, hSet3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨r3, w3⟩ := Market.read_after_set_maxFrontBps _ _ _ _ vm1 hSet3
  obtain ⟨⟨⟩, s4, hSet4, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨r4, w4⟩ := Market.read_after_set_marketId _ _ _ _ vm1 hSet4
  obtain ⟨⟨⟩, s5, hCopyDex, run⟩ := (bind_ok_iff ..).mp run
  have hTo4 : MemStackOr b.tx.sPre s4 (b.tx.inDirtyDataSlots [0, 1]) := by
    have f0 := hMul.2.2.2.1.stack_then (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd setId)
    have liftM {a b' : SvmState} {fs : List FieldSpan}
        (w : StructMemWrites (AccountView.dataPtr (b.tx.slotPtr 1)) fs a b')
        (hfit : ∀ f ∈ fs, f.off.toNat + f.size.toNat ≤ Market.size.toNat) :
        MemStackOr a b' (inSpan b.mktData Market.size) :=
      fun x hx => w x fun h => hx (h.imp_right (Core.Kernels.Specs.inFieldSpans_inSpan vm1 hfit))
    have f14 : MemStackOr u s4 (inSpan b.mktData Market.size) :=
      (liftM w0 (by decide)).trans_same ((liftM w1 (by decide)).trans_same
        ((liftM w2 (by decide)).trans_same ((liftM w3 (by decide)).trans_same (liftM w4 (by decide)))))
    refine (f0.trans_union f14).weaken fun x hx => ?_
    rcases hx with h0 | h1
    · exact TypedSimpleWire.in_slot_dirty (b := b.tx) (i := 0) (nd 0) (by simp) hD szD h0
    · exact TypedSimpleWire.in_slot_dirty (b := b.tx) (i := 1) (nd 1) (by simp) hM szM h1
  have hPreK : readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 0)) = b.dexKey :=
    (ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) (nd 0)).key
  have hHdr0 := b.tx.hdr_unchanged_of_inDirtyDataSlots hTo4 (nd 0)
  have hSub0 := FrameAuto.slot_subspan (b := b.tx) (i := 0) (nd 0) (off := ABI.accKeyOffset) (w := 32)
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
  have hKeyValid := FrameAuto.slot_spanValid hSub0 (nd 0)
  have hDexKey4 : readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr 0)) = b.dexKey :=
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt hKeyValid.2) fun x hx =>
      (hHdr0.subspan (FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
        (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) (nd 0)) (off := 8) (subSz := 32)
        (by decide) x hx).symm).trans hPreK
  have hDex5 : readPubkey s5 (AccountView.dataPtr (b.tx.slotPtr 1) + Market.dexOff) = b.dexKey := by
    have hOldM : b.tx.acct 1 = oldM := AgaveAuto.acctOrEmpty_eq_of_lookup hM
    have hMFit1 : Market.size.toNat ≤ (b.tx.acct 1).data.size := by
      rw [hOldM, szM]
      exact Nat.le_refl _
    have hSub1 : FrameAuto.WithinSlot b.tx 1 (AccountView.dataPtr (b.tx.slotPtr 1) + Market.dexOff) 32 := by
      have hOff : ABI.accDataOffset.toNat + Market.dexOff.toNat + 32 ≤ FrameAuto.slotSize b.tx 1 := by
        have h1 : ABI.accDataOffset.toNat = 88 := rfl
        have h2 : Market.dexOff.toNat + 32 ≤ Market.size.toNat := by decide
        have h3 : FrameAuto.slotSize b.tx 1 =
            88 + (b.tx.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat := rfl
        omega
      have hPtr : AccountView.dataPtr (b.tx.slotPtr 1) + Market.dexOff =
          b.tx.slotPtr 1 + (ABI.accDataOffset + Market.dexOff) := UInt64.add_assoc _ _ _
      rw [hPtr]
      exact FrameAuto.slot_subspan (b := b.tx) (i := 1) (nd 1) (off := ABI.accDataOffset + Market.dexOff) (w := 32)
        (by
          rw [show (ABI.accDataOffset + Market.dexOff).toNat = ABI.accDataOffset.toNat + Market.dexOff.toNat from
            by decide]
          exact hOff)
    have hDisj := FrameAuto.slots_disjoint hSub1 hSub0 (by decide : (1 : Fin 4) ≠ 0) (nd 1) (nd 0)
    have hNW := (vm1.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).2.1
    have hEq := (pubkeyCopy_ok_iff _ _ _ _ hDisj hNW (Nat.le_of_lt hKeyValid.2)).mp hCopyDex
    rw [hEq]
    exact (readPubkey_writePubkey_same s4 _ _ hNW).trans hDexKey4
  have hSp5 : s5.stackSp = u.stackSp :=
    (PeelFrameAuto.pubkeyCopy_stackSp hCopyDex).trans
      ((storeU64_stackSp hSet4).trans ((storeU16_stackSp hSet3).trans
        ((storeU8_stackSp hSet2).trans ((storeU32_stackSp hSet1).trans hSp0))))
  have hTail := create_tail_bookFields vm1 (hSp5.symm ▸ hSpLo) (hSp5.symm ▸ (hSp ▸ hMul.2.2.1.2)) run
  have h5Ag (fOff : UInt64) (w : Nat) (hw : fOff.toNat + w ≤ Market.size.toNat)
      (hd : fOff.toNat + w ≤ Market.dexOff.toNat ∨ Market.dexOff.toNat + 32 ≤ fOff.toNat) :=
    mem_agree_of_copy vm1 (by decide) hCopyDex fOff w hw hd
  have hS5 : CreateBookFields (Market.read s5 (AccountView.dataPtr (b.tx.slotPtr 1))) =
      (MAGIC_MARKET, STATUS_ACTIVE, b.dexKey, (dexOf oldD).nextMarketId, 0, 0, 0, 0, 0) := by
    have hM5 : (Market.read s5 _).magic = MAGIC_MARKET :=
      (readU32_eq_of_memEqRange (vm1.field_noWrap (off := 0) (w := 4) (by decide)).2.1
        (h5Ag 0 4 (by decide) (by decide))).trans
        ((congrArg Market.magic r4).trans ((congrArg Market.magic r3).trans
          ((congrArg Market.magic r2).trans (congrArg Market.magic r1))))
    have hSt5 : (Market.read s5 _).status = STATUS_ACTIVE :=
      (h5Ag Market.statusOff 1 (by decide) (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩).trans
        ((congrArg Market.status r4).trans ((congrArg Market.status r3).trans (congrArg Market.status r2)))
    have hI5 : (Market.read s5 _).marketId = (dexOf oldD).nextMarketId :=
      (readU64_eq_of_memEqRange (vm1.field_noWrap (off := Market.marketIdOff) (w := 8) (by decide)).2.1
        (h5Ag Market.marketIdOff 8 (by decide) (by decide))).trans
        ((congrArg Market.marketId r4).trans (congrArg Dex.nextMarketId hDexPre))
    have hZ5 (fOff : UInt64) (hw : fOff.toNat + 8 ≤ Market.size.toNat)
        (hd : fOff.toNat + 8 ≤ Market.dexOff.toNat ∨ Market.dexOff.toNat + 32 ≤ fOff.toNat)
        (hz4 : s4.readU64 (AccountView.dataPtr (b.tx.slotPtr 1) + fOff) = 0) :
        s5.readU64 (AccountView.dataPtr (b.tx.slotPtr 1) + fOff) = 0 :=
      (readU64_eq_of_memEqRange (vm1.field_noWrap hw).2.1 (h5Ag fOff 8 hw hd)).trans hz4
    simp only [CreateBookFields, hM5, hSt5, hI5]
    simp only [Market.read, hDex5,
      hZ5 Market.rawBasisLongOff (by decide) (by decide)
        ((congrArg Market.rawBasisLong r4).trans ((congrArg Market.rawBasisLong r3).trans
          ((congrArg Market.rawBasisLong r2).trans ((congrArg Market.rawBasisLong r1).trans (z64 _ (by decide)))))),
      hZ5 Market.rawBasisShortOff (by decide) (by decide)
        ((congrArg Market.rawBasisShort r4).trans ((congrArg Market.rawBasisShort r3).trans
          ((congrArg Market.rawBasisShort r2).trans ((congrArg Market.rawBasisShort r1).trans (z64 _ (by decide)))))),
      hZ5 Market.activeLegsOff (by decide) (by decide)
        ((congrArg Market.activeLegs r4).trans ((congrArg Market.activeLegs r3).trans
          ((congrArg Market.activeLegs r2).trans ((congrArg Market.activeLegs r1).trans (z64 _ (by decide)))))),
      hZ5 Market.totalPosPnlOff (by decide) (by decide)
        ((congrArg Market.totalPosPnl r4).trans ((congrArg Market.totalPosPnl r3).trans
          ((congrArg Market.totalPosPnl r2).trans ((congrArg Market.totalPosPnl r1).trans (z64 _ (by decide)))))),
      hZ5 Market.realizedPoolOff (by decide) (by decide)
        ((congrArg Market.realizedPool r4).trans ((congrArg Market.realizedPool r3).trans
          ((congrArg Market.realizedPool r2).trans ((congrArg Market.realizedPool r1).trans (z64 _ (by decide))))))]
  have allEq := hTail.trans hS5
  simp only [CreateBookFields, Prod.mk.injEq] at allEq
  exact ⟨b, oldD, hD, allEq.2.2.1, allEq.2.2.2.1, allEq.2.1,
    allEq.2.2.2.2.1, allEq.2.2.2.2.2.1, allEq.2.2.2.2.2.2.1, allEq.2.2.2.2.2.2.2.1, allEq.2.2.2.2.2.2.2.2⟩

#print axioms create_book_fields

end Percolator.Verify.TypedMarketBookCreate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookCreate."
