import Percolator.Verify.AbstractMarketSumsTransportOracle
namespace Percolator.Verify.AbstractMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
theorem initDex_sums (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  have neD : w.dexKey ≠ b.dexKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
    exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
  have neV : w.dexKey ≠ b.vaultPdaKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    have hv : c.accts b.vaultPdaKey = some d := eq ▸ hd'
    have rd : b.tx.acct 3 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hv
    exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans (rd ▸ live.2.1))
  apply preserve h
  · intro k
    by_cases eqD : k = b.dexKey
    · subst k
      have rd : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
      exact sized hd read.lookup sd (read.data_size_eq.trans (rd ▸ sd)) (by decide)
    by_cases eqV : k = b.vaultPdaKey
    · subst k
      apply nonlive_key
      · intro a ha hl
        have rd : b.tx.acct 3 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
        exact (by decide : (0 : Nat) ≠ Market.size.toNat) (vsz.symm.trans (rd ▸ hl.2.1))
      · intro a ha hl
        have hSz : 165 < Market.size.toNat := by decide
        cases Option.some.inj (vp.symm.trans ha)
        have := hl.2.1
        omega
    · exact framed fr (not_or.mpr ⟨eqD, eqV⟩)
  · obtain ⟨d, _, hd', _⟩ := inv
    obtain ⟨d', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
    simp only [Chain.acctOrEmpty, hp, hd', dexOf, bytes]
theorem slot_credit_zero {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (live : IsMktAcct w.progId a)
    (hi : b.sPre.readU64 (b.dataPtr i.val + Market.insuranceOff) = 0)
    (hb : b.sPre.readU64 (b.dataPtr i.val + Market.bufferOff) = 0)
    (hr : b.sPre.readU64 (b.dataPtr i.val + Market.rewardAccruedOff) = 0) : marketCredit a = 0 := by
  have old : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have hp := Market.readBytes_eq_read_pre b nd
    (show Market.size.toNat ≤ (b.acct i).data.size by simpa only [old, live.2.1] using Nat.le_refl _)
  have ins := (congrArg Market.insurance hp).trans hi
  have buf := (congrArg Market.buffer hp).trans hb
  have rew := (congrArg Market.rewardAccrued hp).trans hr
  change (mktOf (b.acct i)).insurance = 0 at ins
  change (mktOf (b.acct i)).buffer = 0 at buf
  change (mktOf (b.acct i)).rewardAccrued = 0 at rew
  rw [old] at ins buf rew
  simp only [marketCredit, ins, buf, rew, UInt64.toNat_zero, Nat.zero_add]
def closeMarketChecks (data : Ptr) (dlen : UInt64) : SolanaM UInt64 := do
  SolanaM.require (dlen == Market.size) Err.invalidAccountData
  SolanaM.require ((← Market.get_status data) == STATUS_RESOLVED) PErr.invalidStatus
  SolanaM.require ((← Market.get_oiLong data) == 0 && (← Market.get_oiShort data) == 0 &&
                   (← Market.get_rawBasisLong data) == 0 && (← Market.get_rawBasisShort data) == 0 &&
                   (← Market.get_insurance data) == 0 && (← Market.get_insFronted data) == 0 &&
                   (← Market.get_buffer data) == 0 &&
                   (← Market.get_realizedPool data) == 0 && (← Market.get_rewardAccrued data) == 0 &&
                   (← Market.get_activeLegs data) == 0 && (← Market.get_totalPosPnl data) == 0) PErr.nonzeroState
  pure (Market.size >>> 3)
theorem closeMarketChecks_zero {data dlen v : UInt64} {s t : SvmState}
    (run : closeMarketChecks data dlen s = .ok v t) :
    s.readU64 (data + Market.insuranceOff) = 0 ∧ s.readU64 (data + Market.bufferOff) = 0 ∧
      s.readU64 (data + Market.rewardAccruedOff) = 0 := by
  unfold closeMarketChecks at run
  svm_peel_all run
  have guards : ((((((((((s.readU64 (data + Market.oiLongOff) = 0 ∧
    s.readU64 (data + Market.oiShortOff) = 0) ∧
    s.readU64 (data + Market.rawBasisLongOff) = 0) ∧
    s.readU64 (data + Market.rawBasisShortOff) = 0) ∧
    s.readU64 (data + Market.insuranceOff) = 0) ∧
    s.readU64 (data + Market.insFrontedOff) = 0) ∧
    s.readU64 (data + Market.bufferOff) = 0) ∧
    s.readU64 (data + Market.realizedPoolOff) = 0) ∧
    s.readU64 (data + Market.rewardAccruedOff) = 0) ∧
    s.readU64 (data + Market.activeLegsOff) = 0) ∧
    s.readU64 (data + Market.totalPosPnlOff) = 0) := by
    assumption
  exact ⟨guards.1.1.1.1.1.1.2, guards.1.1.1.1.2, guards.1.1.2⟩
theorem close_market_guards
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    (magic : (serializeTx c metas signers ix w.progId).readU32
      (AccountView.dataPtr (b.tx.slotPtr 0)) = MAGIC_MARKET) :
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.insuranceOff) = 0 ∧
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.bufferOff) = 0 ∧
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.rewardAccruedOff) = 0 := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  change (serializeTx c metas signers ix w.progId).readU32
    (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_MARKET at magic
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  rw [magic] at run
  simp only [show (MAGIC_MARKET == MAGIC_PORTFOLIO) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at run
  have factored : (closeMarketChecks (AccountView.dataPtr (bx.tx.slotPtr 0))
    (bx.tx.sPre.readU64 (bx.tx.slotPtr 0 + ABI.accDataLenOffset)) >>= fun words => do
      zeroWordsRun (AccountView.dataPtr (bx.tx.slotPtr 0)) words
      PortfolioHeader.set_magic (AccountView.dataPtr (bx.tx.slotPtr 0)) MAGIC_CLOSED
      let al ← AccountView.lamports (bx.tx.slotPtr 0)
      let dl ← AccountView.lamports bx.destPtr
      AccountView.setLamports bx.destPtr (← checkedAdd64 dl al)
      AccountView.setLamports (bx.tx.slotPtr 0) 0) bx.tx.sPre = .ok () sPost := by
    simpa only [closeMarketChecks, bind_assoc, TxSlotBundle.sPre] using run
  obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp factored
  exact closeMarketChecks_zero checked
theorem close_zero_market
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsMktAcct w.progId a) : marketCredit a = 0 := by
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have slot := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup
  have size : (b.tx.acct 0).data.size = Market.size.toNat := old ▸ live.2.1
  have magic := (slot.readU32 0
    (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size from size ▸ by decide)).trans
      (show byteArrayReadU32 (b.tx.acct 0).data 0 = MAGIC_MARKET from old ▸ live.2.2)
  simp only [u64_add_0] at magic
  obtain ⟨hi, hb, hr⟩ := close_market_guards b bounds run magic
  exact slot_credit_zero b.tx 0 b.acc_nonDup ha live hi hb hr
theorem one_market {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (ha : c.accts (b.key i) = some a) (sz : a.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (inSpan (b.dataPtr i.val) Market.size))
    (fields : mk (Market.read sPost (b.dataPtr i.val)) = mk (mktOf a)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (span_dirty b i nd ha sz)
  have rd := (readback_of_header (b := b) ⟨nd, wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  have old : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have read : mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
      Market.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Market)
        (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
  have fld := (congrArg mk read).trans fields
  simp only [mk, Prod.mk.injEq] at fld
  apply one_pres inv h (avoid_frame b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val]) fun j hj =>
      congrArg b.key (Fin.ext (List.mem_singleton.mp hj)))) (key_ne_dex b i inv ha (sz ▸ by decide))
  apply (pair ha rd.lookup ?_ ?_).1
  · simp only [IsMktAcct, rd.owner_eq, rd.data_size_eq, old, fld.1, fld.2.1]
  · exact fld.2.2
end Percolator.Verify.AbstractMarketSumsTransport
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTransport."
