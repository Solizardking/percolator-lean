/-
  Percolator.Verify.TypedClearDeadLegFreshTx (Issue #160 / #25 fix)
  Serialized Agave transaction-level trailing-account provenance and pre-execution
  sibling freshness for compiled `Core.dispatch` Op 13 (`handleClearDeadLeg`).
-/
import Percolator.Verify.TypedClearDeadLegFreshTrail

set_option autoImplicit false

namespace Percolator.Verify.TypedClearDeadLegFresh

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedTradeAndLiqSpecs Percolator.Verify.TypedTradeWire1

/-- **`Core.dispatch` Op 13 (`clearDeadLeg`) Sibling-Freshness + Serialized Trailing-Market
    Provenance + Pre-Execution Sibling Theorem (Issue #160 / #25 fix).** -/
theorem core_dispatch_clearDeadLeg_shortfall_siblings_fresh
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hLen : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId hCpi
    ∃ (u : DMPCtx c metas signers ix progId) (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      Core.Kernels.getClockSlot s = .ok curSlot sClk ∧
      findLegLoop (u.b.dataPtr 2) (Market.read s (u.b.dataPtr 1)).marketId 0 sClk = .ok slotIdx sClk ∧
      slotIdx.toNat < 8 ∧
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) slotIdx curSlot true sClk =
        .ok sf sSettle ∧
      (sf > 0 →
        Op13ShortfallSiblingsFresh ACC_MEM_LO (u.b.slotPtr 1) (u.b.slotPtr 2) u.b.progIdPtr curSlot sSettle ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
          (legAt s (u.b.dataPtr 2) j).active ≠ 0 →
          (legAt s (u.b.dataPtr 2) j).side ≠ SIDE_FLAT →
          (legAt s (u.b.dataPtr 2) j).lastRefreshSlot = curSlot) ∧
        (∀ j : UInt64, j.toNat < 8 →
          (legAt sSettle (u.b.dataPtr 2) j).active ≠ 0 →
          (legAt sSettle (u.b.dataPtr 2) j).side ≠ SIDE_FLAT →
          ∃ sChk mFound,
            (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sChk.mem x = sSettle.mem x) ∧
            accKey sChk mFound = (legAt sSettle (u.b.dataPtr 2) j).market ∧
            accOwner sChk mFound = progId ∧
            sChk.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
            (Market.read sChk (AccountView.dataPtr mFound)).magic = MAGIC_MARKET ∧
            (mFound = u.b.slotPtr 1 ∨
              ∃ i : Nat, 3 ≤ i ∧ i < metas.length ∧ mFound = u.b.slotPtr i))) := by
  dsimp only
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hParseIx := hv.parseIxOnly_valid
  have hByte : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = IxOp.clearDeadLeg := by
    have h0 := serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) hLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at h0
    exact (congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) _).trans h0
  have hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
    unfold Core.dispatch at hDisp
    svm_symexec hDisp
    cases hParseIx.symm.trans hparse
    simpa (config := { decide := true }) only [u64_add_0, hByte, ↓reduceIte] using hDisp
  have hRunCopy := hRun
  unfold handleClearDeadLeg at hRunCopy
  obtain ⟨⟨dex0, mkt0, pfl0, slice0, pid0⟩, sP0, hP0, h1⟩ := (bind_ok_iff ..).mp hRunCopy
  dsimp only at h1
  obtain ⟨_, s1, hChk, h1⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s2, hR1, h1⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hR2, _⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, _, _, _⟩ := dmp_prefix hCpi hB hP0 hChk hR1 hR2
  have hRoom := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi
    (k := 360) (by omega)
  obtain ⟨dex, mkt, pfl, slice, pid, sClk, sSettle, curSlot, slotIdx, sf,
    hParse, hClk, hFind, hi, hSettle, hClkM, hOther, hFresh⟩ :=
    handleClearDeadLeg_shortfall_siblings_fresh hRoom hRun fun dex' mkt' pfl' slice' pid' sP' hP' => by
      cases hP0.symm.trans hP'
      exact u.pf
  cases hP0.symm.trans hParse
  refine ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hFind, hi, hSettle, fun hSfPos => ?_⟩
  have hFr := hFresh hSfPos
  refine ⟨hFr, ?_, ?_⟩
  · intro j hj hne hA hS
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAll⟩ := hFr
    have hEq : legAt sSettle (u.b.dataPtr 2) j =
        legAt (serializeTxWithCpi c metas signers ix progId hCpi) (u.b.dataPtr 2) j := hOther j hj hne
    rw [← hEq] at hA hS ⊢
    exact (hAll j hj hA hS).1
  · intro j hj hA hS
    obtain ⟨_, tc, ts, freshCtx, sCtx, sFresh, hTc, _, hTsPos, _, _, _, _, hAll⟩ := hFr
    obtain ⟨sChk, _, hChkAcc, hLegChk, _, mFound, hNz, hKey, hSrc, hOwn, hSz, hMag, _⟩ :=
      (hAll j hj hA hS).2
    have hClkS := (o13_clock (hRoom.mono (by omega)) hClk).2
    obtain ⟨_, _, _, _, cSettle, _, _, _⟩ :=
      o10_core u.pf hi curSlot true sClk sSettle sf rfl rfl rfl rfl (o13_room hRoom hClkS (by omega)) hSettle
    have hSettleWall : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) sSettle
        (Wall (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) (legPtrAt (u.b.dataPtr 2) slotIdx)) := by
      intro x hx
      have h1 := cSettle.w x hx
      have h2 := hClkM x (fun h => hx (Or.inl (h.elim id False.elim)))
      exact h1.trans h2
    have hAccsLen : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
    have hLen3 : 3 ≤ (txAccSpecs c metas signers).length := hAccsLen ▸ u.b.hLen
    have hNd (a : Fin 3) : ((txAccSpecs c metas signers)[a.val]'(by omega)).isDup = false :=
      u.b.hNonDup a (u.hnd a)
    have hSlotDataLen (a : Fin 3) (sz : Nat) (hEqSz : (u.b.acct a).data.size = sz) (hLt : sz < UInt64.size) :
        sz ≤ ((txAccSpecs c metas signers)[a.val]'(by omega)).dataLen.toNat := by
      have hSl := hv.slotsValid a.val (by omega)
      unfold ValidAccSlot at hSl
      simp only [hNd a, Bool.false_eq_true, ↓reduceIte] at hSl
      have hInfo := (u.b.slot_info (i := a) (u.hnd a)).2.2.2.2.2.2.1
      have hEq : ((txAccSpecs c metas signers)[a.val]'(by omega)).dataLen =
          UInt64.ofNat (u.b.acct a).data.size := hSl.2.2.2.2.2.2.2.1.symm.trans hInfo
      have hMod : (UInt64.ofNat sz).toNat = sz := UInt64.toNat_ofNat_of_lt hLt
      rw [hEq, hEqSz, hMod]
      exact Nat.le_refl _
    have hDLen0 : Dex.size.toNat ≤ ((txAccSpecs c metas signers)[0]'(by omega)).dataLen.toNat :=
      hSlotDataLen 0 Dex.size.toNat (by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [u.hD, u.szD]) (by decide)
    have hDLen1 : Market.size.toNat ≤ ((txAccSpecs c metas signers)[1]'(by omega)).dataLen.toNat :=
      hSlotDataLen 1 Market.size.toNat (by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [u.hM, u.szM]) (by decide)
    have hDLen2 : PflOff.size.toNat ≤ ((txAccSpecs c metas signers)[2]'(by omega)).dataLen.toNat :=
      hSlotDataLen 2 PflOff.size.toNat (by
        unfold TxSlotBundle.acct Chain.acctOrEmpty
        rw [u.hP, u.szP]) (by decide)
    have hNotWall (x : Ptr)
        (h0 : ¬ ((u.b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (u.b.dataPtr 0).toNat + Dex.size.toNat))
        (h1 : ¬ ((u.b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (u.b.dataPtr 1).toNat + Market.size.toNat))
        (h2 : ¬ ((u.b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (u.b.dataPtr 2).toNat + PflOff.size.toNat))
        (hLo : ACC_MEM_LO.toNat ≤ x.toNat) :
        sSettle.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x :=
      settle_wall_agree_outside u.pf hi hSettleWall h0 h1 h2 hLo
    have hProgEq : readPubkey sChk u.b.progIdPtr = progId := by
      have hPidCpi : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) u.b.progIdPtr = progId :=
        (u.b.sPreCpi_readPubkey hCpi u.b.progIdPtr).trans (serializeTx_progId_eq c metas signers ix progId hB)
      refine Eq.trans ?_ hPidCpi
      have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := hv.accPtr_toNat (Nat.le_refl _)
      have hNo := hv.noWrap
      have hA8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + (8 : UInt64)).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
      have hProgNat : u.b.progIdPtr.toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + (UInt64.ofNat ix.size).toNat := by
        unfold TxSlotBundle.progIdPtr TxSlotBundle.specs
        rw [u64_add_toNat_noWrap (by omega), hA8]
      refine readPubkey_eq_of_mem_agree (by omega) fun x hx => ?_
      unfold inSpanNat at hx
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by omega
      have hOut : x.toNat < ACC_MEM_LO.toNat + 8 ∨
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) ≤ x.toNat := Or.inr (by omega)
      exact (hChkAcc _ hLo).trans (hNotWall _
        (data_slot_outside_pt hv (by omega) (hNd ⟨0, by omega⟩) hDLen0 hOut)
        (data_slot_outside_pt hv (by omega) (hNd ⟨1, by omega⟩) hDLen1 hOut)
        (data_slot_outside_pt hv (by omega) (hNd ⟨2, by omega⟩) hDLen2 hOut) hLo)
    refine ⟨sChk, mFound, hChkAcc, hKey.trans (congrArg Leg.market hLegChk), hProgEq ▸ hOwn, hSz, hMag, ?_⟩
    rcases hSrc with rfl | ⟨hTcPos, hTrFind, _⟩
    · exact Or.inl rfl
    · right
      have hHdrSettle (a : Nat) (ha : a < (txAccSpecs c metas signers).length) {off : Nat} (hOff : off < 88)
          (hOffStr : off < ((txAccSpecs c metas signers)[a]'ha).stride.toNat) :
          sSettle.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + UInt64.ofNat off) =
            (serializeTxWithCpi c metas signers ix progId hCpi).mem
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + UInt64.ofNat off) := by
        have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
        have hNo := hv.noWrap
        have hle := accOffsetNat_add_stride_le_total ha
        have hOffN : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hOff (by decide))
        have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + UInt64.ofNat off).toNat := by
          rw [u64_add_toNat_noWrap (by omega), hOffN]
          omega
        exact hNotWall _
          (data_slot_disjoint_hdr hv (by omega) ha (hNd ⟨0, by omega⟩) hDLen0 hOff hOffStr)
          (data_slot_disjoint_hdr hv (by omega) ha (hNd ⟨1, by omega⟩) hDLen1 hOff hOffStr)
          (data_slot_disjoint_hdr hv (by omega) ha (hNd ⟨2, by omega⟩) hDLen2 hOff hOffStr) hLo
      have hStrPos (a : Nat) (ha : a < (txAccSpecs c metas signers).length) :
          0 < ((txAccSpecs c metas signers)[a]'ha).stride.toNat := by
        have hSl := hv.slotsValid a ha
        unfold ValidAccSlot at hSl
        cases hd : ((txAccSpecs c metas signers)[a]'ha).isDup
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hSl
          have := spec_stride_ge_data hd hSl.2.2.2.2.2.2.2.2
          omega
        · unfold SerializedAccSpec.stride
          simp only [hd, ↓reduceIte]
          decide
      have hHdrOf (sX : SvmState) (hAg : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sX.mem x = sSettle.mem x)
          (a : Nat) (ha : a < (txAccSpecs c metas signers).length) :
          sX.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) =
            (serializeTxWithCpi c metas signers ix progId hCpi).mem
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) ∧
          ((serializeTxWithCpi c metas signers ix progId hCpi).mem
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) = ABI.nonDupMarker →
            sX.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + ABI.accDataLenOffset) =
              (serializeTxWithCpi c metas signers ix progId hCpi).readU64
                (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + ABI.accDataLenOffset)) := by
        have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
        have hNo := hv.noWrap
        have hle := accOffsetNat_add_stride_le_total (accs := txAccSpecs c metas signers) ha
        constructor
        · have h0 := hHdrSettle a ha (off := 0) (by omega) (hStrPos a ha)
          rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
          exact (hAg _ (by omega)).trans h0
        · intro hMk
          have hNdA : ((txAccSpecs c metas signers)[a]'ha).isDup = false := by
            have hSl := hv.slotsValid a ha
            unfold ValidAccSlot at hSl
            cases hd : ((txAccSpecs c metas signers)[a]'ha).isDup
            · rfl
            · simp only [hd, ↓reduceIte] at hSl
              exact absurd (hSl.1.symm.trans hMk) hSl.2
          have hSl := hv.slotsValid a ha
          unfold ValidAccSlot at hSl
          simp only [hNdA, Bool.false_eq_true, ↓reduceIte] at hSl
          have hStr88 := spec_stride_ge_data hNdA hSl.2.2.2.2.2.2.2.2
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a + ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat + 80 := by
            rw [u64_add_toNat_noWrap (by omega), h80]
          refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
          unfold inSpanNat at hx
          rw [hP80] at hx
          have hDiff : x.toNat - (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat < 88 := by omega
          have hDiffN : (UInt64.ofNat (x.toNat - (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat)).toNat =
              x.toNat - (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat :=
            UInt64.toNat_ofNat_of_lt (Nat.lt_trans hDiff (by decide))
          have hEqX : x = accPtr ACC_MEM_LO (txAccSpecs c metas signers) a +
              UInt64.ofNat (x.toNat - (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat) := by
            apply UInt64.toNat_inj.mp
            rw [u64_add_toNat_noWrap (by omega), hDiffN]
            omega
          rw [hEqX]
          exact (hAg _ (by
            rw [← hEqX]
            omega)).trans (hHdrSettle a ha hDiff (by omega))
      have hNumEq : sSettle.readU64 ACC_MEM_LO = UInt64.ofNat (txAccSpecs c metas signers).length := by
        rw [← hv.numAccsEq]
        refine readU64_eq_of_mem_agree (by decide) fun x hx => ?_
        exact hNotWall x
          (data_slot_outside_pt hv (by omega) (hNd ⟨0, by omega⟩) hDLen0 (Or.inl hx.2))
          (data_slot_outside_pt hv (by omega) (hNd ⟨1, by omega⟩) hDLen1 (Or.inl hx.2))
          (data_slot_outside_pt hv (by omega) (hNd ⟨2, by omega⟩) hDLen2 (Or.inl hx.2)) hx.1
      have hTcGt : tc > 0 := UInt64.lt_iff_toNat_lt.mpr hTcPos
      obtain ⟨sPreNc, hPreNcMem, hNcPre⟩ := hTsPos hTcGt
      have hPreAg (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sPreNc.mem x = sSettle.mem x :=
        hPreNcMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), id⟩)
      have hNcPreEq : AccountView.nextCursor (u.b.slotPtr 2) sPreNc = .ok (u.b.slotPtr 3) sPreNc :=
        nextCursor_of_hdr_agree (hHdrOf sPreNc hPreAg 2 (by omega)).1
          (hHdrOf sPreNc hPreAg 2 (by omega)).2 (hv.nextCursor_at (k := 2) (by omega))
      have hTsEq : ts = u.b.slotPtr 3 := (SvmStep.ok.inj (hNcPreEq.symm.trans hNcPre)).1.symm
      rw [hTsEq] at hTrFind
      have hTcNat : 3 + tc.toNat ≤ (txAccSpecs c metas signers).length := by
        rw [hNumEq] at hTc
        have hLt64 := hv.lenLt64
        by_cases hgt : UInt64.ofNat (txAccSpecs c metas signers).length > 3
        · simp only [hgt, ↓reduceIte] at hTc
          rw [hTc]
          have h3 : (3 : UInt64).toNat = 3 := rfl
          have hLenToNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat =
              (txAccSpecs c metas signers).length := UInt64.toNat_ofNat_of_lt hLt64
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hLenToNat, h3]
          omega
        · simp only [hgt, ↓reduceIte] at hTc
          rw [hTc] at hTcPos
          exact absurd hTcPos (by decide)
      obtain ⟨i, hi1, hi2, hEq⟩ := findMktInTrailLoop_slotPtr hv (hHdrOf sChk hChkAcc) hTcNat hNz hTrFind
      exact ⟨i, hi1, by omega, hEq⟩

end Percolator.Verify.TypedClearDeadLegFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedClearDeadLegFresh."
