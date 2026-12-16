/- Percolator.Verify.AbstractClearDeadLegTx (#160/#25, #171 Swap #10):
   Agave `Core.dispatch` Op 13 sibling-freshness, trailing-market provenance & `AbstractMaintStep`. -/
import Percolator.Verify.AbstractClearDeadLegFresh
set_option autoImplicit false
namespace Percolator.Verify.AbstractClearDeadLegTx
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreMaintOps
open Percolator.Verify.AbstractClearDeadLegFresh
/-- Unfold `Core.dispatch` on `IxOp.clearDeadLeg` directly to `handleClearDeadLeg`. -/
theorem core_dispatch_eq_clearDeadLeg {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hByte : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = IxOp.clearDeadLeg := by
    have h0 := serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) hLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at h0
    exact (congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) _).trans h0
  unfold Core.dispatch at hDisp
  svm_symexec hDisp
  cases hv.parseIxOnly_valid.symm.trans hparse
  simpa (config := { decide := true }) only [u64_add_0, hByte, ↓reduceIte] using hDisp
private theorem nextCursor_of_hdr_agree {acc ts : Ptr} {s0 s1 : SvmState} (hDup : s1.mem acc = s0.mem acc)
    (hLen : s0.mem acc = ABI.nonDupMarker →
      s1.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset))
    (hNc : AccountView.nextCursor acc s0 = .ok ts s0) : AccountView.nextCursor acc s1 = .ok ts s1 := by
  rw [nextCursor_ok_iff] at hNc ⊢
  refine ⟨rfl, ?_⟩
  rw [show s1.readU8 acc = s0.readU8 acc from hDup]
  by_cases hEq : s0.readU8 acc = ABI.nonDupMarker
  · simpa only [beq_iff_eq.mpr hEq, ↓reduceIte, hLen hEq] using hNc.2
  · simpa only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] using hNc.2
private theorem inDirtyDataSlots_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {dirty : List Nat} {x : Ptr} (hx : b.inDirtyDataSlots dirty x) :
    ∃ a : Fin k, (b.slotPtr a.val).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr (a.val + 1)).toNat := by
  obtain ⟨a, _, hnd, hIn⟩ := hx
  have hI := b.slot_info hnd
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId b.hB
  have hLenS : a.val < (txAccSpecs c metas signers).length :=
    (txAccSpecs_length c metas signers).symm ▸ Nat.lt_of_lt_of_le a.isLt b.hLen
  have hpa : (b.slotPtr a.val).toNat = _ := hv.accPtr_toNat (Nat.le_of_lt hLenS)
  have hpa1 : (b.slotPtr (a.val + 1)).toNat = _ := hv.accPtr_toNat hLenS
  have hSucc := accOffsetNat_succ hLenS
  have hSlot := hv.slotsValid a.val hLenS
  have hNdF := b.hNonDup a hnd
  simp only [ValidAccSlot, hNdF, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hStr := (accStride_bounds _ hSlot.2.2.2.2.2.2.2.2).1
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
  have hDLen : ((txAccSpecs c metas signers)[a.val]'hLenS).dataLen.toNat = (b.acct a).data.size :=
    (congrArg UInt64.toNat (hSlot.2.2.2.2.2.2.2.1.symm.trans hI.2.2.2.2.2.2.1)).trans
      (UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (b.hB.2.1 (b.accMeta a) (List.getElem_mem (Nat.lt_of_lt_of_le a.isLt b.hLen)))))
  unfold TxSlotBundle.dataPtr inSpanNat at hIn
  rw [hPD] at hIn
  have hS : 88 + (b.acct a).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      ((txAccSpecs c metas signers)[a.val]'hLenS).stride.toNat := by
    simp only [SerializedAccSpec.stride, hNdF, Bool.false_eq_true, ↓reduceIte]
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  exact ⟨a, by omega, by omega⟩
private theorem findMktInTrailLoop_slotPtr {s0 sChk : SvmState} {input lpKey mFound : Ptr}
    {accs : List SerializedAccSpec} {ixLen rem : UInt64} (hv : ValidSerializedInput s0 input accs ixLen)
    (hHdr : ∀ j (_hj : j < accs.length), sChk.mem (accPtr input accs j) = s0.mem (accPtr input accs j) ∧
      (s0.mem (accPtr input accs j) = ABI.nonDupMarker →
        sChk.readU64 (accPtr input accs j + ABI.accDataLenOffset) =
          s0.readU64 (accPtr input accs j + ABI.accDataLenOffset)))
    {k : Nat} (hk : k + rem.toNat ≤ accs.length) (hNz : mFound ≠ 0)
    (hRun : findMktInTrailLoop (accPtr input accs k) lpKey rem sChk = .ok mFound sChk) :
    ∃ i : Nat, k ≤ i ∧ i < k + rem.toNat ∧ mFound = accPtr input accs i := by
  induction hn : rem.toNat generalizing k rem with
  | zero =>
    unfold findMktInTrailLoop at hRun
    have hNot : ¬ (rem > 0) := fun hgt => Nat.not_lt_zero _ (hn ▸ UInt64.lt_iff_toNat_lt.mp hgt)
    simp only [hNot, ↓reduceDIte, pure, SolanaM.pure, SvmStep.ok.injEq] at hRun
    exact absurd hRun.1.symm hNz
  | succ r ih =>
    have hGt : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_eq (Nat.zero_lt_succ r) hn.symm)
    have hKlt : k < accs.length := by omega
    unfold findMktInTrailLoop at hRun
    simp only [hGt, ↓reduceDIte] at hRun
    have hStep (hNext : (do
          let nxt ← AccountView.nextCursor (accPtr input accs k)
          findMktInTrailLoop nxt lpKey (rem - 1)) sChk = .ok mFound sChk) :
        ∃ i : Nat, k ≤ i ∧ i < k + (r + 1) ∧ mFound = accPtr input accs i := by
      obtain ⟨nxt, s1, hNc, hRec⟩ := (bind_ok_iff ..).mp hNext
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj
        ((nextCursor_of_hdr_agree (hHdr k hKlt).1 (hHdr k hKlt).2 (hv.nextCursor_at hKlt)).symm.trans hNc)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hSub : (rem - 1).toNat = r := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, hn]
        omega
      obtain ⟨i, hi1, hi2, hEq⟩ := ih (k := k + 1) (rem := rem - 1) (by omega) hRec hSub
      exact ⟨i, by omega, by omega, hEq⟩
    cases hb1 : (sChk.readU8 (accPtr input accs k) == ABI.nonDupMarker)
    · exact hStep (by simpa only [rawLoadU8, bind, SolanaM.bind, hb1, Bool.false_eq_true, ↓reduceIte] using hRun)
    · simp only [rawLoadU8, bind, SolanaM.bind, hb1, ↓reduceIte] at hRun
      obtain ⟨eqB, sEq, hPeq, hTail⟩ := (bind_ok_iff ..).mp hRun
      obtain rfl := PureM.pubkeyEq _ _ sChk eqB sEq hPeq
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hTail
        exact hStep hTail
      · simp only [↓reduceIte, pure, SolanaM.pure, SvmStep.ok.injEq] at hTail
        exact ⟨k, Nat.le_refl _, by omega, hTail.1.symm⟩
/-- **`Core.dispatch` Op 13 (`clearDeadLeg`) Sibling-Freshness + Serialized Trailing-Market Provenance.** -/
theorem core_dispatch_clearDeadLeg_shortfall_siblings_fresh {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId hCpi
    ∃ (u : DMPCtx c metas signers ix progId) (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      Core.Kernels.getClockSlot s = .ok curSlot sClk ∧ slotIdx.toNat < 8 ∧
      findLegLoop (u.b.dataPtr 2) (Market.read s (u.b.dataPtr 1)).marketId 0 sClk = .ok slotIdx sClk ∧
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) slotIdx curSlot true sClk =
        .ok sf sSettle ∧
      (sf > 0 → Op13ShortfallSiblingsFresh ACC_MEM_LO (u.b.slotPtr 1) (u.b.slotPtr 2) u.b.progIdPtr curSlot sSettle ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
          (legAt s (u.b.dataPtr 2) j).active ≠ 0 → (legAt s (u.b.dataPtr 2) j).side ≠ SIDE_FLAT →
          (legAt s (u.b.dataPtr 2) j).lastRefreshSlot = curSlot) ∧
        (∀ j : UInt64, j.toNat < 8 → (legAt sSettle (u.b.dataPtr 2) j).active ≠ 0 →
          (legAt sSettle (u.b.dataPtr 2) j).side ≠ SIDE_FLAT →
          ∃ sChk mFound, (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sChk.mem x = sSettle.mem x) ∧
            accKey sChk mFound = (legAt sSettle (u.b.dataPtr 2) j).market ∧ accOwner sChk mFound = progId ∧
            sChk.readU64 (mFound + ABI.accDataLenOffset) = Market.size ∧
            (Market.read sChk (AccountView.dataPtr mFound)).magic = MAGIC_MARKET ∧
            (mFound = u.b.slotPtr 1 ∨ ∃ i : Nat, 3 ≤ i ∧ i < metas.length ∧ mFound = u.b.slotPtr i))) := by
  dsimp only
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hRun := core_dispatch_eq_clearDeadLeg hB hLen hOp hDisp
  have hRunC := hRun
  unfold handleClearDeadLeg at hRunC
  obtain ⟨⟨_, _, _, _, _⟩, _, hP0, _, _, hChk, _, _, hR1, _, _, hR2, _⟩ := (by simpa only [bind_ok_iff] using hRunC :
    ∃ a b, _ ∧ ∃ c d, _ ∧ ∃ e f, _ ∧ ∃ g i, _ ∧ _)
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, _, _, _⟩ := dmp_prefix hCpi hB hP0 hChk hR1 hR2
  have hRoom := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi (k := 360)
    (by omega)
  obtain ⟨_, _, _, _, _, sClk, sSettle, curSlot, slotIdx, sf, hParse, hClk, hi, hFind, hSettle, hClkM, hOther,
    hFresh⟩ := handleClearDeadLeg_shortfall_siblings_fresh hRoom hRun fun _ _ _ _ _ _ hP' => by
      cases hP0.symm.trans hP'
      exact u.pf
  cases hP0.symm.trans hParse
  refine ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hi, hFind, hSettle, fun hSfPos => ?_⟩
  have hFr := hFresh hSfPos
  refine ⟨hFr, fun j hj hne hA hS => ?_, fun j hj hA hS => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAll⟩ := hFr
    have hEq : legAt sSettle (u.b.dataPtr 2) j =
        legAt (serializeTxWithCpi c metas signers ix progId hCpi) (u.b.dataPtr 2) j := hOther j hj hne
    exact hEq ▸ (hAll j hj (hEq.symm ▸ hA) (hEq.symm ▸ hS)).1
  · obtain ⟨_, tc, ts, _, _, _, hTc, _, hTsPos, _, _, _, _, hAll⟩ := hFr
    obtain ⟨sChk, _, hChkAcc, hLegChk, _, mFound, hNz, hKey, hSrc, hOwn, hSz, hMag, _⟩ := (hAll j hj hA hS).2
    have hClkS := (o13_clock (hRoom.mono (by omega)) hClk).2
    obtain ⟨_, _, _, _, cSettle, _, _, _⟩ :=
      o10_core u.pf hi curSlot true sClk sSettle sf rfl rfl rfl rfl (o13_room hRoom hClkS (by omega)) hSettle
    let accs := txAccSpecs c metas signers
    let s0 := serializeTxWithCpi c metas signers ix progId hCpi
    have hv : ValidSerializedInput s0 ACC_MEM_LO accs (UInt64.ofNat ix.size) := hv
    have hDirty : MemStackOr s0 sSettle (u.b.inDirtyDataSlots [0, 1, 2]) := fun x hx =>
      (cSettle.w x (fun h => hx (h.elim Or.inl fun hw =>
        Or.inr (dmp_foot_dirty u (AbstractKernelInvPfl.wall_pflFoot u.pf hi hw))))).trans
        (hClkM x (fun h => hx (Or.inl (h.elim id False.elim))))
    have hAccsLen : accs.length = metas.length := txAccSpecs_length c metas signers
    have hLen3 : 3 ≤ accs.length := hAccsLen ▸ u.b.hLen
    have hStkLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hOutAg (x : Ptr) (hLo : ACC_MEM_LO.toNat ≤ x.toNat) (hNot : ¬ u.b.inDirtyDataSlots [0, 1, 2] x) :
        sSettle.mem x = s0.mem x := hDirty x (not_or.mpr ⟨by omega, hNot⟩)
    have hNotIn (x : Ptr) (hOut : x.toNat < ACC_MEM_LO.toNat + 8 ∨
        ACC_MEM_LO.toNat + 8 + totalAccsBytes accs ≤ x.toNat) : ¬ u.b.inDirtyDataSlots [0, 1, 2] x := by
      intro hIn
      obtain ⟨a, ha1, ha2⟩ := inDirtyDataSlots_bounds u.b hIn
      have hpa : (u.b.slotPtr a.val).toNat = _ := hv.accPtr_toNat (k := a.val) (by omega)
      have hpa1 : (u.b.slotPtr (a.val + 1)).toNat = _ := hv.accPtr_toNat (k := a.val + 1) (by omega)
      have hle := accOffsetNat_add_stride_le_total (accs := accs) (by omega : a.val < accs.length)
      have hSucc := accOffsetNat_succ (accs := accs) (by omega : a.val < accs.length)
      omega
    have hProgEq : readPubkey sChk u.b.progIdPtr = progId := by
      have hNo := hv.noWrap
      have hAfter : (afterAccsPtr ACC_MEM_LO accs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes accs :=
        hv.accPtr_toNat (Nat.le_refl accs.length)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hA8 : (afterAccsPtr ACC_MEM_LO accs + (8 : UInt64)).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes accs + 8 := by rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
      have hProgNat : u.b.progIdPtr.toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes accs + 8 + (UInt64.ofNat ix.size).toNat := by
        change (afterAccsPtr ACC_MEM_LO accs + 8 + UInt64.ofNat ix.size).toNat = _
        rw [u64_add_toNat_noWrap (by omega), hA8]
      refine (readPubkey_eq_of_mem_agree (by omega) fun x hx => ?_).trans
        ((u.b.sPreCpi_readPubkey hCpi u.b.progIdPtr).trans (serializeTx_progId_eq c metas signers ix progId hB))
      unfold inSpanNat at hx
      exact (hChkAcc _ (by omega)).trans (hOutAg _ (by omega) (hNotIn _ (Or.inr (by omega))))
    refine ⟨sChk, mFound, hChkAcc, hKey.trans (congrArg Leg.market hLegChk), hProgEq ▸ hOwn, hSz, hMag, ?_⟩
    rcases hSrc with rfl | ⟨hTcPos, hTrFind, _⟩
    · exact Or.inl rfl
    · right
      have hHdrSettle (a : Nat) (ha : a < accs.length) {off : Nat} (hOff : off < 88)
          (hOffStr : off < (accs[a]'ha).stride.toNat) :
          sSettle.mem (accPtr ACC_MEM_LO accs a + UInt64.ofNat off) =
            s0.mem (accPtr ACC_MEM_LO accs a + UInt64.ofNat off) := by
        have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
        have hNo := hv.noWrap
        have hle := accOffsetNat_add_stride_le_total ha
        have hOffN : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hOff (by decide))
        have hxN : (accPtr ACC_MEM_LO accs a + UInt64.ofNat off).toNat = (accPtr ACC_MEM_LO accs a).toNat + off := by
          rw [u64_add_toNat_noWrap (by omega), hOffN]
        refine hOutAg _ (by omega) fun hIn => ?_
        obtain ⟨k, hk1, hk2⟩ := inDirtyDataSlots_bounds u.b hIn
        have hpk : (u.b.slotPtr k.val).toNat = _ := hv.accPtr_toNat (k := k.val) (by omega)
        have hpk1 : (u.b.slotPtr (k.val + 1)).toNat = _ := hv.accPtr_toNat (k := k.val + 1) (by omega)
        by_cases hle' : a ≤ k.val
        · exact absurd (accOffsetNat_mono hle' (by omega : k.val ≤ accs.length)) (by omega)
        · exact absurd (accOffsetNat_mono (show k.val + 1 ≤ a by omega) (Nat.le_of_lt ha)) (by omega)
      have hHdrOf (sX : SvmState) (hAg : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sX.mem x = sSettle.mem x)
          (a : Nat) (ha : a < accs.length) :
          sX.mem (accPtr ACC_MEM_LO accs a) = s0.mem (accPtr ACC_MEM_LO accs a) ∧
          (s0.mem (accPtr ACC_MEM_LO accs a) = ABI.nonDupMarker →
            sX.readU64 (accPtr ACC_MEM_LO accs a + ABI.accDataLenOffset) =
              s0.readU64 (accPtr ACC_MEM_LO accs a + ABI.accDataLenOffset)) := by
        have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
        have hNo := hv.noWrap
        have hle := accOffsetNat_add_stride_le_total ha
        have hSl := hv.slotsValid a ha
        have hStr88 (hNdA : (accs[a]'ha).isDup = false) : 88 ≤ (accs[a]'ha).stride.toNat := by
          simp only [ValidAccSlot, hNdA, Bool.false_eq_true, ↓reduceIte] at hSl
          simp only [SerializedAccSpec.stride, hNdA, Bool.false_eq_true, ↓reduceIte]
          have := (accStride_bounds _ hSl.2.2.2.2.2.2.2.2).1
          omega
        refine ⟨?_, fun hMk => ?_⟩
        · have hStrPos : 0 < (accs[a]'ha).stride.toNat := by
            cases hd : (accs[a]'ha).isDup
            · exact Nat.lt_of_lt_of_le (by decide) (hStr88 hd)
            · simp only [SerializedAccSpec.stride, hd, ↓reduceIte]
              decide
          have h0 := hHdrSettle a ha (off := 0) (by omega) hStrPos
          rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
          exact (hAg _ (by omega)).trans h0
        · have hNdA : (accs[a]'ha).isDup = false := by
            cases hd : (accs[a]'ha).isDup
            · rfl
            · simp only [ValidAccSlot, hd, ↓reduceIte] at hSl
              exact absurd (hSl.1.symm.trans hMk) hSl.2
          have hS88 := hStr88 hNdA
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hP80 : (accPtr ACC_MEM_LO accs a + ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO accs a).toNat + 80 := by rw [u64_add_toNat_noWrap (by omega), h80]
          refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
          unfold inSpanNat at hx
          rw [hP80] at hx
          have hDiff : x.toNat - (accPtr ACC_MEM_LO accs a).toNat < 88 := by omega
          have hDN : (UInt64.ofNat (x.toNat - (accPtr ACC_MEM_LO accs a).toNat)).toNat =
              x.toNat - (accPtr ACC_MEM_LO accs a).toNat := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hDiff (by decide))
          have hEqX : x = accPtr ACC_MEM_LO accs a + UInt64.ofNat (x.toNat - (accPtr ACC_MEM_LO accs a).toNat) :=
            UInt64.toNat_inj.mp (Eq.symm ((u64_add_toNat_noWrap (by omega)).trans (by omega)))
          have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by omega
          rw [hEqX]
          exact (hAg _ (hEqX ▸ hxLo)).trans (hHdrSettle a ha hDiff (by omega))
      have hNumEq : sSettle.readU64 ACC_MEM_LO = UInt64.ofNat accs.length :=
        (readU64_eq_of_mem_agree (by decide) fun x hx => hOutAg x hx.1 (hNotIn x (Or.inl hx.2))).trans hv.numAccsEq
      obtain ⟨sPreNc, hPreNcMem, hNcPre⟩ := hTsPos (UInt64.lt_iff_toNat_lt.mpr hTcPos)
      have hPreAg (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : sPreNc.mem x = sSettle.mem x :=
        hPreNcMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), id⟩)
      have hNcPreEq := nextCursor_of_hdr_agree (hHdrOf sPreNc hPreAg 2 (by omega)).1
        (hHdrOf sPreNc hPreAg 2 (by omega)).2 (hv.nextCursor_at (k := 2) (by omega))
      rw [(SvmStep.ok.inj (hNcPreEq.symm.trans hNcPre)).1.symm] at hTrFind
      have hTcNat : 3 + tc.toNat ≤ accs.length := by
        rw [hNumEq] at hTc
        have hLenN : (UInt64.ofNat accs.length).toNat = accs.length :=
          UInt64.toNat_ofNat_of_lt (show accs.length < UInt64.size from hv.lenLt64)
        have h3 : (3 : UInt64).toNat = 3 := rfl
        by_cases hgt : UInt64.ofNat accs.length > 3
        · simp only [hgt, ↓reduceIte] at hTc
          rw [hTc, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hLenN, h3]
          omega
        · exact absurd ((by simpa only [hgt, ↓reduceIte] using hTc : tc = 0) ▸ hTcPos) (by decide)
      obtain ⟨i, hi1, hi2, hEq⟩ := findMktInTrailLoop_slotPtr hv (hHdrOf sChk hChkAcc) hTcNat hNz hTrFind
      exact ⟨i, hi1, by omega, hEq⟩
/-- **Upgraded Layer-1 + Freshness:** `Core.dispatch` Op 13 refines `AbstractMaintStep` & enforces freshness. -/
theorem core_dispatch_clearDeadLeg_abstract_and_fresh {c : Chain} {w : AbstractWorld} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix) (hLen : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    (∃ w', AbsRel progId (commitTx c metas signers sPost) w' ∧ AbstractMaintStep w w') ∧
    (let s := serializeTxWithCpi c metas signers ix progId hCpi
     ∃ (u : DMPCtx c metas signers ix progId) (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
       Core.Kernels.getClockSlot s = .ok curSlot sClk ∧ slotIdx.toNat < 8 ∧
       settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) slotIdx curSlot true sClk = .ok sf sSettle ∧
       (sf > 0 → Op13ShortfallSiblingsFresh ACC_MEM_LO (u.b.slotPtr 1) (u.b.slotPtr 2)
         u.b.progIdPtr curSlot sSettle)) :=
  ⟨let ⟨w', hR', .mk _ hS⟩ :=
     compiled_op13_refines_abstract hR hB (core_dispatch_eq_clearDeadLeg hB hLen hOp hDisp)
   ⟨w', hR', _, hS⟩,
   let ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hi, _, hSettle, hFresh⟩ :=
     core_dispatch_clearDeadLeg_shortfall_siblings_fresh hB hLen hOp hDisp
   ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hi, hSettle, fun h => (hFresh h).1⟩⟩
end Percolator.Verify.AbstractClearDeadLegTx
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractClearDeadLegTx."
