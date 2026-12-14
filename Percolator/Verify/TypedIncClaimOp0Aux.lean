import Percolator.Verify.TypedIncClaimOp01Pres
import Percolator.Verify.TypedIncClaimCfgFrame

/-!
# Auxiliary Lemmas for Op 0 (`InitWithGenesisTargets`)

Provides `initIncentives_frame`, `nextCursor_of_hdr_agree`, `parseIxOnly_first_slot`,
`slot_succ_ge_data`, `initGenesisDone_preserves_hdr`, and `initGenesisStep_preserves`.
-/

namespace Percolator.Verify.TypedIncClaimOp0Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncentivesGenesisSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp01Pres

theorem initIncentives_frame {s s1 : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleInitIncentives ACC_MEM_LO s = .ok () s1) :
    ∃ n cfgA ixS pidPtr mintA tokA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok mintA s ∧
      AccountView.nextCursor mintA s = .ok tokA s ∧
      n ≥ 3 ∧ s.mem cfgA = ABI.nonDupMarker ∧ s.mem mintA = ABI.nonDupMarker ∧
      s.mem tokA = ABI.nonDupMarker ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfgA) = 0 ∧
      s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 144 ≤ s1.stackSp.toNat ∧
      ∀ (_hCfgHi : (AccountView.dataPtr cfgA).toNat + 208 < 2 ^ 64) (x : Ptr),
        ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ ((AccountView.dataPtr cfgA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfgA).toNat + 208) →
        s1.mem x = s.mem x := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleInitIncentives GovernanceModule.checkRec checkTokenProg
    GovernanceModule.checkSplMint AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, tokProg, hparse, hcursor, hcursor_1,
    hreq.1, hreq_1, hreq_9, hreq_7, hreq_3, by simpa [u64_add_0] using hreq_4,
    Nat.le_trans hstack.2 hHi, by
      have := hstack.1
      omega, fun hCfgHi x hx hNC => hframe.mem x fun bad => ?_⟩
  rcases bad with low |
    ((((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · omega
  all_goals exact wspan_sub0 hCfgHi (by decide) hNC w

theorem nextCursor_of_hdr_agree {s0 s : SvmState} {a b : AccountView}
    (hMk : s0.mem a = ABI.nonDupMarker) (hHi : a.toNat + 88 < 2 ^ 64)
    (hAgree : ∀ x, inSpanNat a 88 x → s.mem x = s0.mem x)
    (hC0 : AccountView.nextCursor a s0 = .ok b s0) :
    AccountView.nextCursor a s = .ok b s := by
  have h0 : s.mem a = ABI.nonDupMarker := (hAgree a ⟨Nat.le_refl _, by omega⟩).trans hMk
  have hLA : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLen : s.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hAgree x ⟨by omega, by omega⟩
  unfold AccountView.nextCursor at hC0 ⊢
  simp only [bind, SolanaM.bind, pure, SolanaM.pure, rawLoadU8, rawLoadU64, SvmState.readU8,
    hMk, h0, beq_self_eq_true, ↓reduceIte, hLen, SvmStep.ok.injEq] at hC0 ⊢
  exact hC0

theorem slot_succ_ge_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k j : Nat} (hk : k < metas.length) (hj : j < metas.length) (hkj : k < j)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false) :
    (incSlotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size ≤
      (incSlotOf c metas sg j).toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hL := txAccSpecs_length c metas sg
  have hBk := hv.accPtr_toNat (k := k) (by omega)
  have hBk1 := hv.accPtr_toNat (k := k + 1) (by omega)
  have hBj := hv.accPtr_toNat (k := j) (by omega)
  have hMo1 := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := k) (j := k + 1) (by omega) (by omega)
  have hMo2 := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := k + 1) (j := j) (by omega) (by omega)
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hC0 := hv.nextCursor_at (k := k) (by omega)
  unfold AccountView.nextCursor at hC0
  simp only [bind, SolanaM.bind, pure, SolanaM.pure, rawLoadU8, rawLoadU64, SvmState.readU8,
    hInfoK.2.2.1, beq_self_eq_true, ↓reduceIte, hInfoK.2.2.2.2.2.2.1, SvmStep.ok.injEq] at hC0
  have hM := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hSzLt : (c.acctOrEmpty (metas[k]'hk).key).data.size < 2 ^ 64 := by
    have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    omega
  have hStr := accStride_bounds (UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size) (by
    rw [UInt64.toNat_ofNat_of_lt' hSzLt]
    exact hM)
  rw [UInt64.toNat_ofNat_of_lt' hSzLt] at hStr
  have hEq1 := congrArg UInt64.toNat hC0.1.symm
  rw [UInt64.toNat_add] at hEq1
  have hLeK : (incSlotOf c metas sg k).toNat ≤ (incSlotOf c metas sg (k + 1)).toNat := by
    unfold incSlotOf
    rw [hBk, hBk1]
    omega
  have hLeJ : (incSlotOf c metas sg (k + 1)).toNat ≤ (incSlotOf c metas sg j).toNat := by
    unfold incSlotOf
    rw [hBk1, hBj]
    omega
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold incSlotOf at hLeK hLeJ ⊢
  omega

abbrev GenStepInv (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (k : Nat) (s : SvmState) : Prop :=
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ 1680 - 112 * (k - 3) ≤ s.stackSp.toNat ∧
  (∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
    ∀ x, inSpanNat (incSlotOf c metas sg j) 88 x → s.mem x = (serializeTx c metas sg ix pid).mem x) ∧
  (∀ j (_hj : j < metas.length), k ≤ j →
    s.mem (incSlotOf c metas sg j) = (serializeTx c metas sg ix pid).mem (incSlotOf c metas sg j))

abbrev GenPreserves (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (s sPost : SvmState) : Prop :=
  (∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
    j ≠ 0 → (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 144 →
    ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = s.mem x) ∧
  (∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
    ∀ x, inSpanNat (incSlotOf c metas sg j) 88 x → sPost.mem x = s.mem x)

theorem initGenesisDone_preserves_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {idx sum : UInt64} {s sPost : SvmState} (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (hRun : initGenesisDone (incSlotOf c metas sg 0) idx sum s = .ok () sPost) :
    GenPreserves c metas sg s sPost := by
  refine ⟨fun j hj hndj hj0 _ x hx =>
      initGenesisDone_preserves_non0 (pid := pid) hB h0lt hnd0 hSz0 hRun j hj hndj hj0 x hx,
    fun j hj hndj x hx => ?_⟩
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0lt hnd0
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 +
      (c.acctOrEmpty (metas[0]'h0lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  unfold initGenesisDone at hRun
  svm_symexec hRun
  have hW : ∀ (off : UInt64), off.toNat + 8 ≤ 208 →
      ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg 0) + off) 8 x := fun off hoff hIn => by
    have hAdd : (AccountView.dataPtr (incSlotOf c metas sg 0) + off).toNat =
        (incSlotOf c metas sg 0).toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hPD0]
    unfold inSpan at hIn
    rw [hAdd] at hIn
    by_cases hj0 : j = 0
    · subst hj0
      unfold inSpanNat at hx
      omega
    · have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSpanNat at hx
        unfold inSlotFull inSpanNat
        omega
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h0lt hj (Ne.symm hj0) hnd0 hndj hFullJ (by
        unfold inSlotFull inSpanNat
        unfold incSlotOf at hIn
        omega)
  rw [hs₂, mem_writeU64_outside_span _ _ _ _ (by
        have hOff : IncentiveConfig.weightReserveOff.toNat + 8 ≤ 208 := by decide
        rw [u64_add_toNat_noWrap (by omega), hPD0]
        omega) (hW _ (by decide)),
    hs₁, mem_writeU64_outside_span _ _ _ _ (by
        have hOff : IncentiveConfig.targetCountOff.toNat + 8 ≤ 208 := by decide
        rw [u64_add_toNat_noWrap (by omega), hPD0]
        omega) (hW _ (by decide))]

theorem initGenesisStep_preserves {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    {nextStep : AccountView → UInt64 → UInt64 → SolanaM Unit}
    {n : UInt64} (hn : n = UInt64.ofNat metas.length) {progId ixBase : Ptr}
    {k : Nat} (hk3 : 3 ≤ k) (hk17 : k ≤ 17)
    (hNext : ∀ {idx sum : UInt64} {s sPost : SvmState},
      idx.toNat + 3 = k + 1 → GenStepInv c metas sg ix pid (k + 1) s →
      nextStep (incSlotOf c metas sg (k + 1)) idx sum s = .ok () sPost →
      GenPreserves c metas sg s sPost)
    {idx count maxT sum : UInt64} {s sPost : SvmState}
    (hIdx : idx.toNat + 3 = k) (hInv : GenStepInv c metas sg ix pid k s)
    (hRun : initGenesisStep n (incSlotOf c metas sg 0) progId ixBase (incSlotOf c metas sg k)
      idx count maxT sum nextStep s = .ok () sPost) :
    GenPreserves c metas sg s sPost := by
  unfold initGenesisStep at hRun
  split at hRun
  · obtain ⟨_, s0', hReqN, hRun1⟩ := (bind_ok_iff ..).mp hRun
    simp only [SolanaM.require] at hReqN
    by_cases hNGe : n ≥ idx + 4
    · simp only [hNGe, decide_true, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at hReqN
      have hEqS0 : s0' = s := hReqN.2.symm
      subst hEqS0
      have hkLt : k < metas.length := by
        have h4 := UInt64.le_iff_toNat_le.mp hNGe
        rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h4
        have h4c : (4 : UInt64).toNat = 4 := rfl
        have hAdd : (idx + 4).toNat = idx.toNat + 4 := by
          rw [u64_add_toNat_noWrap (by omega), h4c]
        omega
      obtain ⟨newSum, s1, hT, hRun2⟩ := (bind_ok_iff ..).mp hRun1
      have hCurNonDup : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hkLt)).isDup = false := by
        unfold initGenesisTarget GovernanceModule.checkSized AccountView.requireNonDup at hT
        simp only [bind_assoc] at hT
        svm_symexec hT
        exact nonDup_of_mem_marker hB hkLt ((hInv.2.2.2 k hkLt (Nat.le_refl _)).symm.trans hreq)
      have hT1 := initGenesisTarget_preserves_non144 (pid := pid) hB hkLt rfl hInv.1 (by omega)
        (hInv.2.2.1 k hkLt hCurNonDup) hT
      have hInfoK := serializeTx_slot_info c metas sg ix pid hB hkLt hCurNonDup
      have hHiK : (incSlotOf c metas sg k).toNat + 88 +
          (c.acctOrEmpty (metas[k]'hkLt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
      have hHdr1 : ∀ j (hj : j < metas.length),
          ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
          ∀ x, inSpanNat (incSlotOf c metas sg j) 88 x → s1.mem x = (serializeTx c metas sg ix pid).mem x :=
        fun j hj hndj x hx => (hT1.2.2.2.1 j hj hndj x hx).trans (hInv.2.2.1 j hj hndj x hx)
      split at hRun2
      · have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
        have hL := txAccSpecs_length c metas sg
        have hC1 := nextCursor_of_hdr_agree hInfoK.2.2.1 (by omega) (hHdr1 k hkLt hCurNonDup)
          (hv.nextCursor_at (k := k) (by omega))
        obtain ⟨nxt, s1', hCcur, hRun3⟩ := (bind_ok_iff ..).mp hRun2
        have hNxt : nxt = incSlotOf c metas sg (k + 1) ∧ s1' = s1 := by
          have := hCcur.symm.trans hC1
          exact SvmStep.ok.inj this
        rw [hNxt.1, hNxt.2] at hRun3
        have hSzK : (c.acctOrEmpty (metas[k]'hkLt).key).data.size = 144 := by
          unfold initGenesisTarget GovernanceModule.checkSized AccountView.requireNonDup at hT
          simp only [bind_assoc] at hT
          svm_symexec hT
          have hLA : (incSlotOf c metas sg k + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg k).toNat + 80 :=
            u64_add_toNat_noWrap (by
              have : ABI.accDataLenOffset.toNat = 80 := rfl
              omega)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hLk0 : (serializeTx c metas sg ix pid).readU64 (incSlotOf c metas sg k + ABI.accDataLenOffset) =
              IncentiveTarget.size :=
            (readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
              hInv.2.2.1 k hkLt hCurNonDup x ⟨by omega, by omega⟩).symm.trans hreq_3
          exact slot_sz_of_dataLen (pid := pid) hB hkLt hCurNonDup hLk0
        have hInv1 : GenStepInv c metas sg ix pid (k + 1) s1 :=
          ⟨hT1.1, by omega, hHdr1, fun j hj hkj =>
            (hT1.2.2.2.2 _ (by
              have hGe := slot_succ_ge_data (pid := pid) hB hkLt hj (by omega) hCurNonDup
              omega)).trans (hInv.2.2.2 j hj (by omega))⟩
        have hAdd1 : (idx + 1).toNat + 3 = k + 1 := by
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by omega), h1]
          omega
        have hP := hNext hAdd1 hInv1 hRun3
        exact ⟨fun j hj hndj hj0 hj144 x hx => (hP.1 j hj hndj hj0 hj144 x hx).trans (hT1.2.2.1 j hj hndj hj144 x hx),
          fun j hj hndj x hx => (hP.2 j hj hndj x hx).trans (hT1.2.2.2.1 j hj hndj x hx)⟩
      · have hD := initGenesisDone_preserves_hdr (pid := pid) hB h0lt hnd0 hSz0 hRun2
        exact ⟨fun j hj hndj hj0 hj144 x hx => (hD.1 j hj hndj hj0 hj144 x hx).trans (hT1.2.2.1 j hj hndj hj144 x hx),
          fun j hj hndj x hx => (hD.2 j hj hndj x hx).trans (hT1.2.2.2.1 j hj hndj x hx)⟩
    · simp only [hNGe, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hReqN
      cases hReqN
  · exact initGenesisDone_preserves_hdr (pid := pid) hB h0lt hnd0 hSz0 hRun

end Percolator.Verify.TypedIncClaimOp0Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp0Aux."
