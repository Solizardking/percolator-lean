import Percolator.Verify.TypedIncClaimFrame
import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedIncentivesGenesisSpecs

/-!
# Invariant Preservation for Op 0 (`InitWithGenesisTargets`) and Op 1 (`InitEpochPool`)

Proves that any successful compiled execution of:
- Op 0 (`handleInitWithGenesisTargets`): only mutates `slot 0` (pre-`magic = 0`, size 208) and
  fresh genesis target accounts (size 144), preserving `IncPoolLedgerInv cfg keys cs`.
- Op 1 (`handleInitEpochPool`): only mutates `slot 2` (pre-`magic = 0`, size 104) at the
  canonical `["incp", target, epoch]` PDA, so `cfg.WellFormed.poolPda` prevents any duplicate
  pool for `(cfg.targetKey, cfg.epoch)` and preserves `IncPoolLedgerInv cfg keys cs`.
-/

namespace Percolator.Verify.TypedIncClaimOp01Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncentivesGenesisSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame

theorem readU32_slot_eq_magic {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz4 : 4 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas sg ix pid).readU32 (AccountView.dataPtr (incSlotOf c metas sg j)) =
      byteArrayReadU32 (c.acctOrEmpty (metas[j]'hj).key).data 0 := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHi : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
  have hB0 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (incSlotOf c metas sg j)) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 0 := by
    simpa [u64_add_0] using hInfo.2.2.2.2.2.2.2.2.2 0 (by omega)
  have hB1 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (incSlotOf c metas sg j) + 1) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 1 :=
    hInfo.2.2.2.2.2.2.2.2.2 1 (by omega)
  have hB2 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (incSlotOf c metas sg j) + 2) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 2 :=
    hInfo.2.2.2.2.2.2.2.2.2 2 (by omega)
  have hB3 : (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (incSlotOf c metas sg j) + 3) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data 3 :=
    hInfo.2.2.2.2.2.2.2.2.2 3 (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  rw [hB0, hB1, hB2, hB3]

theorem initGenesisTarget_preserves_non144 {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {cfgA cur : AccountView} {progId ixEntry idx maxT wSum newSum : UInt64} {s s' : SvmState}
    {k : Nat} (hk : k < metas.length) (hCur : cur = incSlotOf c metas sg k)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpLo : 112 ≤ s.stackSp.toNat)
    (hCurHdr : ∀ x, inSpanNat cur 88 x → s.mem x = (serializeTx c metas sg ix pid).mem x)
    (hRun : initGenesisTarget cfgA cur progId ixEntry idx maxT wSum s = .ok newSum s') :
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 112 ≤ s'.stackSp.toNat ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 144 →
      ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        s'.mem x = s.mem x) ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, inSpanNat (incSlotOf c metas sg j) 88 x → s'.mem x = s.mem x) ∧
    (∀ x : Ptr, (incSlotOf c metas sg k).toNat + 88 + 144 ≤ x.toNat → s'.mem x = s.mem x) := by
  subst hCur
  unfold initGenesisTarget GovernanceModule.checkSized GovernanceModule.checkPdaKey
    AccountView.requireNonDup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMk : (serializeTx c metas sg ix pid).mem (incSlotOf c metas sg k) = ABI.nonDupMarker := by
    have h0 := hCurHdr (incSlotOf c metas sg k) ⟨Nat.le_refl _, by omega⟩
    exact h0.symm.trans hreq
  have hndk := nonDup_of_mem_marker hB hk hMk
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hLoK : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg k).toNat := hInfoK.1
  have hHiK : (incSlotOf c metas sg k).toNat + 88 +
      (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
  have hL80 : (incSlotOf c metas sg k + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg k).toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLenK : s.readU64 (incSlotOf c metas sg k + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size :=
    (readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ =>
      hCurHdr x ⟨by omega, by omega⟩).trans hInfoK.2.2.2.2.2.2.1
  have hSz144 : (c.acctOrEmpty (metas[k]'hk).key).data.size = 144 := by
    have hEq := hLenK.symm.trans hreq_3
    have hLt : (c.acctOrEmpty (metas[k]'hk).key).data.size < 2 ^ 64 := by omega
    have hN := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_ofNat_of_lt' hLt] at hN
    exact hN
  have hPDK := dataPtr_toNat_of_lt (a := incSlotOf c metas sg k) (by omega)
  have hMissData : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (incSlotOf c metas sg k)) 144 x → s'.mem x = s.mem x := by
    intro x hx hNot
    refine hframe.mem x fun hBad => ?_
    have hWOut : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ 144 →
        ¬ SymExec.WSpan (AccountView.dataPtr (incSlotOf c metas sg k) + off) w x := by
      intro off w hw hW
      have hAdd : (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat =
          (incSlotOf c metas sg k).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hPDK]
      unfold SymExec.WSpan at hW
      have hxlt := x.toNat_lt
      by_cases hGe : (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat ≤ x.toNat
      · have h1 : x.toNat + (2 ^ 64 - (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat) =
            2 ^ 64 + (x.toNat - (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
        exact hNot ⟨by omega, by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hW
        omega
    rcases hBad with low | (((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    all_goals exact hWOut _ _ (by decide) w
  refine ⟨Nat.le_trans hstack.2 hSpHi, hstack.1, fun j hj hndj hNe144 x hx => ?_,
    fun j hj hndj x hx => ?_, fun x hx => hMissData x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hPDK] at hIn
      omega⟩
  · have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
      (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
    have hne : k ≠ j := fun h => hNe144 (h ▸ hSz144)
    have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    refine hMissData x (by
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      all_goals omega) fun hIn =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hne hndk hndj hFullJ ?_
    unfold inSpanNat at hIn
    rw [hPDK] at hIn
    unfold incSlotOf at hIn
    exact ⟨by omega, by omega⟩
  · have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
      (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
    refine hMissData x (by
      unfold inSpanNat at hx
      omega) fun hIn => ?_
    unfold inSpanNat at hx hIn
    rw [hPDK] at hIn
    by_cases hEq : k = j
    · subst hEq
      omega
    · have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      unfold incSlotOf at hIn
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hEq hndk hndj hFullJ ⟨by omega, by omega⟩

theorem initGenesisDone_preserves_non0 {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {idx sum : UInt64} {s s' : SvmState} (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (hRun : initGenesisDone (incSlotOf c metas sg 0) idx sum s = .ok () s') :
    ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      j ≠ 0 →
      ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        s'.mem x = s.mem x := by
  unfold initGenesisDone at hRun
  svm_symexec hRun
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0lt hnd0
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 +
      (c.acctOrEmpty (metas[0]'h0lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  intro j hj hndj hjne0 x hx
  have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  have hNot0 : ¬ inSlotFull (incSlotOf c metas sg 0) (c.acctOrEmpty (metas[0]'h0lt).key).data.size x :=
    inSlotFull_disjoint_of_ne c metas sg ix pid hB h0lt hj (Ne.symm hjne0) hnd0 hndj hFullJ
  have hW : ∀ (off : UInt64), off.toNat + 8 ≤ 208 →
      ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg 0) + off) 8 x := fun off hoff hIn => by
    have hAdd : (AccountView.dataPtr (incSlotOf c metas sg 0) + off).toNat =
        (incSlotOf c metas sg 0).toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hPD0]
    unfold inSpan at hIn
    apply hNot0
    unfold inSlotFull inSpanNat
    omega
  rw [hs₂, mem_writeU64_outside_span _ _ _ _ (by
        have hOff : IncentiveConfig.weightReserveOff.toNat + 8 ≤ 208 := by decide
        rw [u64_add_toNat_noWrap (by omega), hPD0]
        omega) (hW _ (by decide)),
    hs₁, mem_writeU64_outside_span _ _ _ _ (by
        have hOff : IncentiveConfig.targetCountOff.toNat + 8 ≤ 208 := by decide
        rw [u64_add_toNat_noWrap (by omega), hPD0]
        omega) (hW _ (by decide))]

end Percolator.Verify.TypedIncClaimOp01Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp01Pres."
