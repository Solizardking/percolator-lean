import Percolator.Verify.AbstractVaultLpTakeoverLiqStep
import Percolator.Verify.AbstractVaultLpTakeoverLiqMode0
import Percolator.Verify.AbstractExactCoreSpecLiquidateFee
import LeanSVM.Verify.Hygiene

/-!
End-to-end VM header-preservation (`+0`, `+40..+72` owner, `+80..+88` dataLen on every non-dup
slot) for compiled `Core.dispatch` Op 12 (`handleLiquidate`, `mode = 1`) on any
`ValidSerializedInput cs ACC_MEM_LO specs 10` state with `cs.stackSp = STACK_MEM_HI` and
`cs.cpiHandler = defaultCpiHandler` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqMode1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.AbstractVaultLpTakeoverLiqAux Percolator.Verify.AbstractVaultLpTakeoverLiqVm
open Percolator.Verify.AbstractVaultLpTakeoverLiqStep Percolator.Verify.AbstractVaultLpTakeoverLiqMode0

/-- Compiled `Core.dispatch` Op 12 (`handleLiquidate`, both `mode = 0` and `mode = 1`) under
`defaultCpiHandler` preserves every non-dup slot's dup marker, owner, and dataLen. -/
theorem core_liquidate_mode1_vm_headers {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hCpi : cs.cpiHandler = defaultCpiHandler)
    (hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hNd7 : ∀ h7 : 7 < specs.length, (specs[7]'h7).isDup = false)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    ∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → cs'.mem x = cs.mem x := by
  have hLiq := dispatch_liquidate_op hv hIx0 hRun
  have hRm : StackRoom cs 2048 := by
    unfold StackRoom
    rw [hSp]
    decide
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sFresh,
    hU, hNum, hModeLd, _, hDMP, _, _, hVM, _, hiV, _, _, _, _, hInStk, _, _, _, _,
    hSettleRun, hFreshStk, hFreshStep, hMpqFresh, hPostFresh⟩ :=
    handleLiquidate_to_postFresh hRm (fun _ _ _ _ _ _ _ _ _ hU hDMP _ _ => by
      obtain ⟨hL7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd⟩ := unpack_liq_slots hv hU
      obtain ⟨s0, s1, s2⟩ := checkDMP_slots hv hL7 hNd hDMP
      exact pframe_of_slots hv (by omega) (by omega) (by omega)
        (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) (hNd ⟨2, by decide⟩) (by decide) (by decide) (by decide)
        (Nat.le_of_eq (congrArg UInt64.toNat s0).symm) (Nat.le_of_eq (congrArg UInt64.toNat s1).symm)
        (Nat.le_of_eq (congrArg UInt64.toNat s2).symm)) hLiq
  obtain ⟨hL7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd7Base⟩ := unpack_liq_slots hv hU
  obtain ⟨s0, s1, s2⟩ := checkDMP_slots hv hL7 hNd7Base hDMP
  have z0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s0).symm
  have z1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s1).symm
  have z2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s2).symm
  have n0 := hNd7Base ⟨0, by decide⟩
  have n1 := hNd7Base ⟨1, by decide⟩
  have n2 := hNd7Base ⟨2, by decide⟩
  have n6 := hNd7Base ⟨6, by decide⟩
  have pfV := pframe_of_slots hv (by omega) (by omega) (by omega) n0 n1 n2
    (by decide) (by decide) (by decide) z0 z1 z2
  have hRmIn : StackRoom sIn 56 := hInStk.2.room_after (hRm.mono (by omega))
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx (mode == 0)
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxVSet, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pfV hiV curSlot (mode == 0) sIn sSettle sf rfl rfl rfl rfl hRmIn hSF hRW hSettleRun
  have hRmFresh : StackRoom sFresh 64 := hFreshStep.room_after (hRm.mono (by omega))
  obtain ⟨liqFee, sFeeIn, sFee, hFeeStep, hMpqFeeIn, _, _, hFeeRun, hTailRun⟩ :=
    liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRmFresh hPostFresh
  have hPreToFeeIn : MemStackOr cs sFeeIn (PflFoot
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))) :=
    (hInStk.1.weaken fun _ h => h.elim).trans_same
      ((ctxVSet.w.weaken fun _ => wall_pflFoot pfV hiV).trans_same
        ((hFreshStk.1.weaken fun _ h => h.elim).trans_same (hFeeStep.2.1.weaken fun _ h => h.elim)))
  have hCpiFeeIn : sFeeIn.cpiHandler = defaultCpiHandler :=
    (hMpqFeeIn.1.trans hMpqFresh.1).trans hCpi
  have hSpFeeIn : 1200 ≤ sFeeIn.stackSp.toNat ∧ sFeeIn.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    obtain ⟨h1, h2⟩ := hFreshStep.trans hFeeStep.1
    rw [hSp] at h1 h2
    have : 2048 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, h2⟩
  have hKeep {u : SvmState} (hMem : MemStackOr cs u (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))))
      (k : Nat) (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false) (x : Ptr)
      (hx : hdrSpan specs k x) : u.mem x = cs.mem x :=
    hdr_kept hv hMem hk hNdK hx
      (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n2 hNdK z0 z1 z2 pfV hx)
  obtain ⟨hHdrFee, hRmFee⟩ : (∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → sFee.mem x = cs.mem x) ∧ StackRoom sFee 600 := by
    rcases AbstractExactCoreSpecLiquidateFee.liqFeeBlock_raw pfV hiV _ _ liqFee _ _ _ _ _ hFeeRun with
      ⟨-, rfl⟩ | ⟨-, u, c, -, mq, hSpU, hT⟩
    · exact ⟨hKeep hPreToFeeIn, ⟨by omega, hSpFeeIn.2⟩⟩
    have hMem := hPreToFeeIn.trans_same (c.w.weaken fun _ => wall_pflFoot pfV hiV)
    have hTok := checkVM_tokKey_ne_zero hVM
    rw [← tokKey_eq_of_pflFoot hv hL7 hNd7Base z0 z1 z2 pfV hMem] at hTok
    rw [← hSpU] at hSpFeeIn
    obtain ⟨hTr, hS1, hS2⟩ := defaultCpi_transfer_preserves_hdrs hv hL7 hNd7Base (mq.cpi.trans hCpiFeeIn) hTok
      ⟨by omega, hSpFeeIn.2⟩ hT
    exact ⟨fun k hk hNdK x hx => (hTr k hk hNdK x hx).trans (hKeep hMem k hk hNdK x hx), ⟨by omega, by omega⟩⟩
  exact @liqTail_any_hdrs cs sFee cs' specs hv hL7 n0 n1 n2 n6 hNd7 z0 z1 z2 pfV
    pid n sf _ curSlot mid freshCtx slotIdx mode side hiV hNum hRmFee hHdrFee hTailRun

#print axioms core_liquidate_mode1_vm_headers

end Percolator.Verify.AbstractVaultLpTakeoverLiqMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqMode1."
