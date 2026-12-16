import Percolator.Verify.AbstractLinkedCpiTx
import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
import Percolator.Verify.AbstractAuthenticModuleWithdrawStage
import LeanSVM.Verify.Hygiene
/-! # `InsuranceModule` Op 2 as a Linked-CPI Caller (`AbstractInsDelayedWithdrawTx`, Issue #171)

The `Withdraw` counterpart of `AbstractLinkedCpiTx.deposit_linkedCpiTx`.  `withdrawPre` is `handleWithdrawK 0` up
to its PDA-signed 7-account Core `WithdrawInsurance` CPI, and `withdraw_linkedCpiTx` packages a withdraw dispatch
that reaches the syscall at `sPre` as an `AbstractLinkedCpiTx.LinkedCpiTx`.  A concrete withdraw witness supplies
the prefix run, a `CpiStepBundle` for the Core callee and a `commitCheck`, and `LinkedCpiTx.commit` does the rest.
No handler is executed symbolically in this leaf. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedWithdrawTx
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto AccountView
open Percolator Percolator.InsuranceModule Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.TypedModuleMathAndIns (InsLiquidityAccounts)
open Percolator.Verify.AbstractAuthenticModuleWithdrawStage Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open Percolator.Verify.AbstractLinkedCpiTx

/-- `handleWithdrawK 0` through the share burn. -/
def withdrawBurn := do
  let r ← wdPreWrites 0 ACC_MEM_LO
  wdBurnWrites r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
  pure r

/-- `handleWithdrawK 0` up to the linked syscall: `[buf, infos, seeds, burn, payout, newTotal, nav]`. -/
def withdrawPre : SolanaM (List UInt64) := do
  let r ← withdrawBurn
  let p ← wdCpiPrep r.1
  let x ← cpiWithdrawStage r.1.core p.1 r.2.2.2.2.2.2.2.1 (keyPtr r.1.market) (dataPtr r.1.pool +
    InsPoolOff.cooldownSlots) (dataPtr r.1.pool + InsPoolOff.withdrawDelaySlots) p.2 (poolWithdrawOp 0) (poolTag 0)
  pure [x.1, x.2.1, x.2.2, r.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2, r.2.2.2.2.2.2.1]

/-- Op byte `2` on a parsed input whose first account carries pool kind `0` dispatches to `handleWithdrawK 0`. -/
theorem dispatch_eq_withdrawK0 {s : SvmState} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} (hP : Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s) (hL1 : ix.len ≥ 1)
    (hOp : s.readU8 (ix.ptr + 0) = 2) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (dataPtr acc0 + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleWithdrawK 0 ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleWithdraw peekPoolKind
  have hNe0 : ((2 : UInt8) == 0) = false := rfl
  have hNe1 : ((2 : UInt8) == 1) = false := rfl
  have hEq2 : ((2 : UInt8) == 2) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte, SolanaM.pure, loadU8,
    rawLoadU8, hOp, hNe0, hNe1, hEq2, Bool.false_eq_true, AccountView.dataLen, rawLoadU64, decide_eq_true hGe1,
    decide_eq_true hSz0, Bool.and_self, hK0]

/-- `dispatch_eq_withdrawK0` on a validly serialized input, from three entry-state reads. -/
theorem valid_dispatch_eq_withdrawK0 {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hV : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hIx : ixLen ≥ 1) (hN : UInt64.ofNat specs.length ≥ 1)
    (hRd : s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = 2 ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      s.readU8 (dataPtr (accPtr ACC_MEM_LO specs 0) + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleWithdrawK 0 ACC_MEM_LO s :=
  dispatch_eq_withdrawK0 hV.parseIxOnly_valid hIx hRd.1 hN hRd.2.1 hRd.2.2

/-- **Op 2 is a `LinkedCpiTx`**: a withdraw dispatch with a positive payout whose prefix reaches the syscall at
    `sPre`, plus the step bundle of its PDA-signed 7-account Core CPI. -/
theorem withdraw_linkedCpiTx {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {s0 sMid sPre u : SvmState} {rMid : InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64} {buf infos sg l1 l2 l3 l4 : UInt64} {specs : List SerializedAccSpec}
    {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s0 = handleWithdrawK 0 ACC_MEM_LO s0)
    (hBurn : withdrawBurn s0 = .ok rMid sMid) (hPos : rMid.2.2.2.2.2.2.2.1 > 0)
    (hPre : withdrawPre s0 = .ok [buf, infos, sg, l1, l2, l3, l4] sPre)
    (b : CpiStepBundle calleeId calleeProg fallback sPre u buf infos 7 sg 1 specs dpairs ixData) :
    LinkedCpiTx calleeId calleeProg fallback (InsuranceModule.dispatch ACC_MEM_LO) s0 sPre u buf infos 7 sg 1
      specs dpairs ixData where
  step := b
  tail := fun sCpi hSys => by
    obtain ⟨rW, sW, hW, hBW⟩ := (bind_ok_iff ..).mp hBurn
    obtain ⟨⟨⟩, sB, -, hPure⟩ := (bind_ok_iff ..).mp hBW
    have hPosW : rW.2.2.2.2.2.2.2.1 > 0 := (SvmStep.ok.inj hPure).1 ▸ hPos
    have hK : handleWithdrawK 0 ACC_MEM_LO s0 = (withdrawPre >>= fun x => match x with
        | [b, i, g, a1, a2, a3, a4] => sysInvokeSignedC b i 7 g 1 >>= fun rc =>
            SolanaM.require (rc == 0) rc >>= fun _ => log64 EVT_INS_WITHDRAW a1 a2 a3 a4
        | _ => pure ()) s0 := by
      rw [handleWithdrawK_eq_stages]
      unfold withdrawPre withdrawBurn
      simp only [cpiWithdrawInsurance_eq_stage, bind_assoc, pure_bind]
      have bW {α : Type} {f : _ → SolanaM α} : (wdPreWrites 0 ACC_MEM_LO >>= f) s0 = f rW sW := by
        simp only [Bind.bind, SolanaM.bind, hW]
      rw [bW, bW]
      simp only [ite_eq_left hPosW, bind_assoc]
    rw [hOp, hK]
    simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure,
      log64]
    exact ⟨_, rfl, rfl⟩

end Percolator.Verify.AbstractInsDelayedWithdrawTx
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedWithdrawTx."
