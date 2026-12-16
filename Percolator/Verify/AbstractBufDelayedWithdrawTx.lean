import Percolator.Verify.AbstractLinkedCpiTx
import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
import Percolator.Verify.AbstractAuthenticModuleWithdrawStage
import LeanSVM.Verify.Hygiene
/-! # `InsuranceModule` Op 2 as a Linked-CPI Caller, Any Pool Kind (`AbstractBufDelayedWithdrawTx`, Issues #167, #171)

Kind-generic sibling of `AbstractInsDelayedWithdrawTx` (which fixes `kind = 0`).  `withdrawPreK kind` is
`handleWithdrawK kind` up to its PDA-signed 7-account Core `WithdrawInsurance` / `WithdrawBuffer` CPI, and
`withdrawK_linkedCpiTx` packages a withdraw dispatch that reaches the syscall at `sPre` as an
`AbstractLinkedCpiTx.LinkedCpiTx`.  No handler is executed symbolically in this leaf. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractBufDelayedWithdrawTx
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto AccountView
open Percolator Percolator.InsuranceModule Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractAuthenticModuleWithdrawStage Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open Percolator.Verify.AbstractLinkedCpiTx

/-- `handleWithdrawK kind` up to the linked syscall: `[buf, infos, seeds, burn, payout, newTotal, nav]`. -/
def withdrawPreK (kind : UInt8) : SolanaM (List UInt64) := do
  let r ← wdPreWrites kind ACC_MEM_LO
  wdBurnWrites r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
  let p ← wdCpiPrep r.1
  let x ← cpiWithdrawStage r.1.core p.1 r.2.2.2.2.2.2.2.1 (keyPtr r.1.market) (dataPtr r.1.pool +
    InsPoolOff.cooldownSlots) (dataPtr r.1.pool + InsPoolOff.withdrawDelaySlots) p.2 (poolWithdrawOp kind)
    (poolTag kind)
  pure [x.1, x.2.1, x.2.2, r.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2, r.2.2.2.2.2.2.1]

/-- Op byte `2` on a validly serialized input whose first account carries pool kind `kind` dispatches to
    `handleWithdrawK kind`. -/
theorem valid_dispatch_eq_withdrawK {kind : UInt8} {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hV : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hIx : ixLen ≥ 1) (hN : UInt64.ofNat specs.length ≥ 1)
    (hRd : s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = 2 ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      s.readU8 (dataPtr (accPtr ACC_MEM_LO specs 0) + InsPoolOff.poolKind) = kind) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleWithdrawK kind ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleWithdraw peekPoolKind
  have hNe0 : ((2 : UInt8) == 0) = false := rfl
  have hNe1 : ((2 : UInt8) == 1) = false := rfl
  have hEq2 : ((2 : UInt8) == 2) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hV.parseIxOnly_valid, SolanaM.require, decide_eq_true hIx, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hRd.1, hNe0, hNe1, hEq2, Bool.false_eq_true, AccountView.dataLen, rawLoadU64,
    decide_eq_true hN, decide_eq_true hRd.2.1, Bool.and_self, hRd.2.2]

/-- **Op 2 is a `LinkedCpiTx`**: a withdraw dispatch with a positive payout whose prefix reaches the syscall at
    `sPre`, plus the step bundle of its PDA-signed 7-account Core CPI. -/
theorem withdrawK_linkedCpiTx {kind : UInt8} {calleeId : Pubkey} {calleeProg : SvmProgram}
    {fallback : VerifyCpiHandler} {s0 sPre u : SvmState} {buf infos sg l1 l2 l3 l4 : UInt64}
    {specs : List SerializedAccSpec} {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s0 = handleWithdrawK kind ACC_MEM_LO s0)
    (hPre : withdrawPreK kind s0 = .ok [buf, infos, sg, l1, l2, l3, l4] sPre) (hPos : l2 > 0)
    (b : CpiStepBundle calleeId calleeProg fallback sPre u buf infos 7 sg 1 specs dpairs ixData) :
    LinkedCpiTx calleeId calleeProg fallback (InsuranceModule.dispatch ACC_MEM_LO) s0 sPre u buf infos 7 sg 1
      specs dpairs ixData where
  step := b
  tail := fun sCpi hSys => by
    obtain ⟨rW, sW, hW, hBW⟩ := (bind_ok_iff ..).mp hPre
    obtain ⟨⟨⟩, sB, -, hCP⟩ := (bind_ok_iff ..).mp hBW
    obtain ⟨p, sP, -, hSt⟩ := (bind_ok_iff ..).mp hCP
    obtain ⟨x, sX, -, hPure⟩ := (bind_ok_iff ..).mp hSt
    have hL := (SvmStep.ok.inj hPure).1
    simp only [List.cons.injEq] at hL
    have hPosW : rW.2.2.2.2.2.2.2.1 > 0 := hL.2.2.2.2.1 ▸ hPos
    have hK : handleWithdrawK kind ACC_MEM_LO s0 = (withdrawPreK kind >>= fun x => match x with
        | [b, i, g, a1, a2, a3, a4] => sysInvokeSignedC b i 7 g 1 >>= fun rc =>
            SolanaM.require (rc == 0) rc >>= fun _ => log64 EVT_INS_WITHDRAW a1 a2 a3 a4
        | _ => pure ()) s0 := by
      rw [handleWithdrawK_eq_stages]
      unfold withdrawPreK
      simp only [cpiWithdrawInsurance_eq_stage, bind_assoc, pure_bind]
      have bW {α : Type} {f : _ → SolanaM α} : (wdPreWrites kind ACC_MEM_LO >>= f) s0 = f rW sW := by
        simp only [Bind.bind, SolanaM.bind, hW]
      rw [bW, bW]
      simp only [ite_eq_left hPosW, bind_assoc]
    rw [hOp, hK]
    simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure,
      log64]
    exact ⟨_, rfl, rfl⟩

end Percolator.Verify.AbstractBufDelayedWithdrawTx
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedWithdrawTx."
