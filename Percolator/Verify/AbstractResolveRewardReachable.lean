import Percolator.Verify.AbstractRewardBurnStage
import Percolator.Verify.AbstractRewardDbLocal
import Percolator.Verify.AbstractRewardDbOp1
import Percolator.Verify.AbstractRewardDbOp2
import Percolator.Verify.AbstractRewardDbOp3
import Percolator.Verify.AbstractRewardDbOp4
import Percolator.Verify.AbstractResolveRewardSinkStage
import LeanSVM.Verify.Hygiene

/-!
Capstone trace-reachability closure for Percolator Issues #130 and #147:
1. `completeRewardDbStep_preserves_inv` / `completeRewardDbTrace_preserves_inv`
2. `completeRewardDbTrace_claimQuote_liveness`
3. `completeRewardDbTrace_settleEpoch_liveness_spl_burn`
4. `completeRewardDbTrace_settleEpoch_liveness_wsol_sink`
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractResolveRewardReachable

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountCpiInputs Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardSettleAndTrace Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardBurnStage Percolator.Verify.AbstractRewardDbLocal
open Percolator.Verify.AbstractRewardDbOp1 Percolator.Verify.AbstractRewardDbOp2
open Percolator.Verify.AbstractRewardDbOp3 Percolator.Verify.AbstractRewardDbOp4
open Percolator.Verify.AbstractRewardSinkPre Percolator.Verify.AbstractResolveRewardSinkStage

theorem completeRewardDbStep_preserves_inv {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (step : CompleteRewardDbStep authPda L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init unsigned opcode bound run => exact False.elim (op0 ⟨inv, unsigned, opcode, bound, run⟩)
  | startEpoch epKey unsigned idle fresh epochMeta opcode bound run =>
    exact op1 ⟨inv, unsigned, opcode, bound, run⟩ epochMeta idle fresh
  | submitBid epKey rcKey unsigned active epochMeta receiptMeta opcode bound run =>
    exact op2 ⟨inv, unsigned, opcode, bound, run⟩ active epochMeta receiptMeta
  | settleEpoch epKey unsigned active epochMeta opcode bound run =>
    exact op3 ⟨inv, unsigned, opcode, bound, run⟩ active epochMeta
  | claimQuote epKey rcKey before after pre rest unsigned split epochMeta receiptMeta
      opcode bound run =>
    exact op4 ⟨inv, unsigned, opcode, bound, run⟩ split epochMeta receiptMeta
  | revert _ _ _ _ _ => exact inv
  | slot next _ => exact inv.slot next
  | donation increase => exact completeRewardDb_donation_preserves_inv inv increase

theorem completeRewardDbTrace_preserves_inv {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : CompleteRewardDbTrace authPda L₀ c₀ L c) : CompleteRewardDbInv authPda L c :=
  (completeRewardDbTrace_preserves_inv_iff authPda).mpr
    (fun inv step => completeRewardDbStep_preserves_inv inv step) initial trace

theorem completeRewardDbTrace_claimQuote_liveness {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : CompleteRewardDbTrace authPda L₀ c₀ L c)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post :=
  completeRewardDbTrace_claimQuote_liveness_of_step_preservation
    (fun inv step => completeRewardDbStep_preserves_inv inv step)
    initial trace reads cfgMeta inputs

theorem completeRewardDbTrace_settleEpoch_liveness_spl_burn {a e : Pubkey}
    {K L : RewardDbLayout} {d c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : BurnPre a e L c t v au m p y) (init : CompleteRewardDbInv a K d)
    (tr : CompleteRewardDbTrace a K d L c)
    (req : VerifiedSettleRequest (t.serialize L c) (v L.cfgKey) (v e) (v L.targetEscrowKey) m p)
    (j : DispatchAt ACC_MEM_LO (t.serialize L c) (v L.cfgKey) 3)
    (g : SettleGuards (t.serialize L c) j.n (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p j.pid)
    (cs : (v L.cfgKey).nextCursor (t.serialize L c) = .ok (v e) (t.serialize L c) ∧
      (v e).nextCursor (t.serialize L c) = .ok au (t.serialize L c) ∧
      au.nextCursor (t.serialize L c) = .ok (v L.targetEscrowKey) (t.serialize L c) ∧
      (v L.targetEscrowKey).nextCursor (t.serialize L c) = .ok m (t.serialize L c) ∧
      m.nextCursor (t.serialize L c) = .ok p (t.serialize L c))
    (mode : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.burnMode) = 0) :
    ∃ w, RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () w ∧
      SettlePost (v L.cfgKey) (v e) (v L.targetEscrowKey) m y (t.serialize L c) w := by
  have h := completeRewardDbTrace_preserves_inv init tr
  obtain ⟨c1, c2, c3, c4, c5⟩ := cs
  exact settleEpoch_dispatch_spl_burn j.parse c1 c2 c3 c4 c5 g pre.geo
    (complete_settleCore h pre.active pre.reads req) j.len j.op mode rfl
    (fun z room eq mt => stageBurn h pre ⟨room, eq, mt⟩)

theorem completeRewardDbTrace_settleEpoch_liveness_wsol_sink {a e : Pubkey}
    {K L : RewardDbLayout} {d c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : SinkPre a e L c t v au m p y) (init : CompleteRewardDbInv a K d)
    (tr : CompleteRewardDbTrace a K d L c)
    (req : VerifiedSettleRequest (t.serialize L c) (v L.cfgKey) (v e) (v L.targetEscrowKey) m p)
    (j : DispatchAt ACC_MEM_LO (t.serialize L c) (v L.cfgKey) 3)
    (g : SettleGuards (t.serialize L c) j.n (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p j.pid)
    (cs : (v L.cfgKey).nextCursor (t.serialize L c) = .ok (v e) (t.serialize L c) ∧
      (v e).nextCursor (t.serialize L c) = .ok au (t.serialize L c) ∧
      au.nextCursor (t.serialize L c) = .ok (v L.targetEscrowKey) (t.serialize L c) ∧
      (v L.targetEscrowKey).nextCursor (t.serialize L c) = .ok m (t.serialize L c) ∧
      m.nextCursor (t.serialize L c) = .ok p (t.serialize L c))
    (n7 : (j.n ≥ 7) = true)
    (positive : 0 < ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat)
    (mode : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.burnMode) ≠ 0)
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    ∃ w, RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () w ∧
      SettlePostNative (v L.cfgKey) (v e) (v L.targetEscrowKey) m y (t.serialize L c) w := by
  have h := completeRewardDbTrace_preserves_inv init tr
  obtain ⟨c1, c2, c3, c4, c5⟩ := cs
  exact settleEpoch_dispatch_wsol_sink j.parse c1 c2 c3 c4 c5 g pre.geo
    (complete_settleCore h pre.active pre.reads req) j.len j.op positive mode native rfl
    (fun z room eq mt => stageSink h pre ⟨room, eq, mt⟩ n7 native)

end Percolator.Verify.AbstractResolveRewardReachable

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveRewardReachable."
