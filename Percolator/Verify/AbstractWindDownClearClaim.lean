import Percolator.Verify.AbstractWindDownClearClaimA

namespace Percolator.Verify.AbstractWindDownClearClaim
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs AbstractWindDownLosingLeg AbstractWindDownLosingComplete
/-- All three classes drain to zero OI, with slot readbacks retained in the trace and terminal assertion. -/
theorem drain_with_slot_readback (E : Pr) {dk mk : Pubkey} {Q : Chain → ChainAcct → ChainAcct → Prop}
    (ds : List DrainStep) {c : Chain} {d m : ChainAcct} (en : WdEnv E.pid dk mk c d m)
    (hr : RawOi (Market.readBytes m.data)) (plan : Plan E dk mk Q ds c d m) :
    ∃ c₁ d₁ m₁, DrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧ WdEnv E.pid dk mk c₁ d₁ m₁ ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      (Market.readBytes m₁.data).rawBasisLong = 0 ∧ (Market.readBytes m₁.data).rawBasisShort = 0 ∧
      (Market.readBytes m₁.data).activeLegs = 0 ∧ Q c₁ d₁ m₁ := by
  induction ds generalizing c d m with
  | nil => exact ⟨c, d, m, .nil c d m, en, hr.1 plan.1, hr.2 plan.2.1, plan⟩
  | cons s ss ih =>
    obtain ⟨c₁, d₁, m₁, step⟩ := step_run E s plan.1
    have inv := step_invariant plan.1 step hr
    obtain ⟨c₂, d₂, m₂, tr, en₂, rest⟩ := ih inv.1 inv.2 (plan.2 c₁ d₁ m₁ step)
    exact ⟨c₂, d₂, m₂, .cons step tr, en₂, rest⟩

/-- Claimants are reconstructed from the final drain accounts. Zero-PnL freed slots are omitted
from `templates`, since they need no claim. No disjointness from drain keys is required. -/
structure ClaimReady (E : Pr) (dk mk : Pubkey) (templates : List Jb)
    (c : Chain) (d m : ChainAcct) : Prop where
  accounts : ∀ j ∈ templates, ∃ f, c.accts j.key = some f
  distinct : (dk :: mk :: (templates.map (rebuild c)).map Jb.key).Nodup
  claims : ∀ j ∈ templates.map (rebuild c), COk E.pid dk mk (resolvedM (Market.readBytes m.data)) j
  pnl : (Market.readBytes m.data).totalPosPnl ≠ 0
  pool : (Market.readBytes m.data).realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat
  cap : (Dex.readBytes d.data).totalCapital.toNat + (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64
  full : ((templates.map (rebuild c)).map (·.leg.posPnl.toNat)).sum =
    (Market.readBytes m.data).totalPosPnl.toNat
  insuranceAuth : (Market.readBytes m.data).insuranceAuth ≠ Pubkey.zero
  bufferAuth : (Market.readBytes m.data).bufferAuth ≠ Pubkey.zero
  insurance : (Market.readBytes m.data).insurance.toNat + (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64
  totalInsurance : (Dex.readBytes d.data).totalInsurance.toNat +
    (Market.readBytes m.data).realizedPool.toNat < 2 ^ 64

/-- Complete same-portfolio composition. The claimant list uses post-drain headers and legs,
including portfolios just cleared by op 13. Equality invokes the final all-claimants dust sweep. -/
theorem winddown_drain_resolve_same_claimants (E : Pr) {dk mk : Pubkey} (ds : List DrainStep)
    (templates : List Jb) {c : Chain} {d m : ChainAcct} (en : WdEnv E.pid dk mk c d m)
    (hr : RawOi (Market.readBytes m.data))
    (plan : Plan E dk mk (ClaimReady E dk mk templates) ds c d m) :
    ∃ c₁ d₁ m₁ c₂ c₃ d₃ m₃,
      DrainTrace E dk mk ds c d m c₁ d₁ m₁ ∧
      (Market.readBytes m₁.data).oiLong = 0 ∧ (Market.readBytes m₁.data).oiShort = 0 ∧
      StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved (templates.map (rebuild c₁)).length c₂ c₃ ∧
      (∀ j ∈ templates.map (rebuild c₁), ∃ f, c₃.accts j.key = some f ∧
        PortfolioHeader.readBytes f.data =
          { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (Market.readBytes m₁.data))) }) ∧
      Env E.pid dk mk (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      Done (resolvedM (Market.readBytes m₁.data)) (Dex.readBytes d₁.data)
        ((templates.map (rebuild c₁)).map (Jb.pay (resolvedM (Market.readBytes m₁.data)))).sum
        (Market.readBytes m₃.data) (Dex.readBytes d₃.data) := by
  obtain ⟨c₁, d₁, m₁, tr, en₁, ol, os, rl, rs, al, ready⟩ :=
    drain_with_slot_readback E ds en hr plan
  let cs := templates.map (rebuild c₁)
  let R := resolvedM (Market.readBytes m₁.data)
  have nd := ready.distinct
  have ne : dk ≠ mk := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dk ∧ j.key ≠ mk := by
    intro j hj
    have mem := List.mem_map_of_mem (f := Jb.key) hj
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ mem)),
      fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ mem)⟩
  have hj : ∀ j ∈ cs, c₁.accts j.key = some j.acct := by
    intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
    obtain ⟨f, hf⟩ := ready.accounts j₀ hj₀
    simp [rebuild, hf]
  obtain ⟨c₂, d₂, m₂, resolve, en₂, rd, rm, fr⟩ :=
    resolve_step E en₁.toEnv ne en₁.winddown en₁.mdex ol os rl rs al ready.pnl
  have den : R.resolvedDen ≠ 0 := ready.pnl
  have denPos : 0 < R.resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have payBound : (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat := by
    have h := TypedSequentialShortfall.map_div_sum_le (cs.map (·.leg.posPnl.toNat)) R.resolvedNum.toNat _ denPos
    rw [List.map_map] at h
    have full : (cs.map (·.leg.posPnl.toNat)).sum = R.resolvedDen.toNat := ready.full
    rw [full, Nat.mul_div_cancel_left _ denPos] at h
    exact h
  obtain ⟨c₃, d₃, m₃, claims, en₃, paid, -, -, done⟩ :=
    AbstractWindDownMulti.claims_all E (M1 := R) (D1 := Dex.readBytes d₂.data) rfl en₁.mdex den rfl
      (UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)) (rd ▸ ready.pool) (rd ▸ ready.cap) cs
      (env_self en₂) nd
      (fun j hj' => ⟨(fr _ (hk j hj').1 (hk j hj').2).trans (hj j hj'), ready.claims j hj'⟩)
      (cur_init rm rfl) payBound (Nat.le_of_eq ready.full)
      (fun _ => ⟨ready.insuranceAuth, ready.bufferAuth, ready.insurance, rd ▸ ready.totalInsurance⟩)
  refine ⟨c₁, d₁, m₁, c₂, c₃, d₃, m₃, tr, ol, os, resolve, claims, paid, en₃, ?_⟩
  have final := done ready.full
  rwa [rd] at final
end Percolator.Verify.AbstractWindDownClearClaim
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownClearClaim."
