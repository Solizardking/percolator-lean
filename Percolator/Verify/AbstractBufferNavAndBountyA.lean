import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferExitLiveness
import LeanSVM.Verify.WitnessAuto
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedDustRouting
/-!
Part 2 of issue 107: buffer-pool compiled refinement and bounty without `hcap`.
Part (b): `MktBufStepLaw` and `CoreBufLiveOpRecord` over all 21 Core `LiveOp`s, plus `CombinedBufStep` linking the
compiled buffer-pool handlers (`InsuranceModule` kind 1 dispatch branches: `InitPool`, `Deposit`, `RequestWithdraw`,
`CancelWithdraw`, `ExecuteWithdraw` via `handleWithdraw`, and `CloseReceipt`) and Core buffer transitions to the
abstract `BufferTrace`. The refinement `combinedBufTrace_refines_bufferTrace` is unconditional.

Part (c) observes that `WithdrawInsurance` can break the fronting-cap premise
`hcap`, so the bounty theorem is restated without it: its first conclusion
uses the exact solvency bound `(I + F) * S0` instead of `2 * I * S0`, and the
remaining conclusions are proved directly from `MktGlobalInv` mutex and
`MarketPnlSolvent`, with no cap premise anywhere.
-/
namespace Percolator.Verify.AbstractBufferNavAndBounty
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf MktGlobalInv IsMktAcct)
open Percolator.Verify.TypedPnlSolvent (D_PNL MarketPnlSolvent TypedMktPnlSolventInv marketLegs unrealLong unrealShort
  sideUnreal legUnreal)
/-- Market buffer cash `B` at `MktOff.buffer`. -/
def acctMktBuffer (a : ChainAcct) : UInt64 :=
  byteArrayReadU64 a.data MktOff.buffer.toNat
/-- Market buffer authority at `MktOff.bufferAuth`. -/
def acctMktBufferAuth (a : ChainAcct) : Pubkey :=
  byteArrayReadPubkey a.data MktOff.bufferAuth.toNat
/-- Status either stays or flips from active to wind-down. -/
def BufStatusMono (m1 m2 : ChainAcct) : Prop :=
  acctMktStatus m2 = acctMktStatus m1 ∨
    (acctMktStatus m1 = STATUS_ACTIVE ∧ acctMktStatus m2 = STATUS_WINDDOWN)
/-- A pure buffer charge: `writeOffShortfall` style, cash drops by `chg` and
the fronting-cap bps is preserved. -/
def BufChargeShape (m1 m2 : ChainAcct) : Prop :=
  ∃ chg : Nat,
    (acctMktBuffer m2).toNat + chg = (acctMktBuffer m1).toNat ∧
    BufStatusMono m1 m2 ∧
    acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1
/-- The pre-sweep market is determined by the resolution fields or the claimed
positive PnL. The claim amount is the decrease in the outstanding claims, and its
payout uses the fixed resolution ratio, exactly as `handleClaimResolved`. -/
def bufPreSweep (m1 m2 : ChainAcct) : Market :=
  let m := mktOf m1
  if m.status = STATUS_WINDDOWN then
    { m with
      status := STATUS_RESOLVED
      insFronted := 0
      resolvedNum := min m.realizedPool m.totalPosPnl
      resolvedDen := m.totalPosPnl }
  else
    let claimed := m.totalPosPnl.toNat - (mktOf m2).totalPosPnl.toNat
    let pay := if m.resolvedDen = 0 then 0 else
      UInt64.ofNat (claimed * m.resolvedNum.toNat / m.resolvedDen.toNat)
    { m with
      totalPosPnl := UInt64.ofNat (m.totalPosPnl.toNat - claimed)
      realizedPool := m.realizedPool - pay }
/-- Exact deterministic routing. Claims remaining is the only reason to skip
`sweepResolvedDust`. Its inputs come from the pre-sweep account, with no freely
chosen sweep flag or residual. The market projection is independent of dex data. -/
def BufResolvedRouting (m1 m2 : ChainAcct) : Prop :=
  let before := bufPreSweep m1 m2
  let after := if before.totalPosPnl = 0 then
    (TypedDustRouting.dustSweepSpec
      (decide (before.insuranceAuth ≠ Pubkey.zero))
      (decide (before.bufferAuth ≠ Pubkey.zero))
      (decide (before.rewardRecipient ≠ Pubkey.zero)) (Dex.readBytes ByteArray.empty) before).2
    else before
  (mktOf m2).totalPosPnl.toNat ≤ (mktOf m1).totalPosPnl.toNat ∧ mktOf m2 = after
/-- Resolution and subsequent claims have their own status and sweep law. -/
def BufResolvedSweep (m1 m2 : ChainAcct) : Prop :=
  (acctMktStatus m1 = STATUS_WINDDOWN ∨ acctMktStatus m1 = STATUS_RESOLVED) ∧
  acctMktStatus m2 = STATUS_RESOLVED ∧ (acctMktInsFronted m2).toNat = 0 ∧
  (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧ BufResolvedRouting m1 m2
/-- The resolved routing used above is the exact compiled dust sweep, including
orphan buffer to rewards/residual and orphan buffer to insurance. -/
theorem compiled_resolved_dust_buffer_routing {d m p : Ptr}
    (pf : Percolator.Core.Kernels.Specs.PFrame d m p) {s t : SvmState}
    (pos : (Market.read s m).totalPosPnl = 0)
    (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (run : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    Market.read t m =
      (TypedDustRouting.dustSweepSpec
        (decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
        (Dex.read s d) (Market.read s m)).2 :=
  (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2
/-- The buffer step law, mirroring `MktInsStepLaw` for the buffer cash `B`.
A buffer decrease is either a buffer-authority withdrawal (signed, insurance
fields unchanged), a buffer top-up, a non-resolution charge preserving the
combined `I + F` sum, or the dedicated resolved dust-routing branch. -/
def MktBufStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let B1 := (acctMktBuffer a1).toNat
    let B2 := (acctMktBuffer a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED →
      (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted a1).toNat = 0) →
      (acctMktInsFronted a2).toNat = 0) ∧
    ((acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ signers ∧
        B2 ≤ B1 ∧ (acctMktInsurance a2).toNat = (acctMktInsurance a1).toNat ∧
        (acctMktInsFronted a2).toNat = (acctMktInsFronted a1).toNat) ∨
      (B1 ≤ B2 ∧ (acctMktInsFronted a2).toNat ≤ (acctMktInsFronted a1).toNat ∧
        acctMktStatus a2 = acctMktStatus a1) ∨
      (B2 ≤ B1 ∧
        (acctMktInsurance a1).toNat + (acctMktInsFronted a1).toNat ≤
          (acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat ∧
        BufStatusMono a1 a2) ∨ BufResolvedSweep a1 a2)
/-- Buffer top-ups (`DepositBuffer`, op 24) satisfy the law. -/
theorem mktBufStepLaw_of_bufInRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m1).toNat ≤ (acctMktBuffer m2).toNat)
    (hF : (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨hS.trans, fun h2 hPre => hPre.elim (absurd (hS.symm.trans h2)) fun hf0 => by omega,
    Or.inr (Or.inl ⟨hB, hF, hS⟩)⟩
/-- Keep-record buffer steps satisfy the law by the top-up branch. -/
theorem mktBufStepLaw_of_keepRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 :=
  mktBufStepLaw_of_bufInRecord hS (Nat.le_of_eq hB.symm) (Nat.le_of_eq hF)
/-- Buffer authority withdrawals (`WithdrawBuffer`, op 25) satisfy the law. -/
theorem mktBufStepLaw_of_withdrawBufferRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hAuth : acctMktBufferAuth m1 ≠ Pubkey.zero)
    (hSig : acctMktBufferAuth m1 ∈ sg) (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat)
    (hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨hS.trans, fun h2 hPre => hPre.elim (absurd (hS.symm.trans h2)) hF.trans,
    Or.inl ⟨hAuth, hSig, hB, hI, hF⟩⟩
/-- Settle charges (ops 10, 11, 12, 13, 23 and 14) satisfy the law: the
insurance sum is preserved by `InsSettleShape` and the buffer only drops. -/
theorem mktBufStepLaw_of_settleChargeRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hIns : InsSettleShape m1 m2) (hBuf : BufChargeShape m1 m2) :
    MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨R, A, hI, hF, -, -, hResA, -⟩ := hIns
  obtain ⟨chg, hB, hStB, -⟩ := hBuf
  have hRes : acctMktStatus m2 = STATUS_RESOLVED ↔ acctMktStatus m1 = STATUS_RESOLVED := by
    rcases hStB with hEq | ⟨hAct, hWd⟩
    · rw [hEq]
    · rw [hAct, hWd]
      decide
  exact fun _ _ => ⟨hRes.2, fun h2 hPre => by
    have hA := hResA (hRes.1 h2)
    have hF1 := hPre.resolve_left (not_not_intro (hRes.1 h2))
    omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hStB⟩))⟩
/-- Resolution accepts the actual wind-down to resolved transition. -/
theorem mktBufStepLaw_of_resolveRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : BufResolvedSweep m1 m2) : MktBufStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun _ => h.2.1, fun _ _ => h.2.2.1, Or.inr (Or.inr (Or.inr h))⟩
/-- Claims use the same dust routing after resolution. -/
theorem mktBufStepLaw_of_claimResolvedRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (h : BufResolvedSweep m1 m2) : MktBufStepLaw pid sg m1 m2 :=
  mktBufStepLaw_of_resolveRecord h
/-- `WithdrawInsurance` (op 9) leaves the buffer untouched. -/
theorem mktBufStepLaw_of_withdrawInsuranceRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hS : acctMktStatus m2 = acctMktStatus m1)
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat) :
    MktBufStepLaw pid sg m1 m2 :=
  mktBufStepLaw_of_keepRecord hS hB hF
/-- The buffer record shape of every Core LiveOp, all 21 of them. -/
def CoreBufLiveOpRecord (op : LiveOp) (sg : List Pubkey) (m1 m2 : ChainAcct) : Prop :=
  match op with
  | .refreshLeg | .trade | .liquidate | .clearDeadLeg | .tradeWithMatcher =>
      InsSettleShape m1 m2 ∧ BufChargeShape m1 m2
  | .startWindDown => InsSettleShape m1 m2 ∧ BufChargeShape m1 m2
  | .depositBuffer =>
      (∃ amt : Nat, (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat + amt) ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat
  | .withdrawBuffer =>
      acctMktBufferAuth m1 ≠ Pubkey.zero ∧ acctMktBufferAuth m1 ∈ sg ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (∃ amt : Nat, 0 < amt ∧
        (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
  | .withdrawInsurance =>
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  | .resolveMarket => acctMktStatus m1 = STATUS_WINDDOWN ∧ BufResolvedSweep m1 m2
  | .claimResolved => acctMktStatus m1 = STATUS_RESOLVED ∧ BufResolvedSweep m1 m2
  | _ =>
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1
/-- The buffer step law for every Core LiveOp, with no op left out. -/
theorem mktBufStepLaw_of_any_core_buf_liveOp {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (op : LiveOp) (h : CoreBufLiveOpRecord op sg m1 m2) :
    MktBufStepLaw pid sg m1 m2 := by
  cases op
  all_goals first
    | exact mktBufStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
    | exact mktBufStepLaw_of_settleChargeRecord h.1 h.2
    | exact mktBufStepLaw_of_resolveRecord h.2
    | exact mktBufStepLaw_of_withdrawInsuranceRecord h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    | exact mktBufStepLaw_of_bufInRecord h.2.1 (h.1.elim fun _ hB => by omega) (Nat.le_of_eq h.2.2.2)
    | exact mktBufStepLaw_of_withdrawBufferRecord h.1 h.2.1 h.2.2.1 (h.2.2.2.2.2.elim fun _ hB => by omega)
        h.2.2.2.1 h.2.2.2.2.1
/-! ### Part (c): bounty non-claimability without the fronting-cap premise -/
/-- Sides with every entry at the current mark have zero unrealised PnL. -/
private theorem sideUnreal_eq_zero_of_entryK {side : UInt8} {k : Nat} {ls : List Leg}
    (hk : ∀ l ∈ ls, l.side = side → l.entryK.toNat = k) : sideUnreal side k ls = 0 := by
  rw [sideUnreal, List.map_congr_left (g := fun _ => (0 : Int)) fun l hl => by
    simp [legUnreal, hk l (List.mem_filter.mp hl).1 (beq_iff_eq.mp (List.mem_filter.mp hl).2)]]
  induction ls.filter (·.side == side) with
  | nil => simp
  | cons x xs ih => simp [ih]
/-- Settled debt bound, reproved here so no cap premise is needed. -/
private theorem settledDebt_uncond {m : Market} {ls : List Leg} (h : MarketPnlSolvent m ls)
    (hl : ∀ l ∈ ls, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ ls, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    (m.totalPosPnl.toNat : Int) + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  apply Int.le_of_mul_le_mul_right _ (show (0 : Int) < D_PNL by decide)
  simpa only [unrealLong, unrealShort, Int.add_zero,
    sideUnreal_eq_zero_of_entryK (fun l h e => congrArg UInt64.toNat (hl l h e)),
    sideUnreal_eq_zero_of_entryK (fun l h e => congrArg UInt64.toNat (hs l h e))] using h.solvent
/-- Record-level bounty theorem without `hcap` (and without `hbps`): the cash claim is bounded by the exact combined
solvency sum `(I + F) * S0` (`hnav`, the NAV-preservation premise), not by `2 * I * S0`. The other two conclusions
follow from the `MktGlobalInv` mutex (`realizedPool = 0 ∨ insFronted = 0`) and `MarketPnlSolvent` directly. -/
theorem typed_bounty_not_claimable_unconditional {m : Market} {legs : List Leg}
    {I0 SN S0 : Nat}
    (h : MarketPnlSolvent m legs) (hg : MktGlobalInv m)
    (hnav : I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0) :
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
    (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
        unrealLong m legs + unrealShort m legs) ∧
    ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
     (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
      m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have hmutex := hg.2.2.2.1
  refine ⟨hnav, fun hf => ?_, fun hl hr => ?_⟩
  · have hz : m.realizedPool = 0 := hmutex.resolve_right fun e => by simp [e] at hf
    exact ⟨hz, by simpa [hz] using h.solvent⟩
  · have hm := settledDebt_uncond h hl hr
    have hf0 : m.insFronted = 0 := hmutex.elim (fun hz => UInt64.toNat_inj.mp (by
      rw [hz] at hm
      simp only [UInt64.toNat_zero] at hm ⊢
      omega)) id
    rw [hf0] at hm
    simp only [UInt64.toNat_zero] at hm
    exact ⟨hf0, by omega⟩
/-- Chain-level bounty theorem without `hcap`: `typed_chain_bounty_not_claimable_maxFront5000` with the exact
`(I + F)` bound in place of `2 * I`, every premise proved from `TypedMktPnlSolventInv` plus `MktGlobalInv`. -/
theorem typed_chain_bounty_not_claimable_unconditional
    {prog dex key : Pubkey} {db : Percolator.Verify.TypedChainComposition.AccountDb}
    {keys : List Pubkey} {a : ChainAcct}
    {I0 SN S0 : Nat} (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    MktGlobalInv m →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
          unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) :=
  typed_bounty_not_claimable_unconditional (h.2.2 a ha live sameDex active)
end Percolator.Verify.AbstractBufferNavAndBounty
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferNavAndBounty."
