import Percolator.Verify.AbstractResolveFrontedDebt
import Percolator.Verify.AbstractGenesisReachable
import Percolator.Verify.AbstractMarketSumsTransport
import LeanSVM.Verify.Hygiene
/-! Split helper for `AbstractResolveDebtBase` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtBase0
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractMarketSumsTransport Classical
/-- Closed-form compiled saturating loss for leg `l` against market `m`. -/
def legLossNat (m : Market) (l : Leg) : Nat :=
  if l.side = SIDE_FLAT ∨ l.rawBasis = 0 ∨
      l.entryK.toNat ≤ TypedChainComposition.kSideOf m l.side then 0
  else min (UInt64.size - 1)
    (TypedAdlSafety.ceilDivN
      (l.rawBasis.toNat * (l.entryK.toNat - TypedChainComposition.kSideOf m l.side)) D)

/-- Closed-form uncovered bad debt (beyond posPnl, capital, lockedMm, and market buffer). -/
def legUncoveredDebt (m : Market) (h : PortfolioHeader) (l : Leg) : Nat :=
  legLossNat m l - (l.posPnl.toNat + h.capital.toNat + l.lockedMm.toNat + m.buffer.toNat)

/-- First active slot index `< 8` matching `mid` (mirrors `findLegLoop`). -/
def findLegIdx (p : ChainAcct) (mid : UInt64) : Option Nat :=
  (List.range MAX_LEGS.toNat).find? fun j =>
    (legOf p j).active != 0 && (legOf p j).marketId == mid

/-- Deterministic uncovered bad debt for a market/portfolio pair in pre-state `c`. -/
def slotUncoveredDebt (mk : Pubkey) (mA pA : ChainAcct) : Nat :=
  match findLegIdx pA (mktOf mA).marketId with
  | none => 0
  | some j =>
    if (legOf pA j).market == mk then legUncoveredDebt (mktOf mA) (pflOf pA) (legOf pA j) else 0

/-- Deterministic saturation excess for a market/portfolio pair in pre-state `c`. -/
def slotSatExcess (mk : Pubkey) (mA pA : ChainAcct) : Nat :=
  match findLegIdx pA (mktOf mA).marketId with
  | none => 0
  | some j =>
    if (legOf pA j).market == mk then refreshSatExcess (mktOf mA) (legOf pA j) else 0

/-- Sum of `refreshSatExcess` over all active legs in `pA` referencing market `mk`. -/
def pflSatExcess (mk : Pubkey) (mA pA : ChainAcct) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    let l := legOf pA j
    if l.active != 0 && l.market == mk then refreshSatExcess (mktOf mA) l else 0).sum

/-- Lookup-guarded slot helper on chain `c`. -/
def acctPairDebt (f : Pubkey → ChainAcct → ChainAcct → Nat)
    (c : AccountDb) (mk pk : Pubkey) : Nat :=
  match c.accts mk, c.accts pk with
  | some mA, some pA => f mk mA pA
  | _, _ => 0

/-- Trace record retaining the exact step kind, pre/post chains, and tx metadata/ix. -/
structure DebtStepRec where
  kind : StepKind
  pre : AccountDb
  post : AccountDb
  metas : List TxAccMeta
  ix : ByteArray

/-- Helper reading the `i`-th account meta key if present. -/
def metaKeyAt (metas : List TxAccMeta) (i : Nat) : Option Pubkey :=
  metas[i]?.map TxAccMeta.key

/-- Deterministic uncovered bad debt accrued for market `mk` on step `r`.
    Strictly `0` on EVERY step except `Liquidate` (`mode = 0`) and `ClearDeadLeg`. -/
def recUncoveredDebt (r : DebtStepRec) (mk : Pubkey) : Nat :=
  match r.kind with
  | .live .liquidate =>
    let mode := if 2 ≤ r.ix.size then byteArrayRead r.ix 1 else 0
    if mode == 0 && metaKeyAt r.metas 1 == some mk then
      match metaKeyAt r.metas 2 with
      | some pk => acctPairDebt slotUncoveredDebt r.pre mk pk
      | none => 0
    else 0
  | .live .clearDeadLeg =>
    if metaKeyAt r.metas 1 == some mk then
      match metaKeyAt r.metas 2 with
      | some pk => acctPairDebt slotUncoveredDebt r.pre mk pk
      | none => 0
    else 0
  | _ => 0

/-- Deterministic saturation excess accrued for market `mk` on step `r` (`0` under `NoSatLoss`). -/
def recSatDebt (r : DebtStepRec) (mk : Pubkey) : Nat :=
  match r.kind with
  | .live .refreshLeg =>
    let optFlag := if 2 ≤ r.ix.size then byteArrayRead r.ix 1 else 0
    if optFlag == 0 && metaKeyAt r.metas 1 == some mk then
      match metaKeyAt r.metas 2 with
      | some pk => acctPairDebt slotSatExcess r.pre mk pk
      | none => 0
    else 0
  | .live .clearDeadLeg =>
    if metaKeyAt r.metas 1 == some mk then
      match metaKeyAt r.metas 2 with
      | some pk => acctPairDebt slotSatExcess r.pre mk pk
      | none => 0
    else 0
  | .live .liquidate =>
    let mode := if 2 ≤ r.ix.size then byteArrayRead r.ix 1 else 0
    if metaKeyAt r.metas 1 == some mk then
      let vDebt := match metaKeyAt r.metas 2 with
        | some pk => acctPairDebt slotSatExcess r.pre mk pk
        | none => 0
      let tDebt := if mode == 1 then
        match metaKeyAt r.metas 7 with
        | some tk => acctPairDebt slotSatExcess r.pre mk tk
        | none => 0
        else 0
      vDebt + tDebt
    else 0
  | .live .trade =>
    if metaKeyAt r.metas 1 == some mk then
      let lDebt := match metaKeyAt r.metas 2 with
        | some pL => acctPairDebt pflSatExcess r.pre mk pL
        | none => 0
      let sDebt := match metaKeyAt r.metas 4 with
        | some pS => acctPairDebt pflSatExcess r.pre mk pS
        | none => 0
      lDebt + sDebt
    else 0
  | .live .tradeWithMatcher =>
    let k := min (if 2 ≤ r.ix.size then (byteArrayRead r.ix 1).toNat else 0) MAX_LEGS.toNat
    ((List.range k).map fun j =>
      if metaKeyAt r.metas (6 + j) == some mk then
        let tDebt := match metaKeyAt r.metas 1 with
          | some pT => acctPairDebt pflSatExcess r.pre mk pT
          | none => 0
        let lDebt := match metaKeyAt r.metas 3 with
          | some pL => acctPairDebt pflSatExcess r.pre mk pL
          | none => 0
        tDebt + lDebt
      else 0).sum
  | _ => 0

/-- Total deterministic uncovered bad debt along trace `log` for market `mk`. -/
def traceUncoveredDebt (log : List DebtStepRec) (mk : Pubkey) : Nat :=
  (log.map fun r => recUncoveredDebt r mk).sum

/-- Total deterministic saturation excess along trace `log` for market `mk`. -/
def traceSatDebt (log : List DebtStepRec) (mk : Pubkey) : Nat :=
  (log.map fun r => recSatDebt r mk).sum

/-- Combined deterministic historical debt along trace `log` for market `mk`. -/
def traceTotalDebt (log : List DebtStepRec) (mk : Pubkey) : Nat :=
  traceUncoveredDebt log mk + traceSatDebt log mk

/-- Every active leg in `c` referencing a live market satisfies `NoSatLoss`. -/
def AllActiveNoSatLoss (pid : Pubkey) (c : AccountDb) : Prop :=
  ∀ mk mA pk pA j, c.accts mk = some mA → IsMktAcct pid mA →
    c.accts pk = some pA → IsPflAcct pid pA → j < MAX_LEGS.toNat →
    (legOf pA j).active ≠ 0 → (legOf pA j).market = mk →
    NoSatLoss (legOf pA j).rawBasis.toNat
      ((legOf pA j).entryK.toNat - TypedChainComposition.kSideOf (mktOf mA) (legOf pA j).side)

theorem recUncoveredDebt_zero_of_nonBankrupt {r : DebtStepRec} {mk : Pubkey}
    (h : r.kind ≠ .live .clearDeadLeg ∧
      (r.kind = .live .liquidate → (if 2 ≤ r.ix.size then byteArrayRead r.ix 1 else 0) ≠ 0)) :
    recUncoveredDebt r mk = 0 := by
  unfold recUncoveredDebt
  cases hk : r.kind with
  | idle => rfl
  | live o =>
    cases o
    all_goals first | rfl | exact (h.1 hk).elim | skip
    have hm : (if 2 ≤ r.ix.size then byteArrayRead r.ix 1 else 0) ≠ 0 := h.2 hk
    simp [hm]

#print axioms recUncoveredDebt_zero_of_nonBankrupt
end Percolator.Verify.AbstractResolveDebtBase0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtBase0."
