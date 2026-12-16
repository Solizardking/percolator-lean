import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.AbstractKernelInvMkt
import Percolator.Verify.AbstractCorePoolNav

/-!
Historical debt accounting at resolution. The cash ledger used here is `poolNet`,
not insurance NAV: withdrawing insurance cash does not change this ledger.

`FrontedDebtStep` is an accounting certificate. Its settlement constructor records
uncovered shortfall and saturation excess separately. The trace theorem below is
conditional on these certificates. Compiled refresh, oracle and cash-operation
bridges below construct the relevant accounting facts directly from execution.
-/
namespace Percolator.Verify.AbstractResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts

abbrev D : Nat := D_PNL

def PotMutex (m : Market) : Prop := m.realizedPool = 0 ∨ m.insFronted = 0

theorem globalInv_potMutex {m : Market} (h : MktGlobalInv m) : PotMutex m := h.2.2.2.1

/-- The numerator is the value installed by resolution, not the old unused field. -/
theorem resolveMarket_fronted_implies_zero_realized {m : Market}
    (mutex : PotMutex m) (fronted : 0 < m.insFronted.toNat) :
    m.realizedPool = 0 ∧ (resolvedMarketOf m).resolvedNum = 0 ∧
      min m.realizedPool m.insFronted = 0 := by
  have zero : m.realizedPool = 0 := mutex.resolve_right (by
    intro h
    simp [h] at fronted)
  simp [zero, resolvedMarketOf, ← UInt64.toNat_inj, UInt64ArithAuto.toNat_min]

/-- U counts atoms of historical uncovered loss, including explicit saturation excess. -/
def FrontedDebtInv (m : Market) (legs : List Leg) (U : Nat) : Prop :=
  ((m.realizedPool.toNat : Int) + U) * D + unrealLong m legs + unrealShort m legs ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D

def debtPotential (m : Market) (legs : List Leg) : Int :=
  poolNet m * D + unrealLong m legs + unrealShort m legs

theorem frontedDebtInv_iff {m : Market} {legs : List Leg} {U : Nat} :
    FrontedDebtInv m legs U ↔ 0 ≤ debtPotential m legs + (U : Int) * D := by
  unfold FrontedDebtInv debtPotential poolNet
  simp only [Int.add_mul, Int.sub_mul]
  omega

theorem solvent_initializes_debt {m : Market} {legs : List Leg}
    (h : MarketPnlSolvent m legs) : FrontedDebtInv m legs 0 := by
  simpa [FrontedDebtInv] using h.solvent

/-- Gross shortfall includes the buffer-covered part. Only the remainder accrues. -/
def uncovered (shortfall buffer : Nat) : Nat := shortfall - min shortfall buffer

/-- Extra atoms needed when the compiled loss quotient saturates at u64::MAX. -/
def satExcess (raw diff charged : Nat) : Nat :=
  TypedAdlSafety.ceilDivN (raw * diff) D - charged

def NoSatLoss (raw diff : Nat) : Prop := raw * diff ≤ (UInt64.size - 1) * D

theorem compiled_loss_satExcess_zero {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (noSat : NoSatLoss raw.toNat diff.toNat)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    satExcess raw.toNat diff.toNat loss.toNat = 0 := by
  have bound := TypedAdlSafety.ceilDivN_le_of_le_mul (show 0 < D by decide) noSat
  exact Nat.sub_eq_zero_of_le (le_of_le_of_eq (Nat.le_min.mpr ⟨bound, Nat.le_refl _⟩)
    (mulDiv64CeilSat_spec (by decide) room run).1.symm)

theorem compiled_loss_with_excess_covers {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤
      (loss.toNat + satExcess raw.toNat diff.toNat loss.toNat) * D := by
  have le : loss.toNat ≤ TypedAdlSafety.ceilDivN (raw.toNat * diff.toNat) D :=
    le_of_eq_of_le (mulDiv64CeilSat_spec (by decide) room run).1 (Nat.min_le_right _ _)
  rw [satExcess, Nat.add_sub_of_le le]
  exact TypedAdlSafety.le_ceilDivN_mul (by decide)

theorem compiled_loss_noSat_covers {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (noSat : NoSatLoss raw.toNat diff.toNat)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤ loss.toNat * D :=
  settle_loss_covers_exact room noSat run

theorem compiled_gain_le_exact {raw diff gain : UInt64} {s t : SvmState}
    (room : StackRoom s 8)
    (run : mulDiv64Sat raw diff (POS_SCALE * K_SCALE) s = .ok gain t) :
    gain.toNat * D ≤ raw.toNat * diff.toNat := settle_gain_le_exact room run

theorem sideUnreal_append (side : UInt8) (k : Nat) (xs ys : List Leg) :
    sideUnreal side k (xs ++ ys) = sideUnreal side k xs + sideUnreal side k ys := by
  simp [sideUnreal, List.sum_append]

theorem settled_unreal_zero {m : Market} {legs : List Leg}
    (settled : ∀ l ∈ legs, l.entryK.toNat = TypedChainComposition.kSideOf m l.side) :
    unrealLong m legs = 0 ∧ unrealShort m legs = 0 := by
  induction legs with
  | nil => exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    have head := settled l (by simp)
    grind [unrealLong, unrealShort, sideUnreal, legUnreal, TypedChainComposition.kSideOf, SIDE_LONG, SIDE_SHORT]

theorem replace_potential {m n : Market} {xs ys old fresh : List Leg}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort) :
    debtPotential n (xs ++ fresh ++ ys) - debtPotential m (xs ++ old ++ ys) =
      (poolNet n - poolNet m) * D + unrealLong n fresh + unrealShort n fresh -
        (unrealLong m old + unrealShort m old) := by
  simp only [debtPotential, unrealLong, unrealShort, sideUnreal_append, long, short, Int.sub_mul]
  omega

structure DebtState where
  market : Market
  legs : List Leg
  debt : Nat

/-- Local posting certificates. No constructor assumes the desired post invariant.
The loss constructor separates burn, cash collection, buffer coverage, and excess.
The position constructor permits one-sided wind-down OI changes.
-/
inductive FrontedDebtStep : DebtState → DebtState → Prop
  | unchanged {a b : DebtState}
      (net : poolNet a.market ≤ poolNet b.market)
      (unreal : unrealLong a.market a.legs + unrealShort a.market a.legs ≤
        unrealLong b.market b.legs + unrealShort b.market b.legs)
      (debt : b.debt = a.debt) : FrontedDebtStep a b
  | settlement {a b : DebtState} {xs ys old fresh : List Leg}
      (before : a.legs = xs ++ old ++ ys) (after : b.legs = xs ++ fresh ++ ys)
      (long : b.market.kLong = a.market.kLong) (short : b.market.kShort = a.market.kShort)
      (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf b.market l.side)
      (burn cash sf buffer credited loss excess : Nat)
      (lossSplit : loss = burn + cash + sf)
      (posting : poolNet b.market - poolNet a.market =
        (burn : Int) + cash + min sf buffer - credited)
      (exposure : unrealLong a.market old + unrealShort a.market old ≤
        ((loss : Int) + excess - credited) * D)
      (debt : b.debt = a.debt + uncovered sf buffer + excess) : FrontedDebtStep a b
  | positions {a b : DebtState} {xs ys old fresh : List Leg}
      (before : a.legs = xs ++ old ++ ys) (after : b.legs = xs ++ fresh ++ ys)
      (long : b.market.kLong = a.market.kLong) (short : b.market.kShort = a.market.kShort)
      (net : poolNet b.market = poolNet a.market)
      (oldSettled : ∀ l ∈ old, l.entryK.toNat = TypedChainComposition.kSideOf a.market l.side)
      (newSettled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf b.market l.side)
      (debt : b.debt = a.debt) : FrontedDebtStep a b

theorem frontedDebtInv_preserved_step {a b : DebtState} (step : FrontedDebtStep a b)
    (inv : FrontedDebtInv a.market a.legs a.debt) : FrontedDebtInv b.market b.legs b.debt := by
  rw [frontedDebtInv_iff] at inv ⊢
  cases step with
  | unchanged net unreal debt =>
    have scaled := Int.mul_le_mul_of_nonneg_right net (show (0 : Int) ≤ D by decide)
    simp only [debt, debtPotential] at inv ⊢
    omega
  | settlement before after long short settled burn cash sf buffer credited loss excess
      lossSplit posting exposure debt =>
    rename_i xs ys old fresh
    have zero := settled_unreal_zero settled
    have pot := replace_potential (xs := xs) (ys := ys) (old := old) (fresh := fresh) long short
    rw [← before, ← after, zero.1, zero.2, posting] at pot
    have covered : min sf buffer ≤ sf := Nat.min_le_left _ _
    simp only [debt, uncovered, lossSplit, Int.natCast_add, Int.ofNat_sub covered, Int.add_mul,
      Int.sub_mul] at exposure pot ⊢
    omega
  | positions before after long short net oldSettled newSettled debt =>
    rename_i xs ys old fresh
    have pot := replace_potential (xs := xs) (ys := ys) (old := old) (fresh := fresh) long short
    generalize (D : Int) = scale at *
    grind [settled_unreal_zero]

inductive FrontedDebtTrace : DebtState → DebtState → Prop
  | refl (a : DebtState) : FrontedDebtTrace a a
  | snoc {a b c : DebtState} (trace : FrontedDebtTrace a b) (step : FrontedDebtStep b c) :
      FrontedDebtTrace a c

theorem frontedDebtInv_trace {a b : DebtState} (trace : FrontedDebtTrace a b)
    (inv : FrontedDebtInv a.market a.legs a.debt) : FrontedDebtInv b.market b.legs b.debt := by
  induction trace with
  | refl => exact inv
  | snoc trace step ih => exact frontedDebtInv_preserved_step step ih

theorem singleton_unreal {m : Market} {l : Leg} (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    unrealLong m [l] + unrealShort m [l] =
      (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - TypedChainComposition.kSideOf m l.side) := by
  grind [unrealLong, unrealShort, sideUnreal, legUnreal, TypedChainComposition.kSideOf, SIDE_LONG, SIDE_SHORT]

/-- The excess is fixed by the pre-state and the compiled saturating quotient. -/
def refreshSatExcess (m : Market) (l : Leg) : Nat :=
  if l.side = SIDE_FLAT ∨ l.rawBasis = 0 then 0 else
    let diff := l.entryK.toNat - TypedChainComposition.kSideOf m l.side
    satExcess l.rawBasis.toNat diff
      (min (UInt64.size - 1) (TypedAdlSafety.ceilDivN (l.rawBasis.toNat * diff) D))

theorem refreshSatExcess_noSat {m : Market} {l : Leg}
    (bound : NoSatLoss l.rawBasis.toNat
      (l.entryK.toNat - TypedChainComposition.kSideOf m l.side)) : refreshSatExcess m l = 0 := by
  have le := TypedAdlSafety.ceilDivN_le_of_le_mul (show 0 < D by decide) bound
  unfold refreshSatExcess satExcess
  split
  · rfl
  · simp only [Nat.min_eq_right le, Nat.sub_self]

theorem refreshSatExcess_gain_flat_zero {m : Market} {l : Leg}
    (nonloss : l.side = SIDE_FLAT ∨ l.rawBasis = 0 ∨
      l.entryK.toNat ≤ TypedChainComposition.kSideOf m l.side) : refreshSatExcess m l = 0 := by
  rcases nonloss with flat | raw | gain
  · simp [refreshSatExcess, flat]
  · simp [refreshSatExcess, raw]
  · exact refreshSatExcess_noSat (by simp [NoSatLoss, Nat.sub_eq_zero_of_le gain])

theorem debt_gain_posting {m n : Market} {l q : Leg} {xs ys : List Leg} {U credit : Nat}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : q.entryK.toNat = TypedChainComposition.kSideOf n q.side)
    (posting : poolNet n - poolNet m = -(credit : Int))
    (exposure : unrealLong m [l] + unrealShort m [l] ≤ -(credit : Int) * D) :
    FrontedDebtInv n (xs ++ [q] ++ ys) U := by
  rw [frontedDebtInv_iff] at inv ⊢
  have pot := replace_potential (xs := xs) (ys := ys) (old := [l]) (fresh := [q]) long short
  rw [posting] at pot
  have zero := settled_unreal_zero (m := n) (legs := [q]) (by simpa using settled)
  generalize (D : Int) = scale at *
  grind

end Percolator.Verify.AbstractResolveFrontedDebt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveFrontedDebt."
