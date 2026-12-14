import Percolator.Verify.TypedVaultOpenDelayedWitnessRun

/-!
Concrete freshness, balance, and payment-input facts for the imported delayed open-leg fixture.
The stable linked-Core read certificate and final dispatcher witness remain outstanding.
-/
namespace Percolator.Verify.TypedVaultOpenDelayedClosure

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultOpenDelayedWitnessRun

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private theorem avoids_wall {p len : UInt64}
    (r : spansDisjoint p len a.receipt 240) (o : spansDisjoint p len a.owner 88)
    (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    Avoids p len (Wall a) := by
  intro x hx hw
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private def LegFreshAt (j : Fin 8) : Prop :=
    s0.readU8 (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride +
      LegOff.active) ≠ 0 →
    s0.readU8 (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride +
      LegOff.side) ≠ SIDE_FLAT →
    s0.readU64 (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride +
      LegOff.lastRefreshSlot) = s0.slot ∧
    s0.readU8 (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride +
      LegOff.bankruptMark) = 0 ∧
    (∃ m ∈ mkts, accKey s0 m = readPubkey s0 (a.vaultPfl.dataPtr + PflOff.headerSize +
      UInt64.ofNat j.val * PflOff.legStride + LegOff.market)) ∧
    (∀ m ∈ mkts, accKey s0 m = readPubkey s0 (a.vaultPfl.dataPtr + PflOff.headerSize +
      UInt64.ofNat j.val * PflOff.legStride + LegOff.market) →
      LegMarketFresh m (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride)
        a.percProg.keyPtr s0.slot 0 s0)

private theorem leg_fresh_zero : LegFreshAt ⟨0, by decide⟩ := by
  intro _ _
  refine ⟨by decide +kernel, by decide +kernel, ⟨mkts.head (by decide), by simp [mkts], by decide +kernel⟩, ?_⟩
  simp only [mkts, List.mem_singleton, forall_eq]
  intro _
  constructor
  all_goals decide +kernel

private theorem leg_inactive : ∀ k : Fin 7,
    s0.readU8 (a.vaultPfl.dataPtr + PflOff.headerSize + UInt64.ofNat (k.val + 1) *
      PflOff.legStride + LegOff.active) = 0 := by decide +kernel

private theorem leg_fresh (j : Fin 8) : LegFreshAt j := by
  by_cases zero : j.val = 0
  · have eq : j = ⟨0, by decide⟩ := Fin.ext zero
    rw [eq]
    exact leg_fresh_zero
  · intro active _
    have bound := j.isLt
    have eq : j.val - 1 + 1 = j.val := by omega
    have inactive := leg_inactive ⟨j.val - 1, by omega⟩
    rw [eq] at inactive
    exact False.elim (active inactive)

/-- The concrete active leg is fresh at the positive fixture slot. -/
theorem open_delayed_fixture_fresh :
    FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s0.slot 0 s0 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor
    · apply (nextCursor_ok_iff ..).mpr
      exact ⟨rfl, by decide +kernel⟩
    · trivial
  · simp only [mkts, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · intro j hj
    simpa only [LegFreshAt, UInt64.ofNat_toNat] using leg_fresh ⟨j.toNat, hj⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- SPL balance words are outside the vault prefix's write region. -/
theorem open_delayed_fixture_balances : BalHyps a := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals apply avoids_wall
  all_goals decide +kernel

/-- Concrete account geometry, PDA authorization, and linked-payment input reads. -/
theorem open_delayed_fixture_payment : PayHypsTrail a mkts s0 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, by decide +kernel, rfl, ?_, ?_⟩
  · simp only [WHdrs, WViews, vtViewsTrail, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, mkts]
    decide +kernel
  · constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · simp only [mkts, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    · trivial
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · constructor
      · simp only [vtViewsTrail, mkts, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        decide +kernel
      · simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        decide +kernel
      all_goals decide +kernel
  · have sep : ∀ v ∈ WHdrs a mkts,
        spansDisjoint v 88 a.receipt 240 ∧ spansDisjoint v 88 a.owner 88 ∧
        spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalShares) 8 ∧
        spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
      simp only [WHdrs, WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro v hv
    obtain ⟨r, o, t, q⟩ := sep v hv
    exact avoids_wall r o t q
  · have sep : ∀ v ∈ WViews a mkts,
        a.receipt.toNat + 240 ≤ v.toNat ∧ a.owner.toNat + 88 ≤ v.toNat ∧
        a.vault.dataPtr.toNat + PvOff.size.toNat ≤ v.toNat := by
      simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro x hx
    obtain ⟨v, hv, lo, _⟩ := hx
    obtain ⟨r, o, t⟩ := sep v hv
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have upper : x.toNat < a.receipt.toNat + 240 := h.2
      omega
    · intro h
      have upper : x.toNat < a.owner.toNat + 88 := h.2
      omega
    · intro h
      have upper : x.toNat < a.vault.dataPtr.toNat + PvOff.size.toNat := h.2
      omega

end Percolator.Verify.TypedVaultOpenDelayedClosure

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedClosure."
