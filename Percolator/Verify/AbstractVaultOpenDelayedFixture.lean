import Percolator.Verify.AbstractVaultOpenDelayedSafety
import LeanSVM.Verify.Hygiene

/-! # Delayed Open-Leg Concrete Fixture & Closure Facts (Issues #114, #115, #171)

Provides the imported slot-100 delayed open-leg fixture (`s0`, `a`, `mkts`, `ix`, `progId`)
plus `open_delayed_fixture_dispatch_inputs`, `open_delayed_fixture_fresh`,
`open_delayed_fixture_balances`, and `open_delayed_fixture_payment`. -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultOpenDelayedFixture

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay
open Percolator.Verify.AbstractVaultOpenDelayedData
open Percolator.Verify.AbstractVaultOpenDelayedSafety

/-- Resolve the imported fixture without copying its state. -/
elab "fixture%" n:ident : term => do
  let wanted := `Percolator.Verify.AbstractVaultOpenDelayedData ++ n.getId
  let env ← Lean.getEnv
  if env.contains wanted then
    return Lean.mkConst wanted
  for (name, _) in env.constants.toList do
    if Lean.privateToUserName? name == some wanted then
      return Lean.mkConst name
  throwError "Missing imported fixture declaration {wanted}"

private abbrev witnessState : SvmState := fixture% witnessState
private abbrev witnessAccs : Accs := fixture% witnessAccs
private abbrev witnessAcc : Nat → AccountView := fixture% witnessAcc
private abbrev pvAccounts := fixture% pvAccounts
private abbrev fixtureSpecs := fixture% fixtureSpecs

abbrev s0 : SvmState := witnessState
abbrev a : Accs := witnessAccs
abbrev mkts : List AccountView := [witnessAcc 11]
abbrev ix : LeanSVM.ByteSlice := ⟨17180018352, 9⟩
abbrev progId : Ptr := 17180018361

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

theorem avoids_wall {p len : UInt64} (r : spansDisjoint p len a.receipt 240)
    (o : spansDisjoint p len a.owner 88) (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    Avoids p len (Wall a) := fun _ hx hw => by
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private theorem valid : ValidSerializedInput s0 ACC_MEM_LO (fixtureSpecs pvAccounts) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have slots : ∀ j : Fin 14, ValidAccSlot s0 (accPtr ACC_MEM_LO (fixtureSpecs pvAccounts) j.val)
      ((fixtureSpecs pvAccounts)[j.val]'(by exact j.isLt)) := by decide +kernel
  exact slots ⟨k, hk⟩

private theorem hdr_hp : Input.parseIxOnly ACC_MEM_LO s0 = .ok (14, a.vault, ix, progId) s0 := by
  have parsed := valid.parseIxOnly_valid
  have endPtr : afterAccsPtr ACC_MEM_LO (fixtureSpecs pvAccounts) = 17180018344 := by decide +kernel
  rw [endPtr] at parsed
  exact parsed

private theorem hdr : HdrN 14 ACC_MEM_LO a ix progId s0 := by
  constructor
  · exact hdr_hp
  all_goals first
    | decide +kernel
    | exact (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩

private theorem lay : LayTrail a ix mkts := by
  constructor
  · constructor
    all_goals decide +kernel
  all_goals
    simp only [mkts, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem nav : NavHyp a ix s0.slot s0 := by
  constructor
  all_goals decide +kernel

private theorem burn : B1HypFull a ix s0 := by
  constructor
  · decide +kernel
  · intro _
    decide +kernel
  · decide +kernel

/-- Concrete dispatcher inputs and payout arithmetic, reusing the imported open fixture exactly. -/
theorem open_delayed_fixture_dispatch_inputs :
    HdrN 14 ACC_MEM_LO a ix progId s0 ∧ LayTrail a ix mkts ∧ NavHyp a ix s0.slot s0 ∧
    B1HypFull a ix s0 ∧ WithdrawSafety a mkts 14 s0 ∧ payoutOfFull a ix s0 = 1 :=
  ⟨hdr, lay, nav, burn, open_delayed_fixture_withdrawSafety, by decide +kernel⟩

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

private theorem leg_fresh (j : Fin 8) : LegFreshAt j := by
  by_cases zero : j.val = 0
  · have eq : j = ⟨0, by decide⟩ := Fin.ext zero
    rw [eq]
    exact leg_fresh_zero
  · intro active _
    have bound := j.isLt
    have inact : ∀ k : Fin 7, s0.readU8 (a.vaultPfl.dataPtr + PflOff.headerSize +
        UInt64.ofNat (k.val + 1) * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
    have fact := inact ⟨j.val - 1, by omega⟩
    rw [show j.val - 1 + 1 = j.val from by omega] at fact
    exact False.elim (active fact)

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
    · exact (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩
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
  · have sep : ∀ v ∈ WHdrs a mkts, spansDisjoint v 88 a.receipt 240 ∧ spansDisjoint v 88 a.owner 88 ∧
        spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalShares) 8 ∧
        spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
      simp only [WHdrs, WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro v hv
    obtain ⟨r, o, t, q⟩ := sep v hv
    exact avoids_wall r o t q
  · have sep : ∀ v ∈ WViews a mkts, a.receipt.toNat + 240 ≤ v.toNat ∧ a.owner.toNat + 88 ≤ v.toNat ∧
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

end Percolator.Verify.AbstractVaultOpenDelayedFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenDelayedFixture."
