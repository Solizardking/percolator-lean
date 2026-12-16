import Percolator.Verify.AbstractVaultInvExitStates
import Percolator.Verify.AbstractVaultOpenPay
import Percolator.Verify.AbstractVaultLpFlatWdBridge

/-!
# Post-Fill Open-Leg Op 3 Inputs of the Inventory-Bearing Exit Witness (Issue #195)

Header, layout, NAV, burn, leg freshness, SPL balance and payment-geometry premises of the compiled
open-leg `WithdrawVault` on the post-fill state `wdS 2` (`totalIm = 5000 > 0`, one active `50000`-unit
short leg refreshed at slot `10`). The proofs follow `AbstractVaultOpenDelayedFixture` on the same
14-account pointer layout. The header comes from the serializer (`AgaveTxBounds.valid_input`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitOpenHdr

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.AbstractVaultInvExitStates Percolator.Verify.AbstractVaultInvExitKit

abbrev s0 : SvmState := wdS 2
abbrev a : Accs := wdA
abbrev mkts : List AccountView := [wdMkt]
abbrev ix : LeanSVM.ByteSlice := wdIxS
abbrev progId : Ptr := wdPid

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

private theorem valid : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs (ixDb 2) wdMetas [sampleUser2Key]) 9 := by
  have h := LinkedCpiAuto.validSerializedInput_of_mem_eq (wdS_mem 2)
    ((wd_bounds 2 (Or.inr (Or.inr rfl))).valid_input sampleVaultProgId)
  rw [show UInt64.ofNat wdIx.size = 9 from by decide] at h
  exact h

private theorem hdr_hp : Input.parseIxOnly ACC_MEM_LO s0 = .ok (14, a.vault, ix, progId) s0 := by
  have parsed := valid.parseIxOnly_valid
  have eqs : UInt64.ofNat (txAccSpecs (ixDb 2) wdMetas [sampleUser2Key]).length = 14 ∧
      accPtr ACC_MEM_LO (txAccSpecs (ixDb 2) wdMetas [sampleUser2Key]) 0 = a.vault ∧
      afterAccsPtr ACC_MEM_LO (txAccSpecs (ixDb 2) wdMetas [sampleUser2Key]) = 17180018344 := by decide +kernel
  rw [eqs.1, eqs.2.1, eqs.2.2] at parsed
  exact parsed

set_option hygiene false in
local macro "cur%" : term => `((nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩)

private theorem hdr : HdrN 14 ACC_MEM_LO a ix progId s0 := by
  refine ⟨hdr_hp, cur%, cur%, cur%, cur%, cur%, cur%, cur%, cur%, cur%, cur%, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  decide_all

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

/-- Dispatcher inputs and payout arithmetic of the post-fill state: the queued `960000` shares are
    worth exactly `960000` tokens. -/
theorem post_dispatch_inputs :
    HdrN 14 ACC_MEM_LO a ix progId s0 ∧ LayTrail a ix mkts ∧ NavHyp a ix s0.slot s0 ∧
    B1HypFull a ix s0 ∧ payoutOfFull a ix s0 = 960000 :=
  ⟨hdr, lay, nav, burn, by decide +kernel⟩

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
  refine ⟨?_, ?_, ⟨wdMkt, List.mem_singleton.mpr rfl, ?_⟩, fun m hm _ => ?_⟩
  rotate_left 3
  · obtain rfl := List.mem_singleton.mp hm
    constructor
    decide_all
  decide_all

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

/-- The remaining `50000`-unit leg is fresh at slot `10` (the fill refreshed it in the same slot). -/
theorem post_fresh :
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
theorem post_balances : BalHyps a := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals apply avoids_wall
  all_goals decide +kernel

/-- Concrete account geometry, PDA authorization, and linked-payment input reads. -/
theorem post_payment : PayHypsTrail a mkts s0 := by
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

end Percolator.Verify.AbstractVaultInvExitOpenHdr

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitOpenHdr."
