import Percolator.Verify.AbstractVaultLinkedTakeoverPhases
import Percolator.Verify.AbstractAuthenticCorePoolFrame
import LeanSVM.Verify.Hygiene

/-!
Entry slots and trailing-market path of `PercolatorVault` Op 4 on any valid serialized input (Issue #176).

`takeover_slots` identifies the thirteen fixed accounts of a `TakeoverEntry` with serialized slots `0 .. 12`
and shows they are non-duplicate. `trail_path` builds the `TakeoverTrailPath` of any run of non-duplicate
slots. Both are stated over `ValidSerializedInput`, so they apply to the linked entry state
`serializeLinkedCoreTx`, unlike `takeover_entry_bundle`, which is tied to `serializeTxWithCpi`.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverSlots

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractShareLedgerVaultTakeover

private theorem cursor_step {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    {cur next : AccountView} (hCur : cur = accPtr ACC_MEM_LO specs k)
    (hStep : AccountView.nextCursor cur s = .ok next s) : next = accPtr ACC_MEM_LO specs (k + 1) := by
  subst hCur
  rw [valid.nextCursor_at hk] at hStep
  exact (SvmStep.ok.inj hStep).1.symm

theorem slot_window {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) : AccWindow (accPtr ACC_MEM_LO specs k) := by
  obtain ⟨h1, h2, _, _, h5, h6⟩ := nonDup_slot_bounds hv hk hnd
  exact AccWindow.of_inAccMem88 ⟨by omega, by omega⟩

theorem takeover_slots {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {vault pfl perc fee victim : AccountView}
    (entry : TakeoverEntry ACC_MEM_LO s vault pfl perc fee victim) :
    13 ≤ specs.length ∧ entry.count.toNat = specs.length ∧
    [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map (accPtr ACC_MEM_LO specs) ∧
    ∀ j (hj : j < specs.length), j < 13 → (specs[j]'hj).isDup = false := by
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans hv.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have e0 : vault = accPtr ACC_MEM_LO specs 0 := congrArg (fun p => p.2.1) fields
  have count : entry.count.toNat = specs.length := by
    dsimp only at countEq
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
  have enough : 13 ≤ specs.length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    omega
  have e1 := cursor_step hv (by omega) e0 entry.cursor0
  have e2 := cursor_step hv (by omega) e1 entry.cursor1
  have e3 := cursor_step hv (by omega) e2 entry.cursor2
  have e4 := cursor_step hv (by omega) e3 entry.cursor3
  have e5 := cursor_step hv (by omega) e4 entry.cursor4
  have e6 := cursor_step hv (by omega) e5 entry.cursor5
  have e7 := cursor_step hv (by omega) e6 entry.cursor6
  have e8 := cursor_step hv (by omega) e7 entry.cursor7
  have e9 := cursor_step hv (by omega) e8 entry.cursor8
  have e10 := cursor_step hv (by omega) e9 entry.cursor9
  have e11 := cursor_step hv (by omega) e10 entry.cursor10
  have e12 := cursor_step hv (by omega) e11 entry.cursor11
  have slotList : [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint,
      entry.dexVault, entry.token, pfl, entry.auth, perc, entry.feed] =
      (List.range 13).map (accPtr ACC_MEM_LO specs) := by
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    rfl
  refine ⟨enough, count, slotList, fun j hj hj13 => ?_⟩
  exact nonDup_of_marker_on_validInput hv hj
    (entry.markers _ (slotList ▸ List.mem_map.mpr ⟨j, List.mem_range.mpr hj13, rfl⟩))

theorem trail_path {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) : ∀ (r k : Nat), k + r ≤ specs.length →
    (∀ j (hj : j < specs.length), k ≤ j → j < k + r → (specs[j]'hj).isDup = false) →
    TakeoverTrailPath s (accPtr ACC_MEM_LO specs k) ((List.range' k r).map (accPtr ACC_MEM_LO specs))
  | 0, k, _, _ => .nil _
  | 1, k, hfit, hnd => .last _ (slot_window hv (by omega) (hnd k (by omega) (Nat.le_refl _) (by omega)))
  | r + 2, k, hfit, hnd => by
    have ih := trail_path hv (r + 1) (k + 1) (by omega) fun j hj h1 h2 => hnd j hj (by omega) (by omega)
    have hL : (List.range' k (r + 2)).map (accPtr ACC_MEM_LO specs) =
        accPtr ACC_MEM_LO specs k :: accPtr ACC_MEM_LO specs (k + 1) ::
          (List.range' (k + 2) r).map (accPtr ACC_MEM_LO specs) := by
      simp [List.range'_succ]
    have hL' : (List.range' (k + 1) (r + 1)).map (accPtr ACC_MEM_LO specs) =
        accPtr ACC_MEM_LO specs (k + 1) :: (List.range' (k + 2) r).map (accPtr ACC_MEM_LO specs) := by
      simp [List.range'_succ]
    rw [hL]
    exact .step (slot_window hv (by omega) (hnd k (by omega) (Nat.le_refl _) (by omega)))
      (hv.nextCursor_at (by omega)) (hL' ▸ ih)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverSlots."
end Percolator.Verify.AbstractVaultLinkedTakeoverSlots
