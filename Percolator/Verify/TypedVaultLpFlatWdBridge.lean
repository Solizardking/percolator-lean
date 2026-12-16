import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedVaultLpWithdrawPre
import Percolator.Verify.TypedVaultLpDelta
import LeanSVM.Verify.Hygiene
/-!
Symbolic zero-closure bridge from `TypedVaultCpiDischarge.handleWithdrawVault_end_to_end`
to `(pvWithdrawPreCpi, hwCpi)` under `TypedVaultLpDelta.vaultLinkedPre` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpFlatWdBridge
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.TypedVaultCpiDischarge
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpDelta

instance instDecInAccMem (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance instDecSpansDisjoint (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance instDecStackRoom (s : SvmState) (n : Nat) : Decidable (StackRoom s n) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance instDecCallerAccount (s : SvmState) (a : AccountView) : Decidable (CallerAccount s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance instDecOffCurve (pk : Pubkey) : Decidable (ConcreteIsOffCurvePda pk) :=
  inferInstanceAs (Decidable (ed25519IsOffCurve pk = true))

/-- Convert `spansDisjoint` on the 4 `Wall` regions into `Avoids p len (Wall a)`. -/
theorem avoids_wall {a : Accs} {p len : UInt64}
    (r : spansDisjoint p len a.receipt 240) (o : spansDisjoint p len a.owner 88)
    (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    Avoids p len (Wall a) := fun x hx hw => by
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private theorem validAccSlot_of_mem_eq {s1 s2 : SvmState} {p : Ptr} {spec : SerializedAccSpec}
    (hm : s1.mem = s2.mem) (h : ValidAccSlot s1 p spec) : ValidAccSlot s2 p spec := by
  unfold ValidAccSlot at h ⊢
  cases hD : spec.isDup with
  | true =>
    simp only [hD, ↓reduceIte, SvmState.readU8, hm] at h ⊢
    exact h
  | false =>
    simp only [hD, Bool.false_eq_true, ↓reduceIte, SvmState.readU8, SvmState.readU64,
      SvmState.readU32, readPubkey, hm] at h ⊢
    exact h

/-- `ValidSerializedInput` for any `vaultLinkedPre` state with `AgaveTxBounds`. -/
theorem validSerializedInput_vaultLinkedPre {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (vaultLinkedPre cfg c metas sg ix) ACC_MEM_LO
      (txAccSpecs c metas sg) (UInt64.ofNat ix.size) := by
  have hV := hB.valid_input cfg.vaultProgId
  have hm : (serializeTx c metas sg ix cfg.vaultProgId).mem =
      (vaultLinkedPre cfg c metas sg ix).mem := rfl
  exact ⟨hV.aboveAccLo, hV.noWrap, hV.lenLt64,
    by simpa only [SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, hm]
      using hV.numAccsEq,
    fun k hk => validAccSlot_of_mem_eq hm (hV.slotsValid k hk),
    by simpa only [SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, hm]
      using hV.ixLenEq⟩

/-- Construct `PayHyps.cpiAvoid` on `CpiFoot s (Seven a)` from slot lower bounds. -/
theorem cpiFoot_avoids_wall {s : SvmState} {a : Accs}
    (hSep : ∀ y ∈ Seven a, a.receipt.toNat + 240 ≤ y.toNat ∧
      a.owner.toNat + 88 ≤ y.toNat ∧
      a.vault.dataPtr.toNat + PvOff.size.toNat ≤ y.toNat) :
    ∀ x, CpiFoot s (Seven a) x →
      ¬ inSpanNat a.receipt 240 x ∧ ¬ inSpanNat a.owner 88 x ∧
      ¬ inSpanNat a.vault.dataPtr PvOff.size.toNat x := by
  intro x ⟨v, hv, lo, _⟩
  obtain ⟨r, o, t⟩ := hSep v hv
  exact ⟨fun h => by
      have upper : x.toNat < a.receipt.toNat + 240 := h.2
      omega,
    fun h => by
      have upper : x.toNat < a.owner.toNat + 88 := h.2
      omega,
    fun h => by
      have upper : x.toNat < a.vault.dataPtr.toNat + PvOff.size.toNat := h.2
      omega⟩

/-- Split `handleWithdrawVault_end_to_end` into `(pvWithdrawPreCpi, hwCpi)` with exact
`payout` and `nm = 0` and `1265 ≤ uB2.stackSp.toNat`. -/
theorem flat_wd_linked_of_end_to_end {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a0 : Accs} {ixSlice : LeanSVM.ByteSlice} {pidPtr : Ptr} {payout : UInt64}
    (H : EndToEndVaultHyps ACC_MEM_LO a0 ixSlice pidPtr (vaultLinkedPre cfg c metas sg ix))
    (hPayout : (match pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre cfg c metas sg ix) with
      | .ok (_, p, _, nm) u => (p == payout) && (nm == 0) && decide (1265 ≤ u.stackSp.toNat)
      | .err _ _ => false) = true) :
    ∃ a mk uB2 tPv,
      pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre cfg c metas sg ix) =
        .ok (a, payout, mk, 0) uB2 ∧
      1265 ≤ uB2.stackSp.toNat ∧
      hwCpi a payout mk 0 uB2 = .ok () tPv := by
  obtain ⟨tPv, hRun, _⟩ := handleWithdrawVault_end_to_end H
  rw [handleWithdrawVault_eq_preCpi_bind_hwCpi] at hRun
  simp only [Bind.bind, SolanaM.bind] at hRun
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre cfg c metas sg ix) with
  | err _ _ =>
    rw [hPre] at hRun
    cases hRun
  | ok r uB2 =>
    rcases r with ⟨a, p, mk, nm⟩
    rw [hPre] at hRun hPayout
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPayout
    rcases hPayout with ⟨⟨rfl, rfl⟩, hSp⟩
    exact ⟨a, mk, uB2, tPv, rfl, hSp, hRun⟩

/-- Concrete slot pointers for the 11-account `sampleDb0` / `sampleDbPosPnl` withdrawal layout. -/
def sampleWdrAccs : Accs :=
  ⟨17179869192, 17179879832, 17179890320, 17179900656, 17179911160, 17179921632,
   17179932944, 17179943280, 17179953704, 17179964208, 17179974544⟩
def sampleWdrIxS : LeanSVM.ByteSlice := ⟨17179984880 + 8, 9⟩
def sampleWdrPid : Ptr := 17179984880 + 17

theorem sampleWdr_lay : Lay sampleWdrAccs sampleWdrIxS := by
  constructor
  all_goals decide +kernel

theorem sampleWdr_clear : CoreClear sampleWdrAccs := by
  have hS : ∀ v ∈ Seven sampleWdrAccs ++ [sampleWdrAccs.percProg],
      inAccMem v 1064 ∧ spansDisjoint v 1064 sampleWdrAccs.receipt 240 ∧
      spansDisjoint v 1064 sampleWdrAccs.owner 88 ∧
      spansDisjoint v 1064 (sampleWdrAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v 1064 (sampleWdrAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true]
    decide +kernel
  intro v hv
  obtain ⟨m, r, o, t, q⟩ := hS v hv
  exact ⟨m, avoids_wall r o t q⟩

theorem sampleWdr_bal : BalHyps sampleWdrAccs :=
  ⟨by decide +kernel, by decide +kernel,
   avoids_wall (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   avoids_wall (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem sampleWdr_hdr_avoids : ∀ v ∈ Hdrs sampleWdrAccs, Avoids v 88 (Wall sampleWdrAccs) := by
  have hS : ∀ x ∈ Hdrs sampleWdrAccs, spansDisjoint x 88 sampleWdrAccs.receipt 240 ∧
      spansDisjoint x 88 sampleWdrAccs.owner 88 ∧
      spansDisjoint x 88 (sampleWdrAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint x 88 (sampleWdrAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true]
    decide +kernel
  intro v hv
  obtain ⟨r, o, t, q⟩ := hS v hv
  exact avoids_wall r o t q

theorem sampleWdr_cpiAvoid (s : SvmState) :
    ∀ x, CpiFoot s (Seven sampleWdrAccs) x →
      ¬ inSpanNat sampleWdrAccs.receipt 240 x ∧ ¬ inSpanNat sampleWdrAccs.owner 88 x ∧
      ¬ inSpanNat sampleWdrAccs.vault.dataPtr PvOff.size.toNat x :=
  cpiFoot_avoids_wall (by
    simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel)

theorem sampleWdr_hdr_mem : ∀ v ∈ Hdrs sampleWdrAccs, inAccMem v 88 := by
  simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, and_true]
  decide +kernel

#print axioms avoids_wall
#print axioms validSerializedInput_vaultLinkedPre
#print axioms cpiFoot_avoids_wall
#print axioms flat_wd_linked_of_end_to_end

end Percolator.Verify.TypedVaultLpFlatWdBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpFlatWdBridge."
