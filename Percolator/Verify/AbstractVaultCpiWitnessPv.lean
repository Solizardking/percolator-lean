import Percolator.Verify.AbstractVaultCpiEndToEnd
import Percolator.Verify.AbstractVaultCpiFixture

/-! Concrete positive-payout vault end-to-end witness. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFinal

private theorem pv_valid : ValidSerializedInput pvState ACC_MEM_LO (fixtureSpecs pvAccounts) 9 :=
  valid_of_fin (n := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel)

private theorem pv_pay : payoutOf pvAccs pvIx pvState = 1 := by
  decide +kernel

private theorem pv_core_sp :
    CoreSplProp pvState (pvAcc 4) (pvAcc 9) (pvAcc 8) (pvAcc 7) (pvAcc 3) := by
  decide +kernel

private theorem pv_core_dx :
    accOwner pvState (pvAcc 4) = accKey pvState (pvAcc 10) ∧
    pvState.readU64 (pvAcc 4 + ABI.accDataLenOffset) = DexOff.size ∧
    pvState.readU32 ((pvAcc 4).dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accKey pvState (pvAcc 7) = readPubkey pvState ((pvAcc 4).dataPtr + DexOff.quoteMint) ∧
    accKey pvState (pvAcc 8) = readPubkey pvState ((pvAcc 4).dataPtr + DexOff.vaultPda) ∧
    accOwner pvState (pvAcc 5) = accKey pvState (pvAcc 10) ∧
    pvState.readU64 (pvAcc 5 + ABI.accDataLenOffset) = PflOff.size ∧
    pvState.readU32 ((pvAcc 5).dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey pvState (pvAcc 4) = readPubkey pvState ((pvAcc 5).dataPtr + PflOff.dex) ∧
    accKey pvState (pvAcc 6) = readPubkey pvState ((pvAcc 5).dataPtr + PflOff.owner) ∧
    (1 : UInt64) > 0 ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 5).dataPtr + PflOff.capital)).toNat ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 4).dataPtr + DexOff.totalCapital)).toNat ∧
    (∀ j : Fin 8, pvState.mem ((pvAcc 5).dataPtr + 144 + UInt64.ofNat j.val * 104) = 0) ∧
    pvState.readU64 ((pvAcc 5).dataPtr + PflOff.totalIm) = 0 ∧
    pvState.readU64 ((pvAcc 5).dataPtr + PflOff.totalLockedMm) = 0 ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 4).dataPtr + DexOff.vaultBalance)).toNat := by
  decide +kernel

theorem pv_coreFacts_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey pvState (pvAcc 4))
      (pvState.mem ((pvAcc 4).dataPtr + DexOff.vaultBump)))
      (pubkeyToBytes (accKey pvState (pvAcc 10))) =
      pubkeyToBytes (accKey pvState (pvAcc 8)) := by
  decide +kernel

theorem pv_coreFacts_offCurve : ConcreteIsOffCurvePda (accKey pvState (pvAcc 8)) := by
  decide +kernel

private theorem pv_coreFacts : CoreVaultCpiPremises pvState (pvAcc 10) (pvAcc 4) (pvAcc 5) (pvAcc 6)
    (pvAcc 3) (pvAcc 7) (pvAcc 8) (pvAcc 9) 1 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := pv_core_dx
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := pv_core_sp
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
    d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    pv_coreFacts_pda, pv_coreFacts_offCurve⟩
  all_goals
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem avoids_wall {a : Accs} {p len : UInt64}
    (h : spansDisjoint p len a.receipt 240 ∧ spansDisjoint p len a.owner 88 ∧
      spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    CpiBufAuto.Avoids p len (Wall a) := fun x hx hw => by
  obtain ⟨r, o, t, q⟩ := h
  rcases hw with ((h | h) | h) | h
  all_goals exact not_inSpan_of_spansDisjoint (by assumption) h hx

private theorem pv_checks : VaultHeaderChecks pvAccs pvIx pvPid pvState := by
  constructor
  all_goals decide +kernel

private theorem pv_lay : Lay pvAccs pvIx := by
  constructor
  all_goals decide +kernel

private theorem pv_payment : PayHyps pvAccs pvIx pvState := by
  refine ⟨?mem, ?slots, ⟨pv_coreFacts.nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?geom⟩, ?_, rfl, ?avw, ?avf⟩
  case mem =>
    simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true]
    decide +kernel
  case slots =>
    simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  case geom =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
  case avw =>
    have sep : ∀ v ∈ Hdrs pvAccs,
        spansDisjoint v 88 pvAccs.receipt 240 ∧ spansDisjoint v 88 pvAccs.owner 88 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
      simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, and_true]
      decide +kernel
    exact fun v hv => avoids_wall (sep v hv)
  case avf =>
    have sep : ∀ v ∈ Seven pvAccs,
        pvAccs.receipt.toNat + 240 ≤ v.toNat ∧ pvAccs.owner.toNat + 88 ≤ v.toNat ∧
        pvAccs.vault.dataPtr.toNat + PvOff.size.toNat ≤ v.toNat := by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro x ⟨v, hv, lo, _⟩
    obtain ⟨r, o, t⟩ := sep v hv
    exact ⟨fun h => Nat.not_lt.mpr (Nat.le_trans r lo) h.2, fun h => Nat.not_lt.mpr (Nat.le_trans o lo) h.2,
      fun h => Nat.not_lt.mpr (Nat.le_trans t lo) h.2⟩
  all_goals decide +kernel

private theorem pv_initial : EndToEndVaultHyps ACC_MEM_LO pvAccs pvIx pvPid pvState := by
  refine ⟨⟨fixtureSpecs pvAccounts, pv_valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩, pv_checks, by decide +kernel, by decide +kernel, pv_lay,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        fun j hj => by
          have fin : ∀ k : Fin 8, pvState.readU8 (pvAccs.vaultPfl.dataPtr + PflOff.headerSize +
              UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
          simpa only [UInt64.ofNat_toNat] using fin ⟨j.toNat, hj⟩⟩,
      ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel,
        avoids_wall ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
        avoids_wall ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
      pv_payment, ?_, ⟨defaultCpiHandler, rfl⟩, fun _ => pv_pay ▸ pv_coreFacts⟩
  have sep : ∀ v ∈ Seven pvAccs ++ [pvAccs.percProg],
      inAccMem v 1064 ∧ spansDisjoint v 1064 pvAccs.receipt 240 ∧ spansDisjoint v 1064 pvAccs.owner 88 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies,
      implies_true, and_true]
    decide +kernel
  exact fun v hv => ⟨(sep v hv).1, avoids_wall (sep v hv).2⟩

/-- Permanent positive-payout vault regression: burn one share and pay exactly one token
    through real vault dispatch and `handleWithdrawVault_end_to_end`. -/
theorem vault_withdraw_end_to_end_witness :
    payoutOf pvAccs pvIx pvState = 1 ∧ (payoutOf pvAccs pvIx pvState).toNat > 0 ∧
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO pvState = .ok () v ∧
      splBalance v pvAccs.destTok = 101 ∧ splBalance v pvAccs.dexVault = 1999 ∧
      v.readU64 (pvAccs.vault.dataPtr + PvOff.totalShares) = 1999 ∧
      v.readU64 (pvAccs.receipt.dataPtr + PvRecOff.shares) = 99 := by
  obtain ⟨v, run, _, total, _, receipt, db, vb, _, _⟩ :=
    vault_withdraw_dispatch_end_to_end pv_initial (by decide +kernel)
  refine ⟨pv_pay, pv_pay ▸ Nat.one_pos, v, run, ?_, ?_, ?_, ?_⟩
  · rw [db, pv_pay]
    decide +kernel
  · rw [vb, pv_pay]
    decide +kernel
  · rw [total]
    decide +kernel
  · exact (receipt.1 (by decide +kernel)).trans (by decide +kernel)

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
