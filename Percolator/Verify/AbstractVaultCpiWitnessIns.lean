import Percolator.Verify.AbstractCoreCpiEndToEnd
import Percolator.Verify.AbstractVaultCpiFixture

/-! Concrete positive-payout Insurance/Buffer end-to-end witness. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge

private theorem zero_gt_elim {x : UInt64} {P : Prop} (hz : x = 0) (h : x > 0) : P := by
  rw [hz] at h
  exact (UInt64.not_lt_zero h).elim

private theorem ins_valid {k : UInt8} (hk : k = 0 ∨ k = 1) :
    ValidSerializedInput (insState k) ACC_MEM_LO (fixtureSpecs (insAccounts k)) 9 := by
  rcases hk with rfl | rfl
  all_goals
    exact valid_of_fin (n := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl (by decide +kernel) (by decide +kernel)

private abbrev InsDxProp (k : UInt8) : Prop :=
    accOwner (insState k) (insAcc k 3) = accKey (insState k) (insAcc k 9) ∧
    (insState k).readU64 (insAcc k 3 + ABI.accDataLenOffset) = DexOff.size ∧
    (insState k).readU32 ((insAcc k 3).dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accKey (insState k) (insAcc k 6) = readPubkey (insState k) ((insAcc k 3).dataPtr + DexOff.quoteMint) ∧
    accKey (insState k) (insAcc k 7) = readPubkey (insState k) ((insAcc k 3).dataPtr + DexOff.vaultPda) ∧
    accOwner (insState k) (insAcc k 4) = accKey (insState k) (insAcc k 9) ∧
    (insState k).readU64 (insAcc k 4 + ABI.accDataLenOffset) = MktOff.size ∧
    (insState k).readU32 ((insAcc k 4).dataPtr + MktOff.magic) = MAGIC_MARKET ∧
    accKey (insState k) (insAcc k 3) = readPubkey (insState k) ((insAcc k 4).dataPtr + MktOff.dex) ∧
    readPubkey (insState k) ((insAcc k 4).dataPtr + poolAuthOff k) ≠ Pubkey.zero ∧
    accKey (insState k) (insAcc k 0) = readPubkey (insState k) ((insAcc k 4).dataPtr + poolAuthOff k) ∧
    (1 : UInt64) > 0 ∧
    (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 4).dataPtr + poolCashOff k)).toNat ∧
    (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 3).dataPtr +
      (if k == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat ∧
    (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 3).dataPtr + DexOff.vaultBalance)).toNat

private theorem ins_core_dx0 : InsDxProp 0 := by decide +kernel

private theorem ins_core_dx1 : InsDxProp 1 := by decide +kernel

private theorem ins_core_sp (k : UInt8) (hk : k = 0 ∨ k = 1) :
    CoreSplProp (insState k) (insAcc k 3) (insAcc k 8) (insAcc k 7) (insAcc k 6) (insAcc k 5) := by
  rcases hk with rfl | rfl
  all_goals decide +kernel

private theorem ins_coreFacts (k : UInt8) (hk : k = 0 ∨ k = 1) :
    CorePoolCpiPremises k (insState k) (insAcc k 9) (insAcc k 3) (insAcc k 4) (insAcc k 0)
      (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) 1 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
    hk.elim (fun h => h ▸ ins_core_dx0) (fun h => h ▸ ins_core_dx1)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := ins_core_sp k hk
  rcases hk with rfl | rfl
  all_goals
    refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
      d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
      by decide +kernel, by decide +kernel⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel

private theorem ins_parsed {k : UInt8} (hk : k = 0 ∨ k = 1) :
    Parsed10 (insState k) ACC_MEM_LO 10 (insAcc k 0) (insAcc k 1) (insAcc k 2) (insAcc k 3)
      (insAcc k 4) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9)
      (insPid k) (insIx k) := by
  have hv := ins_valid hk
  rcases hk with rfl | rfl
  all_goals
    exact ⟨hv.parseIxOnly_valid, by decide +kernel,
      hv.nextCursor_at (k := 0) (by decide), hv.nextCursor_at (k := 1) (by decide),
      hv.nextCursor_at (k := 2) (by decide), hv.nextCursor_at (k := 3) (by decide),
      hv.nextCursor_at (k := 4) (by decide), hv.nextCursor_at (k := 5) (by decide),
      hv.nextCursor_at (k := 6) (by decide), hv.nextCursor_at (k := 7) (by decide),
      hv.nextCursor_at (k := 8) (by decide)⟩

private abbrev InsGuardsProp (k : UInt8) : Prop :=
    ((insState k).readU8 (insAcc k 0 + ABI.accIsWritableOffset) != 0) = true ∧
    ((insState k).readU8 (insAcc k 1 + ABI.accIsWritableOffset) != 0) = true ∧
    ((insState k).readU8 (insAcc k 2 + ABI.accIsSignerOffset) != 0) = true ∧
    readPubkey (insState k) (insAcc k 0).ownerPtr = readPubkey (insState k) (insPid k) ∧
    InsPoolOff.size ≤ (insState k).readU64 (insAcc k 0 + ABI.accDataLenOffset) ∧
    (insState k).readU32 ((insAcc k 0).dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    readPubkey (insState k) (insAcc k 9).keyPtr =
      readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.percolatorProg) ∧
    readPubkey (insState k) (insAcc k 3).keyPtr =
      readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.dex) ∧
    readPubkey (insState k) (insAcc k 4).keyPtr =
      readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.market) ∧
    readPubkey (insState k) (insAcc k 6).keyPtr =
      readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.quoteMint) ∧
    readPubkey (insState k) (insAcc k 1).ownerPtr = readPubkey (insState k) (insPid k) ∧
    (insState k).readU64 (insAcc k 1 + ABI.accDataLenOffset) = InsRecOff.size ∧
    (insState k).readU32 ((insAcc k 1).dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
    readPubkey (insState k) ((insAcc k 1).dataPtr + InsRecOff.pool) =
      readPubkey (insState k) (insAcc k 0).keyPtr ∧
    readPubkey (insState k) ((insAcc k 1).dataPtr + InsRecOff.owner) =
      readPubkey (insState k) (insAcc k 2).keyPtr ∧
    0 < (insState k).readU64 ((insIx k).ptr + 1) ∧
    (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) ≤
      (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) ∧
    (insState k).readU64 ((insIx k).ptr + 1) ≤
      (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) ∧
    0 < (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares)

private theorem ins_guards_b0 : InsGuardsProp 0 := by decide +kernel

private theorem ins_guards_b1 : InsGuardsProp 1 := by decide +kernel

private theorem ins_guards (k : UInt8) (hk : k = 0 ∨ k = 1) :
    WdGuards (insState k) (insAcc k 0) (insAcc k 1) (insAcc k 2) (insAcc k 3) (insAcc k 4)
      (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9) (insPid k) (insIx k) := by
  have hNd : ∀ a ∈ [insAcc k 0, insAcc k 1, insAcc k 2, insAcc k 3, insAcc k 4,
      insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8, insAcc k 9],
      InsuranceModule.requireNonDup a (insState k) = .ok () (insState k) := by
    rcases hk with rfl | rfl
    all_goals
      intro a ha
      refine (requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
      revert a ha
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
    hk.elim (fun h => h ▸ ins_guards_b0) (fun h => h ▸ ins_guards_b1)
  exact ⟨hNd, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩

private theorem ins_initial (k : UInt8) (hk : k = 0 ∨ k = 1) :
    EndToEndPoolHyps k (insState k) ACC_MEM_LO 10 (insAcc k 0) (insAcc k 1) (insAcc k 2)
      (insAcc k 3) (insAcc k 4) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9)
      (insPid k) (insIx k) 2000 := by
  have hVal : wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 = 1 := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  have hCoreCpi : ∀ payout : UInt64,
      payout.toNat = wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 →
      payout > 0 → CorePoolCpiPremises k (insState k) (insAcc k 9) (insAcc k 3) (insAcc k 4)
        (insAcc k 0) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) payout :=
    fun _ hp' _ => (UInt64.toNat_inj.mp (hp'.trans hVal) : _ = (1 : UInt64)) ▸ ins_coreFacts k hk
  rcases hk with rfl | rfl
  all_goals
    refine ⟨ins_parsed (by decide), ins_guards _ (by decide), wdMinOk_legacy _ _ _ _ _ (by decide),
      by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, zero_gt_elim (by decide +kernel),
      zero_gt_elim (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨defaultCpiHandler, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, hCoreCpi⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel

private theorem ins_witness_of (k : UInt8) (hk : k = 0 ∨ k = 1) :
    ∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState k) = .ok () v ∧
      splBalance v (insAcc k 5) = 101 ∧ splBalance v (insAcc k 7) = 1999 ∧
      v.readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) = 99 := by
  have hInit := ins_initial k hk
  have hDec : (insState k).readU8 ((insAcc k 0).dataPtr + InsPoolOff.poolKind) = k ∧
      wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 = 1 ∧
      (2 : UInt8) = (insState k).readU8 ((insIx k).ptr + 0) ∧
      splBalance (insState k) (insAcc k 5) + 1 = 101 ∧
      splBalance (insState k) (insAcc k 7) - 1 = 1999 ∧
      (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) -
        (insState k).readU64 ((insIx k).ptr + 1) = 1999 ∧
      (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) -
        (insState k).readU64 ((insIx k).ptr + 1) = 99 := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  obtain ⟨hKind, hVal, hOp, hOut1, hOut2, hOut3, hOut4⟩ := hDec
  obtain ⟨v, run, hps, hrs, pay⟩ := handleWithdraw_end_to_end hInit hKind
  obtain ⟨amount, amountEq, db, vb, _⟩ := pay (Nat.lt_of_lt_of_eq Nat.one_pos hVal.symm)
  obtain rfl : amount = 1 := UInt64.toNat_inj.mp (amountEq.trans hVal)
  refine ⟨v, ?_, db.trans hOut1, vb.trans hOut2, hps.trans hOut3, hrs.trans hOut4⟩
  unfold InsuranceModule.dispatch
  rw [bind_run hInit.parsed.parse]
  exact bind_step (guard (by decide : decide ((9 : UInt64) ≥ 1) = true))
    (bind_step ((loadU8_ok_iff (insIx k).ptr 0 2 (insState k) (insState k)).mpr ⟨hOp, rfl⟩) run)

/-- Permanent positive-payout regressions: insurance and buffer each pay exactly one token,
    through module dispatch, the public end-to-end theorem, linked Core, and real SPL. -/
theorem ins_withdraw_end_to_end_witness :
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 0) = .ok () v ∧
      splBalance v (insAcc 0 5) = 101 ∧ splBalance v (insAcc 0 7) = 1999 ∧
      v.readU64 ((insAcc 0 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 0 1).dataPtr + InsRecOff.shares) = 99) ∧
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 1) = .ok () v ∧
      splBalance v (insAcc 1 5) = 101 ∧ splBalance v (insAcc 1 7) = 1999 ∧
      v.readU64 ((insAcc 1 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 1 1).dataPtr + InsRecOff.shares) = 99) ∧
    wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 = 1 ∧
    wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 = 1 ∧
    0 < wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 ∧
    0 < wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 :=
  ⟨ins_witness_of 0 (Or.inl rfl), ins_witness_of 1 (Or.inr rfl), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
