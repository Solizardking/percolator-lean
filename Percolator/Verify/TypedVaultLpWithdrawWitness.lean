import Percolator.Verify.TypedVaultLpWitnessFixture
import Percolator.Verify.TypedVaultLpFlatWdBridge
/-!
Closed, non-vacuous compiled witnesses for `VaultLpStep.vaultCancelQueue` (Op 6) and
**POSITIVE-PAYOUT** `VaultLpStep.vaultWithdrawCpi` (`payout = 200000 > 0`, Op 3 + linked compiled
Core Op 7 `handleWithdrawCollateral` under `vaultLinkedPre`) — Issue #150.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpWithdrawWitness
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawLink
open Percolator.Verify.TypedVaultLpCoreCpi Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultWithdrawCpi Percolator.Verify.TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultCpiDischarge Percolator.Verify.TypedVaultLpFlatWdBridge

private theorem sampleAccts0_stride_all :
    sampleAccts0.all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel
private theorem sampleDb0_stride_bound (k : Pubkey) :
    (sampleDb0.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDb0
  dsimp only
  cases h : sampleAccts0.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleAccts0_stride_all a (List.mem_of_find?_eq_some h))
def cancelMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩]
def cancelSigners : List Pubkey := [sampleUser2Key]
def cancelIx : ByteArray := ByteArray.mk #[6]
private theorem cancel_bounds : AgaveTxBounds sampleDb0 cancelMetas cancelSigners cancelIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
private theorem cancel_run_ok :
    ∃ t, handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) = .ok () t ∧
      vaultPendingOf (commitTx sampleDb0 cancelMetas cancelSigners t) sampleUser2RecKey = 0 := by
  have h : (match handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) with
    | .ok () t =>
      vaultPendingOf (commitTx sampleDb0 cancelMetas cancelSigners t) sampleUser2RecKey == 0
    | .err _ _ => false) = true := by
    decide +kernel
  cases hRun : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx sampleDb0 cancelMetas cancelSigners cancelIx
        sampleVaultLpConfig.vaultProgId) with
  | err _ _ =>
    rw [hRun] at h
    cases h
  | ok u t =>
    cases u
    rw [hRun] at h
    exact ⟨t, rfl, beq_iff_eq.mp h⟩
/-- Closed inhabitant of `VaultLpStep.vaultCancelQueue` executing compiled Op 6 on `sampleDb0`
and clearing `sampleUser2RecKey`'s pending shares from `50000` to `0`. -/
theorem witness_vaultCancelQueue_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 c' ∧
      vaultPendingOf c' sampleUser2RecKey = 0 := by
  obtain ⟨t, hRun, hPend0⟩ := cancel_run_ok
  have hRO : cancelMetas.all (fun m => !m.isWritable || m.key != sampleLpPflKey) = true := by
    decide
  refine ⟨commitTx sampleDb0 cancelMetas cancelSigners t,
    .vaultCancelQueue cancelMetas cancelSigners cancelIx t cancel_bounds (by decide) ?_ hRun,
    hPend0⟩
  intro m hm hw
  have h1 := List.all_eq_true.mp hRO m hm
  rw [hw] at h1
  change m.key ≠ sampleLpPflKey
  simpa using h1
def wdrPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPvSigners : List Pubkey := [sampleUser2Key]
def wdrPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000
private theorem wdrPv_bounds : AgaveTxBounds sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
private theorem wdrPv_nonDup_all :
    (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel
private def wdrS0 : SvmState :=
  TypedVaultLpDelta.vaultLinkedPre sampleVaultLpConfig sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx

private theorem wdr_core_d :
    accOwner wdrS0 sampleWdrAccs.dex = accKey wdrS0 sampleWdrAccs.percProg ∧
    wdrS0.readU64 (sampleWdrAccs.dex + ABI.accDataLenOffset) = DexOff.size ∧
    wdrS0.readU32 (sampleWdrAccs.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accKey wdrS0 sampleWdrAccs.mint = readPubkey wdrS0 (sampleWdrAccs.dex.dataPtr + DexOff.quoteMint) ∧
    accKey wdrS0 sampleWdrAccs.dexVault = readPubkey wdrS0 (sampleWdrAccs.dex.dataPtr + DexOff.vaultPda) ∧
    accOwner wdrS0 sampleWdrAccs.vaultPfl = accKey wdrS0 sampleWdrAccs.percProg ∧
    wdrS0.readU64 (sampleWdrAccs.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    wdrS0.readU32 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey wdrS0 sampleWdrAccs.dex = readPubkey wdrS0 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.dex) ∧
    accKey wdrS0 sampleWdrAccs.vaultAuthPda = readPubkey wdrS0 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.owner) ∧
    (200000 : UInt64) > 0 ∧
    (200000 : UInt64).toNat ≤ (wdrS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital)).toNat ∧
    (200000 : UInt64).toNat ≤ (wdrS0.readU64 (sampleWdrAccs.dex.dataPtr + DexOff.totalCapital)).toNat ∧
    (∀ j : Fin 8, wdrS0.mem (sampleWdrAccs.vaultPfl.dataPtr + 144 + UInt64.ofNat j.val * 104) = 0) ∧
    wdrS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalIm) = 0 ∧
    wdrS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 ∧
    (200000 : UInt64).toNat ≤ (wdrS0.readU64 (sampleWdrAccs.dex.dataPtr + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem wdr_core_s :
    accKey wdrS0 sampleWdrAccs.tokProg = splTokenProgId ∧
    wdrS0.readU64 (sampleWdrAccs.dexVault + ABI.accDataLenOffset) = 165 ∧
    wdrS0.readU64 (sampleWdrAccs.mint + ABI.accDataLenOffset) = 82 ∧
    wdrS0.readU64 (sampleWdrAccs.destTok + ABI.accDataLenOffset) = 165 ∧
    accOwner wdrS0 sampleWdrAccs.dexVault = splTokenProgId ∧
    accOwner wdrS0 sampleWdrAccs.mint = splTokenProgId ∧
    accOwner wdrS0 sampleWdrAccs.destTok = splTokenProgId ∧
    wdrS0.mem (sampleWdrAccs.mint.dataPtr + 45) = 1 ∧
    wdrS0.mem (sampleWdrAccs.mint.dataPtr + 44) = wdrS0.mem (sampleWdrAccs.dex.dataPtr + DexOff.decimals) ∧
    wdrS0.mem (sampleWdrAccs.dexVault.dataPtr + 108) = 1 ∧
    wdrS0.mem (sampleWdrAccs.destTok.dataPtr + 108) = 1 ∧
    readPubkey wdrS0 sampleWdrAccs.dexVault.dataPtr = accKey wdrS0 sampleWdrAccs.mint ∧
    readPubkey wdrS0 sampleWdrAccs.destTok.dataPtr = accKey wdrS0 sampleWdrAccs.mint ∧
    wdrS0.readU32 (sampleWdrAccs.dexVault.dataPtr + 109) = 0 ∧
    wdrS0.readU32 (sampleWdrAccs.destTok.dataPtr + 109) = 0 ∧
    readPubkey wdrS0 (sampleWdrAccs.dexVault.dataPtr + 32) = accKey wdrS0 sampleWdrAccs.dexVault ∧
    (wdrS0.readU32 (sampleWdrAccs.dexVault.dataPtr + 72) ≠ 1 ∨
      readPubkey wdrS0 (sampleWdrAccs.dexVault.dataPtr + 76) ≠ accKey wdrS0 sampleWdrAccs.dexVault) ∧
    (200000 : UInt64).toNat ≤ (splBalance wdrS0 sampleWdrAccs.dexVault).toNat ∧
    (splBalance wdrS0 sampleWdrAccs.destTok).toNat + (200000 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem wdr_core_g :
    wdrS0.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    (∀ a ∈ Seven sampleWdrAccs, inAccMem a 88) ∧
    ((Seven sampleWdrAccs).map (accKey wdrS0)).Nodup ∧
    (∀ a ∈ Seven sampleWdrAccs,
      a.dataPtr.toNat + (wdrS0.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      wdrS0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) ∧
    ((Seven sampleWdrAccs).Pairwise fun a b =>
      a.toNat + 88 + (wdrS0.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (wdrS0.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) := by
  refine ⟨by decide, ?_, by decide +kernel, ?_, by decide +kernel⟩
  all_goals
    simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem wdr_coreFacts : CoreVaultCpiPremises wdrS0 sampleWdrAccs.percProg sampleWdrAccs.dex
    sampleWdrAccs.vaultPfl sampleWdrAccs.vaultAuthPda sampleWdrAccs.destTok sampleWdrAccs.mint
    sampleWdrAccs.dexVault sampleWdrAccs.tokProg 200000 := by
  have ⟨g1, g2, g3, g4, g5⟩ := wdr_core_g
  have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := wdr_core_d
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := wdr_core_s
  exact ⟨g1, g2, g3, g4, g5,
    d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    by decide +kernel, by decide +kernel⟩

private theorem wdr_pay : PayHyps sampleWdrAccs sampleWdrIxS wdrS0 := by
  refine ⟨sampleWdr_hdr_mem, by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel,
    ⟨wdr_coreFacts.nodup, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    by decide +kernel, rfl, sampleWdr_hdr_avoids, sampleWdr_cpiAvoid wdrS0⟩
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem wdr_checks : VaultHeaderChecks sampleWdrAccs sampleWdrIxS sampleWdrPid wdrS0 := by
  constructor
  all_goals decide +kernel

private theorem wdr_ptrs :
    (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners).length = 11 ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 0 = sampleWdrAccs.vault ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 1 = sampleWdrAccs.receipt ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 2 = sampleWdrAccs.owner ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 3 = sampleWdrAccs.destTok ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 4 = sampleWdrAccs.dex ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 5 = sampleWdrAccs.vaultPfl ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 6 = sampleWdrAccs.vaultAuthPda ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 7 = sampleWdrAccs.mint ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 8 = sampleWdrAccs.dexVault ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 9 = sampleWdrAccs.tokProg ∧
    accPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) 10 = sampleWdrAccs.percProg ∧
    afterAccsPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) + 8 = sampleWdrIxS.ptr ∧
    UInt64.ofNat wdrPvIx.size = sampleWdrIxS.len ∧
    afterAccsPtr ACC_MEM_LO (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) + 8 +
      UInt64.ofNat wdrPvIx.size = sampleWdrPid := by
  decide +kernel

private theorem wdr_end_to_end :
    EndToEndVaultHyps ACC_MEM_LO sampleWdrAccs sampleWdrIxS sampleWdrPid wdrS0 := by
  have ⟨pL, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, pIx, pLen, pPid⟩ := wdr_ptrs
  have hVal : ValidSerializedInput wdrS0 ACC_MEM_LO
      (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners) sampleWdrIxS.len := by
    have h0 := validSerializedInput_vaultLinkedPre (cfg := sampleVaultLpConfig) wdrPv_bounds
    rw [pLen] at h0
    exact h0
  refine ⟨⟨txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners, hVal,
      pL, p0.symm, p1.symm, p2.symm, p3.symm, p4.symm, p5.symm, p6.symm, p7.symm, p8.symm,
      p9.symm, p10.symm, pIx.symm, (pLen ▸ pPid).symm⟩,
    wdr_checks, by decide, by decide, sampleWdr_lay,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun j hj => by
        have fin : ∀ k : Fin 8, wdrS0.readU8 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.headerSize +
            UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
        simpa only [UInt64.ofNat_toNat] using fin ⟨j.toNat, hj⟩⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩,
    sampleWdr_bal, wdr_pay, sampleWdr_clear, ⟨defaultCpiHandler, by
      have hk : accKey wdrS0 sampleWdrAccs.percProg = concreteTypedWorld.progId := by decide +kernel
      rw [hk]
      rfl⟩,
    fun _ => by
      have hp : payoutOf sampleWdrAccs sampleWdrIxS wdrS0 = 200000 := by decide +kernel
      rw [hp]
      exact wdr_coreFacts⟩

private theorem wdrPv_run_ok :
    ∃ a mk u t,
      pvWithdrawPreCpi ACC_MEM_LO wdrS0 = .ok (a, (200000 : UInt64), mk, 0) u ∧
      1265 ≤ u.stackSp.toNat ∧
      TypedVaultWithdrawExists.hwCpi a 200000 mk 0 u = .ok () t :=
  flat_wd_linked_of_end_to_end wdr_end_to_end (by decide +kernel)

/-- Closed inhabitant of atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT
`payout = 200000 > 0`** executing compiled `pvWithdrawPreCpi` + `hwCpi` under `vaultLinkedPre`
(real linked Core Op 7 + SPL Token CPI + post-CPI `pvRequireExitGate`), proving exact post-state
`totalShares = 800000` & `VaultRealizedEquity = 800000`! -/
theorem witness_vaultWithdrawCpi_positive_step :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDb0 c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hRoom, hCpi⟩ := wdrPv_run_ok
  let bPv : TxSlotBundle sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrPv_bounds
      hLen := by decide
      nonDup := fun _ => true
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrPv_nonDup_all _ hMem }
  have hRecRO : ∀ m ∈ wdrPvMetas, m.isWritable = true → m.key ≠ sampleOtherRecKey := by
    have hAll : wdrPvMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true := by
      decide +kernel
    intro m hm hw
    have h1 := List.all_eq_true.mp hAll m hm
    rw [hw] at h1
    simpa using h1
  have hWr5 : ∀ m5, wdrPvMetas[5]? = some m5 → m5.isWritable = true := by
    intro m5 hm
    cases Option.some.inj hm
    rfl
  have hNoTrail : ∀ (j : Fin wdrPvMetas.length), 11 ≤ j.val → j.val < 11 + (0 : UInt64).toNat →
      (txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners)[j.val].isDup = false := fun j h1 h2 => by
    change j.val < 11 + 0 at h2
    omega
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDb0 (commitTx sampleDb0 wdrPvMetas wdrPvSigners tPv) :=
    .vaultWithdrawCpi wdrPvMetas wdrPvSigners wdrPvIx a 200000 mk 0 uB2 tPv bPv
      (by decide) (by decide) rfl rfl rfl hWr5 hRecRO hRoom
      (by decide) (by decide) hNoTrail (fun h => by cases h) hPre hCpi
  obtain ⟨postPfl, hPostPfl, _, hEqPost, _, _, _, _, _, hTotPost, _, _, _⟩ :=
    TypedVaultLpWdAuthGate.withdraw_authentic_pos_post_gate wdrPv_bounds rfl rfl rfl
      hWr5 sample_vault_live.1 sample_pfl_lk
      rfl (by decide +kernel) (by decide +kernel) hRoom (by decide) (by decide)
      hNoTrail (fun h => by cases h) hPre hCpi
  have hReal0 : VaultRealizedEquity sampleLpPflAcct = 1000000 := by decide +kernel
  have hTot0 : vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [show sampleVaultLpConfig.vaultKey = sampleVaultKey from rfl, sample_vault_lk]
    decide +kernel
  have hBurn : (byteArrayReadU64 wdrPvIx 1).toNat = 200000 := by decide +kernel
  refine ⟨_, postPfl, hStep, ?_, hPostPfl, ?_⟩
  · rw [show sampleVaultKey = sampleVaultLpConfig.vaultKey from rfl, hTotPost, hTot0, hBurn]
  · rw [hEqPost, hReal0]
    decide

#print axioms witness_vaultCancelQueue_step
#print axioms witness_vaultWithdrawCpi_positive_step
end Percolator.Verify.TypedVaultLpWithdrawWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawWitness."
