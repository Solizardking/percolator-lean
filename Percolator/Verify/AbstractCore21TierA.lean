/-
  Percolator.Verify.AbstractCore21TierA — M7b Tier-A Promise Swap (ALL 21/21 Core Opcodes):
  Unifies `AbstractCore14Step`, `AbstractMaintStep`, and `AbstractTradeStep` into
  `AbstractCore21Step`, proves `CompiledCore21Step ⊑ AbstractCore21Step`, and proves all 3
  Tier-A promises in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers):
  (1) Multi-DEX Custody, 5-Bucket Conservation & `PortfolioCapConserved` (`#175`, `#177`),
  (2) Frozen DEX (`quoteMint`, `vaultPda`) & Market Rules/Authorities (`mktFrozenFields`),
  (3) Outflow Characterization: `splVault` decreases ONLY on `dexKey`'s `{Op 7, 9, 12, 21, 25}`.
-/
import Percolator.Verify.AbstractCore21TierASlices
import Percolator.Verify.AbstractCore21ForeignFrame
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21TierA

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.Verify.AbstractSimpleSpecs
open TypedChainComposition AbstractWorld AbstractCoreHelpers AbstractCoreAdminOps AbstractCoreAdminBridge
open AbstractCore14Demo AbstractCoreMaintOps AbstractCoreTradeOps AbstractCoreWitness AbstractCore21CapHelpers
open AbstractCore21Helpers AbstractCore21MultiDex AbstractCore21ForeignNonSpl AbstractCore21ForeignFrame
open AbstractCore21Slices AbstractCore21TierASlices
-- Keep PROOFS.md section 5.5 line anchors intact (`L77`, `L86`, `L140`).


/-! ## 1. Unified 21-Opcode Step Relations & Forward Simulation -/

/-- Unified Layer-2 abstract step relation covering ALL 21 Core opcodes. -/
inductive AbstractCore21Step (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | core14 {w w' : AbstractWorld} : AbstractCore14Step dexKey w w' →
      ForeignVaultIsolated dexKey w w' → AbstractCore21Step dexKey w w'
  | maint {w w' : AbstractWorld} : AbstractMaintStep w w' → AbstractCore21Step dexKey w w'
  | trade {w w' : AbstractWorld} : AbstractTradeStep w w' →
      ForeignVaultIsolated dexKey w w' → AbstractCore21Step dexKey w w'

/-- Unified compiled concrete step relation covering ALL 21 Core opcodes over `AccountDb`. -/
inductive CompiledCore21Step (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | core14 {c c' : AccountDb} : CompiledCore14Step progId dexKey hCpi c c' →
      ConcreteForeignVaultFrame progId dexKey c c' → CompiledCore21Step progId dexKey hCpi c c'
  | maint {c c' : AccountDb} : CompiledMaintSliceStep progId hCpi c c' →
      CompiledCore21Step progId dexKey hCpi c c'
  | trade {c c' : AccountDb} : CompiledTradeSliceStep progId hCpi c c' →
      ConcreteForeignVaultFrame progId dexKey c c' → CompiledCore21Step progId dexKey hCpi c c'

/-- Master Layer-1 forward simulation across ALL 21 Core opcodes. -/
theorem compiled_core21_refines (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCore21Step progId dexKey hCpi) (AbstractCore21Step dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | core14 h hCF =>
    obtain ⟨w', hR', hA⟩ := compiled_core14_refines progId dexKey hCpi c c' w hR h
    exact ⟨w', hR', .core14 hA (foreignVaultIsolated_of_concrete hR hR' hCF)⟩
  | maint h =>
    obtain ⟨w', hR', hA⟩ := compiled_maint_slice_refines progId hCpi c c' w hR h
    exact ⟨w', hR', .maint hA⟩
  | trade h hCF =>
    obtain ⟨w', hR', hA⟩ := compiled_trade_slice_refines progId hCpi c c' w hR h
    exact ⟨w', hR', .trade hA (foreignVaultIsolated_of_concrete hR hR' hCF)⟩

/-! ## 2. Pure Layer-2 Proofs of All 3 Tier-A Promises Across All 21 Core Opcodes -/

/-- **Combined Tier-A Step Theorem (ALL 21/21 Core Opcodes)**: in pure Layer-2 math,
    every step preserves `TierAInv` (Promise 1), satisfies `StepRulesFrozen` (Promise 2),
    and satisfies `¬ IsOutflowStep dexKey w w' → vBal ≤ vBal'` (Promise 3). -/
theorem abstractCore21Step_tierA (dexKey qMint vPda : Pubkey) (w w' : AbstractWorld)
    (hI : TierAInv dexKey qMint vPda w) (hStep : AbstractCore21Step dexKey w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  cases hStep with
  | core14 h14 hIso => exact core14Step_tierA dexKey qMint vPda hI h14 hIso
  | maint hM => exact maintStep_tierA dexKey qMint vPda hI hM
  | trade hT hIso => exact tradeStep_tierA dexKey qMint vPda hI hT hIso

/-! ## 3. Compiled 21-Op Trace Lift, Multi-DEX `InitDex` Preservation & Non-Vacuity -/

/-- **Compiled 21-Op Trace Tier-A Theorem**: lifts `TierAInv` across arbitrary compiled
    `AccountDb` traces of ALL 21 Core opcodes in 3 lines via `sim_lifts_inv`. -/
theorem compiled_core21_trace_tierA (progId dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace (CompiledCore21Step progId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ :=
  sim_lifts_inv (compiled_core21_refines progId dexKey hCpi)
    (fun w w' hI hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1) hR₀ hI₀ hTr

/-- **Compiled 21-Op Step Frozen Rules & Outflow Characterization** (Promises 2 & 3). -/
theorem compiled_core21_step_frozen_and_outflow (progId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) {c c' : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w)
    (hStep : CompiledCore21Step progId dexKey hCpi c c') :
    ∃ w', AbsRel progId c' w' ∧ TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨w', hR', hA⟩ := compiled_core21_refines progId dexKey hCpi c c' w hR hStep
  exact ⟨w', hR', abstractCore21Step_tierA dexKey qMint vPda w w' hI hA⟩

/-- **Compiled Multi-DEX `InitDex` Preservation**: a compiled `handleInitDex` (Op 0) creating
    any `otherDex ≠ dexKey` with any mint preserves `TierAInv` and inhabits `CompiledCore21Step`. -/
theorem initDex_other_dex_preserves_tierA (progId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    let c' := commitTx c metas signers post
    CompiledCore21Step progId dexKey hCpi c c' ∧
    ∃ (otherDex kVault kMint : Pubkey) (dOther : Dex) (w' : AbstractWorld),
      otherDex ≠ dexKey ∧ w'.dex otherDex = some dOther ∧ dOther.quoteMint = kMint ∧
      dOther.vaultPda = kVault ∧ AbsRel progId c' w' ∧ TierAInv dexKey qMint vPda w' ∧
      TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨kD, kV, kM, old, aD', aV', bump, dec, freeze, hNe, hOld, hSz, hMag0, hV0, hD', hIsD', hRdD',
    hV', hIsV', hAmtV', hOth⟩ := initDex_commit_spl hB hRun
  have hNoD : w.dex kD = none := by
    cases h : w.dex kD with
    | none => rfl
    | some d =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel kD d).mp h
      exact absurd (hIs.2.2.symm.trans (Option.some.inj (ha.symm.trans hOld) ▸ hMag0)) (by decide)
  have hNoV : w.splBalances kV = none := by
    cases h : w.splBalances kV with
    | none => rfl
    | some b =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.splRel kV b).mp h
      exact absurd ((hV0 a ha).symm.trans hIs.2.1) (by decide)
  have hR' := absRel_initDex_step (c' := commitTx c metas signers post) hR rfl
    hOld hSz hV0 hD' hIsD' hRdD' hV' hIsV' hAmtV' hOth
  obtain ⟨d0, _, hD0, _⟩ := hI.dexBacked
  have hStep : CompiledCore21Step progId dexKey hCpi c (commitTx c metas signers post) :=
    .core14 (.admin (.op0 hB hRun)) (initDex_foreignVaultFrame (singleDexHasVaultSpl_of_tierA hR hI) hB hRun)
  obtain ⟨w'', hR'', hA⟩ := compiled_core21_refines progId dexKey hCpi c _ w hR hStep
  have hPost := abstractCore21Step_tierA dexKey qMint vPda w w'' hI hA
  obtain rfl := AbsRel.unique hR' hR''
  have hNeD : kD ≠ dexKey := fun h => nomatch ((h ▸ hNoD).symm.trans hD0)
  exact ⟨hStep, kD, kV, kM, _, _, hNeD, mapUpdate_self .., rfl, rfl, hR', hPost.1, hPost⟩

theorem compiledCore21_of_initDex {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    CompiledCore21Step progId dexKey hCpi c (commitTx c metas signers post) :=
  .core14 (.admin (.op0 hB hRun)) (initDex_foreignVaultFrame hVSpl hB hRun)

/-- Concrete non-vacuity witness: `TierAInv` holds on `witnessWorld`. -/
theorem core21_tierA_witness_inv :
    TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda witnessWorld where
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1],
    by rw [witness_dex_ok.2.2.2.1]
       exact Nat.zero_le _, rfl, rfl,
    pflCap_empty (fun _ _ hp => nomatch hp) witness_dex_ok.2.2.2.2⟩
  mktGlobal := fun _ _ hm _ => nomatch hm

def otherWitnessDexKey : Pubkey := ⟨2, 0, 0, 0⟩
def otherWitnessDex : Dex :=
  { zeroDex with magic := MAGIC_DEX, nextMarketId := 1, quoteMint := ⟨3, 0, 0, 0⟩, vaultPda := ⟨4, 0, 0, 0⟩ }
def multiDexWitnessWorld : AbstractWorld :=
  { witnessWorld with dex := mapUpdate witnessWorld.dex otherWitnessDexKey otherWitnessDex }

/-- Concrete multi-DEX non-vacuity witness: `TierAInv` holds even with a second DEX `otherDex ≠ witnessDexKey`. -/
theorem core21_tierA_multiDex_witness :
    otherWitnessDexKey ≠ witnessDexKey ∧
    multiDexWitnessWorld.dex otherWitnessDexKey = some otherWitnessDex ∧
    TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint
      (dexOf witnessDexAcct).vaultPda multiDexWitnessWorld :=
  ⟨by decide, mapUpdate_self witnessWorld.dex otherWitnessDexKey otherWitnessDex,
    { dexBacked := ⟨dexOf witnessDexAcct, 0,
        by simp [multiDexWitnessWorld, mapUpdate_ne _ _ (by decide : witnessDexKey ≠ otherWitnessDexKey),
          witnessWorld],
        witness_dex_ok.2.1, by simp [multiDexWitnessWorld, witnessWorld, witness_dex_ok.2.2.1],
        by rw [witness_dex_ok.2.2.2.1]
           exact Nat.zero_le _, rfl, rfl,
        pflCap_empty (fun _ _ hp => nomatch hp) witness_dex_ok.2.2.2.2⟩
      mktGlobal := fun _ _ hm _ => nomatch hm }⟩

/-! ## 4. Positive & Negative Checks: Unbacked Portfolio Capital Inflation Impossible (#177) -/

/-- Under `TierAInv`, every live portfolio's credit (`capital + totalLockedMm`) is bounded by
    `d.totalCapital`, `d.vaultBalance`, and the SPL vault balance `vBal`. -/
theorem tierA_credit_le_vault {dexKey qMint vPda kP : Pubkey} {w : AbstractWorld}
    {d : Dex} {p : PortfolioState} {vBal : Nat}
    (hI : TierAInv dexKey qMint vPda w) (hD : w.dex dexKey = some d)
    (hV : w.splBalances vPda = some vBal) (hP : w.portfolios kP = some p) (hPD : p.hdr.dex = dexKey) :
    p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat ≤ d.totalCapital.toNat ∧
    d.totalCapital.toNat ≤ d.vaultBalance.toNat ∧ d.vaultBalance.toNat ≤ vBal := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, _, hVP0, hCap0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hVP0 ▸ hV).symm.trans hV0)
  have hLe := pflCap_credit_le hCap0 hP hPD
  unfold DexBucketsConserved at hCon0
  exact ⟨hLe, by omega, hVLe0⟩

/-- **Positive Check**: across any 21-opcode `AbstractCore21Step` trace starting from `TierAInv`,
    every live DEX portfolio's credit remains bounded by `dₙ.totalCapital` and `vBalₙ`. -/
theorem no_unbacked_capital_inflation_trace {dexKey qMint vPda kP : Pubkey}
    {w₀ wₙ : AbstractWorld} {dₙ : Dex} {pₙ : PortfolioState} {vBalₙ : Nat}
    (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace (AbstractCore21Step dexKey) w₀ wₙ)
    (hDₙ : wₙ.dex dexKey = some dₙ) (hVₙ : wₙ.splBalances vPda = some vBalₙ)
    (hPₙ : wₙ.portfolios kP = some pₙ) (hPDₙ : pₙ.hdr.dex = dexKey) :
    pₙ.hdr.capital.toNat + pₙ.hdr.totalLockedMm.toNat ≤ dₙ.totalCapital.toNat ∧
    dₙ.totalCapital.toNat ≤ vBalₙ := by
  have hIₙ := hTr.preserves_inv (fun w w' hI hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1) hI₀
  have hB := tierA_credit_le_vault hIₙ hDₙ hVₙ hPₙ hPDₙ
  exact ⟨hB.1, Nat.le_trans hB.2.1 hB.2.2⟩

/-- **Negative Check (General)**: unbacked portfolio capital inflation (`vBalₙ < capital + totalLockedMm`)
    is impossible along any `AbstractCore21Step` trace from `TierAInv`. -/
theorem unbacked_capital_inflation_impossible {dexKey qMint vPda kP : Pubkey}
    {w₀ wₙ : AbstractWorld} {pₙ : PortfolioState} {vBalₙ : Nat}
    (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace (AbstractCore21Step dexKey) w₀ wₙ)
    (hVₙ : wₙ.splBalances vPda = some vBalₙ)
    (hPₙ : wₙ.portfolios kP = some pₙ) (hPDₙ : pₙ.hdr.dex = dexKey)
    (hInf : vBalₙ < pₙ.hdr.capital.toNat + pₙ.hdr.totalLockedMm.toNat) : False := by
  have hIₙ := hTr.preserves_inv (fun w w' hI hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1) hI₀
  obtain ⟨dₙ, _, hDₙ, _, _, _, _, _, _⟩ := hIₙ.dexBacked
  have hB := no_unbacked_capital_inflation_trace hI₀ hTr hDₙ hVₙ hPₙ hPDₙ
  omega

/-- Concrete unbacked-capital-inflation counterexample portfolio (`capital = 1`, `totalLockedMm = 0`). -/
def inflatedWitnessPfl : PortfolioState :=
  { hdr := { AbstractSimpleSpecs.zeroHeader with
      magic := MAGIC_PORTFOLIO, dex := witnessDexKey, capital := 1, totalLockedMm := 0 },
    legs := fun _ => Core.Kernels.Specs.zeroLeg }

/-- Concrete unbacked-capital-inflation counterexample world (`capital = 1`, `totalCapital = 0`, `vBal = 0`). -/
def inflatedWitnessWorld (pflKey : Pubkey) : AbstractWorld :=
  { witnessWorld with
    portfolios := mapUpdate witnessWorld.portfolios pflKey inflatedWitnessPfl }

/-- **Negative Check (Concrete Witness)**: `inflatedWitnessWorld` violates `TierAInv`. -/
theorem inflatedWitnessWorld_not_tierA (pflKey : Pubkey) :
    ¬ TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint
        (dexOf witnessDexAcct).vaultPda (inflatedWitnessWorld pflKey) := fun hI => by
  obtain ⟨d, _, hD, _, _, _, _, _, hCap⟩ := hI.dexBacked
  have hD0 : (inflatedWitnessWorld pflKey).dex witnessDexKey = some (dexOf witnessDexAcct) := by
    simp [inflatedWitnessWorld, witnessWorld]
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  have hP : (inflatedWitnessWorld pflKey).portfolios pflKey = some inflatedWitnessPfl := by
    simp [inflatedWitnessWorld]
  have hLe := pflCap_credit_le hCap hP rfl
  rw [witness_dex_ok.2.2.2.2] at hLe
  dsimp only [inflatedWitnessPfl] at hLe
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  omega

/-- **Negative Check (Concrete Step)**: `inflatedWitnessWorld` cannot be reached from `witnessWorld`
    in one `AbstractCore21Step`. -/
theorem inflatedWitnessWorld_unreachable (pflKey : Pubkey) :
    ¬ AbstractCore21Step witnessDexKey witnessWorld (inflatedWitnessWorld pflKey) := fun hStep =>
  inflatedWitnessWorld_not_tierA pflKey (abstractCore21Step_tierA witnessDexKey
    (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
    witnessWorld (inflatedWitnessWorld pflKey) core21_tierA_witness_inv hStep).1

/-- **Negative Check (Single Step from `witnessWorld`)**: no `AbstractCore21Step` from `witnessWorld`
    with zero SPL vault balance can produce non-zero portfolio credit. -/
theorem witnessWorld_no_unbacked_step (w' : AbstractWorld)
    (hStep : AbstractCore21Step witnessDexKey witnessWorld w')
    (hV : w'.splBalances witnessVaultKey = some 0) (k : Pubkey) (p : PortfolioState)
    (hP : w'.portfolios k = some p) (hPD : p.hdr.dex = witnessDexKey) :
    p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat = 0 := by
  have hI' := (abstractCore21Step_tierA witnessDexKey (dexOf witnessDexAcct).quoteMint
    (dexOf witnessDexAcct).vaultPda witnessWorld w' core21_tierA_witness_inv hStep).1
  obtain ⟨d', _, hD', _, _, _, _, _, _⟩ := hI'.dexBacked
  have hB := tierA_credit_le_vault hI' hD' (witness_dex_ok.2.2.1 ▸ hV) hP hPD
  omega

/-- Constructs `CompiledCore21Step` on foreign-DEX `Op 6 DepositCollateral` from `DexVaultPdaOwned`,
    vault PDA non-signer status, and `ForeignVaultDistinct` (no premise on counterparty `metas[3]`). -/
theorem compiledCore21_of_foreignDep {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hOwnA : DexVaultPdaOwned progId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers)
    (hV0 : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    CompiledCore21Step progId dexKey hCpi c (commitTx c metas signers post) :=
  .core14 (.core9 (.core (.op6 hV0 hB hPol hNe22 hRun)))
    (depositCollateral_foreignVaultFrame hOwnA hNoSig hB hPol hNe22 hRun hDisj)

/-- Constructs `CompiledCore21Step` on foreign-DEX `Op 7 WithdrawCollateral` from `ForeignVaultDistinct`,
    covering permissionless withdrawals whose `destTok` (`metas[3]`) equals `dexKey`'s vault PDA. -/
theorem compiledCore21_of_foreignWd {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hV0 : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    CompiledCore21Step progId dexKey hCpi c (commitTx c metas signers post) :=
  .core14 (.core9 (.core (.op7 hV0 hB hPol hNe22 hRun)))
    (withdrawCollateral_foreignVaultFrame hVSpl hB hPol hNe22 hRun hDisj)

/-- Constructs `CompiledCore21Step` on foreign-DEX `Op 12 Liquidate` from `ForeignVaultDistinct`
    (no premise on liquidator fee token account `metas[3]`). -/
theorem compiledCore21_of_foreignLiq {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler}
    {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {post : SvmState} (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hV0 : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    CompiledCore21Step progId dexKey hCpi c (commitTx c metas signers post) :=
  .trade (.op12 hV0 hB hPol hRun) (liquidate_foreignVaultFrame hR hVSpl hV0 hB hPol hRun hDisj)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21TierA."

end Percolator.Verify.AbstractCore21TierA
