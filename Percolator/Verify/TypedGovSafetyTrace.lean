import Percolator.Verify.TypedGovVaultStepA6
import Percolator.Verify.TypedGovVaultStepB3
import Percolator.Verify.TypedGovVaultStepC3
import Percolator.Verify.TypedGovDispatchStep

/-!
# Compiled 11-Opcode Governance Escrow Solvency, Owner-Only Unlock, and `EscrowTrace` Projection

Composes all 11 opcodes (`0..10`) of compiled `GovernanceModule.dispatch` (with authentic
`defaultCpiHandler` SPL Token `TransferChecked` and System allocation CPIs) over arbitrary
interleaved Agave traces from genesis:
1. `compiled_gov_trace_projects_to_escrowTrace`: projects every reachable compiled Agave chain
   state onto `TypedGovernanceSpecs.EscrowTrace (splTokenAmount c cfg.vaultKey).toNat (pubkeyLedger cfg c)`.
2. `compiled_gov_trace_escrow_solvency`: proves `(ks.map (liveEscrowAmt cfg c)).sum ≤ splTokenAmount c cfg.vaultKey`
   for EVERY finite `Nodup` list of voter escrow keys `ks : List Pubkey` (and per-key solvency).
3. `compiled_gov_dispatch_owner_only_decrease_or_close`: proves ONLY the escrow's `owner` (as tx signer)
   can decrease, unlock, or close any live voter escrow.
-/

namespace Percolator.Verify.TypedGovSafetyTrace

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovDispatchStep
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovVaultStepA2
open Percolator.Verify.TypedGovVaultStepA3 Percolator.Verify.TypedGovVaultStepA4
open Percolator.Verify.TypedGovVaultStepA5 Percolator.Verify.TypedGovVaultStepA6
open Percolator.Verify.TypedGovVaultStepB3 Percolator.Verify.TypedGovVaultStepC3

private theorem preserve_step {cfg : GovRealmCfg} {c c' : Chain}
    (hR' : GovRealmLive cfg c') (hV : splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey)
    (hE : ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k) :
    GovRealmLive cfg c' ∧
    (EscrowTrace (splTokenAmount c cfg.vaultKey).toNat (pubkeyLedger cfg c) →
      EscrowTrace (splTokenAmount c' cfg.vaultKey).toNat (pubkeyLedger cfg c')) ∧
    (∀ k, liveEscrowAmt cfg c' k < liveEscrowAmt cfg c k → False) := by
  refine ⟨hR', fun hTr => ?_, fun k hLt => by
    rw [hE k] at hLt
    omega⟩
  have hLed : pubkeyLedger cfg c' = pubkeyLedger cfg c := by
    funext i
    unfold pubkeyLedger
    split
    · exact hE (natToPubkey i)
    · rfl
  rw [hV, hLed]
  exact hTr

/-- **Master 11-Opcode Compiled `GovernanceModule.dispatch` Vault-Solvency & Escrow-Ledger Step Law**. -/
theorem gov_dispatch_escrow_trace_step {cfg : GovRealmCfg} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.escAuthKey ∉ sg)
    (hUniq : byteArrayRead ix 0 = 2 → metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey →
      PdaTargetSeedUnique cfg.escAuthKey
        (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump) (pubkeyToBytes cfg.govProg))
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    (EscrowTrace (splTokenAmount c cfg.vaultKey).toNat (pubkeyLedger cfg c) →
      EscrowTrace (splTokenAmount c' cfg.vaultKey).toNat (pubkeyLedger cfg c')) ∧
    (∀ k, liveEscrowAmt cfg c' k < liveEscrowAmt cfg c k → (escrowRecord c k).owner ∈ sg) := by
  obtain ⟨_, hRoute⟩ := govOpPrefix_serializeTx hB hDisp
  rcases route_cases hRoute with
    ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨hOp2, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ |
    ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩
  · have h := op0_initRealm_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · obtain ⟨hR', d, hV, hCases⟩ := op1_lock_vault_step hWf hR hB hNoPdaSig hOp
    refine ⟨hR', fun hTr => ?_, fun k hLt => ?_⟩
    · rcases hCases with hEq | ⟨eKey, _, hUpd, hOth⟩
      · have hLed : pubkeyLedger cfg (commitTx c metas sg sPost) = pubkeyLedger cfg c := by
          funext i
          unfold pubkeyLedger
          split
          · exact hEq (natToPubkey i)
          · rfl
        rw [hV, hLed]
        exact escrowTrace_add_donation (d := d) hTr
      · have hLed := pubkeyLedger_eq_update hUpd hOth
        rw [hV, hLed, ← pubkeyLedger_at cfg c eKey]
        exact EscrowTrace.lock (TypedGovSafetyDefs.pubkeyToNat eKey) d hTr
    · rcases hCases with hEq | ⟨eKey, _, hUpd, hOth⟩
      · rw [hEq k] at hLt
        omega
      · by_cases hk : k = eKey
        · subst hk
          rw [hUpd] at hLt
          omega
        · rw [hOth k hk] at hLt
          omega
  · obtain ⟨hR', hCases⟩ := op2_unlock_vault_step hWf hR hB hNoPdaSig (hUniq hOp2) hOp
    refine ⟨hR', fun hTr => ?_, fun k hLt => ?_⟩
    · rcases hCases with ⟨d, hV, hEq⟩ | ⟨eKey, d, _, _, hLeE, _, hV, hUpd, hOth⟩
      · have hLed : pubkeyLedger cfg (commitTx c metas sg sPost) = pubkeyLedger cfg c := by
          funext i
          unfold pubkeyLedger
          split
          · exact hEq (natToPubkey i)
          · rfl
        rw [hV, hLed]
        exact escrowTrace_add_donation (d := d) hTr
      · have hLed := pubkeyLedger_eq_update hUpd hOth
        rw [hV, hLed, ← pubkeyLedger_at cfg c eKey]
        exact EscrowTrace.unlock (TypedGovSafetyDefs.pubkeyToNat eKey) d hTr (by
          rw [pubkeyLedger_at]
          exact hLeE)
    · rcases hCases with ⟨_, _, hEq⟩ | ⟨eKey, _, _, _, _, hSig, _, _, hOth⟩
      · rw [hEq k] at hLt
        omega
      · by_cases hk : k = eKey
        · subst hk
          exact hSig
        · rw [hOth k hk] at hLt
          omega
  · have h := op3_createProp_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op4_castVote_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op5_finalize_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op6_allocVote_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op7_closeEscrow_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op8_closeVoteRec_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op9_closeProp_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩
  · have h := op10_veto_vault_step hWf hR hB hOp
    have p := preserve_step h.1 h.2.1 h.2.2
    exact ⟨p.1, p.2.1, fun k hLt => False.elim (p.2.2 k hLt)⟩

/-- Genesis precondition for a compiled Governance realm: realm + mint + vault are live and
    every voter escrow starts empty (`liveEscrowAmt = 0`). Vault balance may start at any `v0 ≥ 0`. -/
structure GovGenesis (cfg : GovRealmCfg) (c0 : Chain) : Prop where
  realmLive : GovRealmLive cfg c0
  escrowsEmpty : ∀ k, liveEscrowAmt cfg c0 k = 0

/-- One step of a compiled Agave Governance trace:
    - `govDispatch`: real compiled `GovernanceModule.dispatch` committed via `commitTx`,
    - `slotTick`: monotonic advancement of the Agave slot clock,
    - `externalNonGovTx`: non-governance program tx (`progId ≠ cfg.govProg`), preserving
      `cfg.govProg`-owned accounts, `GovRealmLive cfg`, monotonic slot, and non-decreasing vault. -/
inductive CompiledGovStep (cfg : GovRealmCfg) : Chain → Chain → Prop where
  | govDispatch (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hB : AgaveTxBounds c metas sg ix)
      (hNoPdaSig : cfg.escAuthKey ∉ sg)
      (hUniq : byteArrayRead ix 0 = 2 → metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey →
        PdaTargetSeedUnique cfg.escAuthKey
          (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump) (pubkeyToBytes cfg.govProg))
      (hDisp : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
      CompiledGovStep cfg c (commitTx c metas sg sPost)
  | slotTick (c : Chain) (newSlot : UInt64) (hMono : c.slot.toNat ≤ newSlot.toNat) :
      CompiledGovStep cfg c { c with slot := newSlot }
  | externalNonGovTx (c c' : Chain) (progId : Pubkey)
      (hNonGov : progId ≠ cfg.govProg)
      (hMono : c.slot.toNat ≤ c'.slot.toNat)
      (hRLive : GovRealmLive cfg c')
      (hGovOwnPres : ∀ k, (c.acctOrEmpty k).owner = cfg.govProg ∨ (c'.acctOrEmpty k).owner = cfg.govProg →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
      (hVaultNonDec : (splTokenAmount c cfg.vaultKey).toNat ≤ (splTokenAmount c' cfg.vaultKey).toNat) :
      CompiledGovStep cfg c c'

/-- Multi-step compiled Agave Governance trace from `c0` to `c`. -/
inductive CompiledGovTrace (cfg : GovRealmCfg) : Chain → Chain → Prop where
  | nil (c : Chain) : CompiledGovTrace cfg c c
  | step {c0 c1 c2 : Chain} (hTr : CompiledGovTrace cfg c0 c1) (hS : CompiledGovStep cfg c1 c2) :
      CompiledGovTrace cfg c0 c2

/-- **Headline Projection Theorem**: Every compiled Agave `GovernanceModule.dispatch` trace from
    genesis preserves `GovRealmLive cfg` and projects cleanly onto `TypedGovernanceSpecs.EscrowTrace`. -/
theorem compiled_gov_trace_projects_to_escrowTrace {cfg : GovRealmCfg} {c0 c : Chain}
    (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0) (hTr : CompiledGovTrace cfg c0 c) :
    GovRealmLive cfg c ∧
    EscrowTrace (splTokenAmount c cfg.vaultKey).toNat (pubkeyLedger cfg c) := by
  induction hTr with
  | nil =>
    refine ⟨hGen.realmLive, ?_⟩
    have hZ : pubkeyLedger cfg c0 = fun _ => 0 := by
      funext i
      unfold pubkeyLedger
      split
      · exact hGen.escrowsEmpty (natToPubkey i)
      · rfl
    rw [hZ]
    exact EscrowTrace.genesis (splTokenAmount c0 cfg.vaultKey).toNat
  | @step c1 c2 _ hS ih =>
    cases hS with
    | govDispatch metas sg ix sPost hB hNoPda hUniq hDisp =>
      have hStep := gov_dispatch_escrow_trace_step hWf ih.1 hB hNoPda hUniq hDisp
      exact ⟨hStep.1, hStep.2.1 ih.2⟩
    | slotTick newSlot _ =>
      have hR' : GovRealmLive cfg { c1 with slot := newSlot } :=
        ⟨ih.1.realmExists, ih.1.realmOwner, ih.1.realmSize, ih.1.realmMagic, ih.1.realmMint,
         ih.1.realmVault, ih.1.realmBump, ih.1.realmPeriodPos, ih.1.mintExists, ih.1.mintOwner,
         ih.1.mintSize, ih.1.mintInit, ih.1.mintDecimals, ih.1.mintNoFreeze, ih.1.vaultExists,
         ih.1.vaultOwner, ih.1.vaultSize, ih.1.vaultInit, ih.1.vaultMint, ih.1.vaultAuth,
         ih.1.vaultNoDelegate, ih.1.vaultNonNative, ih.1.vaultNoClose⟩
      have hLed : pubkeyLedger cfg { c1 with slot := newSlot } = pubkeyLedger cfg c1 := rfl
      have hV : splTokenAmount { c1 with slot := newSlot } cfg.vaultKey = splTokenAmount c1 cfg.vaultKey := rfl
      rw [hV, hLed]
      exact ⟨hR', ih.2⟩
    | externalNonGovTx _ _ _ _ hR' hPres hVGe =>
      have hLed : pubkeyLedger cfg c2 = pubkeyLedger cfg c1 := by
        funext i
        unfold pubkeyLedger
        split
        · by_cases hG : (c1.acctOrEmpty (natToPubkey i)).owner = cfg.govProg ∨
              (c2.acctOrEmpty (natToPubkey i)).owner = cfg.govProg
          · exact liveEscrowAmt_eq_of_owner_data (hPres _ hG).1 (hPres _ hG).2
          · have h1 : (c1.acctOrEmpty (natToPubkey i)).owner ≠ cfg.govProg := fun h => hG (Or.inl h)
            have h2 : (c2.acctOrEmpty (natToPubkey i)).owner ≠ cfg.govProg := fun h => hG (Or.inr h)
            simp only [liveEscrowAmt, h1, h2, false_and, ↓reduceIte]
        · rfl
      refine ⟨hR', ?_⟩
      rw [hLed, show (splTokenAmount c2 cfg.vaultKey).toNat =
        (splTokenAmount c1 cfg.vaultKey).toNat +
          ((splTokenAmount c2 cfg.vaultKey).toNat - (splTokenAmount c1 cfg.vaultKey).toNat) by omega]
      exact escrowTrace_add_donation (d := (splTokenAmount c2 cfg.vaultKey).toNat -
        (splTokenAmount c1 cfg.vaultKey).toNat) ih.2

/-- **Headline Compiled Governance Escrow Solvency**: Over any compiled Agave trace from genesis,
    the vault SPL balance backs the sum of ALL live voter escrows (arbitrary finite `Nodup` sets)
    as well as every individual live voter escrow. -/
theorem compiled_gov_trace_escrow_solvency {cfg : GovRealmCfg} {c0 c : Chain}
    (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0) (hTr : CompiledGovTrace cfg c0 c) :
    (∀ ks : List Pubkey, ks.Nodup →
      (ks.map (liveEscrowAmt cfg c)).sum ≤ (splTokenAmount c cfg.vaultKey).toNat) ∧
    (∀ k : Pubkey, liveEscrowAmt cfg c k ≤ (splTokenAmount c cfg.vaultKey).toNat) := by
  have hProj := (compiled_gov_trace_projects_to_escrowTrace hWf hGen hTr).2
  exact ⟨fun ks hNd => escrowTrace_list_sum_le hProj ks hNd, fun k => by
    have h1 := escrowTrace_list_sum_le hProj [k] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    simpa using h1⟩

/-- **Headline Compiled Owner-Only Unlock/Close Theorem**: Across all 11 opcodes of compiled
    `GovernanceModule.dispatch`, any transaction NOT signed by a live escrow's `owner` preserves
    its serialized bytes, `unlockSlot`, and `liveEscrowAmt` (cannot decrease, unlock, or close it). -/
theorem compiled_gov_dispatch_owner_only_decrease_or_close {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c)
    (hE : GovEscrowLive cfg escrowKey ownerKey c) (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.escAuthKey ∉ sg)
    (hUniq : byteArrayRead ix 0 = 2 → metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey →
      PdaTargetSeedUnique cfg.escAuthKey
        (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump) (pubkeyToBytes cfg.govProg))
    (hNotOwner : ownerKey ∉ sg)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    (c'.acctOrEmpty escrowKey).data = (c.acctOrEmpty escrowKey).data ∧
    escrowUnlockSlot c' escrowKey = escrowUnlockSlot c escrowKey ∧
    liveEscrowAmt cfg c' escrowKey = liveEscrowAmt cfg c escrowKey := by
  have hPres := gov_dispatch_non_owner_preserves_escrow_data hWf hE hB hDisp hNotOwner
  have hStep := gov_dispatch_escrow_trace_step hWf hR hB hNoPdaSig hUniq hDisp
  have hGe : liveEscrowAmt cfg c escrowKey ≤ liveEscrowAmt cfg (commitTx c metas sg sPost) escrowKey :=
    Nat.le_of_not_lt fun hLt => hNotOwner (hE.owner ▸ hStep.2.2 escrowKey hLt)
  refine ⟨hPres.1, hPres.2, ?_⟩
  by_cases hOwn : ((commitTx c metas sg sPost).acctOrEmpty escrowKey).owner = cfg.govProg
  · exact liveEscrowAmt_eq_of_owner_data (hOwn.trans hE.ownerProg.symm) hPres.1
  · have hZ : liveEscrowAmt cfg (commitTx c metas sg sPost) escrowKey = 0 := by
      simp only [liveEscrowAmt, hOwn, false_and, ↓reduceIte]
    omega

end Percolator.Verify.TypedGovSafetyTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSafetyTrace."
