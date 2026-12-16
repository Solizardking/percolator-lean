import Percolator.Verify.AbstractGovUnlockCpiPost

/-!
# Governance Vault, Realm, and Escrow-Ledger Step for Op `2` (`UnlockVoteCoins`)

Derives `op2_unlock_vault_step` from `AbstractGovUnlockCpiPost.unlock_cpi_bundle`: preserves
`GovRealmLive cfg` and either keeps all `liveEscrowAmt` unchanged or debits one escrow `eKey`
(with `eKey.owner ∈ sg`) and `cfg.vaultKey` by the exact same `d > 0`.
-/

namespace Percolator.Verify.AbstractGovUnlockStep

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.AbstractGovUnlockCpiPost

theorem op2_unlock_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.escAuthKey ∉ sg)
    (hUniq : metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey →
      PdaTargetSeedUnique cfg.escAuthKey
        (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump) (pubkeyToBytes cfg.govProg))
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    ((∃ d : Nat,
        (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat + d ∧
        ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k) ∨
      (∃ (eKey : Pubkey) (d : Nat),
        0 < d ∧
        d ≤ (splTokenAmount c cfg.vaultKey).toNat ∧
        d ≤ liveEscrowAmt cfg c eKey ∧
        (escrowRecord c eKey).owner ∈ sg ∧
        (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - d ∧
        liveEscrowAmt cfg c' eKey = liveEscrowAmt cfg c eKey - d ∧
        ∀ k, k ≠ eKey → liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k)) := by
  obtain ⟨hLen8, amt, hAmtPos, _, hOwn1, hSz1, _, hSz3, hOwn3P, hSz3P, _, hSz5, hOwn5P, hSz5P,
    hSig2, _, hRlmV, hAuth5, hPdaOut, hLe5, hNoOv3, hAmt5, hAmt3, h5NonAmt, h3NonAmt,
    hOwn1P, hSz1P, hEsc, hSameOf⟩ := unlock_cpi_bundle hR hB hOk
  rcases hEsc with ⟨hPreM, hPreR, hPreO, hAmtLe, hEscPost⟩
  have h1NeR : (metas[1]'(by omega)).key ≠ cfg.realmKey := fun e => by
    rw [e] at hPreM
    have hBad : GOV_REALM_MAGIC = GOV_ESCROW_MAGIC := hR.realmMagic.symm.trans hPreM
    cases hBad
  have h3NeR : (metas[3]'(by omega)).key ≠ cfg.realmKey := fun e => by
    have hBad : 165 = 88 := (e ▸ hSz3).symm.trans hR.realmSize
    omega
  have h5NeR : (metas[5]'(by omega)).key ≠ cfg.realmKey := fun e => by
    have hBad : 165 = 88 := (e ▸ hSz5).symm.trans hR.realmSize
    omega
  have hR' := hSameOf cfg.realmKey h1NeR h3NeR h5NeR
  have h1NeM : (metas[1]'(by omega)).key ≠ cfg.mintKey := fun e =>
    hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.mintOwner))
  have h3NeM : (metas[3]'(by omega)).key ≠ cfg.mintKey := fun e => by
    have hBad : 165 = 82 := (e ▸ hSz3).symm.trans hR.mintSize
    omega
  have h5NeM : (metas[5]'(by omega)).key ≠ cfg.mintKey := fun e => by
    have hBad : 165 = 82 := (e ▸ hSz5).symm.trans hR.mintSize
    omega
  have hM' := hSameOf cfg.mintKey h1NeM h3NeM h5NeM
  have h1NeV : (metas[1]'(by omega)).key ≠ cfg.vaultKey := fun e =>
    hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.vaultOwner))
  have hOtherEsc : ∀ k, k ≠ (metas[1]'(by omega)).key →
      liveEscrowAmt cfg (commitTx c metas sg sPost) k = liveEscrowAmt cfg c k := fun k hk => by
    by_cases h3k : (metas[3]'(by omega)).key = k
    · subst h3k
      rw [liveEscrowAmt_zero_of_size_ne (by
        rw [hSz3P]
        decide)]
      exact (liveEscrowAmt_zero_of_size_ne (by
        rw [hSz3]
        decide)).symm
    · by_cases h5k : (metas[5]'(by omega)).key = k
      · subst h5k
        rw [liveEscrowAmt_zero_of_size_ne (by
          rw [hSz5P]
          decide)]
        exact (liveEscrowAmt_zero_of_size_ne (by
          rw [hSz5]
          decide)).symm
      · exact liveEscrowAmt_eq_of_owner_data (hSameOf k hk.symm h3k h5k).1 (hSameOf k hk.symm h3k h5k).2
  by_cases h0R : (metas[0]'(by omega)).key = cfg.realmKey
  · have h5V : (metas[5]'(by omega)).key = cfg.vaultKey := hRlmV h0R
    have hRLive : GovRealmLive cfg (commitTx c metas sg sPost) :=
      vaultLive_of_amount_only_update hR
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists)
        (h5V ▸ hOwn5P) (h5V ▸ hSz5P) (h5V ▸ (h5NonAmt (h5V.symm ▸ hR.vaultNoDelegate)))
    refine ⟨hRLive, Or.inr ⟨(metas[1]'(by omega)).key, amt.toNat, hAmtPos, h5V ▸ hLe5, ?_, ?_, ?_, ?_, hOtherEsc⟩⟩
    · simp only [liveEscrowAmt, hOwn1, hSz1, hPreM, hPreR, h0R, true_and]
      exact hAmtLe
    · unfold escrowRecord
      rw [hPreO]
      exact hSig2
    · rw [← h5V, hAmt5, u64_sub_toNat_noWrap hLe5]
    · simp only [liveEscrowAmt, hOwn1, hSz1, hOwn1P, hSz1P, hEscPost, hPreM, hPreR, h0R, true_and]
      exact u64_sub_toNat_noWrap hAmtLe
  · have h5NeV : (metas[5]'(by omega)).key ≠ cfg.vaultKey := fun h5V => by
      rw [h5V] at hAuth5
      rcases hAuth5 with hOw | hDel
      · have h6Eq : (metas[6]'(by omega)).key = cfg.escAuthKey := hOw.symm.trans hR.vaultAuth
        obtain ⟨bump, hPda⟩ := hPdaOut (h6Eq.symm ▸ hNoPdaSig)
        rw [h6Eq] at hPda
        have h0Ne : metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey := by
          have h0lt : 0 < metas.length := by omega
          rw [List.getElem?_eq_getElem h0lt]
          intro hEq
          exact h0R (Option.some.inj hEq)
        have hEqS := pda3_target_seed_unique (hUniq h0Ne) hPda
        exact h0R hEqS.2.1
      · have hBad : (0 : UInt32) = 1 := hR.vaultNoDelegate.symm.trans hDel
        cases hBad
    have hAllEsc : ∀ k, liveEscrowAmt cfg (commitTx c metas sg sPost) k = liveEscrowAmt cfg c k := fun k => by
      by_cases hk1 : k = (metas[1]'(by omega)).key
      · subst hk1
        have hNeR : (VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey :=
          hPreR.symm ▸ h0R
        have hNeRP : (VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty
            (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey := by
          rw [hEscPost]
          exact hNeR
        simp only [liveEscrowAmt, hNeR, hNeRP, and_false, ↓reduceIte]
      · exact hOtherEsc k hk1
    by_cases h3V : (metas[3]'(by omega)).key = cfg.vaultKey
    · have hRLive : GovRealmLive cfg (commitTx c metas sg sPost) :=
        vaultLive_of_amount_only_update hR
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists)
          (h3V ▸ hOwn3P) (h3V ▸ hSz3P) (h3V ▸ h3NonAmt)
      refine ⟨hRLive, Or.inl ⟨amt.toNat, ?_, hAllEsc⟩⟩
      rw [← h3V, hAmt3, u64_add_toNat_noWrap hNoOv3]
    · have hV' := hSameOf cfg.vaultKey h1NeV h3V h5NeV
      have hRLive : GovRealmLive cfg (commitTx c metas sg sPost) :=
        govRealmLive_of_same_accts hR
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2
      refine ⟨hRLive, Or.inl ⟨0, by
        unfold splTokenAmount
        rw [hV'.2, Nat.add_zero], hAllEsc⟩⟩

end Percolator.Verify.AbstractGovUnlockStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockStep."
