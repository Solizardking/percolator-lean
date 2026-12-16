import Percolator.Verify.TypedGovVaultStepB2

/-!
# Governance Vault, Realm, and Escrow-Ledger Step for Op `1` (`LockVoteCoins`)

Derives from `TypedGovVaultStepB2.lock_cpi_bundle`:
1. `op1_lock_vault_step`: preserves `GovRealmLive cfg`, never debits `cfg.vaultKey`, and either
   keeps all `liveEscrowAmt` unchanged (vault `+= d`, `d ≥ 0`) or credits one escrow `eKey` and
   `cfg.vaultKey` by the exact same `d > 0`.
2. `op1_fresh_lock_init_live`: fresh-lock initialization (`magic = 0 → GOV_ESCROW_MAGIC`)
   establishes `GovEscrowLive cfg escrowKey ownerKey c'` with `unlockSlot = 0` and positive amount.
-/

namespace Percolator.Verify.TypedGovVaultStepB3

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.TypedGovVaultStepB2

theorem op1_lock_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.escAuthKey ∉ sg)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    ∃ d : Nat,
      (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat + d ∧
      ((∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k) ∨
        (∃ eKey : Pubkey, 0 < d ∧
          liveEscrowAmt cfg c' eKey = liveEscrowAmt cfg c eKey + d ∧
          ∀ k, k ≠ eKey → liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k)) := by
  obtain ⟨hLen7, amt, hAmtPos, hOwn0, hOwn1, hSz1, hOwn3, hSz3, hSz3P, hOwn5, hSz5, hSig2,
    hAuth3, hRlmV, hNoOv5, hAmt5, h5NonAmt, hOwn5P, hSz5P, _, hOwn1P, hSz1P, hEsc, hSameOf⟩ :=
    lock_cpi_bundle hR hB hOk
  have h3NeV : (metas[3]'(by omega)).key ≠ cfg.vaultKey := fun e => by
    rw [e] at hAuth3
    rcases hAuth3 with hOw | hDel
    · exact hNoPdaSig ((hR.vaultAuth.symm.trans hOw) ▸ hSig2)
    · have hBad : (0 : UInt32) = 1 := hR.vaultNoDelegate.symm.trans hDel
      cases hBad
  have h1NeR : (metas[1]'(by omega)).key ≠ cfg.realmKey := fun e => by
    rcases hEsc with ⟨hPre0, _⟩ | ⟨hPreM, _⟩
    · rw [e] at hPre0
      have hBad : GOV_REALM_MAGIC = 0 := hR.realmMagic.symm.trans hPre0
      cases hBad
    · rw [e] at hPreM
      have hBad : GOV_REALM_MAGIC = GOV_ESCROW_MAGIC := hR.realmMagic.symm.trans hPreM
      cases hBad
  have hR' := hSameOf cfg.realmKey h1NeR
    (fun e => hWf.govNeSpl ((e ▸ hR.realmOwner).symm.trans hOwn3))
    (fun e => hWf.govNeSpl ((e ▸ hR.realmOwner).symm.trans hOwn5))
  have h1NeM : (metas[1]'(by omega)).key ≠ cfg.mintKey := fun e =>
    hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.mintOwner))
  have h3NeM : (metas[3]'(by omega)).key ≠ cfg.mintKey := fun e => by
    have := (e ▸ hSz3).symm.trans hR.mintSize
    cases this
  have h5NeM : (metas[5]'(by omega)).key ≠ cfg.mintKey := fun e => by
    have := (e ▸ hSz5).symm.trans hR.mintSize
    cases this
  have hM' := hSameOf cfg.mintKey h1NeM h3NeM h5NeM
  have h1NeV : (metas[1]'(by omega)).key ≠ cfg.vaultKey := fun e =>
    hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.vaultOwner))
  have hRLive : GovRealmLive cfg (commitTx c metas sg sPost) := by
    by_cases h5V : (metas[5]'(by omega)).key = cfg.vaultKey
    · exact vaultLive_of_amount_only_update hR
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists)
        (h5V ▸ hOwn5P) (h5V ▸ hSz5P) (h5V ▸ h5NonAmt)
    · have hV' := hSameOf cfg.vaultKey h1NeV h3NeV h5V
      exact govRealmLive_of_same_accts hR
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2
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
  refine ⟨hRLive, ?_⟩
  by_cases h0R : (metas[0]'(by omega)).key = cfg.realmKey
  · have h5V : (metas[5]'(by omega)).key = cfg.vaultKey := hRlmV h0R
    refine ⟨amt.toNat, ?_, Or.inr ⟨(metas[1]'(by omega)).key, hAmtPos, ?_, hOtherEsc⟩⟩
    · rw [← h5V, hAmt5, u64_add_toNat_noWrap hNoOv5]
    · rcases hEsc with ⟨hPre0, hPostM, hPostR, _, _, hPostA⟩ | ⟨hPreM, hPreR, _, hNoOvE, hPostM, hPostR, _, _, hPostA⟩
      · have hPreL : liveEscrowAmt cfg c (metas[1]'(by omega)).key = 0 :=
          liveEscrowAmt_zero_of_magic_ne fun h => by
            rw [hPre0] at h
            cases h
        rw [hPreL, Nat.zero_add]
        simp only [liveEscrowAmt, hOwn1P, hSz1P, hPostM, hPostR, h0R, hPostA, true_and]
        rfl
      · simp only [liveEscrowAmt, hOwn1, hSz1, hPreM, hPreR, hOwn1P, hSz1P, hPostM, hPostR, h0R, hPostA, true_and]
        exact u64_add_toNat_noWrap hNoOvE
  · have hAllEsc : ∀ k, liveEscrowAmt cfg (commitTx c metas sg sPost) k = liveEscrowAmt cfg c k := fun k => by
      by_cases hk1 : k = (metas[1]'(by omega)).key
      · subst hk1
        rcases hEsc with ⟨hPre0, _, hPostR, _⟩ | ⟨_, hPreR, _, _, _, hPostR, _⟩
        · have hPreL : liveEscrowAmt cfg c (metas[1]'(by omega)).key = 0 :=
            liveEscrowAmt_zero_of_magic_ne fun h => by
              rw [hPre0] at h
              cases h
          have hPostNe : (VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty
              (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey := hPostR.symm ▸ h0R
          rw [hPreL]
          simp only [liveEscrowAmt, hPostNe, and_false, ↓reduceIte]
        · have hPreNe : (VoteEscrow.readBytes (c.acctOrEmpty (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey :=
            hPreR.symm ▸ h0R
          have hPostNe : (VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty
              (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey := (hPostR.trans hPreR).symm ▸ h0R
          simp only [liveEscrowAmt, hPreNe, hPostNe, and_false, ↓reduceIte]
      · exact hOtherEsc k hk1
    by_cases h5V : (metas[5]'(by omega)).key = cfg.vaultKey
    · refine ⟨amt.toNat, ?_, Or.inl hAllEsc⟩
      rw [← h5V, hAmt5, u64_add_toNat_noWrap hNoOv5]
    · have hV' := hSameOf cfg.vaultKey h1NeV h3NeV h5V
      refine ⟨0, by
        unfold splTokenAmount
        rw [hV'.2, Nat.add_zero], Or.inl hAllEsc⟩

theorem op1_fresh_lock_init_live {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hM0 : metas[0]?.map TxAccMeta.key = some cfg.realmKey)
    (hM1 : metas[1]?.map TxAccMeta.key = some escrowKey)
    (hM2 : metas[2]?.map TxAccMeta.key = some ownerKey)
    (hFresh : (escrowRecord c escrowKey).magic = 0)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovEscrowLive cfg escrowKey ownerKey c' ∧
    escrowUnlockSlot c' escrowKey = 0 ∧
    0 < (escrowRecord c' escrowKey).amount.toNat ∧
    (splTokenAmount c' cfg.vaultKey).toNat =
      (splTokenAmount c cfg.vaultKey).toNat + (escrowRecord c' escrowKey).amount.toNat := by
  obtain ⟨hLen7, amt, hAmtPos, _, _, _, _, _, _, _, _, _, _, hRlmV, hNoOv5, hAmt5, _, _, _,
    hEx1P, hOwn1P, hSz1P, hEsc, _⟩ := lock_cpi_bundle hR hB hOk
  have h0R : (metas[0]'(by omega)).key = cfg.realmKey := by
    have hG : metas[0]? = some (metas[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hG] at hM0
    exact Option.some.inj hM0
  have h1E : (metas[1]'(by omega)).key = escrowKey := by
    have hG : metas[1]? = some (metas[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hG] at hM1
    exact Option.some.inj hM1
  have h2O : (metas[2]'(by omega)).key = ownerKey := by
    have hG : metas[2]? = some (metas[2]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hG] at hM2
    exact Option.some.inj hM2
  rw [h0R, h1E, h2O] at hEsc
  rw [h1E] at hEx1P hOwn1P hSz1P
  have h5V : (metas[5]'(by omega)).key = cfg.vaultKey := hRlmV h0R
  rcases hEsc with ⟨_, hMag, hRlm, hOwn, hUl, hAmt⟩ | ⟨hPreM, _⟩
  · refine ⟨⟨hEx1P, hOwn1P, hSz1P, hMag, hRlm, hOwn⟩, hUl, by
      unfold escrowRecord
      rw [hAmt]
      exact hAmtPos, ?_⟩
    unfold escrowRecord
    rw [hAmt, ← h5V, hAmt5, u64_add_toNat_noWrap hNoOv5]
  · unfold escrowRecord at hFresh
    rw [hFresh] at hPreM
    cases hPreM

end Percolator.Verify.TypedGovVaultStepB3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepB3."
