import Percolator.Verify.AbstractGovVaultStepB2

/-!
# Governance Vault, Realm, and Escrow-Ledger Step for Op `1` (`LockVoteCoins`)
`op1_lock_vault_step` and `op1_fresh_lock_init_live`, both derived from `lock_cpi_bundle`.
-/

namespace Percolator.Verify.AbstractGovVaultStepB3

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp
open Percolator.Verify.AbstractGovVaultStepB2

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
    · cases (hR.vaultNoDelegate.symm.trans hDel : (0 : UInt32) = 1)
  have h1NeR : (metas[1]'(by omega)).key ≠ cfg.realmKey := fun e => by
    rcases hEsc with ⟨hPre0, _⟩ | ⟨hPreM, _⟩
    · cases (hR.realmMagic.symm.trans (e ▸ hPre0) : GOV_REALM_MAGIC = 0)
    · cases (hR.realmMagic.symm.trans (e ▸ hPreM) : GOV_REALM_MAGIC = GOV_ESCROW_MAGIC)
  have hR' := hSameOf cfg.realmKey h1NeR
    (fun e => hWf.govNeSpl ((e ▸ hR.realmOwner).symm.trans hOwn3))
    (fun e => hWf.govNeSpl ((e ▸ hR.realmOwner).symm.trans hOwn5))
  have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn1.symm.trans (e ▸ hR.mintOwner)))
    (fun e => by cases (e ▸ hSz3).symm.trans hR.mintSize)
    (fun e => by cases (e ▸ hSz5).symm.trans hR.mintSize)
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
      exact (liveEscrowAmt_zero_of_size_ne (hSz3P ▸ by decide)).trans
        (liveEscrowAmt_zero_of_size_ne (hSz3 ▸ by decide)).symm
    · by_cases h5k : (metas[5]'(by omega)).key = k
      · subst h5k
        exact (liveEscrowAmt_zero_of_size_ne (hSz5P ▸ by decide)).trans
          (liveEscrowAmt_zero_of_size_ne (hSz5 ▸ by decide)).symm
      · exact liveEscrowAmt_eq_of_owner_data (hSameOf k hk.symm h3k h5k).1 (hSameOf k hk.symm h3k h5k).2
  refine ⟨hRLive, ?_⟩
  by_cases h0R : (metas[0]'(by omega)).key = cfg.realmKey
  · have h5V : (metas[5]'(by omega)).key = cfg.vaultKey := hRlmV h0R
    refine ⟨amt.toNat, ?_, Or.inr ⟨(metas[1]'(by omega)).key, hAmtPos, ?_, hOtherEsc⟩⟩
    · rw [← h5V, hAmt5, u64_add_toNat_noWrap hNoOv5]
    · rcases hEsc with ⟨hPre0, hPostM, hPostR, _, _, hPostA⟩ | ⟨hPreM, hPreR, _, hNoOvE, hPostM, hPostR, _, _, hPostA⟩
      · rw [liveEscrowAmt_zero_of_magic_ne (c := c) fun h => (by cases hPre0.symm.trans h), Nat.zero_add]
        simp only [liveEscrowAmt, hOwn1P, hSz1P, hPostM, hPostR, h0R, hPostA, true_and]
        rfl
      · simp only [liveEscrowAmt, hOwn1, hSz1, hPreM, hPreR, hOwn1P, hSz1P, hPostM, hPostR, h0R, hPostA, true_and]
        exact u64_add_toNat_noWrap hNoOvE
  · have hAllEsc : ∀ k, liveEscrowAmt cfg (commitTx c metas sg sPost) k = liveEscrowAmt cfg c k := fun k => by
      by_cases hk1 : k = (metas[1]'(by omega)).key
      · subst hk1
        rcases hEsc with ⟨hPre0, _, hPostR, _⟩ | ⟨_, hPreR, _, _, _, hPostR, _⟩
        · have hPostNe : (VoteEscrow.readBytes ((commitTx c metas sg sPost).acctOrEmpty
              (metas[1]'(by omega)).key).data).realm ≠ cfg.realmKey := hPostR.symm ▸ h0R
          rw [liveEscrowAmt_zero_of_magic_ne (c := c) fun h => by cases hPre0.symm.trans h]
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
  have h0R : (metas[0]'(by omega)).key = cfg.realmKey := Option.some.inj
    ((congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega))).symm.trans hM0)
  have h1E : (metas[1]'(by omega)).key = escrowKey := Option.some.inj
    ((congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega))).symm.trans hM1)
  have h2O : (metas[2]'(by omega)).key = ownerKey := Option.some.inj
    ((congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega))).symm.trans hM2)
  rw [h0R, h1E, h2O] at hEsc
  rw [h1E] at hEx1P hOwn1P hSz1P
  have h5V : (metas[5]'(by omega)).key = cfg.vaultKey := hRlmV h0R
  rcases hEsc with ⟨_, hMag, hRlm, hOwn, hUl, hAmt⟩ | ⟨hPreM, _⟩
  · refine ⟨⟨hEx1P, hOwn1P, hSz1P, hMag, hRlm, hOwn⟩, hUl,
      Nat.lt_of_lt_of_eq hAmtPos (congrArg UInt64.toNat hAmt.symm), ?_⟩
    unfold escrowRecord
    rw [hAmt, ← h5V, hAmt5, u64_add_toNat_noWrap hNoOv5]
  · cases (hFresh.symm.trans hPreM : (0 : UInt32) = GOV_ESCROW_MAGIC)

end Percolator.Verify.AbstractGovVaultStepB3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovVaultStepB3."
