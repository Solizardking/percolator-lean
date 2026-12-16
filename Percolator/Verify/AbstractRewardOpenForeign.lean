import Percolator.Verify.AbstractRewardOpenDefs

/-!
Arbitrary foreign Agave step preservation for `CompleteRewardDbInv` (Issue #151).
Foreign steps may freely mutate any account NOT owned by `L.progId` (Core Dex/Market/Portfolio,
Vault, Insurance, Matcher, oracles, user wallets), allocate fresh zero-initialized `L.progId`
accounts, and credit (never debit) `L.quoteVaultKey` and `L.targetEscrowKey`.
-/
namespace Percolator.Verify.AbstractRewardOpenForeign

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs

private theorem foreign_vault_pubkeys {L : RewardDbLayout} {c d : AccountDb}
    (step : RewardDbForeignStep L c d) {k : Pubkey}
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) :
    dbPubkey d k 0 = dbPubkey c k 0 ∧ dbPubkey d k 32 = dbPubkey c k 32 := by
  constructor
  all_goals
    simp (disch := decide) only [dbPubkey, dbWord, byteArrayReadU64, byteArrayReadU32,
      UInt64.reduceAdd, UInt64.reduceToNat, step.vaultData k hk]

private theorem foreign_zero_magic {ba : ByteArray}
    (hZero : ∀ i, byteArrayRead ba i = 0) :
    (byteArrayReadU64 ba BidOff.magic.toNat).toUInt32 = 0 := by
  have h4 : byteArrayReadU32 ba 0 = 0 := by
    unfold byteArrayReadU32
    simp only [hZero]
    decide
  have h8 : byteArrayReadU64 ba 0 = 0 := by
    unfold byteArrayReadU64
    have h4b : byteArrayReadU32 ba 4 = 0 := by
      unfold byteArrayReadU32
      simp only [hZero]
      decide
    rw [h4, h4b]
    decide
  change (byteArrayReadU64 ba 0).toUInt32 = 0
  rw [h8]
  decide

/-- Foreign Agave steps cannot create or erase live reward receipts, even when allocating fresh
zero-initialized accounts owned by `L.progId`. -/
theorem foreign_receipt_bound_iff {L : RewardDbLayout} {c d : AccountDb}
    (step : RewardDbForeignStep L c d) (rc ep : Pubkey) (epId : UInt64) :
    RewardReceiptBound L d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
  by_cases hOwn : dbOwner c rc = L.progId
  · obtain ⟨hOwn', hData⟩ := step.owned rc hOwn
    simp only [RewardReceiptBound, dbPubkey, dbWord, hOwn, hOwn', hData]
  · constructor
    · intro hb
      have hZero := step.freshOwned rc hOwn hb.1
      have hMg : (dbWord d rc BidOff.magic).toUInt32 = 0 := foreign_zero_magic hZero
      exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_BID) (hMg.symm.trans hb.2.1))
    · intro hb
      exact False.elim (hOwn hb.1)

/-- Arbitrary foreign Agave steps preserve `CompleteRewardDbInv` without freezing unrelated
Core, Vault, Insurance, Matcher, or oracle accounts. -/
theorem completeRewardDb_foreignStep_preserves_inv {authPda : Pubkey} {L : RewardDbLayout}
    {c d : AccountDb} (inv : CompleteRewardDbInv authPda L c)
    (step : RewardDbForeignStep L c d) : CompleteRewardDbInv authPda L d := by
  have hCfg := step.owned L.cfgKey inv.accounting.binding.cfgOwner
  have hCfgWord (off : UInt64) : dbWord d L.cfgKey off = dbWord c L.cfgKey off := by
    simp only [dbWord, hCfg.2]
  have hCfgPk (off : UInt64) : dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off := by
    simp only [dbPubkey, hCfgWord]
  have hAct (ep : Pubkey) (ha : L.activeEpoch? = some ep) :
      dbOwner d ep = L.progId ∧ dbData d ep = dbData c ep :=
    step.owned ep (inv.accounting.binding.activeOwner ep ha)
  have hSett (p : Pubkey × List Pubkey) (hp : p ∈ L.settledEpochs) :
      dbOwner d p.1 = L.progId ∧ dbData d p.1 = dbData c p.1 :=
    step.owned p.1 (inv.accounting.binding.settledOwner p hp)
  have hRec (rc : Pubkey) (hr : rc ∈ L.receipts) :
      dbOwner d rc = L.progId ∧ dbData d rc = dbData c rc :=
    step.owned rc (inv.accounting.binding.receiptOwner rc hr)
  have hActEp (ep : Pubkey) (ha : L.activeEpoch? = some ep) :
      dbEpoch d ep L.activeReceipts = dbEpoch c ep L.activeReceipts :=
    dbEpoch_congr (hAct ep ha).2 fun rc hr => (hRec rc (List.mem_append_left _ hr)).2
  have hSettEp (p : Pubkey × List Pubkey) (hp : p ∈ L.settledEpochs) :
      dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 :=
    dbEpoch_congr (hSett p hp).2 fun rc hr =>
      (hRec rc (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hr⟩))).2
  have hLiab : L.liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    congr 2
    exact List.map_congr_left fun p hp => by rw [hSettEp p hp]
  have hBind : RewardDbBinding L d := by
    refine ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      hCfg.1,
      (step.vaultOwner _ (Or.inl rfl)).trans inv.accounting.binding.quoteOwner,
      (step.vaultOwner _ (Or.inr rfl)).symm ▸ inv.accounting.binding.targetOwner,
      fun ep ha => (hAct ep ha).1,
      fun p hp => (hSett p hp).1,
      fun rc hr => (hRec rc hr).1,
      (hCfgPk RewOff.quoteVault).trans inv.accounting.binding.quoteKey,
      (hCfgPk RewOff.targetEscrow).trans inv.accounting.binding.targetKey⟩
  have hAcc : RewardDbInv L d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, inv.accounting.epochDistinct,
      inv.accounting.receiptDistinct, inv.accounting.inactiveReceipts, hBind⟩
    · rw [hCfgWord, hCfgWord, hCfgWord]
      exact Nat.le_trans inv.accounting.quoteBacking step.quoteNonDec
    · intro ep ha
      have hTot : dbWord d ep EpochOff.totalBids = dbWord c ep EpochOff.totalBids := by
        simp only [dbWord, (hAct ep ha).2]
      rw [hTot]
      exact Nat.le_trans (inv.accounting.targetBacking ep ha) step.targetNonDec
    · intro ep ha
      simp only [dbByte, (hAct ep ha).2]
      exact inv.accounting.activeOpen ep ha
    · intro ep ha
      rw [hActEp ep ha, hCfgWord]
      exact inv.accounting.activeAccounting ep ha
    · intro hi
      rw [hCfgWord]
      exact inv.accounting.inactive hi
    · intro p hp
      rw [hSettEp p hp]
      simp only [dbByte, (hSett p hp).2]
      exact inv.accounting.epochs p hp
    · rw [hLiab, hCfgWord]
      exact inv.accounting.pendingBacking
  have hRecEx : RewardReceiptExact L d := by
    refine ⟨?_, ?_, inv.receipts.inactive, ?_, ?_, ?_⟩
    · intro ep ha rc
      rw [foreign_receipt_bound_iff step,
        show dbWord d ep EpochOff.epochId = dbWord c ep EpochOff.epochId by
          simp only [dbWord, (hAct ep ha).2]]
      exact inv.receipts.active ep ha rc
    · intro ep ha rc epId hb
      exact inv.receipts.activeComplete ep ha rc epId
        ((foreign_receipt_bound_iff step rc ep epId).mp hb)
    · intro p hp
      refine ⟨(inv.receipts.settled p hp).1, fun rc => ?_⟩
      rw [foreign_receipt_bound_iff step,
        show dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId by
          simp only [dbWord, (hSett p hp).2]]
      exact (inv.receipts.settled p hp).2 rc
    · intro p hp rc epId hb
      exact inv.receipts.settledComplete p hp rc epId
        ((foreign_receipt_bound_iff step rc p.1 epId).mp hb)
    · intro ep hna hns rc epId hb
      exact inv.receipts.untracked ep hna hns rc epId
        ((foreign_receipt_bound_iff step rc ep epId).mp hb)
  have hEpBind : RewardEpochBinding L d := by
    refine ⟨by simpa only [hCfgWord] using inv.epochs.cfgMagic, ?_, ?_, inv.epochs.settledDistinct⟩
    · intro ep ha
      obtain ⟨_, hMg, hCf, hSet, hFr, hPtr⟩ := inv.epochs.active ep ha
      exact ⟨(hAct ep ha).1, by simpa only [dbWord, (hAct ep ha).2] using hMg,
        by simpa only [dbPubkey, dbWord, (hAct ep ha).2] using hCf,
        by simpa only [dbByte, (hAct ep ha).2] using hSet, hFr, (hCfgPk _).trans hPtr⟩
    · intro p hp
      obtain ⟨_, hMg, hCf, hSet⟩ := inv.epochs.settled p hp
      exact ⟨(hSett p hp).1, by simpa only [dbWord, (hSett p hp).2] using hMg,
        by simpa only [dbPubkey, dbWord, (hSett p hp).2] using hCf,
        by simpa only [dbByte, (hSett p hp).2] using hSet⟩
  have hQPk := foreign_vault_pubkeys step (Or.inl rfl)
  have hTPk := foreign_vault_pubkeys step (Or.inr rfl)
  have hDel (k : Pubkey) (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) :
      byteArrayReadU32 (dbData d k) 72 = byteArrayReadU32 (dbData c k) 72 := by
    simp (disch := decide) only [byteArrayReadU32, step.vaultData k hk]
  have hCls (k : Pubkey) (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) :
      byteArrayReadU32 (dbData d k) 129 = byteArrayReadU32 (dbData c k) 129 := by
    simp (disch := decide) only [byteArrayReadU32, step.vaultData k hk]
  have hCust : RewardDbCustody authPda L d :=
    ⟨by simpa only [dbByte, hCfg.2] using inv.custody.derived, inv.custody.offCurve,
      hQPk.2.trans inv.custody.quoteAuthority, hTPk.2.trans inv.custody.targetAuthority,
      (hDel _ (Or.inl rfl)).trans inv.custody.quoteDelegate,
      (hDel _ (Or.inr rfl)).trans inv.custody.targetDelegate,
      (hCls _ (Or.inl rfl)).trans inv.custody.quoteCloseAuthority,
      (hCls _ (Or.inr rfl)).trans inv.custody.targetCloseAuthority,
      (step.vaultData _ (Or.inl rfl) 108 (Or.inr (by decide))).trans inv.custody.quoteInitialized,
      (step.vaultData _ (Or.inr rfl) 108 (Or.inr (by decide))).trans inv.custody.targetInitialized,
      inv.custody.distinct,
      (by
        rw [hQPk.1, hCfgPk]
        exact inv.custody.quoteMint),
      (by
        rw [hTPk.1, hCfgPk]
        exact inv.custody.targetMint),
      (by
        rw [step.vaultOwner _ (Or.inr rfl), hCfgPk]
        exact inv.custody.targetProgram)⟩
  exact ⟨hAcc, hRecEx, hEpBind, hCust⟩

end Percolator.Verify.AbstractRewardOpenForeign

#print axioms Percolator.Verify.AbstractRewardOpenForeign.foreign_receipt_bound_iff
#print axioms Percolator.Verify.AbstractRewardOpenForeign.completeRewardDb_foreignStep_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenForeign."
