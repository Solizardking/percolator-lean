import Percolator.Verify.AbstractRewardAccountNativeSettle

/-!
Shared account-database prefix/custody/binding/receipt-bound frame helpers and
complete invariant preservation for Ops 0 and 1 (`init`, `startEpoch`).
-/
namespace Percolator.Verify.AbstractRewardAccountOpStart

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete

/-- Word equality from byte-prefix agreement. -/
theorem prefixWord {c d : AccountDb} (key : Pubkey) (limit : Nat)
    (frame : ∀ off : Nat, off < limit → byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
    (off : UInt64) (fit : off.toNat + 8 ≤ limit) : dbWord d key off = dbWord c key off :=
  byteArrayReadU64_eq_of_bytes fun i hi => frame (off.toNat + i) (by omega)

/-- Pubkey equality from byte-prefix agreement. -/
theorem prefixPubkey {c d : AccountDb} (key : Pubkey) (limit : Nat)
    (frame : ∀ off : Nat, off < limit → byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
    (off : UInt64) (fit : off.toNat + 32 ≤ limit) (small : limit < 2 ^ 64) :
    dbPubkey d key off = dbPubkey c key off := by
  have w (k : UInt64) (hk : k.toNat + 8 ≤ 32) : dbWord d key (off + k) = dbWord c key (off + k) :=
    prefixWord key limit frame (off + k) (Nat.le_trans (Nat.add_le_add_right
      (Nat.le_of_eq (u64_add_toNat_noWrap (by omega))) 8) (by omega))
  simp only [dbPubkey, prefixWord key limit frame off (by omega), w 8 (by decide), w 16 (by decide), w 24 (by decide)]

theorem magic_eq_of_bytes4 {c d : AccountDb} (key : Pubkey)
    (h4 : ∀ i : Nat, i < 4 → byteArrayRead (dbData d key) i = byteArrayRead (dbData c key) i) :
    (dbWord d key 0).toUInt32 = (dbWord c key 0).toUInt32 := by
  have h32 (db : AccountDb) : (dbWord db key 0).toUInt32 = byteArrayReadU32 (dbData db key) 0 := by
    change ((byteArrayReadU32 (dbData db key) 0).toUInt64 |||
      ((byteArrayReadU32 (dbData db key) 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64,
      show ∀ v : UInt64, (v <<< 32).toUInt32 = 0 from fun v =>
        UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32]), UInt32.or_zero]
  rw [h32, h32, byteArrayReadU32_eq_of_bytes fun i hi => by simpa using h4 i hi]

/-- Rebuild `RewardDbCustody` from unchanged cfg prefix (`< 296`), vault headers/flags, and target owner. -/
theorem custody_rebuild {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (h : RewardDbCustody authPda L c) (active : Option Pubkey) (receipts : List Pubkey)
    (settled : List (Pubkey × List Pubkey)) (targetOwner : dbOwner d L.targetEscrowKey = dbOwner c L.targetEscrowKey)
    (cfg : ∀ off : Nat, off < 296 → byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quote : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (target : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off = byteArrayRead (dbData c L.targetEscrowKey) off) :
    RewardDbCustody authPda
      { L with activeEpoch? := active, activeReceipts := receipts, settledEpochs := settled } d := by
  have cfgPk := prefixPubkey L.cfgKey 296 cfg
  have qPk := prefixPubkey L.quoteVaultKey 64 (fun off h => quote off (Or.inl h))
  have tPk := prefixPubkey L.targetEscrowKey 64 (fun off h => target off (Or.inl h))
  exact ⟨by simpa only [dbByte, RewOff.pdaBump, UInt64.reduceToNat, cfg 4 (by decide)] using h.derived,
    h.offCurve, (qPk 32 (by decide) (by decide)).trans h.quoteAuthority,
    (tPk 32 (by decide) (by decide)).trans h.targetAuthority,
    by simpa (disch := decide) only [byteArrayReadU32, quote] using h.quoteDelegate,
    by simpa (disch := decide) only [byteArrayReadU32, target] using h.targetDelegate,
    by simpa (disch := decide) only [byteArrayReadU32, quote] using h.quoteCloseAuthority,
    by simpa (disch := decide) only [byteArrayReadU32, target] using h.targetCloseAuthority,
    (quote 108 (by decide)).trans h.quoteInitialized, (target 108 (by decide)).trans h.targetInitialized, h.distinct,
    (qPk 0 (by decide) (by decide)).trans (h.quoteMint.trans (cfgPk _ (by decide) (by decide)).symm),
    (tPk 0 (by decide) (by decide)).trans (h.targetMint.trans (cfgPk _ (by decide) (by decide)).symm),
    targetOwner.trans (h.targetProgram.trans (cfgPk _ (by decide) (by decide)).symm)⟩

/-- Rebuild binding from pre-state owners and the unchanged config prefix. -/
theorem binding_rebuild {L : RewardDbLayout} {c d : AccountDb}
    (h : RewardDbBinding L c) (owners : ∀ key, dbOwner d key = dbOwner c key)
    (active : Option Pubkey) (receipts : List Pubkey) (settled : List (Pubkey × List Pubkey))
    (ha : ∀ ep, active = some ep → dbOwner c ep = L.progId)
    (hs : ∀ p ∈ settled, dbOwner c p.1 = L.progId)
    (hr : ∀ rc ∈ receipts ++ settled.flatMap Prod.snd, dbOwner c rc = L.progId)
    (cfg : ∀ off : Nat, off < 296 → byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off) :
    RewardDbBinding { L with activeEpoch? := active, activeReceipts := receipts, settledEpochs := settled } d :=
  ⟨h.notToken, h.notToken2022, (owners _).trans h.cfgOwner, (owners _).trans h.quoteOwner,
    by simpa only [owners] using h.targetOwner, fun ep m => (owners _).trans (ha ep m),
    fun p m => (owners _).trans (hs p m), fun rc m => (owners _).trans (hr rc m),
    (prefixPubkey L.cfgKey 296 cfg _ (by decide) (by decide)).trans h.quoteKey,
    (prefixPubkey L.cfgKey 296 cfg _ (by decide) (by decide)).trans h.targetKey⟩

theorem not_magic_bid {c : AccountDb} {key : Pubkey} {m : UInt32}
    (h : (dbWord c key 0).toUInt32 = m) (hne : m ≠ MAGIC_BID := by decide) :
    (dbWord c key BidOff.magic).toUInt32 ≠ MAGIC_BID := fun hb => hne (h.symm.trans hb)

theorem receiptBound_iff_of_badMagic {L L' : RewardDbLayout} {c d : AccountDb} {rc ep : Pubkey} {epId : UInt64}
    (hOld : (dbWord c rc BidOff.magic).toUInt32 ≠ MAGIC_BID)
    (hNew : (dbWord d rc BidOff.magic).toUInt32 ≠ MAGIC_BID) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId :=
  iff_of_false (fun h => hNew h.2.1) (fun h => hOld h.2.1)

theorem receiptBound_iff_of_foreign {L L' : RewardDbLayout} {c d : AccountDb} {rc ep : Pubkey} {epId : UInt64}
    (hProg : L'.progId = L.progId) (owners : dbOwner d rc = dbOwner c rc) (hFor : dbOwner c rc ≠ L.progId) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId :=
  iff_of_false (fun h => hFor (owners.symm.trans (h.1.trans hProg))) (fun h => hFor h.1)

theorem receiptBound_iff_of_data {L L' : RewardDbLayout} {c d : AccountDb} {rc ep : Pubkey} {epId : UInt64}
    (hProg : L'.progId = L.progId) (hCfg : L'.cfgKey = L.cfgKey)
    (owners : dbOwner d rc = dbOwner c rc) (data : dbData d rc = dbData c rc) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
  simp only [RewardReceiptBound, dbPubkey, dbWord, hProg, hCfg, owners, data]

theorem epoch_data_of_footprint {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) {key : Pubkey}
    (hOwn : dbOwner c key = L.progId) (hMagic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH)
    (hFoot : key ≠ L.cfgKey → key ≠ L.quoteVaultKey → key ≠ L.targetEscrowKey → dbData d key = dbData c key) :
    dbData d key = dbData c key :=
  hFoot (fun heq => (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) (inv.epochs.cfgMagic.symm.trans (heq ▸ hMagic)))
    (inv.accounting.binding.not_vault hOwn).1 (inv.accounting.binding.not_vault hOwn).2

/-- Config magic excludes successful reinitialization, and rollback retains the complete database. -/
theorem complete_op0_init_preserves {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {tx : RewardDbTxn} {cfg : AccountView} (inv : CompleteRewardDbInv authPda L c)
    (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
    (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) = (dbWord c L.cfgKey RewOff.magic).toUInt32) :
    ∃ code failed, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed ∧
      CompleteRewardDbInv authPda L (tx.execute L c) := by
  have initialized : (tx.serialize L c).readU32 (cfg.dataPtr + 0) ≠ 0 := by
    rw [magic, inv.epochs.cfgMagic]
    decide
  obtain ⟨code, failed, run⟩ := compiled_init_rejects_initialized (l := L.atViews (fun _ => cfg)) entry
    (by decide : 144 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat) initialized
  exact ⟨code, failed, run, completeRewardDb_revert_preserves_inv inv run⟩

/-- Compiled start preserves the complete invariant across its explicit persistent write footprint. -/
theorem complete_op1_startEpoch_preserves {authPda epKey : Pubkey} {L : RewardDbLayout}
    {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
    {dex mkt auth mint vault tok prog : AccountView} {dexKey mktKey dexVaultKey : Pubkey}
    (inv : CompleteRewardDbInv authPda L c) (idle : L.activeEpoch? = none)
    (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
    (inputs : CompiledStartInput (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c)) (after : RewardDbReadback (L.start epKey) d view post)
    (epochOwner : dbOwner c epKey = L.progId) (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [dexKey, mktKey, dexVaultKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.quoteVaultKey →
      key ∉ [dexKey, mktKey, dexVaultKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, (off < 296 ∨ 328 ≤ off ∧ off < 352 ∨ 376 ≤ off) →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (epochBlank : (dbWord c epKey EpochOff.magic).toUInt32 = 0)
    (epochMagic : (dbWord d epKey EpochOff.magic).toUInt32 = MAGIC_EPOCH)
    (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey) (epochSettled : dbByte d epKey EpochOff.settled = 0)
    (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey) :
    CompleteRewardDbInv authPda (L.start epKey) d := by
  have cfgPrefix := fun off h => cfgFrame off (Or.inl h)
  have cfgMagic := prefixWord L.cfgKey 296 cfgPrefix RewOff.magic (by decide)
  have binding := binding_rebuild inv.accounting.binding owners (some epKey) [] L.settledEpochs
    (fun _ m => Option.some.inj m ▸ epochOwner) inv.accounting.binding.settledOwner
    (fun _ m => inv.accounting.binding.receiptOwner _ (List.mem_append_right _ m)) cfgPrefix
  have receipt rc ep epId : RewardReceiptBound (L.start epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases hCfg : rc = L.cfgKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
        (not_magic_bid ((congrArg UInt64.toUInt32 cfgMagic).trans inv.epochs.cfgMagic))
    by_cases hEp : rc = epKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid epochBlank) (not_magic_bid epochMagic)
    by_cases token : rc = L.quoteVaultKey
    · exact token ▸ receiptBound_iff_of_foreign rfl (owners _) inv.vault_owners.1
    by_cases ext : rc ∈ [dexKey, mktKey, dexVaultKey]
    · exact receiptBound_iff_of_foreign rfl (owners _) (foreign rc ext)
    exact receiptBound_iff_of_data rfl rfl (owners _) (footprint rc hCfg hEp token ext)
  have settledData (p : Pubkey × List Pubkey) (m : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    let old := inv.epochs.settled p m
    epoch_data_of_footprint inv old.1 old.2.1 fun hCfg hQ _ =>
      footprint p.1 hCfg (fun h => fresh (List.mem_map.mpr ⟨p, m, h⟩)) hQ (fun ext => foreign p.1 ext old.1)
  have shape : RewardDbShape (L.start epKey) :=
    ⟨by simpa only [RewardDbLayout.start, Option.toList_some, List.singleton_append, List.nodup_cons]
        using And.intro fresh inv.epochs.settledDistinct,
      by simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append,
        inv.receipts.inactive idle] using inv.accounting.receiptDistinct, fun imp => nomatch imp⟩
  have accounting : RewardDbInv (L.start epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before (.start inputs run) after shape binding
  have noFresh rc epId := inv.receipts.untracked epKey (by simp [idle]) fresh rc epId
  refine ⟨accounting, ⟨?_, ?_, (fun imp => nomatch imp), ?_, ?_, ?_⟩,
    ⟨(congrArg UInt64.toUInt32 cfgMagic).trans inv.epochs.cfgMagic, ?_, ?_, inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody (some epKey) [] L.settledEpochs (owners _) cfgPrefix quoteFrame
      (fun _ _ => by rw [targetFrame])⟩
  · intro _ active rc
    cases Option.some.inj active
    simpa only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      using fun h => noFresh rc _ ((receipt rc epKey _).mp h)
  · intro _ active rc epId h
    cases Option.some.inj active
    exact (noFresh rc epId ((receipt rc epKey epId).mp h)).elim
  · exact fun p m => ⟨(inv.receipts.settled p m).1, fun rc => by
      simpa only [receipt, dbWord, settledData p m] using (inv.receipts.settled p m).2 rc⟩
  · exact fun p m rc epId h => inv.receipts.settledComplete p m rc epId ((receipt rc p.1 epId).mp h)
  · exact fun ep _ untracked rc epId h =>
      inv.receipts.untracked ep (by simp [idle]) untracked rc epId ((receipt rc ep epId).mp h)
  · intro _ active
    cases Option.some.inj active
    exact ⟨accounting.binding.activeOwner epKey rfl, epochMagic, epochCfg, epochSettled, fresh, activeKey⟩
  · exact fun p m => by simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, settledData p m, owners]
      using inv.epochs.settled p m

end Percolator.Verify.AbstractRewardAccountOpStart

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountOpStart."
