import Percolator.Verify.TypedRewardAccountDbClosureFinal

namespace Percolator.Verify.TypedRewardAccountDbOpPres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete

/-- Word equality from byte-prefix agreement. -/
private theorem prefixWord {c d : AccountDb} (key : Pubkey) (limit : Nat)
    (frame : ∀ off : Nat, off < limit → byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
    (off : UInt64) (fit : off.toNat + 8 ≤ limit) : dbWord d key off = dbWord c key off :=
  byteArrayReadU64_eq_of_bytes fun i hi => frame (off.toNat + i) (by omega)

/-- Pubkey equality from byte-prefix agreement. -/
private theorem prefixPubkey {c d : AccountDb} (key : Pubkey) (limit : Nat)
    (frame : ∀ off : Nat, off < limit → byteArrayRead (dbData d key) off = byteArrayRead (dbData c key) off)
    (off : UInt64) (fit : off.toNat + 32 ≤ limit) (small : limit < 2 ^ 64) :
    dbPubkey d key off = dbPubkey c key off := by
  have w (k : UInt64) (hk : k.toNat + 8 ≤ 32) : dbWord d key (off + k) = dbWord c key (off + k) :=
    prefixWord key limit frame (off + k) (Nat.le_trans (Nat.add_le_add_right
      (Nat.le_of_eq (u64_add_toNat_noWrap (by omega))) 8) (by omega))
  simp only [dbPubkey, prefixWord key limit frame off (by omega),
    w 8 (by decide), w 16 (by decide), w 24 (by decide)]

private theorem magic_eq_of_bytes4 {c d : AccountDb} (key : Pubkey)
    (h4 : ∀ i : Nat, i < 4 → byteArrayRead (dbData d key) i = byteArrayRead (dbData c key) i) :
    (dbWord d key 0).toUInt32 = (dbWord c key 0).toUInt32 := by
  have h32 (db : AccountDb) : (dbWord db key 0).toUInt32 = byteArrayReadU32 (dbData db key) 0 := by
    change ((byteArrayReadU32 (dbData db key) 0).toUInt64 |||
      ((byteArrayReadU32 (dbData db key) 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64,
      show ∀ v : UInt64, (v <<< 32).toUInt32 = 0 from fun v =>
        UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32]), UInt32.or_zero]
  rw [h32, h32, byteArrayReadU32_eq_of_bytes fun i hi => by simpa using h4 i hi]

/-- Rebuild `RewardDbCustody` from unchanged cfg prefix (`< 296`), unchanged vault headers/flags
(outside `[64, 72)`), and unchanged target escrow owner. -/
theorem custody_rebuild {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (h : RewardDbCustody authPda L c)
    (active : Option Pubkey) (receipts : List Pubkey) (settled : List (Pubkey × List Pubkey))
    (targetOwner : dbOwner d L.targetEscrowKey = dbOwner c L.targetEscrowKey)
    (cfg : ∀ off : Nat, off < 296 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quote : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (target : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off) :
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
    (quote 108 (by decide)).trans h.quoteInitialized,
    (target 108 (by decide)).trans h.targetInitialized, h.distinct,
    (qPk 0 (by decide) (by decide)).trans (h.quoteMint.trans (cfgPk _ (by decide) (by decide)).symm),
    (tPk 0 (by decide) (by decide)).trans (h.targetMint.trans (cfgPk _ (by decide) (by decide)).symm),
    targetOwner.trans (h.targetProgram.trans (cfgPk _ (by decide) (by decide)).symm)⟩

/-- Rebuild binding from pre-state owners and the unchanged config prefix. -/
private theorem binding_rebuild {L : RewardDbLayout} {c d : AccountDb}
    (h : RewardDbBinding L c) (owners : ∀ key, dbOwner d key = dbOwner c key)
    (active : Option Pubkey) (receipts : List Pubkey) (settled : List (Pubkey × List Pubkey))
    (ha : ∀ ep, active = some ep → dbOwner c ep = L.progId)
    (hs : ∀ p ∈ settled, dbOwner c p.1 = L.progId)
    (hr : ∀ rc ∈ receipts ++ settled.flatMap Prod.snd, dbOwner c rc = L.progId)
    (cfg : ∀ off : Nat, off < 296 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off) :
    RewardDbBinding
      { L with activeEpoch? := active, activeReceipts := receipts, settledEpochs := settled } d :=
  ⟨h.notToken, h.notToken2022, (owners _).trans h.cfgOwner, (owners _).trans h.quoteOwner,
    by simpa only [owners] using h.targetOwner, fun ep m => (owners _).trans (ha ep m),
    fun p m => (owners _).trans (hs p m), fun rc m => (owners _).trans (hr rc m),
    (prefixPubkey L.cfgKey 296 cfg _ (by decide) (by decide)).trans h.quoteKey,
    (prefixPubkey L.cfgKey 296 cfg _ (by decide) (by decide)).trans h.targetKey⟩

private theorem not_magic_bid {c : AccountDb} {key : Pubkey} {m : UInt32}
    (h : (dbWord c key 0).toUInt32 = m) (hne : m ≠ MAGIC_BID := by decide) :
    (dbWord c key BidOff.magic).toUInt32 ≠ MAGIC_BID :=
  fun hb => hne (h.symm.trans hb)

private theorem receiptBound_iff_of_badMagic {L L' : RewardDbLayout} {c d : AccountDb}
    {rc ep : Pubkey} {epId : UInt64}
    (hOld : (dbWord c rc BidOff.magic).toUInt32 ≠ MAGIC_BID)
    (hNew : (dbWord d rc BidOff.magic).toUInt32 ≠ MAGIC_BID) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId :=
  iff_of_false (fun h => hNew h.2.1) (fun h => hOld h.2.1)

private theorem receiptBound_iff_of_foreign {L L' : RewardDbLayout} {c d : AccountDb}
    {rc ep : Pubkey} {epId : UInt64} (hProg : L'.progId = L.progId)
    (owners : dbOwner d rc = dbOwner c rc) (hFor : dbOwner c rc ≠ L.progId) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId :=
  iff_of_false (fun h => hFor (owners.symm.trans (h.1.trans hProg))) (fun h => hFor h.1)

private theorem receiptBound_iff_of_data {L L' : RewardDbLayout} {c d : AccountDb}
    {rc ep : Pubkey} {epId : UInt64} (hProg : L'.progId = L.progId) (hCfg : L'.cfgKey = L.cfgKey)
    (owners : dbOwner d rc = dbOwner c rc) (data : dbData d rc = dbData c rc) :
    RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
  simp only [RewardReceiptBound, dbPubkey, dbWord, hProg, hCfg, owners, data]

private theorem epoch_data_of_footprint {authPda : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) {key : Pubkey}
    (hOwn : dbOwner c key = L.progId) (hMagic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH)
    (hFoot : key ≠ L.cfgKey → key ≠ L.quoteVaultKey → key ≠ L.targetEscrowKey → dbData d key = dbData c key) :
    dbData d key = dbData c key :=
  hFoot (fun heq => (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) (inv.epochs.cfgMagic.symm.trans (heq ▸ hMagic)))
    (inv.accounting.binding.not_vault hOwn).1 (inv.accounting.binding.not_vault hOwn).2

/-- Config magic excludes successful reinitialization, and rollback retains the complete database. -/
theorem complete_op0_init_preserves {authPda : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {tx : RewardDbTxn} {cfg : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
    (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) =
      (dbWord c L.cfgKey RewOff.magic).toUInt32) :
    ∃ code failed, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed ∧
      CompleteRewardDbInv authPda L (tx.execute L c) := by
  have initialized : (tx.serialize L c).readU32 (cfg.dataPtr + 0) ≠ 0 := by
    rw [magic, inv.epochs.cfgMagic]
    decide
  have room : StackRoom (tx.serialize L c) 144 :=
    (by decide : 144 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat)
  obtain ⟨code, failed, run⟩ := compiled_init_rejects_initialized
    (l := L.atViews (fun _ => cfg)) entry room initialized
  exact ⟨code, failed, run, completeRewardDb_revert_preserves_inv inv run⟩

/-- Compiled start preserves the complete invariant across its explicit persistent write footprint. -/
theorem complete_op1_startEpoch_preserves {authPda epKey : Pubkey} {L : RewardDbLayout}
    {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
    {dex mkt auth mint vault tok prog : AccountView} {dexKey mktKey dexVaultKey : Pubkey}
    (inv : CompleteRewardDbInv authPda L c)
    (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledStartInput
      (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.start epKey) d view post)
    (epochOwner : dbOwner c epKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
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
    (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey)
    (epochSettled : dbByte d epKey EpochOff.settled = 0)
    (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey) :
    CompleteRewardDbInv authPda (L.start epKey) d := by
  have cfgPrefix := fun off h => cfgFrame off (Or.inl h)
  have cfgMagic : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic :=
    prefixWord L.cfgKey 296 cfgPrefix RewOff.magic (by decide)
  have binding : RewardDbBinding (L.start epKey) d := binding_rebuild inv.accounting.binding owners
    (some epKey) [] L.settledEpochs (fun _ m => Option.some.inj m ▸ epochOwner)
    inv.accounting.binding.settledOwner (fun _ m => inv.accounting.binding.receiptOwner _ (List.mem_append_right _ m))
    cfgPrefix
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound (L.start epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases hCfg : rc = L.cfgKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
        (not_magic_bid (congrArg UInt64.toUInt32 cfgMagic |>.trans inv.epochs.cfgMagic))
    · by_cases hEp : rc = epKey
      · subst rc
        exact receiptBound_iff_of_badMagic (not_magic_bid epochBlank) (not_magic_bid epochMagic)
      · by_cases token : rc = L.quoteVaultKey
        · exact token ▸ receiptBound_iff_of_foreign rfl (owners _) inv.vault_owners.1
        · by_cases ext : rc ∈ [dexKey, mktKey, dexVaultKey]
          · exact receiptBound_iff_of_foreign rfl (owners _) (foreign rc ext)
          · exact receiptBound_iff_of_data rfl rfl (owners _) (footprint rc hCfg hEp token ext)
  have settledData p (member : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    have old := inv.epochs.settled p member
    epoch_data_of_footprint inv old.1 old.2.1 fun hCfg hQ _ =>
      footprint p.1 hCfg (fun h => fresh (List.mem_map.mpr ⟨p, member, h⟩)) hQ (fun ext => foreign p.1 ext old.1)
  have shape : RewardDbShape (L.start epKey) :=
    ⟨by simpa only [RewardDbLayout.start, Option.toList_some, List.singleton_append, List.nodup_cons]
        using And.intro fresh inv.epochs.settledDistinct,
      by simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append,
        inv.receipts.inactive idle] using inv.accounting.receiptDistinct,
      fun imp => nomatch imp⟩
  have accounting : RewardDbInv (L.start epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before (.start inputs run) after shape binding
  have idleNe : L.activeEpoch? ≠ some epKey := by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true]
  have noFresh rc epId := inv.receipts.untracked epKey idleNe fresh rc epId
  refine ⟨accounting, ⟨?_, ?_, (fun imp => nomatch imp), ?_, ?_, ?_⟩,
    ⟨congrArg UInt64.toUInt32 cfgMagic |>.trans inv.epochs.cfgMagic, ?_, ?_, inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody (some epKey) [] L.settledEpochs (owners _)
      cfgPrefix quoteFrame (fun off _ => by rw [targetFrame])⟩
  · intro ep active rc
    cases Option.some.inj active
    simpa only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      using fun h => noFresh rc _ ((receipt rc epKey _).mp h)
  · intro ep active rc epId h
    cases Option.some.inj active
    exact False.elim (noFresh rc epId ((receipt rc epKey epId).mp h))
  · intro p member
    refine ⟨(inv.receipts.settled p member).1, fun rc => ?_⟩
    simpa only [receipt, dbWord, settledData p member] using (inv.receipts.settled p member).2 rc
  · exact fun p member rc epId h => inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId).mp h)
  · exact fun ep _ untracked rc epId h =>
      inv.receipts.untracked ep (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
        untracked rc epId ((receipt rc ep epId).mp h)
  · intro ep active
    cases Option.some.inj active
    exact ⟨accounting.binding.activeOwner epKey rfl, epochMagic, epochCfg, epochSettled, fresh, activeKey⟩
  · intro p member
    simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, settledData p member, owners]
      using inv.epochs.settled p member

/-- Compiled submit preserves exact receipt tracking for both a fresh bid and a top-up. -/
theorem complete_op2_submitBid_preserves {authPda epKey bidRecKey bidderTokKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {bidder mint tok : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (_unsigned : authPda ∉ tx.signers)
    (active : L.activeEpoch? = some epKey)
    (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledBidInput
      (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
      (view bidderTokKey) mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.bid bidRecKey) d view post)
    (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
    (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
      key ≠ L.targetEscrowKey → dbData d key = dbData c key)
    (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off)
    (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
      (dbWord c bidRecKey BidOff.magic).toUInt32)
    (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧
        bidRecKey ∉ L.activeReceipts) ∨ bidRecKey ∈ L.activeReceipts)
    (freshFields : bidRecKey ∉ L.activeReceipts →
      (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧
      dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
      dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
      dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
    (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
      byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off) :
    CompleteRewardDbInv authPda (L.bid bidRecKey) d := by
  have epPrefix := fun off h => epochFrame off (Or.inl h)
  have epWord := prefixWord epKey 64 epPrefix
  have epId : dbWord d epKey EpochOff.epochId = dbWord c epKey EpochOff.epochId := epWord _ (by decide)
  have oldActive := inv.epochs.active epKey active
  have oldTopup (m : bidRecKey ∈ L.activeReceipts) := (inv.receipts.active epKey active bidRecKey).mp m
  have binding : RewardDbBinding (L.bid bidRecKey) d := binding_rebuild inv.accounting.binding owners
    L.activeEpoch? (L.bid bidRecKey).activeReceipts L.settledEpochs
    inv.accounting.binding.activeOwner inv.accounting.binding.settledOwner
    (fun rc member => by
      by_cases tracked : bidRecKey ∈ L.activeReceipts
      · simp only [RewardDbLayout.bid, ite_eq_left tracked] at member
        exact inv.accounting.binding.receiptOwner rc member
      · simp only [RewardDbLayout.bid, ite_eq_right tracked, List.mem_append, List.mem_cons] at member
        rcases member with (rfl | m) | m
        · exact freshOwner tracked
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_left _ m)
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_right _ m))
    (fun off _ => by rw [cfgFrame])
  have newReceipt : RewardReceiptBound (L.bid bidRecKey) d bidRecKey epKey (dbWord c epKey EpochOff.epochId) := by
    refine ⟨binding.receiptOwner bidRecKey ?_, ?_⟩
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [RewardDbLayout.receipts, RewardDbLayout.bid, List.mem_append, ite_eq_left member]
        exact Or.inl member
      · simp only [RewardDbLayout.receipts, RewardDbLayout.bid, List.mem_append, ite_eq_right member,
          List.mem_cons, true_or]
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · have frame := topupFrame member
        have old := oldTopup member
        exact ⟨(congrArg UInt64.toUInt32 (prefixWord bidRecKey 112 frame _ (by decide))).trans old.2.1,
          (prefixPubkey bidRecKey 112 frame _ (by decide) (by decide)).trans old.2.2.1,
          (prefixPubkey bidRecKey 112 frame _ (by decide) (by decide)).trans old.2.2.2.1,
          (prefixWord bidRecKey 112 frame _ (by decide)).trans old.2.2.2.2⟩
      · exact freshFields member
  have oldOther ep (diff : ep ≠ epKey) epId (h : RewardReceiptBound L c bidRecKey ep epId) : False :=
    receiptCase.elim (fun f => (by decide : (0 : UInt32) ≠ MAGIC_BID) (f.1.symm.trans h.2.1))
      (fun m => diff (h.2.2.2.1.symm.trans (oldTopup m).2.2.2.1))
  have newOther ep (diff : ep ≠ epKey) epId (h : RewardReceiptBound (L.bid bidRecKey) d bidRecKey ep epId) :
      False :=
    diff (h.2.2.2.1.symm.trans newReceipt.2.2.2.1)
  have receipt (rc ep : Pubkey) (epId : UInt64) (diff : rc ≠ bidRecKey) :
      RewardReceiptBound (L.bid bidRecKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases epoch : rc = epKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid oldActive.2.1)
        (not_magic_bid ((congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans oldActive.2.1))
    · by_cases token : rc = bidderTokKey ∨ rc = L.targetEscrowKey
      · exact receiptBound_iff_of_foreign rfl (owners _)
          (token.elim (fun h => h ▸ bidderForeign) (fun h => h ▸ inv.vault_owners.2))
      · exact receiptBound_iff_of_data rfl rfl (owners _)
          (footprint rc epoch diff (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have settledDiff p (m : p ∈ L.settledEpochs) : p.1 ≠ epKey :=
    fun same => oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, m, same⟩)
  have settledReceipt p (m : p ∈ L.settledEpochs) : bidRecKey ∉ p.2 :=
    fun tracked => oldOther p.1 (settledDiff p m) _ ((inv.receipts.settled p m).2 _ |>.mp tracked)
  have settledData p (m : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    have old := inv.epochs.settled p m
    footprint p.1 (settledDiff p m)
      (fun same => receiptCase.elim
        (fun f => (by decide : (0 : UInt32) ≠ MAGIC_EPOCH) (f.1.symm.trans (same ▸ old.2.1)))
        (fun tr => (by decide : MAGIC_BID ≠ MAGIC_EPOCH) ((oldTopup tr).2.1.symm.trans (same ▸ old.2.1))))
      (fun same => bidderForeign (same ▸ old.1)) (inv.accounting.binding.not_vault old.1).2
  have shape : RewardDbShape (L.bid bidRecKey) := by
    refine ⟨inv.accounting.epochDistinct, ?_, fun h => nomatch (active.symm.trans h)⟩
    by_cases member : bidRecKey ∈ L.activeReceipts
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_left member]
        using inv.accounting.receiptDistinct
    · have absent : bidRecKey ∉ L.receipts := by
        simp only [RewardDbLayout.receipts, List.mem_append, not_or]
        exact ⟨member, fun h => Exists.elim (List.mem_flatMap.mp h) fun p ⟨hp, tr⟩ => settledReceipt p hp tr⟩
      simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_right member,
        List.cons_append, List.nodup_cons] using And.intro absent inv.accounting.receiptDistinct
  have branch : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0) ↔ bidRecKey ∉ L.activeReceipts :=
    ⟨fun blank m => (by decide : (0 : UInt32) ≠ MAGIC_BID) (blank.symm.trans (oldTopup m).2.1),
      fun absent => receiptCase.elim And.left (fun m => False.elim (absent m))⟩
  have compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
      (L.atViews view) (tx.serialize L c) ((L.bid bidRecKey).atViews view) post := by
    have step := Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep.bid inputs run
    have layout :
        { L.atViews view with
          activeReceipts := Percolator.Verify.TypedRewardFullTrace.bidNextReceipts
            (tx.serialize L c) (L.atViews view) (view bidRecKey) } = (L.bid bidRecKey).atViews view := by
      unfold Percolator.Verify.TypedRewardFullTrace.bidNextReceipts
      rw [receiptRead]
      by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [branch, member, not_true_eq_false, ite_false, RewardDbLayout.bid, ite_eq_left,
          RewardDbLayout.atViews]
      · simp only [branch, member, not_false_eq_true, ite_true, RewardDbLayout.bid, ite_false,
          RewardDbLayout.atViews, List.map_cons]
    rwa [layout] at step
  have accounting : RewardDbInv (L.bid bidRecKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ⟨?_, ?_, (fun h => nomatch (active.symm.trans h)), ?_, ?_, ?_⟩,
    ⟨by simpa only [RewardDbLayout.bid, dbWord, cfgFrame] using inv.epochs.cfgMagic, ?_, ?_,
      inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody L.activeEpoch? (L.bid bidRecKey).activeReceipts L.settledEpochs (owners _)
      (fun off _ => by rw [cfgFrame]) (fun off _ => by rw [quoteFrame]) targetFrame⟩
  · intro ep ha rc
    cases Option.some.inj (active.symm.trans ha)
    rw [epId]
    by_cases same : rc = bidRecKey
    · subst rc
      refine ⟨fun _ => newReceipt, fun _ => ?_⟩
      simp only [RewardDbLayout.bid]
      split
      · assumption
      · exact List.mem_cons_self
    · rw [receipt rc epKey _ same]
      have membership : rc ∈ (L.bid bidRecKey).activeReceipts ↔ rc ∈ L.activeReceipts := by
        simp only [RewardDbLayout.bid]
        split
        · rfl
        · simp only [List.mem_cons, same, false_or]
      rw [membership]
      exact inv.receipts.active epKey active rc
  · intro ep ha rc epId h
    cases Option.some.inj (active.symm.trans ha)
    by_cases same : rc = bidRecKey
    · subst rc
      simp only [RewardDbLayout.bid]
      split
      · assumption
      · exact List.mem_cons_self
    · have m := inv.receipts.activeComplete epKey active rc epId ((receipt rc epKey epId same).mp h)
      simp only [RewardDbLayout.bid]
      split
      · exact m
      · exact List.mem_cons_of_mem _ m
  · intro p member
    refine ⟨(inv.receipts.settled p member).1, fun rc => ?_⟩
    rw [show dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId by simp only [dbWord, settledData p member]]
    by_cases same : rc = bidRecKey
    · subst rc
      exact iff_of_false (settledReceipt p member) (newOther p.1 (settledDiff p member) _)
    · rw [receipt rc p.1 _ same]
      exact (inv.receipts.settled p member).2 rc
  · intro p member rc epId h
    by_cases same : rc = bidRecKey
    · exact False.elim (newOther p.1 (settledDiff p member) epId (same ▸ h))
    · exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId same).mp h)
  · intro ep inactive untracked rc epId h
    by_cases same : rc = bidRecKey
    · exact False.elim (newOther ep (fun eq => inactive (eq ▸ active)) epId (same ▸ h))
    · exact inv.receipts.untracked ep inactive untracked rc epId ((receipt rc ep epId same).mp h)
  · intro ep ha
    cases Option.some.inj (active.symm.trans ha)
    exact ⟨(owners _).trans oldActive.1,
      (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans oldActive.2.1,
      (prefixPubkey epKey 64 epPrefix _ (by decide) (by decide)).trans oldActive.2.2.1,
      (epochFrame 4 (by decide)).trans oldActive.2.2.2.1, oldActive.2.2.2.2.1,
      by simpa only [RewardDbLayout.bid, dbPubkey, dbWord, cfgFrame] using oldActive.2.2.2.2.2⟩
  · intro p member
    simpa only [RewardDbLayout.bid, dbWord, dbPubkey, dbByte, settledData p member, owners]
      using inv.epochs.settled p member


open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace

/-- Runtime inputs for native settlement, including the raw CPI writeback prerequisites. -/
structure CompiledNativeSettleInput (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 3
  c1 : AccountView.nextCursor l.cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok au s
  c3 : AccountView.nextCursor au s = .ok l.targetEscrow s
  c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s
  c5 : AccountView.nextCursor tm s = .ok tp s
  guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid
  geometry : GeoS l.cfg ep au l.targetEscrow tm tp sink
  core : SettleCore s l.cfg ep l.targetEscrow tm tp
  positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
  mode : s.readU8 (l.cfg.dataPtr + RewOff.burnMode) ≠ 0
  native : s.readU32 (l.targetEscrow.dataPtr + 109) ≠ 0
  handler : s.cpiHandler = defaultCpiHandler
  staging : ∀ z : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
    Nonempty (NativeSyscallStage s z entry.n l.cfg ep l.targetEscrow tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump)))

/-- Both settlement paths are specified by execution inputs, without a post-state certificate. -/
inductive CompiledDbSettleInput (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) : Prop
  | spl (inputs : CompiledSettleInput ACC_MEM_LO s l ep au tm tp sink)
  | native (inputs : CompiledNativeSettleInput s l ep au tm tp sink)

/-- Actual compiled execution determines the settlement effect in either runtime mode. -/
theorem compiledDbSettle_effect {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
    (h : RewardTraceInv l s) (inputs : CompiledDbSettleInput s l ep au tm tp sink)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    SettlePost l.cfg ep l.targetEscrow tm sink s t ∨
      SettlePostNative l.cfg ep l.targetEscrow tm sink s t := by
  cases inputs with
  | spl i =>
    exact Or.inl (compiled_settle_discharge h i.entry i.active i.c1 i.c2
      i.c3 i.c4 i.c5 i.guards i.geometry i.accounts i.ready run).1
  | native i =>
    obtain ⟨post, ex, ef⟩ := settleEpoch_dispatch_wsol_sink
      i.entry.parse i.c1 i.c2 i.c3 i.c4 i.c5 i.guards i.geometry i.core i.entry.len i.entry.op
      i.positive i.mode i.native i.handler i.staging
    have eq := ex.symm.trans run
    cases eq
    exact Or.inr ef

/-- Compiled settlement moves every active receipt intact to the settled epoch, for SPL burn
and native wSOL sink execution, including custody under token and lamport debits. -/
theorem complete_op3_settleEpoch_preserves {authPda epKey mintKey sinkKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {au tp : AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (active : L.activeEpoch? = some epKey)
    (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
      (view epKey) au (view mintKey) tp (view sinkKey))
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.settle epKey) d view post)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
      key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 344 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off =
        byteArrayRead (dbData c L.targetEscrowKey) off) :
    CompleteRewardDbInv authPda (L.settle epKey) d := by
  have effect := compiledDbSettle_effect (inv.accounting.atViews before) inputs run
  have nativeAccounting {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
      (h : RewardTraceInv l s) (active : l.activeEpoch = some ep)
      (post : SettlePostNative l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
      RewardTraceInv (l.settle ep) t := by
    have ac := h.activeAccounting ep active
    let e := readEpoch s ep l.activeReceipts
    let paid := epochQuotePaidNat e.quotePot e.totalBids e.virtBids
    have paidLe : paid ≤ e.quotePot := (epochQuotePaid_le_pot _ _ _).1
    have eq : readEpoch t ep l.activeReceipts = { e with quotePaid := paid } := by
      have rs : l.activeReceipts.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
          l.activeReceipts.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) :=
        List.map_congr_left fun r hr => by rw [f.receipts r hr]
      dsimp only [e, paid]
      unfold readEpoch
      rw [f.pot, f.total, f.virt, post.2.1, post.2.2.2.2.2.2.2.2.1, post.2.2.2.2.2.2.2.2.2.1, rs]
    have ei : (readEpoch t ep l.activeReceipts).Inv := by
      rw [eq]
      have sum := ac.2.2.2
      have bound := (batch_solvency_all_bidders_claimable e.quotePot e.virtBids e.unclaimed).1
      rw [sum] at bound
      exact ⟨rfl, show e.claimedBids + e.unclaimed.sum = e.totalBids from
          ac.2.1.symm ▸ sum.symm ▸ Nat.zero_add _,
        show e.claimedQuote + (e.unclaimed.map e.payout).sum ≤ paid from
          ac.2.2.1.symm ▸ (Nat.zero_add _).symm ▸ bound⟩
    have rem : (readEpoch t ep l.activeReceipts).remaining = paid := by
      rw [eq]
      change paid - e.claimedQuote = paid
      rw [ac.2.2.1, Nat.sub_zero]
    refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
      fun _ => UInt64.toNat_inj.mp post.2.2.1, ?_, ?_⟩
    · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
          (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
          (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
      rw [post.2.2.1, post.2.2.2.1, post.2.2.2.2.1, f.quote]
      have q := h.quoteBacking
      have pot := ac.1
      dsimp only [e, paid, readEpoch] at paidLe
      dsimp only [readEpoch] at pot
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨ei, post.1⟩
      · rw [f.old.data p hp, f.old.flag p hp]
        exact h.epochs p hp
    · change (readEpoch t ep l.activeReceipts).remaining + l.liability t ≤
        (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
      rw [rem, f.old.liability, post.2.2.2.2.1]
      have old := h.pendingBacking
      change paid + l.liability s ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + paid
      omega
  have cfgPrefix := fun off h => cfgFrame off (by omega)
  have cfgWord := prefixWord L.cfgKey 344 cfgPrefix
  have epWord (off : UInt64) (lo : 8 ≤ off.toNat) (hi : off.toNat + 8 ≤ 72) :
      dbWord d epKey off = dbWord c epKey off :=
    byteArrayReadU64_eq_of_bytes fun i hi' => epochFrame (off.toNat + i) (by omega) (Or.inl (by omega))
  have epCfg : dbPubkey d epKey EpochOff.cfg = dbPubkey c epKey EpochOff.cfg := by
    simp only [dbPubkey]
    rw [epWord _ (by decide) (by decide), epWord _ (by decide) (by decide),
      epWord _ (by decide) (by decide), epWord _ (by decide) (by decide)]
  have epMagic : (dbWord d epKey EpochOff.magic).toUInt32 = (dbWord c epKey EpochOff.magic).toUInt32 :=
    magic_eq_of_bytes4 epKey fun i hi => epochFrame i (by omega) (Or.inl (by omega))
  have oldActive := inv.epochs.active epKey active
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound (L.settle epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases hCfg : rc = L.cfgKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
        (not_magic_bid ((congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic))
    · by_cases hEp : rc = epKey
      · subst rc
        exact receiptBound_iff_of_badMagic (not_magic_bid oldActive.2.1)
          (not_magic_bid (epMagic.trans oldActive.2.1))
      · by_cases token : rc = L.targetEscrowKey ∨ rc ∈ [mintKey, sinkKey]
        · exact receiptBound_iff_of_foreign rfl (owners _)
            (token.elim (fun h => h ▸ inv.vault_owners.2) (foreign rc))
        · exact receiptBound_iff_of_data rfl rfl (owners _)
            (footprint rc hCfg hEp (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have settledData p (member : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    have old := inv.epochs.settled p member
    epoch_data_of_footprint inv old.1 old.2.1 fun hCfg _ hT =>
      footprint p.1 hCfg (fun h => oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, member, h⟩)) hT
        (fun ext => foreign p.1 ext old.1)
  have binding : RewardDbBinding (L.settle epKey) d := binding_rebuild inv.accounting.binding owners
    none [] ((epKey, L.activeReceipts) :: L.settledEpochs) (fun _ m => nomatch m)
    (fun p m => (List.mem_cons.mp m).elim (fun eq => eq ▸ inv.accounting.binding.activeOwner epKey active)
      (inv.accounting.binding.settledOwner p))
    (fun rc m => by
      simp only [List.nil_append, List.flatMap_cons] at m
      exact inv.accounting.binding.receiptOwner rc m)
    (fun off h => cfgFrame off (by omega))
  have shape : RewardDbShape (L.settle epKey) :=
    ⟨by simpa only [RewardDbLayout.settle, Option.toList_none, List.nil_append, List.map_cons,
        List.nodup_cons] using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct,
      by simpa only [RewardDbLayout.receipts, RewardDbLayout.settle, List.nil_append,
        List.flatMap_cons] using inv.accounting.receiptDistinct, fun _ => rfl⟩
  have traceAccounting : RewardTraceInv ((L.settle epKey).atViews view) post := by
    have ha : (L.atViews view).activeEpoch = some (view epKey) := by
      simp only [RewardDbLayout.atViews, active, Option.map_some]
    exact effect.elim (fun b => settle_preserves (inv.accounting.atViews before) ha b frame)
      (fun n => nativeAccounting (inv.accounting.atViews before) ha n frame)
  have accounting : RewardDbInv (L.settle epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbInv.of_atViews traceAccounting after shape binding
  have epId := epWord EpochOff.epochId (by decide) (by decide)
  refine ⟨accounting, ⟨(fun _ m => nomatch m), (fun _ m => nomatch m), (fun _ => rfl), ?_, ?_, ?_⟩,
    ⟨(congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic,
      (fun _ m => nomatch m), ?_,
      by simpa only [RewardDbLayout.settle, List.map_cons, List.nodup_cons]
        using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody none [] ((epKey, L.activeReceipts) :: L.settledEpochs) (owners _)
      (fun off h => cfgFrame off (by omega)) (fun off _ => by rw [quoteFrame]) targetFrame⟩
  · intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨(List.nodup_append.mp inv.accounting.receiptDistinct).1,
        fun rc => (inv.receipts.active epKey active rc).trans (epId ▸ (receipt rc epKey _).symm)⟩
    · have hWord : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, settledData p member]
      exact ⟨(inv.receipts.settled p member).1,
        fun rc => (inv.receipts.settled p member).2 rc |>.trans (hWord ▸ (receipt rc p.1 _).symm)⟩
  · intro p member rc epId h
    rcases List.mem_cons.mp member with rfl | member
    · exact inv.receipts.activeComplete epKey active rc epId ((receipt rc epKey epId).mp h)
    · exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId).mp h)
  · intro ep _ untracked rc epId h
    exact inv.receipts.untracked ep
      (fun same => untracked ((Option.some.inj (active.symm.trans same)) ▸ List.mem_cons_self))
      (fun member => untracked (List.mem_cons_of_mem _ member)) rc epId ((receipt rc ep epId).mp h)
  · intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨(owners _).trans oldActive.1, epMagic.trans oldActive.2.1, epCfg.trans oldActive.2.2.1,
        ((accounting.epochs (epKey, L.activeReceipts) List.mem_cons_self).2 ▸ by decide)⟩
    · simpa only [RewardDbLayout.settle, dbWord, dbPubkey, dbByte, settledData p member, owners]
        using inv.epochs.settled p member

/-- Compiled claim closes one live receipt and preserves accounting, exact tracking, and custody. -/
theorem complete_op4_claimQuote_preserves {authPda epKey bidRecKey destKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {bd au qm tp : AccountView}
    {beforeKeys afterKeys : List (Pubkey × List Pubkey)} {preKeys restKeys : List Pubkey}
    {beforeViews afterViews : List (AccountView × List AccountView)}
    {preViews restViews : List AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      (view epKey) (view bidRecKey) bd au (view destKey) qm tp
      beforeViews afterViews preViews restViews)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
    (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews
        view = { L.atViews view with
          settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : dbOwner c destKey ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ bidRecKey →
      key ≠ L.quoteVaultKey → key ≠ destKey → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 328 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (epochFrame : ∀ off : Nat, off < 96 →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
    (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
    (closed : (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_CLOSED) :
    CompleteRewardDbInv authPda
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d := by
  let L' : RewardDbLayout := { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }
  have distinct : (beforeKeys.flatMap Prod.snd ++ preKeys ++ bidRecKey ::
      (restKeys ++ afterKeys.flatMap Prod.snd)).Nodup := by
    simpa only [split, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append]
      using (List.nodup_append.mp inv.accounting.receiptDistinct).2.1
  have leftAbs : bidRecKey ∉ beforeKeys.flatMap Prod.snd ++ preKeys :=
    fun h => (List.nodup_append.mp distinct).2.2 _ h _ List.mem_cons_self rfl
  have rightAbs : bidRecKey ∉ restKeys ++ afterKeys.flatMap Prod.snd :=
    (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
  have filtNe {xs : List Pubkey} (h : bidRecKey ∉ xs) : xs.filter (fun rc => rc ≠ bidRecKey) = xs :=
    List.filter_eq_self.mpr fun rc hr => decide_eq_true fun eq => h (eq ▸ hr)
  have filtMap {xs : List (Pubkey × List Pubkey)} (h : ∀ p ∈ xs, bidRecKey ∉ p.2) :
      xs.map (fun p => (p.1, p.2.filter (fun rc => rc ≠ bidRecKey))) = xs :=
    (List.map_congr_left fun p hp => congrArg (p.1, ·) (filtNe (h p hp))).trans (List.map_id' xs)
  have removal : beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys =
      L.settledEpochs.map (fun p => (p.1, p.2.filter (fun rc => rc ≠ bidRecKey))) := by
    simp only [split, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, reduceIte,
      filtMap fun p hp h => leftAbs (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, h⟩)),
      filtMap fun p hp h => rightAbs (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, h⟩)),
      filtNe fun h => leftAbs (List.mem_append_right _ h),
      filtNe fun h => rightAbs (List.mem_append_left _ h)]
  have keys : L'.settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
    simp only [L', split, List.map_append, List.map_cons]
  have shape : RewardDbShape L' := by
    refine ⟨keys ▸ inv.accounting.epochDistinct, ?_, inv.receipts.inactive⟩
    have sub : List.Sublist L'.receipts L.receipts := by
      simp only [RewardDbLayout.receipts, L', split, List.flatMap_append, List.flatMap_cons]
      exact .append (.refl _) (.append (.refl _) (.append
        (.append (.refl _) (.cons _ (.refl _))) (.refl _)))
    exact sub.nodup inv.accounting.receiptDistinct
  have member : (epKey, preKeys ++ bidRecKey :: restKeys) ∈ L.settledEpochs :=
    split ▸ List.mem_append_right _ List.mem_cons_self
  have oldReceipt := (inv.receipts.settled _ member).2 bidRecKey |>.mp (List.mem_append_right _ List.mem_cons_self)
  have notActive : bidRecKey ∉ L.activeReceipts := fun tracked =>
    (List.nodup_append.mp inv.accounting.receiptDistinct).2.2 _ tracked _
      (List.mem_flatMap.mpr ⟨_, member, List.mem_append_right _ List.mem_cons_self⟩) rfl
  have cfgWord := prefixWord L.cfgKey 328 cfgFrame
  have cfgPubkey := prefixPubkey L.cfgKey 328 cfgFrame
  have binding : RewardDbBinding L' d := binding_rebuild inv.accounting.binding owners
    L.activeEpoch? L.activeReceipts L'.settledEpochs inv.accounting.binding.activeOwner
    (fun p hp => by
      dsimp only [L'] at hp
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
      exact (congrArg Prod.fst eq) ▸ inv.accounting.binding.settledOwner q hq)
    (fun rc hp => (List.mem_append.mp hp).elim
      (fun m => inv.accounting.binding.receiptOwner rc (List.mem_append_left _ m))
      (fun m => by
        obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp m
        dsimp only [L'] at hp
        obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
        subst p
        exact inv.accounting.binding.receiptOwner rc
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, (List.mem_filter.mp hr).1⟩))))
    (fun off h => cfgFrame off (by omega))
  have epWord := prefixWord epKey 96 epochFrame
  have epPubkey := prefixPubkey epKey 96 epochFrame
  have receipt (rc ep : Pubkey) (epId : UInt64) :
      RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId ∧ rc ≠ bidRecKey := by
    by_cases same : rc = bidRecKey
    · subst rc
      exact ⟨fun h => False.elim ((not_magic_bid closed) h.2.1), fun h => False.elim (h.2 rfl)⟩
    · suffices h : RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId from
        h.trans (and_iff_left same).symm
      by_cases hCfg : rc = L.cfgKey
      · subst rc
        exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
          (not_magic_bid ((congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic))
      · by_cases hEp : rc = epKey
        · subst rc
          have old := (inv.epochs.settled _ member).2.1
          exact receiptBound_iff_of_badMagic (not_magic_bid old)
            (not_magic_bid ((congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans old))
        · by_cases token : rc = L.quoteVaultKey ∨ rc = destKey
          · exact receiptBound_iff_of_foreign rfl (owners _)
              (token.elim (fun h => h ▸ inv.vault_owners.1) (fun h => h ▸ foreign))
          · exact receiptBound_iff_of_data rfl rfl (owners _)
              (footprint rc hCfg hEp same (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have epochData (key : Pubkey) (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH) (different : key ≠ epKey) :
      dbData d key = dbData c key :=
    have rcNe : key ≠ bidRecKey := fun same =>
      (by decide : MAGIC_BID ≠ MAGIC_EPOCH) (oldReceipt.2.1.symm.trans (same ▸ magic))
    epoch_data_of_footprint inv owner magic fun hCfg hQ _ =>
      footprint key hCfg different rcNe hQ (fun same => foreign (same ▸ owner))
  have epochWord (key : Pubkey) (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH)
      (off : UInt64) (fit : off.toNat + 8 ≤ 96) : dbWord d key off = dbWord c key off := by
    by_cases same : key = epKey
    · subst key
      exact epWord off fit
    · simp only [dbWord, epochData key owner magic same]
  have accounting : RewardDbInv L' d := by
    have compiled : Percolator.Verify.TypedRewardFullTrace.FullCompiledRewardStep
        (L.atViews view) (tx.serialize L c) (L'.atViews view) post := by
      rw [layout]
      exact .claim inputs run
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ⟨?_, ?_, inv.receipts.inactive, ?_, ?_, ?_⟩,
    ⟨(congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic, ?_, ?_,
      keys ▸ inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody L.activeEpoch? L.activeReceipts
      (beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys) (owners _)
      (fun off h => cfgFrame off (by omega)) quoteFrame (fun off _ => by rw [targetFrame])⟩
  · intro ep active rc
    have old := inv.epochs.active ep active
    rw [epochWord ep old.1 old.2.1 _ (by decide), receipt, ← inv.receipts.active ep active rc]
    exact (and_iff_left_of_imp fun h (same : rc = bidRecKey) => notActive (same ▸ h)).symm
  · exact fun ep active rc epId h => inv.receipts.activeComplete ep active rc epId ((receipt rc ep epId).mp h).1
  · intro p hp
    dsimp only [L'] at hp
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
    subst p
    have old := inv.epochs.settled q hq
    refine ⟨(inv.receipts.settled q hq).1.filter _, fun rc => ?_⟩
    rw [epochWord q.1 old.1 old.2.1 _ (by decide), receipt]
    simp only [List.mem_filter, decide_eq_true_eq, (inv.receipts.settled q hq).2 rc]
  · intro p hp rc epId h
    dsimp only [L'] at hp
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
    subst p
    have bound := (receipt rc q.1 epId).mp h
    exact List.mem_filter.mpr ⟨inv.receipts.settledComplete q hq rc epId bound.1, decide_eq_true bound.2⟩
  · intro ep inactive untracked rc epId h
    rw [keys] at untracked
    exact inv.receipts.untracked ep inactive untracked rc epId ((receipt rc ep epId).mp h).1
  · intro ep active
    have old := inv.epochs.active ep active
    have different : ep ≠ epKey := fun same => old.2.2.2.2.1 (List.mem_map.mpr ⟨_, member, same.symm⟩)
    change dbOwner d ep = L.progId ∧ _
    rw [cfgPubkey RewOff.activeEpochAcc (by decide) (by decide)]
    simpa only [L', dbWord, dbPubkey, dbByte, epochData ep old.1 old.2.1 different, owners, keys] using old
  · intro p hp
    dsimp only [L'] at hp
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp (removal ▸ hp)
    subst p
    have old := inv.epochs.settled q hq
    by_cases same : q.1 = epKey
    · rw [same] at old ⊢
      exact ⟨(owners _).trans old.1, (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans old.2.1,
        (epPubkey _ (by decide) (by decide)).trans old.2.2.1,
        fun h => old.2.2.2 ((epochFrame 4 (by decide)).symm.trans h)⟩
    · simpa only [L', dbWord, dbPubkey, dbByte, epochData q.1 old.1 old.2.1 same, owners] using old

/-- Verified compiled executions with persistent readback and explicit write footprints.
No constructor contains an invariant or an assumed invariant preservation function. -/
inductive VerifiedRewardDbStep (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {cfg : AccountView}
      (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
      (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) =
        (dbWord c L.cfgKey RewOff.magic).toUInt32) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | startEpoch {epKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
      {view : Pubkey → AccountView} {dex mkt auth mint vault tok prog : AccountView}
      {dexKey mktKey dexVaultKey : Pubkey}
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledStartInput
        (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c))
      (after : RewardDbReadback (L.start epKey) d view post)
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
      (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey)
      (epochSettled : dbByte d epKey EpochOff.settled = 0)
      (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey) :
      VerifiedRewardDbStep authPda L c (L.start epKey) d
  | submitBid {epKey bidRecKey bidderTokKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
      {bidder mint tok : AccountView}
      (_unsigned : authPda ∉ tx.signers) (active : L.activeEpoch? = some epKey)
      (inputs : Percolator.Verify.TypedRewardFullTrace.CompiledBidInput
        (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
        (view bidderTokKey) mint tok)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c))
      (after : RewardDbReadback (L.bid bidRecKey) d view post)
      (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
      (owners : ∀ key, dbOwner d key = dbOwner c key)
      (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
      (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
        key ≠ L.targetEscrowKey → dbData d key = dbData c key)
      (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
      (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
      (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.targetEscrowKey) off =
          byteArrayRead (dbData c L.targetEscrowKey) off)
      (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
        (dbWord c bidRecKey BidOff.magic).toUInt32)
      (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧
          bidRecKey ∉ L.activeReceipts) ∨ bidRecKey ∈ L.activeReceipts)
      (freshFields : bidRecKey ∉ L.activeReceipts →
        (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧
        dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
        dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
        dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
      (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
        byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off) :
      VerifiedRewardDbStep authPda L c (L.bid bidRecKey) d
  | settleEpoch {epKey mintKey sinkKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView} {au tp : AccountView}
      (active : L.activeEpoch? = some epKey)
      (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
        (view epKey) au (view mintKey) tp (view sinkKey))
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
      (before : RewardDbReadback L c view (tx.serialize L c))
      (after : RewardDbReadback (L.settle epKey) d view post)
      (owners : ∀ key, dbOwner d key = dbOwner c key)
      (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
      (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
        key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
      (cfgFrame : ∀ off : Nat, off < 344 →
        byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
      (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
      (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.targetEscrowKey) off =
          byteArrayRead (dbData c L.targetEscrowKey) off) :
      VerifiedRewardDbStep authPda L c (L.settle epKey) d
  | claimQuote {epKey bidRecKey destKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView} {bd au qm tp : AccountView}
      {beforeKeys afterKeys : List (Pubkey × List Pubkey)} {preKeys restKeys : List Pubkey}
      {beforeViews afterViews : List (AccountView × List AccountView)} {preViews restViews : List AccountView}
      (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
      (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
        (view epKey) (view bidRecKey) bd au (view destKey) qm tp
        beforeViews afterViews preViews restViews)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c))
      (after : RewardDbReadback
        { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
      (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews
          view = { L.atViews view with
            settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
      (owners : ∀ key, dbOwner d key = dbOwner c key)
      (foreign : dbOwner c destKey ≠ L.progId)
      (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ bidRecKey →
        key ≠ L.quoteVaultKey → key ≠ destKey → dbData d key = dbData c key)
      (cfgFrame : ∀ off : Nat, off < 328 →
        byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
      (epochFrame : ∀ off : Nat, off < 96 →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
      (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
      (closed : (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_CLOSED) :
      VerifiedRewardDbStep authPda L c
        { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
      {code : UInt64} {failed : SvmState}
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      VerifiedRewardDbStep authPda L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) :
      VerifiedRewardDbStep authPda L c L d

/-- Every verified compiled step preserves all four components of the complete invariant. -/
theorem verifiedRewardDbStep_preserves_inv {authPda : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (step : VerifiedRewardDbStep authPda L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init entry magic => exact (complete_op0_init_preserves inv entry magic).choose_spec.choose_spec.2
  | startEpoch idle fresh inputs run committed before after epochOwner owners foreign footprint cfgFrame quoteFrame
      targetFrame epochBlank epochMagic epochCfg epochSettled activeKey =>
    exact complete_op1_startEpoch_preserves inv idle fresh inputs run committed before after epochOwner
      owners foreign footprint cfgFrame quoteFrame targetFrame epochBlank epochMagic epochCfg epochSettled activeKey
  | submitBid _unsigned active inputs run committed before after freshOwner owners bidderForeign footprint cfgFrame
      quoteFrame epochFrame targetFrame receiptRead receiptCase freshFields topupFrame =>
    exact complete_op2_submitBid_preserves inv _unsigned active inputs run committed before after freshOwner
      owners bidderForeign footprint cfgFrame quoteFrame epochFrame targetFrame receiptRead receiptCase
      freshFields topupFrame
  | settleEpoch active inputs run committed frame before after owners foreign footprint cfgFrame
      quoteFrame epochFrame targetFrame =>
    exact complete_op3_settleEpoch_preserves inv active inputs run committed frame before after owners
      foreign footprint cfgFrame quoteFrame epochFrame targetFrame
  | claimQuote split inputs run committed before after layout owners foreign footprint cfgFrame
      epochFrame quoteFrame targetFrame closed =>
    exact complete_op4_claimQuote_preserves inv split inputs run committed before after layout owners
      foreign footprint cfgFrame epochFrame quoteFrame targetFrame closed
  | revert run => exact completeRewardDb_revert_preserves_inv inv run
  | slot => exact inv.slot _
  | donation increase => exact completeRewardDb_donation_preserves_inv inv increase

/-- Reflexive transitive closure of verified database executions. -/
inductive VerifiedRewardDbTrace (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : VerifiedRewardDbTrace authPda L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
      (previous : VerifiedRewardDbTrace authPda L₀ c L₁ d)
      (next : VerifiedRewardDbStep authPda L₁ d L₂ e) : VerifiedRewardDbTrace authPda L₀ c L₂ e

/-- Complete database safety follows by induction over freshly serialized compiled executions. -/
theorem verifiedRewardDbTrace_preserves_inv {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c) : CompleteRewardDbInv authPda L c := by
  induction trace with
  | refl => exact initial
  | step previous next ih => exact verifiedRewardDbStep_preserves_inv (ih initial) next

open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace

/-- Settlement request guards apart from the settled flag and overflow bounds derived from safety. -/
structure VerifiedSettleRequest (s : SvmState) (cfg ep esc tm tp : AccountView) : Prop where
  activePos : 0 < (s.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey s ep.keyPtr =
      readPubkey s (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  slotGe : (s.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ s.slot.toNat
  escKey : decide (readPubkey s esc.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetEscrow)) = true
  tmKey : decide (readPubkey s tm.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey s tp.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetTokProg)) = true
  room : StackRoom s 520
  align : s.stackSp.toNat % 8 = 0
  virt3 : (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64

/-- Backing and epoch binding supply the missing runtime settlement obligations. -/
theorem complete_settleCore {authPda epKey : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState} {tm tp : AccountView}
    (inv : CompleteRewardDbInv authPda L c) (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view s)
    (request : VerifiedSettleRequest s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp) :
    SettleCore s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp := by
  have ha : (L.atViews view).activeEpoch = some (view epKey) := by
    simp only [RewardDbLayout.atViews, active, Option.map_some]
  have bounds := (inv.accounting.atViews reads).settle_bounds ha
  exact ⟨request.activePos, request.epKey,
    (reads.activeFlag epKey active).trans (inv.epochs.active epKey active).2.2.2.1,
    request.slotGe, request.escKey, request.tmKey, request.tpKey, request.room, request.align,
    request.virt3, request.denomFit, bounds.1, bounds.2.1⟩

/-- Trace-composed constructive settlement with spl burn and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_spl_burn {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64}
    {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) = 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (BurnSyscallStage z (view L.cfgKey) (view L.targetEscrowKey) tm tp au
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePost (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post := by
  have current := verifiedRewardDbTrace_preserves_inv initial trace
  have core := complete_settleCore current active reads request
  exact settleEpoch_dispatch_spl_burn
    parse c1 c2 c3 c4 c5 guards
    geo core len op mode handler staging

/-- Trace-composed constructive settlement with wsol sink and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_wsol_sink {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64}
    {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (positive : 0 < ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids)).toNat)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) ≠ 0)
    (native : (tx.serialize L c).readU32 ((view L.targetEscrowKey).dataPtr + 109) ≠ 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (NativeSyscallStage (tx.serialize L c) z n (view L.cfgKey) (view epKey)
        (view L.targetEscrowKey) tm tp au sink
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePostNative (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post := by
  have current := verifiedRewardDbTrace_preserves_inv initial trace
  have core := complete_settleCore current active reads request
  exact settleEpoch_dispatch_wsol_sink
    parse c1 c2 c3 c4 c5 guards
    geo core len op positive mode native handler
    staging

/-- The complete trace supplies claim counters and solvency to compiled claim execution. -/
theorem verifiedRewardDbTrace_claimQuote_liveness {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c) (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post := by
  exact (verifiedRewardDbTrace_preserves_inv initial trace).claimQuote_liveness reads cfgMeta inputs

end Percolator.Verify.TypedRewardAccountDbOpPres

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbOpPres."
