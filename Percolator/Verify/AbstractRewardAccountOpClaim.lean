import Percolator.Verify.AbstractRewardAccountOpSettle

/-!
Complete invariant preservation for Op 4 (`claimQuote`).
-/
namespace Percolator.Verify.AbstractRewardAccountOpClaim

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart

/-- Compiled claim closes one live receipt and preserves accounting, exact tracking, and custody. -/
theorem complete_op4_claimQuote_preserves {authPda epKey bidRecKey destKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
    {bd au qm tp : AccountView} {beforeKeys afterKeys : List (Pubkey × List Pubkey)} {preKeys restKeys : List Pubkey}
    {beforeViews afterViews : List (AccountView × List AccountView)} {preViews restViews : List AccountView}
    (inv : CompleteRewardDbInv authPda L c)
    (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      (view epKey) (view bidRecKey) bd au (view destKey) qm tp beforeViews afterViews preViews restViews)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback
      { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
    (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews view =
      { L.atViews view with settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
    (owners : ∀ key, dbOwner d key = dbOwner c key) (foreign : dbOwner c destKey ≠ L.progId)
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
  have filtNe {xs : List Pubkey} (h : bidRecKey ∉ xs) : xs.filter (· ≠ bidRecKey) = xs :=
    List.filter_eq_self.mpr fun rc hr => decide_eq_true fun eq => h (eq ▸ hr)
  have filtMap {xs : List (Pubkey × List Pubkey)} (h : ∀ p ∈ xs, bidRecKey ∉ p.2) :
      xs.map (fun p => (p.1, p.2.filter (· ≠ bidRecKey))) = xs :=
    (List.map_congr_left fun p hp => congrArg (p.1, ·) (filtNe (h p hp))).trans (List.map_id' xs)
  have removal : beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys =
      L.settledEpochs.map (fun p => (p.1, p.2.filter (· ≠ bidRecKey))) := by
    simp only [split, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, reduceIte,
      filtMap fun p hp h => leftAbs (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, h⟩)),
      filtMap fun p hp h => rightAbs (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, h⟩)),
      filtNe fun h => leftAbs (List.mem_append_right _ h), filtNe fun h => rightAbs (List.mem_append_left _ h)]
  have keys : L'.settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
    simp only [L', split, List.map_append, List.map_cons]
  have shape : RewardDbShape L' := by
    refine ⟨keys ▸ inv.accounting.epochDistinct, ?_, inv.receipts.inactive⟩
    have sub : List.Sublist L'.receipts L.receipts := by
      simp only [RewardDbLayout.receipts, L', split, List.flatMap_append, List.flatMap_cons]
      exact .append (.refl _) (.append (.refl _) (.append (.append (.refl _) (.cons _ (.refl _))) (.refl _)))
    exact sub.nodup inv.accounting.receiptDistinct
  have member : (epKey, preKeys ++ bidRecKey :: restKeys) ∈ L.settledEpochs :=
    split ▸ List.mem_append_right _ List.mem_cons_self
  have oldRec := (inv.receipts.settled _ member).2 bidRecKey |>.mp (List.mem_append_right _ List.mem_cons_self)
  have notActive : bidRecKey ∉ L.activeReceipts := fun tracked =>
    (List.nodup_append.mp inv.accounting.receiptDistinct).2.2 _ tracked _
      (List.mem_flatMap.mpr ⟨_, member, List.mem_append_right _ List.mem_cons_self⟩) rfl
  have cfgWord := prefixWord L.cfgKey 328 cfgFrame
  have cfgPubkey := prefixPubkey L.cfgKey 328 cfgFrame
  have memUnpack {p} (hp : p ∈ L'.settledEpochs) : ∃ q ∈ L.settledEpochs, (q.1, q.2.filter (· ≠ bidRecKey)) = p :=
    List.mem_map.mp (removal ▸ hp)
  have binding := binding_rebuild inv.accounting.binding owners L.activeEpoch? L.activeReceipts L'.settledEpochs
    inv.accounting.binding.activeOwner
    (fun p hp => (memUnpack hp).elim fun q ⟨hq, eq⟩ => eq ▸ inv.accounting.binding.settledOwner q hq)
    (fun rc hp => (List.mem_append.mp hp).elim
      (fun m => inv.accounting.binding.receiptOwner rc (List.mem_append_left _ m))
      fun m => by
        obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp m
        obtain ⟨q, hq, rfl⟩ := memUnpack hp
        exact inv.accounting.binding.receiptOwner rc
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, (List.mem_filter.mp hr).1⟩)))
    (fun off h => cfgFrame off (by omega))
  have epWord := prefixWord epKey 96 epochFrame
  have epPubkey := prefixPubkey epKey 96 epochFrame
  have receipt rc ep epId :
      RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId ∧ rc ≠ bidRecKey := by
    by_cases same : rc = bidRecKey
    · subst rc
      exact ⟨fun h => ((not_magic_bid closed) h.2.1).elim, fun h => (h.2 rfl).elim⟩
    suffices h : RewardReceiptBound L' d rc ep epId ↔ RewardReceiptBound L c rc ep epId from
      h.trans (and_iff_left same).symm
    by_cases hCfg : rc = L.cfgKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
        (not_magic_bid ((congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic))
    by_cases hEp : rc = epKey
    · subst rc
      have old := (inv.epochs.settled _ member).2.1
      exact receiptBound_iff_of_badMagic (not_magic_bid old)
        (not_magic_bid ((congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans old))
    by_cases token : rc = L.quoteVaultKey ∨ rc = destKey
    · exact receiptBound_iff_of_foreign rfl (owners _) (token.elim (· ▸ inv.vault_owners.1) (· ▸ foreign))
    exact receiptBound_iff_of_data rfl rfl (owners _)
      (footprint rc hCfg hEp same (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have epochData key (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH) (diff : key ≠ epKey) :
      dbData d key = dbData c key :=
    have rcNe : key ≠ bidRecKey := fun same =>
      (by decide : MAGIC_BID ≠ MAGIC_EPOCH) (oldRec.2.1.symm.trans (same ▸ magic))
    epoch_data_of_footprint inv owner magic fun hCfg hQ _ =>
      footprint key hCfg diff rcNe hQ (fun same => foreign (same ▸ owner))
  have epochWord (key : Pubkey) (owner : dbOwner c key = L.progId)
      (magic : (dbWord c key EpochOff.magic).toUInt32 = MAGIC_EPOCH) (off : UInt64)
      (fit : off.toNat + 8 ≤ 96) : dbWord d key off = dbWord c key off := by
    by_cases same : key = epKey
    · exact same ▸ epWord off fit
    · simp only [dbWord, epochData key owner magic same]
  have accounting : RewardDbInv L' d := by
    have compiled : FullCompiledRewardStep (L.atViews view) (tx.serialize L c) (L'.atViews view) post :=
      layout ▸ .claim inputs run
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ⟨?_, ?_, inv.receipts.inactive, ?_, ?_, ?_⟩,
    ⟨(congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic, ?_, ?_,
      keys ▸ inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody L.activeEpoch? L.activeReceipts
      (beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys) (owners _)
      (fun off h => cfgFrame off (by omega)) quoteFrame (fun _ _ => by rw [targetFrame])⟩
  · intro ep active rc
    have old := inv.epochs.active ep active
    rw [epochWord ep old.1 old.2.1 _ (by decide), receipt, ← inv.receipts.active ep active rc]
    exact (and_iff_left_of_imp fun h (same : rc = bidRecKey) => notActive (same ▸ h)).symm
  · exact fun ep active rc epId h => inv.receipts.activeComplete ep active rc epId ((receipt rc ep epId).mp h).1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := memUnpack hp
    have old := inv.epochs.settled q hq
    refine ⟨(inv.receipts.settled q hq).1.filter _, fun rc => ?_⟩
    rw [epochWord q.1 old.1 old.2.1 _ (by decide), receipt]
    simp only [List.mem_filter, decide_eq_true_eq, (inv.receipts.settled q hq).2 rc]
  · intro p hp rc epId h
    obtain ⟨q, hq, rfl⟩ := memUnpack hp
    have bound := (receipt rc q.1 epId).mp h
    exact List.mem_filter.mpr ⟨inv.receipts.settledComplete q hq rc epId bound.1, decide_eq_true bound.2⟩
  · exact fun ep inactive untracked rc epId h =>
      inv.receipts.untracked ep inactive (keys ▸ untracked) rc epId ((receipt rc ep epId).mp h).1
  · intro ep active
    have old := inv.epochs.active ep active
    have different : ep ≠ epKey := fun same => old.2.2.2.2.1 (List.mem_map.mpr ⟨_, member, same.symm⟩)
    change dbOwner d ep = L.progId ∧ _
    rw [cfgPubkey RewOff.activeEpochAcc (by decide) (by decide)]
    simpa only [L', dbWord, dbPubkey, dbByte, epochData ep old.1 old.2.1 different, owners, keys] using old
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := memUnpack hp
    have old := inv.epochs.settled q hq
    by_cases same : q.1 = epKey
    · rw [same] at old ⊢
      exact ⟨(owners _).trans old.1, (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans old.2.1,
        (epPubkey _ (by decide) (by decide)).trans old.2.2.1,
        fun h => old.2.2.2 ((epochFrame 4 (by decide)).symm.trans h)⟩
    · simpa only [L', dbWord, dbPubkey, dbByte, epochData q.1 old.1 old.2.1 same, owners] using old

end Percolator.Verify.AbstractRewardAccountOpClaim

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountOpClaim."
