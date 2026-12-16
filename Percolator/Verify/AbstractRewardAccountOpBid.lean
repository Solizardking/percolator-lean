import Percolator.Verify.AbstractRewardAccountOpStart

/-!
Complete invariant preservation for Op 2 (`submitBid`), covering both fresh bids and top-ups.
-/
namespace Percolator.Verify.AbstractRewardAccountOpBid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart

/-- Compiled submit preserves exact receipt tracking for both a fresh bid and a top-up. -/
theorem complete_op2_submitBid_preserves {authPda epKey bidRecKey bidderTokKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView}
    {bidder mint tok : AccountView} (inv : CompleteRewardDbInv authPda L c) (_unsigned : authPda ∉ tx.signers)
    (active : L.activeEpoch? = some epKey)
    (inputs : CompiledBidInput (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
      (view bidderTokKey) mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (before : RewardDbReadback L c view (tx.serialize L c)) (after : RewardDbReadback (L.bid bidRecKey) d view post)
    (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
    (owners : ∀ key, dbOwner d key = dbOwner c key) (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
    (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
      key ≠ L.targetEscrowKey → dbData d key = dbData c key)
    (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off = byteArrayRead (dbData c L.targetEscrowKey) off)
    (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
      (dbWord c bidRecKey BidOff.magic).toUInt32)
    (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧ bidRecKey ∉ L.activeReceipts) ∨
      bidRecKey ∈ L.activeReceipts)
    (freshFields : bidRecKey ∉ L.activeReceipts →
      (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧ dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
      dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
      dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
    (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
      byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off) :
    CompleteRewardDbInv authPda (L.bid bidRecKey) d := by
  have epPrefix := fun off h => epochFrame off (Or.inl h)
  have epWord := prefixWord epKey 64 epPrefix
  have epId := epWord EpochOff.epochId (by decide)
  have oldActive := inv.epochs.active epKey active
  have oldTopup (m : bidRecKey ∈ L.activeReceipts) := (inv.receipts.active epKey active bidRecKey).mp m
  have binding := binding_rebuild inv.accounting.binding owners L.activeEpoch? (L.bid bidRecKey).activeReceipts
    L.settledEpochs inv.accounting.binding.activeOwner inv.accounting.binding.settledOwner
    (fun rc member => by
      by_cases tracked : bidRecKey ∈ L.activeReceipts
      · simp only [RewardDbLayout.bid, ite_eq_left tracked] at member
        exact inv.accounting.binding.receiptOwner rc
          ((List.mem_append.mp member).elim (List.mem_append_left _) (List.mem_append_right _))
      · simp only [RewardDbLayout.bid, ite_eq_right tracked, List.mem_append, List.mem_cons] at member
        rcases member with (rfl | m) | m
        · exact freshOwner tracked
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_left _ m)
        · exact inv.accounting.binding.receiptOwner rc (List.mem_append_right _ m))
    (fun _ _ => by rw [cfgFrame])
  have newRec : RewardReceiptBound (L.bid bidRecKey) d bidRecKey epKey (dbWord c epKey EpochOff.epochId) := by
    refine ⟨binding.receiptOwner bidRecKey ?_, ?_⟩
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [RewardDbLayout.receipts, RewardDbLayout.bid, List.mem_append, ite_eq_left member]
        exact Or.inl member
      · simp only [RewardDbLayout.receipts, RewardDbLayout.bid, List.mem_append, ite_eq_right member,
          List.mem_cons, true_or]
    · by_cases member : bidRecKey ∈ L.activeReceipts
      · have fr := topupFrame member
        have old := oldTopup member
        exact ⟨(congrArg UInt64.toUInt32 (prefixWord bidRecKey 112 fr _ (by decide))).trans old.2.1,
          (prefixPubkey bidRecKey 112 fr _ (by decide) (by decide)).trans old.2.2.1,
          (prefixPubkey bidRecKey 112 fr _ (by decide) (by decide)).trans old.2.2.2.1,
          (prefixWord bidRecKey 112 fr _ (by decide)).trans old.2.2.2.2⟩
      · exact freshFields member
  have oldOther ep (diff : ep ≠ epKey) epId (h : RewardReceiptBound L c bidRecKey ep epId) : False :=
    receiptCase.elim (fun f => (by decide : (0 : UInt32) ≠ MAGIC_BID) (f.1.symm.trans h.2.1))
      (fun m => diff (h.2.2.2.1.symm.trans (oldTopup m).2.2.2.1))
  have newOther ep (diff : ep ≠ epKey) epId (h : RewardReceiptBound (L.bid bidRecKey) d bidRecKey ep epId) : False :=
    diff (h.2.2.2.1.symm.trans newRec.2.2.2.1)
  have receipt rc ep epId (diff : rc ≠ bidRecKey) :
      RewardReceiptBound (L.bid bidRecKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases epoch : rc = epKey
    · exact epoch ▸ receiptBound_iff_of_badMagic (not_magic_bid oldActive.2.1)
        (not_magic_bid ((congrArg UInt64.toUInt32 (epWord EpochOff.magic (by decide))).trans oldActive.2.1))
    by_cases token : rc = bidderTokKey ∨ rc = L.targetEscrowKey
    · exact receiptBound_iff_of_foreign rfl (owners _) (token.elim (· ▸ bidderForeign) (· ▸ inv.vault_owners.2))
    exact receiptBound_iff_of_data rfl rfl (owners _)
      (footprint rc epoch diff (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have settledDiff (p : Pubkey × List Pubkey) (m : p ∈ L.settledEpochs) : p.1 ≠ epKey :=
    fun same => oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, m, same⟩)
  have settledRec (p : Pubkey × List Pubkey) (m : p ∈ L.settledEpochs) : bidRecKey ∉ p.2 :=
    fun tracked => oldOther p.1 (settledDiff p m) _ ((inv.receipts.settled p m).2 _ |>.mp tracked)
  have settledData (p : Pubkey × List Pubkey) (m : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    let old := inv.epochs.settled p m
    footprint p.1 (settledDiff p m)
      (fun same => receiptCase.elim
        (fun f => (by decide : (0 : UInt32) ≠ MAGIC_EPOCH) (f.1.symm.trans (same ▸ old.2.1)))
        (fun tr => (by decide : MAGIC_BID ≠ MAGIC_EPOCH) ((oldTopup tr).2.1.symm.trans (same ▸ old.2.1))))
      (fun same => bidderForeign (same ▸ old.1)) (inv.accounting.binding.not_vault old.1).2
  have shape : RewardDbShape (L.bid bidRecKey) := by
    refine ⟨inv.accounting.epochDistinct, ?_, fun h => nomatch (active.symm.trans h)⟩
    by_cases member : bidRecKey ∈ L.activeReceipts
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_left member] using inv.accounting.receiptDistinct
    · have absent : bidRecKey ∉ L.receipts := by
        simp only [RewardDbLayout.receipts, List.mem_append, not_or]
        exact ⟨member, fun h => Exists.elim (List.mem_flatMap.mp h) fun p ⟨hp, tr⟩ => settledRec p hp tr⟩
      simpa only [RewardDbLayout.receipts, RewardDbLayout.bid, ite_eq_right member, List.cons_append, List.nodup_cons]
        using And.intro absent inv.accounting.receiptDistinct
  have branch : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0) ↔ bidRecKey ∉ L.activeReceipts :=
    ⟨fun blank m => (by decide : (0 : UInt32) ≠ MAGIC_BID) (blank.symm.trans (oldTopup m).2.1),
      fun absent => receiptCase.elim And.left (fun m => (absent m).elim)⟩
  have compiled : FullCompiledRewardStep (L.atViews view) (tx.serialize L c) ((L.bid bidRecKey).atViews view) post := by
    have step := FullCompiledRewardStep.bid inputs run
    have layout : { L.atViews view with
        activeReceipts := bidNextReceipts (tx.serialize L c) (L.atViews view) (view bidRecKey) } =
        (L.bid bidRecKey).atViews view := by
      unfold bidNextReceipts
      rw [receiptRead]
      by_cases member : bidRecKey ∈ L.activeReceipts
      · simp only [branch, member, not_true_eq_false, ite_false,
          RewardDbLayout.bid, ite_eq_left, RewardDbLayout.atViews]
      · simp only [branch, member, not_false_eq_true, ite_true, RewardDbLayout.bid, ite_false,
          RewardDbLayout.atViews, List.map_cons]
    rwa [layout] at step
  have accounting : RewardDbInv (L.bid bidRecKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbTxn.compiled_preserves_inv inv.accounting before compiled after shape binding
  refine ⟨accounting, ⟨?_, ?_, (fun h => nomatch (active.symm.trans h)), ?_, ?_, ?_⟩,
    ⟨by simpa only [RewardDbLayout.bid, dbWord, cfgFrame] using inv.epochs.cfgMagic,
      ?_, ?_, inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody L.activeEpoch? (L.bid bidRecKey).activeReceipts L.settledEpochs (owners _)
      (fun _ _ => by rw [cfgFrame]) (fun _ _ => by rw [quoteFrame]) targetFrame⟩
  · intro ep ha rc
    cases Option.some.inj (active.symm.trans ha)
    rw [epId]
    by_cases same : rc = bidRecKey
    · subst rc
      refine ⟨fun _ => newRec, fun _ => ?_⟩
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
      exact iff_of_false (settledRec p member) (newOther p.1 (settledDiff p member) _)
    · rw [receipt rc p.1 _ same]
      exact (inv.receipts.settled p member).2 rc
  · exact fun p m rc epId h => (by
      by_cases same : rc = bidRecKey
      · exact (newOther p.1 (settledDiff p m) epId (same ▸ h)).elim
      · exact inv.receipts.settledComplete p m rc epId ((receipt rc p.1 epId same).mp h))
  · exact fun ep inactive untracked rc epId h => (by
      by_cases same : rc = bidRecKey
      · exact (newOther ep (fun eq => inactive (eq ▸ active)) epId (same ▸ h)).elim
      · exact inv.receipts.untracked ep inactive untracked rc epId ((receipt rc ep epId same).mp h))
  · intro ep ha
    cases Option.some.inj (active.symm.trans ha)
    exact ⟨(owners _).trans oldActive.1, (congrArg UInt64.toUInt32 (epWord _ (by decide))).trans oldActive.2.1,
      (prefixPubkey epKey 64 epPrefix _ (by decide) (by decide)).trans oldActive.2.2.1,
      (epochFrame 4 (by decide)).trans oldActive.2.2.2.1, oldActive.2.2.2.2.1,
      by simpa only [RewardDbLayout.bid, dbPubkey, dbWord, cfgFrame] using oldActive.2.2.2.2.2⟩
  · exact fun p m => by simpa only [RewardDbLayout.bid, dbWord, dbPubkey, dbByte, settledData p m, owners]
      using inv.epochs.settled p m

end Percolator.Verify.AbstractRewardAccountOpBid

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountOpBid."
