import Percolator.Verify.AbstractRewardDbPres
/-! Two-tier invariant preservation for `op2` (`submitBid`) and `op3` (`settleEpoch`), plus row-splitting helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbPres2
open LeanSVM Input Verify MathSpecs Percolator RewardModule AbstractRewardAccountDb
open AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardAccountOpStart AbstractRewardTraceInv AbstractRewardDbWorld AbstractRewardDbPres
theorem nodup_drop_mid {α : Type} [DecidableEq α] {p q : List α} {r : α} (h : (p ++ r :: q).Nodup) : (p ++ q).Nodup :=
  h.sublist (List.Sublist.append (List.Sublist.refl p) (List.Sublist.cons r (List.Sublist.refl q)))
theorem mem_split_ne_r {α : Type} {p q : List α} {r k : α} (h : (p ++ r :: q).Nodup) (hk : k ∈ p ++ q) :
    k ≠ r := fun hkr => by
  rw [hkr] at hk
  rw [List.nodup_append, List.nodup_cons] at h
  exact (List.mem_append.mp hk).elim (fun h1 => h.2.2 r h1 r (List.mem_cons_self ..) rfl) h.2.1.1
theorem cut_fst_eq (L : RewardDbLayout) (e r : Pubkey) (b f : Rows) (p q : List Pubkey) (sp : Split L e r b f p q) :
    (cut L e b f p q).settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst := by
  simp only [cut, sp, List.map_append, List.map_cons]
theorem magic_eq_of_bytes4 {c d : AccountDb} {k : Pubkey}
    (h : ∀ i, i < 4 → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i) : magic d k = magic c k :=
  AbstractRewardAccountOpStart.magic_eq_of_bytes4 k h
theorem op2_preserves {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (act : L.activeEpoch? = some e)
    (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r) : CompleteRewardDbInv a (L.bid r) d := by
  obtain ⟨hPreRc, hRcD, n, _, hBalD, hTotD, hAmtD⟩ := obs
  have hAct := inv.epochs.active e act
  have hNeC := ne_of_magic_ne inv.epochs.cfgMagic hAct.2.1 (by decide)
  have ⟨hReC, hReE⟩ : r ≠ L.cfgKey ∧ r ≠ e := hPreRc.elim
    (fun h0 => ⟨ne_of_magic_ne h0 inv.epochs.cfgMagic (by decide), ne_of_magic_ne h0 hAct.2.1 (by decide)⟩)
    (fun hB => ⟨ne_of_magic_ne hB.2.1 inv.epochs.cfgMagic (by decide), ne_of_magic_ne hB.2.1 hAct.2.1 (by decide)⟩)
  have hReV := inv.accounting.binding.not_vault ((fr.owner r).symm.trans hRcD.1)
  have hCfgW (o : UInt64) := edits_cfg_word inv fr hNeC.symm (fun _ => hReC)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (off := o)
  have hCfgPk (o : UInt64) (hnw : o.toNat + 32 < 2 ^ 64) := edits_cfg_pk inv fr hNeC.symm (fun _ => hReC)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hnw (off := o)
  have hEpByte (i : Nat) (hi : i < 64 ∨ 72 ≤ i) := edits_ep_byte inv fr hAct.1 hNeC.symm (fun _ => hReE)
    i (by decide) (fun _ => hi) (fun h => by cases h) (fun h => by cases h)
  have hEpWord (o : UInt64) (hf : o.toNat + 8 ≤ 64 ∨ 72 ≤ o.toNat) := edits_ep_word inv fr hAct.1 hNeC.symm
    (fun _ => hReE) (by decide) (fun _ => hf) (fun h => by cases h) (fun h => by cases h) (o := o)
  have hRMemIff : r ∈ L.activeReceipts ↔ magic c r ≠ 0 :=
    ⟨fun hr => by
      change (dbWord c r BidOff.magic).toUInt32 ≠ 0
      rw [((inv.receipts.active e act r).mp hr).2.1]
      decide,
     fun hne => (inv.receipts.active e act r).mpr (hPreRc.resolve_left hne)⟩
  have hAmtSum : ((if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts).map (amt d)).sum =
      (L.activeReceipts.map (amt c)).sum + n := by
    apply bidSum (List.nodup_append.mp inv.accounting.receiptDistinct).1 n
    · intro k hk hkr
      have hB := (inv.receipts.active e act k).mp hk
      simp only [amt, N, dbWord, edits_other_same inv fr hB.1 (ne_of_magic_ne hB.2.1 inv.epochs.cfgMagic (by decide))
        (ne_of_magic_ne hB.2.1 hAct.2.1 (by decide)) (fun _ => hkr)]
    · by_cases hr : r ∈ L.activeReceipts
      · rw [ite_eq_left hr, ite_eq_right (hRMemIff.mp hr)] at *
        exact hAmtD
      · have h0 : magic c r = 0 := Classical.byContradiction fun hne => hr (hRMemIff.mpr hne)
        rw [ite_eq_right hr]
        rw [ite_eq_left h0] at hAmtD
        exact hAmtD
  have hRNotSet : ∀ p ∈ L.settledEpochs, p.1 ≠ r ∧ r ∉ p.2 := fun p hp =>
    have hPm := (inv.epochs.settled p hp).2.1
    ⟨hPreRc.elim (fun h0 => ne_of_magic_ne hPm h0 (by decide)) (fun hB => ne_of_magic_ne hPm hB.2.1 (by decide)),
      fun hm => hPreRc.elim (fun h0 => absurd (((inv.receipts.settled p hp).2 r).mp hm |>.2.1 ▸ h0 : MAGIC_BID = 0)
        (by decide))
        fun hB2 => hAct.2.2.2.2.1
          (((recUniq hB2).mp (((inv.receipts.settled p hp).2 r).mp hm)).1 ▸ List.mem_map_of_mem hp)⟩
  have hSetSame (p) (hp : p ∈ L.settledEpochs) := edits_row_same inv fr hAct.2.1 p hp
    (fun hEq => hAct.2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hp)) (fun _ => (hRNotSet p hp).1) (fun _ => (hRNotSet p hp).2)
  obtain ⟨hEpEq, hLiab⟩ := rows_eq_of_data hSetSame
  have hNotNone : (L.bid r).activeEpoch? ≠ none := (act ▸ Option.some_ne_none e : L.activeEpoch? ≠ none)
  have hRIn : r ∈ (L.bid r).activeReceipts := if hr : r ∈ L.activeReceipts then
      (show (L.bid r).activeReceipts = L.activeReceipts from ite_eq_left hr).symm ▸ hr
    else (show (L.bid r).activeReceipts = r :: L.activeReceipts from ite_eq_right hr).symm ▸ List.mem_cons_self ..
  have hQV : bal d L.quoteVaultKey = bal c L.quoteVaultKey :=
    edits_qv_same inv fr hAct.1 ⟨by decide, by decide⟩ (fun _ => hReV.1)
  have hBidMem (k : Pubkey) (hk : k ≠ r) : k ∈ (L.bid r).activeReceipts ↔ k ∈ L.activeReceipts :=
    if hr : r ∈ L.activeReceipts then by rw [RewardDbLayout.bid, ite_eq_left hr]
    else by
      rw [RewardDbLayout.bid, ite_eq_right hr, List.mem_cons]
      exact ⟨fun h1 => h1.resolve_left hk, Or.inr⟩
  have hBind := binding_of_own (L.bid r) inv fr.owner rfl rfl rfl rfl inv.accounting.binding.activeOwner
    inv.accounting.binding.settledOwner (fun k hk => (List.mem_append.mp hk).elim
      (fun hkA => if hkr : k = r then hkr ▸ hRcD.1
        else (fr.owner _).trans
          (inv.accounting.binding.receiptOwner k (List.mem_append_left _ ((hBidMem k hkr).mp hkA))))
      fun hkS => (fr.owner _).trans (inv.accounting.binding.receiptOwner k (List.mem_append_right _ hkS)))
    (hCfgPk RewOff.quoteVault (by decide)) (hCfgPk RewOff.targetEscrow (by decide))
  have hOld := inv.accounting.activeAccounting e act
  have hOldP : L.liability c ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat := inv.accounting.pendingBacking
  unfold RewardDbLayout.liability RewardDbLayout.epochs at hOldP
  have hAcc : RewardDbInv (L.bid r) d :=
    ⟨(by change A L d + R L d + P L d ≤ bal d L.quoteVaultKey
         unfold A R P N
         rw [hCfgW, hCfgW, hCfgW, hQV]
         exact inv.accounting.quoteBacking),
      fun ep' hep => Option.some.inj (hep.symm.trans act) ▸
        (by change (E d e).totalBids ≤ bal d L.targetEscrowKey
            rw [hTotD, hBalD]
            exact Nat.add_le_add_right (inv.accounting.targetBacking e act) n),
      fun ep' hep => Option.some.inj (hep.symm.trans act) ▸
        (by change byteArrayRead (dbData d e) 4 = 0
            rw [hEpByte 4 (Or.inl (by decide))]
            exact inv.accounting.activeOpen e act),
      fun ep' hep => Option.some.inj (hep.symm.trans act) ▸
        ⟨(congrArg UInt64.toNat (hEpWord EpochOff.quotePot (Or.inl (by decide)))).trans
            (hOld.1.trans (congrArg UInt64.toNat (hCfgW RewOff.activeQuote)).symm),
          (congrArg UInt64.toNat (hEpWord EpochOff.claimedBids (Or.inr (by decide)))).trans hOld.2.1,
          (congrArg UInt64.toNat (hEpWord EpochOff.claimedQuote (Or.inr (by decide)))).trans hOld.2.2.1,
          (by change ((if r ∈ L.activeReceipts then L.activeReceipts else r :: L.activeReceipts).map (amt d)).sum =
                (E d e).totalBids
              have hSumOld : (L.activeReceipts.map (amt c)).sum = (E c e).totalBids := hOld.2.2.2
              rw [hAmtSum, hTotD, hSumOld])⟩,
      fun h => absurd h hNotNone, fun p hp => (hEpEq p hp).1 ▸ (hEpEq p hp).2 ▸ inv.accounting.epochs p hp,
      (by change (L.bid r).liability d ≤ P L d
          unfold P N RewardDbLayout.liability RewardDbLayout.epochs
          simp only [RewardDbLayout.bid, List.map_map] at hOldP ⊢
          rw [hLiab, hCfgW]
          exact hOldP),
      inv.accounting.epochDistinct,
      (by unfold RewardDbLayout.receipts RewardDbLayout.bid
          by_cases hr : r ∈ L.activeReceipts
          · exact (ite_eq_left hr).symm ▸ inv.accounting.receiptDistinct
          · rw [ite_eq_right hr, List.cons_append, List.nodup_cons]
            exact ⟨fun hm => (List.mem_append.mp hm).elim hr
                (fun h2 => (List.mem_flatMap.mp h2).elim fun p hp => (hRNotSet p hp.1).2 hp.2),
              inv.accounting.receiptDistinct⟩),
      fun h => absurd h hNotNone, hBind⟩
  have hEpM := magic_of_word (hEpWord EpochOff.magic (Or.inl (by decide))) hAct.2.1
  have hCfgM := magic_of_word (hCfgW RewOff.magic) inv.epochs.cfgMagic
  have hRE (k x) (hr : k ≠ r) (j) : RewardReceiptBound (L.bid r) d k x j ↔ RewardReceiptBound L c k x j :=
    edits_receipt_same inv fr rfl rfl hCfgM hAct.2.1 hEpM (fun _ => hr) j
  have hRec : RewardReceiptExact (L.bid r) d :=
    ⟨fun ep' hep k => by
      cases Option.some.inj (hep.symm.trans act)
      rw [hEpWord EpochOff.epochId (Or.inl (by decide))]
      exact if hkr : k = r then hkr.symm ▸ ⟨fun _ => hRcD, fun _ => hRIn⟩
        else by rw [hBidMem k hkr, hRE k e hkr, ← inv.receipts.active e act k],
    fun ep' hep k j hB => by
      cases Option.some.inj (hep.symm.trans act)
      exact if hkr : k = r then hkr.symm ▸ hRIn
        else (hBidMem k hkr).mpr (inv.receipts.activeComplete e act k j ((hRE k e hkr j).mp hB)),
    fun h => absurd h hNotNone,
    fun p hp => ⟨(inv.receipts.settled p hp).1, fun k => by
      simp only [dbWord, (hSetSame p hp).1]
      exact if hkr : k = r then hkr.symm ▸ ⟨fun hm => absurd hm (hRNotSet p hp).2,
          fun hB => absurd (((recUniq hRcD).mp hB).1 ▸ List.mem_map_of_mem hp) hAct.2.2.2.2.1⟩
        else ((inv.receipts.settled p hp).2 k).trans (hRE k p.1 hkr _).symm⟩,
    fun p hp k j hB => if hkr : k = r then
        absurd (((recUniq hRcD).mp (hkr ▸ hB)).1 ▸ List.mem_map_of_mem hp) hAct.2.2.2.2.1
      else inv.receipts.settledComplete p hp k j ((hRE k p.1 hkr j).mp hB),
    fun ep' hNeA hNotS k j hB => if hkr : k = r then hNeA (((recUniq hRcD).mp (hkr ▸ hB)).1 ▸ act)
      else inv.receipts.untracked ep' hNeA hNotS k j ((hRE k ep' hkr j).mp hB)⟩
  have hEps : RewardEpochBinding (L.bid r) d :=
    ⟨hCfgM, fun ep' hep => Option.some.inj (hep.symm.trans act) ▸ ⟨(fr.owner _).trans hAct.1, hEpM,
      (dbPubkey_congr (hEpWord _ (Or.inl (by decide))) (hEpWord _ (Or.inl (by decide)))
        (hEpWord _ (Or.inl (by decide))) (hEpWord _ (Or.inl (by decide)))).trans hAct.2.2.1,
      (hEpByte 4 (Or.inl (by decide)) : dbByte d e EpochOff.settled = dbByte c e EpochOff.settled).trans hAct.2.2.2.1,
      hAct.2.2.2.2.1, (hCfgPk RewOff.activeEpochAcc (by decide)).trans hAct.2.2.2.2.2⟩,
      fun p hp => settled_ep_of_data (fr.owner _) (hSetSame p hp).1 rfl rfl (inv.epochs.settled p hp),
      inv.epochs.settledDistinct⟩
  exact ⟨hAcc, hRec, hEps, edits_custody inv fr L.activeEpoch? (L.bid r).activeReceipts L.settledEpochs
    hNeC (fun _ => hReC.symm) hAct.1 (fun _ => ⟨hReV.1, hReV.2⟩)⟩
theorem op3_preserves {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (act : L.activeEpoch? = some e)
    (fr : Frame c d (edits L c 3 e e)) (obs : D3 L c d e) : CompleteRewardDbInv a (L.settle e) d := by
  obtain ⟨hSettD, hQpD, hActD, hRD, hPD, hQVD⟩ := obs
  have hAct := inv.epochs.active e act
  have hNeC := ne_of_magic_ne inv.epochs.cfgMagic hAct.2.1 (by decide)
  have hCfgW (o : UInt64) (hf : o.toNat + 8 ≤ 344) := edits_cfg_word inv fr hNeC.symm (absurd · ne24_3)
    (fun h => by cases h) (fun _ => hf) (fun h => by cases h) (off := o)
  have hCfgPk (o : UInt64) (hf : o.toNat + 32 ≤ 344) := edits_cfg_pk inv fr hNeC.symm (absurd · ne24_3)
    (fun h => by cases h) (fun _ => hf) (fun h => by cases h) (by omega) (off := o)
  have hEpByte (i : Nat) (hi : i ≠ 4 ∧ (i < 72 ∨ 80 ≤ i)) := edits_ep_byte inv fr hAct.1 hNeC.symm
    (absurd · ne24_3) i (by decide) (fun h => by cases h) (fun _ => hi) (fun h => by cases h)
  have hEpWord (o : UInt64) (hf : (8 ≤ o.toNat ∧ o.toNat + 8 ≤ 72) ∨ 80 ≤ o.toNat) := edits_ep_word inv fr hAct.1
    hNeC.symm (absurd · ne24_3) (by decide) (fun h => by cases h) (fun _ => hf) (fun h => by cases h) (o := o)
  have hActRcSame (k : Pubkey) (hk : k ∈ L.activeReceipts) : dbData d k = dbData c k :=
    let hB := (inv.receipts.active e act k).mp hk
    edits_other_same inv fr hB.1 (ne_of_magic_ne hB.2.1 inv.epochs.cfgMagic (by decide))
      (ne_of_magic_ne hB.2.1 hAct.2.1 (by decide)) (absurd · ne24_3)
  have hHeadEq : dbEpoch d e L.activeReceipts = { dbEpoch c e L.activeReceipts with
        quotePaid := epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids } := by
    unfold dbEpoch
    have hQp : (dbWord d e EpochOff.quotePaid).toNat =
        epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := hQpD
    rw [hEpWord EpochOff.quotePot (Or.inl (by decide)), hEpWord EpochOff.totalBids (Or.inl (by decide)),
      hEpWord EpochOff.virtBids (Or.inl (by decide)), hEpWord EpochOff.claimedBids (Or.inr (by decide)),
      hEpWord EpochOff.claimedQuote (Or.inr (by decide)), hQp]
    exact congrArg _ (List.map_congr_left fun k hk => by simp only [dbWord, hActRcSame k hk])
  have hSetSame (p) (hp : p ∈ L.settledEpochs) := edits_row_same inv fr hAct.2.1 p hp
    (fun hEq => hAct.2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hp)) (absurd · ne24_3) (absurd · ne24_3)
  obtain ⟨hEpEq, hLiab⟩ := rows_eq_of_data hSetSame
  have hOldAct := inv.accounting.activeAccounting e act
  have hBind := binding_of_own (L.settle e) inv fr.owner rfl rfl rfl rfl (fun _ h => by cases h)
    (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hAct.1) (inv.accounting.binding.settledOwner p))
    (fun k hk => by
      unfold RewardDbLayout.receipts RewardDbLayout.settle at hk
      simp only [List.nil_append, List.flatMap_cons, List.mem_append] at hk
      exact (fr.owner _).trans (inv.accounting.binding.receiptOwner k (hk.elim (List.mem_append_left _)
        (List.mem_append_right _))))
    (hCfgPk RewOff.quoteVault (by decide)) (hCfgPk RewOff.targetEscrow (by decide))
  have hQpLe : epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids ≤ (E c e).quotePot := by
    unfold epochQuotePaidNat batchPayoutNat
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_of_le_mul (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hOldP : L.liability c ≤ P L c := inv.accounting.pendingBacking
  unfold RewardDbLayout.liability RewardDbLayout.epochs at hOldP
  simp only [List.map_map] at hOldP
  have hAcc : RewardDbInv (L.settle e) d := by
    refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => UInt64.toNat_inj.mp hActD, fun p hp => (List.mem_cons.mp hp).elim
        (fun h => h ▸ ⟨hHeadEq ▸ settleRow hOldAct.2.1 hOldAct.2.2.1 hOldAct.2.2.2, hSettD⟩)
        (fun hp' => (hEpEq p hp').1 ▸ (hEpEq p hp').2 ▸ inv.accounting.epochs p hp'), ?_,
      (by simpa only [RewardDbLayout.settle, Option.toList_none, List.nil_append, List.map_cons, List.nodup_cons]
        using And.intro hAct.2.2.2.2.1 inv.epochs.settledDistinct),
      (by simpa only [RewardDbLayout.receipts, RewardDbLayout.settle, List.nil_append, List.flatMap_cons]
        using inv.accounting.receiptDistinct), fun _ => rfl, hBind⟩
    · have hOldQ : A L c + R L c + P L c ≤ bal c L.quoteVaultKey := inv.accounting.quoteBacking
      have hPotEq : (E c e).quotePot = A L c := hOldAct.1
      change A L d + R L d + P L d ≤ bal d L.quoteVaultKey
      rw [hActD, hRD, hPD]
      omega
    · have hRem : (dbEpoch d e L.activeReceipts).remaining =
          epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids := by
        rw [hHeadEq]
        change epochQuotePaidNat (E c e).quotePot (E c e).totalBids (E c e).virtBids -
          (dbEpoch c e L.activeReceipts).claimedQuote = _
        rw [hOldAct.2.2.1]
        exact Nat.sub_zero _
      change (L.settle e).liability d ≤ P L d
      unfold RewardDbLayout.liability RewardDbLayout.epochs
      simp only [RewardDbLayout.settle, List.map_cons, List.sum_cons, List.map_map]
      omega
  have hCfgM := magic_of_word (hCfgW RewOff.magic (by decide)) inv.epochs.cfgMagic
  have hEpM := (magic_eq_of_bytes4 fun i hi => hEpByte i ⟨by omega, Or.inl (by omega)⟩).trans hAct.2.1
  have hR (k x j) : RewardReceiptBound (L.settle e) d k x j ↔ RewardReceiptBound L c k x j :=
    edits_receipt_same inv fr rfl rfl hCfgM hAct.2.1 hEpM (absurd · ne24_3) j
  have hRec : RewardReceiptExact (L.settle e) d :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun _ => rfl,
    fun p hp => (List.mem_cons.mp hp).elim
      (fun h => h ▸ ⟨(List.nodup_append.mp inv.accounting.receiptDistinct).1, fun k => by
        rw [hR, hEpWord EpochOff.epochId (Or.inl (by decide))]
        exact inv.receipts.active e act k⟩)
      (fun hp' => ⟨(inv.receipts.settled p hp').1, fun k => by
        simp only [dbWord, (hSetSame p hp').1, hR]
        exact (inv.receipts.settled p hp').2 k⟩),
    fun p hp k j hB => (List.mem_cons.mp hp).elim
      (fun h => by
        subst h
        exact inv.receipts.activeComplete e act k j ((hR k e j).mp hB))
      (fun hp' => inv.receipts.settledComplete p hp' k j ((hR k p.1 j).mp hB)),
    fun ep' _ hNotS k j hB => inv.receipts.untracked ep'
      (fun h => hNotS ((Option.some.inj (act.symm.trans h)) ▸ List.mem_cons_self ..))
      (fun hm => hNotS (List.mem_cons_of_mem e hm)) k j ((hR k ep' j).mp hB)⟩
  have hEps : RewardEpochBinding (L.settle e) d :=
    ⟨hCfgM, (fun _ h => by cases h), fun p hp => (List.mem_cons.mp hp).elim
      (fun h => h ▸ ⟨(fr.owner _).trans hAct.1, hEpM,
        (dbPubkey_congr (hEpWord _ (Or.inl (by decide))) (hEpWord _ (Or.inl (by decide)))
          (hEpWord _ (Or.inl (by decide))) (hEpWord _ (Or.inl (by decide)))).trans hAct.2.2.1,
        hSettD.symm ▸ (by decide : (1 : UInt8) ≠ 0)⟩)
      (fun hp' => settled_ep_of_data (fr.owner _) (hSetSame p hp').1 rfl rfl (inv.epochs.settled p hp')),
      List.nodup_cons.mpr ⟨hAct.2.2.2.2.1, inv.epochs.settledDistinct⟩⟩
  exact ⟨hAcc, hRec, hEps, edits_custody inv fr none [] ((e, L.activeReceipts) :: L.settledEpochs)
    hNeC (absurd · ne24_3) hAct.1 (absurd · ne24_3)⟩
end Percolator.Verify.AbstractRewardDbPres2
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbPres2."
