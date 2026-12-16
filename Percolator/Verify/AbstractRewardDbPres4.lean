import Percolator.Verify.AbstractRewardDbPres2
/-! Two-tier invariant preservation for `op4` (`claimQuote`) and `AbstractRewardStep.preserves_inv`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbPres4
open LeanSVM Input Verify MathSpecs Percolator RewardModule AbstractRewardAccountDb
open AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardTraceInv AbstractRewardDbWorld AbstractRewardDbPres AbstractRewardDbPres2
private theorem cut_rec_sub (L : RewardDbLayout) (e r : Pubkey) (b f : Rows) (p q : List Pubkey)
    (sp : Split L e r b f p q) : (cut L e b f p q).receipts.Sublist L.receipts := by
  unfold RewardDbLayout.receipts cut
  rw [sp]
  simp only [List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.append_left (List.Sublist.append_left
    (List.Sublist.append_right (List.Sublist.append_left (List.sublist_cons_self r q) p) _) _) _
theorem op4_preserves {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (sp : Split L e r b f p q) (fr : Frame c d (edits L c 4 e r))
    (obs : D4 L c d e r) : CompleteRewardDbInv a (cut L e b f p q) d := by
  obtain ⟨hMgR, hCbD, hCqD, hPendD, _, _, _⟩ := obs
  have hRowMem : (e, p ++ r :: q) ∈ L.settledEpochs := sp ▸ List.mem_append_right _ (List.mem_cons_self ..)
  have hSet := inv.epochs.settled _ hRowMem
  have hRecR : RewardReceiptBound L c r e (dbWord c e EpochOff.epochId) :=
    ((inv.receipts.settled _ hRowMem).2 r).mp (List.mem_append_right _ (List.mem_cons_self ..))
  have hNeCE : e ≠ L.cfgKey := ne_of_magic_ne hSet.2.1 inv.epochs.cfgMagic (by decide)
  have hNeCR : r ≠ L.cfgKey := ne_of_magic_ne hRecR.2.1 inv.epochs.cfgMagic (by decide)
  have hNeER : r ≠ e := ne_of_magic_ne hRecR.2.1 hSet.2.1 (by decide)
  have hReV := inv.accounting.binding.not_vault hRecR.1
  have hFstEq := cut_fst_eq L e r b f p q sp
  have hRowNd := (inv.receipts.settled _ hRowMem).1
  have hNoEBf : ∀ row ∈ b ++ f, row.1 ≠ e := fun row hm hEq => by
    have hd := inv.epochs.settledDistinct
    rw [sp, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hd
    exact (List.mem_append.mp hm).elim (fun hb => hd.2.2 row.1 (List.mem_map_of_mem hb) e (List.mem_cons_self ..) hEq)
      (fun hf => hd.2.1.1 (hEq ▸ List.mem_map.mpr ⟨row, hf, rfl⟩))
  have hInOld (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) : row ∈ L.settledEpochs := sp ▸
    (List.mem_append.mp hm).elim (List.mem_append_left _)
      (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2))
  have hOtherRow (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :=
    edits_row_same inv fr hSet.2.1 row (hInOld row hm) (hNoEBf row hm)
      (fun _ => ne_of_magic_ne (inv.epochs.settled row (hInOld row hm)).2.1 hRecR.2.1 (by decide))
      fun _ hr => hNoEBf row hm ((recUniq hRecR).mp (((inv.receipts.settled row (hInOld row hm)).2 r).mp hr)).1
  obtain ⟨hEpBF, hSumBF⟩ := rows_eq_of_data hOtherRow
  have hCfgW (o : UInt64) (hf : o.toNat + 8 ≤ 368 ∨ 384 ≤ o.toNat) :=
    edits_cfg_word inv fr hNeCE (fun _ => hNeCR) (fun h => by cases h) (fun h => by cases h) (fun _ => hf) (off := o)
  have hCfgPk (o : UInt64) (hf : o.toNat + 32 ≤ 368) := edits_cfg_pk inv fr hNeCE (fun _ => hNeCR)
    (fun h => by cases h) (fun h => by cases h) (fun _ => hf) (by omega) (off := o)
  have hEpByte (i : Nat) (hi : i < 96) := edits_ep_byte inv fr hSet.1 hNeCE (fun _ => hNeER) i
    (by decide) (fun h => by cases h) (fun h => by cases h) (fun _ => hi)
  have hEpWord (o : UInt64) (hf : o.toNat + 8 ≤ 96) := edits_ep_word inv fr hSet.1 hNeCE (fun _ => hNeER)
    (by decide) (fun h => by cases h) (fun h => by cases h) (fun _ => hf) (o := o)
  have hActQEq : A L d = A L c := congrArg UInt64.toNat (hCfgW RewOff.activeQuote (Or.inl (by decide)))
  have hActEpSame (aEp : Pubkey) (hAct : L.activeEpoch? = some aEp) :
      dbData d aEp = dbData c aEp ∧ ∀ k ∈ L.activeReceipts, dbData d k = dbData c k :=
    let hA := inv.epochs.active aEp hAct
    let hNeAE : aEp ≠ e := fun hEq => hA.2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hRowMem)
    ⟨edits_other_same inv fr hA.1 (ne_of_magic_ne hA.2.1 inv.epochs.cfgMagic (by decide)) hNeAE
      (fun _ => (ne_of_magic_ne hRecR.2.1 hA.2.1 (by decide)).symm),
     fun k hk => let hBk := (inv.receipts.active aEp hAct k).mp hk
       edits_other_same inv fr hBk.1 (ne_of_magic_ne hBk.2.1 inv.epochs.cfgMagic (by decide))
         (ne_of_magic_ne hBk.2.1 hSet.2.1 (by decide)) (fun _ hEq => hNeAE ((recUniq hRecR).mp (hEq ▸ hBk)).1)⟩
  have hSplitU : (dbEpoch c e (p ++ r :: q)).unclaimed = p.map (amt c) ++ amt c r :: q.map (amt c) := by simp [dbEpoch]
  have hChg := charge (inv.accounting.epochs _ hRowMem).1 (p.map (amt c)) (q.map (amt c)) (amt c r) hSplitU
  have hMidEq :
      dbEpoch d e (p ++ q) = (dbEpoch c e (p ++ r :: q)).close (amt c r) (p.map (amt c) ++ q.map (amt c)) := by
    have hMap : (p ++ q).map (amt d) = p.map (amt c) ++ q.map (amt c) :=
      (List.map_congr_left fun k hk => by
        have hBk := ((inv.receipts.settled _ hRowMem).2 k).mp ((List.mem_append.mp hk).elim
          (List.mem_append_left _) (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
        simp only [amt, N, dbWord,
          edits_other_same inv fr hBk.1 (ne_of_magic_ne hBk.2.1 inv.epochs.cfgMagic (by decide))
            (ne_of_magic_ne hBk.2.1 hSet.2.1 (by decide)) (fun _ => mem_split_ne_r hRowNd hk)]).trans
        (List.map_append ..)
    have hCb : (dbWord d e EpochOff.claimedBids).toNat = (E c e).claimedBids + amt c r := hCbD
    have hCq : (dbWord d e EpochOff.claimedQuote).toNat =
        ((dbEpoch c e (p ++ r :: q)).close (amt c r) (p.map (amt c) ++ q.map (amt c))).claimedQuote :=
      (hCqD : (dbWord d e EpochOff.claimedQuote).toNat = _).trans hChg.2.symm
    unfold dbEpoch Epoch.close
    dsimp only
    rw [hEpWord EpochOff.quotePot (by decide), hEpWord EpochOff.totalBids (by decide),
      hEpWord EpochOff.virtBids (by decide), hEpWord EpochOff.quotePaid (by decide), hCb, hCq, hMap]
    rfl
  have hMidInv :=
    hMidEq ▸ Epoch.close_inv (inv.accounting.epochs _ hRowMem).1 (p.map (amt c)) (q.map (amt c)) (amt c r) hSplitU
  have hBind := binding_of_own (cut L e b f p q) inv fr.owner rfl rfl rfl rfl inv.accounting.binding.activeOwner
    (fun row hr => (List.mem_append.mp hr).elim
      (fun h1 => inv.accounting.binding.settledOwner row (hInOld row (List.mem_append_left _ h1)))
      fun h2 => (List.mem_cons.mp h2).elim (fun eq => eq ▸ hSet.1)
        fun h3 => inv.accounting.binding.settledOwner row (hInOld row (List.mem_append_right _ h3)))
    (fun k hk => (fr.owner _).trans (inv.accounting.binding.receiptOwner k ((cut_rec_sub L e r b f p q sp).subset hk)))
    (hCfgPk RewOff.quoteVault (by decide)) (hCfgPk RewOff.targetEscrow (by decide))
  have hOldQ : A L c + R L c + P L c ≤ bal c L.quoteVaultKey := inv.accounting.quoteBacking
  have hSplitSum :
      (cut L e b f p q).liability d + (E c e).payout (amt c r) + dust (E c e) (amt c r) = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs cut
    rw [sp]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map] at hSumBF ⊢
    rw [hMidEq]
    have hC : ((dbEpoch c e (p ++ r :: q)).close (amt c r) (p.map (amt c) ++ q.map (amt c))).remaining +
        (E c e).payout (amt c r) + dust (E c e) (amt c r) = (dbEpoch c e (p ++ r :: q)).remaining := hChg.1
    omega
  have hOldP : L.liability c ≤ P L c := inv.accounting.pendingBacking
  have hAcc : RewardDbInv (cut L e b f p q) d := by
    refine ⟨(by
        change A L d + R L d + P L d ≤ bal d L.quoteVaultKey
        omega), fun aEp hAct => ?_,
      fun aEp hAct => (congrArg (byteArrayRead · EpochOff.settled.toNat)
        (hActEpSame aEp hAct).1 : dbByte d aEp EpochOff.settled = dbByte c aEp EpochOff.settled).trans
        (inv.accounting.activeOpen aEp hAct), fun aEp hAct => ?_,
      fun hN => UInt64.toNat_inj.mp (hActQEq.trans (congrArg UInt64.toNat (inv.accounting.inactive hN))),
      fun row hrow => (List.mem_append.mp hrow).elim
        (fun h1 => let hm := List.mem_append_left f h1
          (hEpBF row hm).1 ▸ (hEpBF row hm).2 ▸ inv.accounting.epochs row (hInOld row hm))
        fun h2 => (List.mem_cons.mp h2).elim (fun eq => eq ▸ ⟨hMidInv, (by
          change byteArrayRead (dbData d e) EpochOff.settled.toNat = 1
          rw [hEpByte EpochOff.settled.toNat (by decide)]
          exact (inv.accounting.epochs _ hRowMem).2)⟩)
          (fun h3 => let hm := List.mem_append_right b h3
            (hEpBF row hm).1 ▸ (hEpBF row hm).2 ▸ inv.accounting.epochs row (hInOld row hm)),
      (by
        change (cut L e b f p q).liability d ≤ P L d
        omega), (hFstEq.symm ▸ inv.accounting.epochDistinct :
        (L.activeEpoch?.toList ++ (cut L e b f p q).settledEpochs.map Prod.fst).Nodup),
      inv.accounting.receiptDistinct.sublist (cut_rec_sub L e r b f p q sp), inv.accounting.inactiveReceipts, hBind⟩
    · have hTb : (dbWord d aEp EpochOff.totalBids).toNat = (dbWord c aEp EpochOff.totalBids).toNat :=
        congrArg (fun x => (byteArrayReadU64 x EpochOff.totalBids.toNat).toNat) (hActEpSame aEp hAct).1
      have hOldT := inv.accounting.targetBacking aEp hAct
      dsimp only [cut] at hOldT ⊢
      change (dbWord d aEp EpochOff.totalBids).toNat ≤ bal d L.targetEscrowKey
      change (dbWord c aEp EpochOff.totalBids).toNat ≤ bal c L.targetEscrowKey at hOldT
      omega
    · obtain ⟨hE1, hE2⟩ := hActEpSame aEp hAct
      have hEq : dbEpoch d aEp L.activeReceipts = dbEpoch c aEp L.activeReceipts := by
        unfold dbEpoch
        simp only [dbWord, hE1]
        exact congrArg _ (List.map_congr_left fun k hk => by rw [hE2 k hk])
      dsimp only [cut]
      rw [hEq]
      exact ⟨(inv.accounting.activeAccounting aEp hAct).1.trans hActQEq.symm,
        (inv.accounting.activeAccounting aEp hAct).2⟩
  have hCfgM := magic_of_word (hCfgW RewOff.magic (Or.inl (by decide))) inv.epochs.cfgMagic
  have hEpM := magic_of_word (hEpWord EpochOff.magic (by decide)) hSet.2.1
  have hR (k x j) : RewardReceiptBound (cut L e b f p q) d k x j ↔ k ≠ r ∧ RewardReceiptBound L c k x j :=
    if hkr : k = r then by
      subst hkr
      exact ⟨fun h => False.elim ((by decide : MAGIC_CLOSED ≠ MAGIC_BID) (hMgR.symm.trans h.2.1)),
        fun h => False.elim (h.1 rfl)⟩
    else by
      rw [edits_receipt_same (L' := cut L e b f p q) inv fr rfl rfl hCfgM hSet.2.1 hEpM (fun _ => hkr) j]
      exact ⟨fun h => ⟨hkr, h⟩, fun h => h.2⟩
  have hRowSett (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) : row.2.Nodup ∧ ∀ k,
      k ∈ row.2 ↔ RewardReceiptBound (cut L e b f p q) d k row.1 (dbWord d row.1 EpochOff.epochId) := by
    have hId : dbWord d row.1 EpochOff.epochId = dbWord c row.1 EpochOff.epochId := by
      simp only [dbWord, (hOtherRow row hm).1]
    refine ⟨(inv.receipts.settled row (hInOld row hm)).1, fun k => ?_⟩
    rw [hR, hId, ← (inv.receipts.settled row (hInOld row hm)).2 k]
    exact ⟨fun hk => ⟨fun hEq => hNoEBf row hm
        ((recUniq hRecR).mp (hEq ▸ ((inv.receipts.settled row (hInOld row hm)).2 k).mp hk)).1, hk⟩, (·.2)⟩
  have hRec : RewardReceiptExact (cut L e b f p q) d :=
    ⟨fun aEp hAct k => by
      have hId : dbWord d aEp EpochOff.epochId = dbWord c aEp EpochOff.epochId := by
        simp only [dbWord, (hActEpSame aEp hAct).1]
      rw [hR, hId, ← inv.receipts.active aEp hAct k]
      have hNeAE : aEp ≠ e := fun hEq => (inv.epochs.active aEp hAct).2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hRowMem)
      exact ⟨fun hk => ⟨fun hEq => hNeAE
        ((recUniq hRecR).mp (hEq ▸ (inv.receipts.active aEp hAct k).mp hk)).1, hk⟩, (·.2)⟩,
    fun aEp hAct k j hB => inv.receipts.activeComplete aEp hAct k j ((hR k aEp j).mp hB).2, inv.receipts.inactive,
    fun row hrow => (List.mem_append.mp hrow).elim (fun h1 => hRowSett row (List.mem_append_left f h1))
      fun h2 => (List.mem_cons.mp h2).elim (fun eq => by
        subst eq
        refine ⟨nodup_drop_mid hRowNd, fun k => ?_⟩
        rw [hR, hEpWord EpochOff.epochId (by decide), ← (inv.receipts.settled _ hRowMem).2 k]
        exact ⟨fun hk => ⟨mem_split_ne_r hRowNd hk, (List.mem_append.mp hk).elim (List.mem_append_left _)
            (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩,
          fun ⟨hNe, hk⟩ => (List.mem_append.mp hk).elim (List.mem_append_left _)
            (fun h => (List.mem_cons.mp h).elim (False.elim ∘ hNe) (List.mem_append_right _))⟩)
        (fun h3 => hRowSett row (List.mem_append_right b h3)),
    fun row hrow k j hB => by
      obtain ⟨hNe, hBO⟩ := (hR k row.1 j).mp hB
      rcases List.mem_append.mp hrow with h1 | h2
      · exact inv.receipts.settledComplete row (hInOld row (List.mem_append_left _ h1)) k j hBO
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact (List.mem_append.mp (inv.receipts.settledComplete _ hRowMem k j hBO)).elim (List.mem_append_left _)
            (fun h => (List.mem_cons.mp h).elim (False.elim ∘ hNe) (List.mem_append_right _))
        · exact inv.receipts.settledComplete row (hInOld row (List.mem_append_right _ h3)) k j hBO,
    fun ep' hNA hNS k j hB => inv.receipts.untracked ep' hNA (hFstEq ▸ hNS) k j ((hR k ep' j).mp hB).2⟩
  have hEps : RewardEpochBinding (cut L e b f p q) d :=
    ⟨hCfgM, fun aEp hAct => active_ep_of_data (L := L) (L' := cut L e b f p q) (fr.owner _)
        (hActEpSame aEp hAct).1 rfl rfl hFstEq (hCfgPk RewOff.activeEpochAcc (by decide)) (inv.epochs.active aEp hAct),
      fun row hrow => (List.mem_append.mp hrow).elim
        (fun h1 => settled_ep_of_data (fr.owner _) (hOtherRow row (List.mem_append_left f h1)).1 rfl rfl
          (inv.epochs.settled row (hInOld row (List.mem_append_left f h1))))
        fun h2 => (List.mem_cons.mp h2).elim (fun eq => eq ▸ ⟨(fr.owner _).trans hSet.1, hEpM,
          (dbPubkey_congr (hEpWord _ (by decide)) (hEpWord _ (by decide)) (hEpWord _ (by decide))
            (hEpWord _ (by decide))).trans hSet.2.2.1,
          (by change byteArrayRead (dbData d e) EpochOff.settled.toNat ≠ 0
              rw [hEpByte EpochOff.settled.toNat (by decide)]
              exact hSet.2.2.2)⟩)
          fun h3 => settled_ep_of_data (fr.owner _) (hOtherRow row (List.mem_append_right b h3)).1 rfl rfl
            (inv.epochs.settled row (hInOld row (List.mem_append_right b h3))),
      hFstEq.symm ▸ inv.epochs.settledDistinct⟩
  exact ⟨hAcc, hRec, hEps, edits_custody inv fr L.activeEpoch? L.activeReceipts (b ++ (e, p ++ q) :: f)
    hNeCE.symm (fun _ => hNeCR.symm) hSet.1 (fun _ => ⟨hReV.1, hReV.2⟩)⟩
inductive AbstractRewardStep (L : RewardDbLayout) (c d : AccountDb) : RewardDbLayout → Prop
  | op1 (e : Pubkey) (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
      (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e) : AbstractRewardStep L c d (L.start e)
  | op2 (e r : Pubkey) (act : L.activeEpoch? = some e) (fr : Frame c d (edits L c 2 e r)) (obs : D2 L c d e r) :
      AbstractRewardStep L c d (L.bid r)
  | op3 (e : Pubkey) (act : L.activeEpoch? = some e) (fr : Frame c d (edits L c 3 e e)) (obs : D3 L c d e) :
      AbstractRewardStep L c d (L.settle e)
  | op4 (e r : Pubkey) (b f : Rows) (p q : List Pubkey) (sp : Split L e r b f p q)
      (fr : Frame c d (edits L c 4 e r)) (obs : D4 L c d e r) : AbstractRewardStep L c d (cut L e b f p q)
theorem AbstractRewardStep.preserves_inv {a : Pubkey} {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (st : AbstractRewardStep L c d L') : CompleteRewardDbInv a L' d := by
  cases st with
  | op1 e idle fresh fr obs =>
    obtain ⟨own1, blank1, epMg, epCfg, epSet, actKey, pot, tot0, clB0, clQ0, cons⟩ := obs
    have hNe : L.cfgKey ≠ e := ne_of_magic_ne inv.epochs.cfgMagic blank1 (by decide)
    exact op1_preserves_of_pull inv idle fresh fr.owner
      (fun i hi => edits_cfg_bytes inv fr hNe.symm (absurd · ne24_1) i (fun _ => hi)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
      (fun k hk hc he => edits_other_same inv fr hk hc he (absurd · ne24_1))
      (fun k hk i hi => edits_vault_frozen inv fr hk own1 (absurd · ne24_1) i hi)
      own1 blank1 epMg epCfg epSet actKey pot tot0 clB0 clQ0 ((edits_qv_same inv fr own1 ⟨by decide, by decide⟩
        (absurd · ne24_1)).symm ▸ (by
          have := cons
          omega))
  | op2 e r act fr obs => exact op2_preserves inv act fr obs
  | op3 e act fr obs => exact op3_preserves inv act fr obs
  | op4 e r b f p q sp fr obs => exact op4_preserves inv sp fr obs
end Percolator.Verify.AbstractRewardDbPres4
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbPres4."
