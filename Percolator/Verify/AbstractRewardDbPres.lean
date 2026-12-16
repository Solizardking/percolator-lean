import Percolator.Verify.AbstractRewardDbWorld
/-! Two-tier invariant preservation helpers, `edits_*` framing combinators, and `op1_preserves_of_pull`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbPres
open LeanSVM Input Verify MathSpecs Percolator RewardModule AbstractRewardAccountDb
open AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardAccountOpStart AbstractRewardTraceInv AbstractRewardDbWorld
theorem edits_cfg_bytes {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (he : e ≠ L.cfgKey)
    (hr : op = 2 ∨ op = 4 → r ≠ L.cfgKey) (i : Nat) (h1 : op = 1 → i < 296 ∨ 376 ≤ i)
    (h3 : op = 3 → i < 344) (h4 : op = 4 → i < 368 ∨ 384 ≤ i) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i :=
  have hv := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  edits_byte_at fr (Or.inl inv.accounting.binding.cfgOwner) (absurd · hv.1) (absurd · hv.2)
    (fun _ hw => hw.elim (fun ⟨ho, _⟩ => (h1 ho).elim (fun _ => by omega) (fun _ => by omega))
      (Or.elim · (fun ⟨ho, ha⟩ => absurd ha (Nat.not_le_of_gt (h3 ho)))
        (fun ⟨ho, _⟩ => (h4 ho).elim (fun _ => by omega) (fun _ => by omega))))
    (fun h => absurd h.symm he) (fun h ho => hr ho h.symm)
theorem edits_cfg_word {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {off : UInt64}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (he : e ≠ L.cfgKey)
    (hr : op = 2 ∨ op = 4 → r ≠ L.cfgKey) (h1 : op = 1 → off.toNat + 8 ≤ 296 ∨ 376 ≤ off.toNat)
    (h3 : op = 3 → off.toNat + 8 ≤ 344) (h4 : op = 4 → off.toNat + 8 ≤ 368 ∨ 384 ≤ off.toNat) :
    dbWord d L.cfgKey off = dbWord c L.cfgKey off :=
  byteArrayReadU64_eq_of_bytes fun i hi => edits_cfg_bytes inv fr he hr (off.toNat + i)
    (fun ho => (h1 ho).elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
    (fun ho => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (h3 ho))
    (fun ho => (h4 ho).elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
theorem edits_cfg_pk {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {off : UInt64}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (he : e ≠ L.cfgKey)
    (hr : op = 2 ∨ op = 4 → r ≠ L.cfgKey) (h1 : op = 1 → off.toNat + 32 ≤ 296)
    (h3 : op = 3 → off.toNat + 32 ≤ 344) (h4 : op = 4 → off.toNat + 32 ≤ 368) (hnw : off.toNat + 32 < 2 ^ 64) :
    dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off :=
  let w (d0 : UInt64) (k0 : Nat) (hk0 : d0.toNat = k0) (hl : k0 + 8 ≤ 32) :=
    have : (off + d0).toNat = off.toNat + k0 := (u64_add_toNat_noWrap (by omega)).trans (by rw [hk0])
    edits_cfg_word inv fr he hr (off := off + d0) (fun ho => Or.inl (Nat.le_trans (by omega) (h1 ho)))
      (fun ho => Nat.le_trans (by omega) (h3 ho)) (fun ho => Or.inl (Nat.le_trans (by omega) (h4 ho)))
  dbPubkey_congr (edits_cfg_word inv fr he hr (fun ho => Or.inl (Nat.le_trans (by omega) (h1 ho)))
    (fun ho => Nat.le_trans (by omega) (h3 ho)) (fun ho => Or.inl (Nat.le_trans (by omega) (h4 ho))))
    (w 8 8 rfl (by decide)) (w 16 16 rfl (by decide)) (w 24 24 rfl (by decide))
theorem edits_ep_byte {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (heOwn : dbOwner c e = L.progId)
    (hce : e ≠ L.cfgKey) (hre : op = 2 ∨ op = 4 → r ≠ e) (i : Nat) (h1 : op ≠ 1)
    (h2 : op = 2 → i < 64 ∨ 72 ≤ i) (h3 : op = 3 → i ≠ 4 ∧ (i < 72 ∨ 80 ≤ i))
    (h4 : op = 4 → i < 96) : byteArrayRead (dbData d e) i = byteArrayRead (dbData c e) i :=
  have hv := inv.accounting.binding.not_vault heOwn
  edits_byte_at fr (Or.inl heOwn) (absurd · hv.1) (absurd · hv.2) (absurd · hce)
    (fun _ hw => hw.elim h1 (Or.elim · (fun ⟨ho, _⟩ => (h2 ho).elim (fun _ => by omega) (fun _ => by omega))
      (Or.elim · (fun ⟨ho, ha⟩ => ha.elim (h3 ho).1 fun _ => (h3 ho).2.elim (fun _ => by omega) (fun _ => by omega))
        (fun ⟨ho, ha⟩ => Nat.not_le_of_gt (h4 ho) ha)))) (fun h ho => hre ho h.symm)
theorem edits_ep_word {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {o : UInt64}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (heOwn : dbOwner c e = L.progId)
    (hce : e ≠ L.cfgKey) (hre : op = 2 ∨ op = 4 → r ≠ e) (h1 : op ≠ 1)
    (h2 : op = 2 → o.toNat + 8 ≤ 64 ∨ 72 ≤ o.toNat) (h3 : op = 3 → (8 ≤ o.toNat ∧ o.toNat + 8 ≤ 72) ∨ 80 ≤ o.toNat)
    (h4 : op = 4 → o.toNat + 8 ≤ 96) : dbWord d e o = dbWord c e o :=
  byteArrayReadU64_eq_of_bytes fun i hi => edits_ep_byte inv fr heOwn hce hre (o.toNat + i) h1
    (fun ho => (h2 ho).elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
    (fun ho => (h3 ho).elim (fun _ => ⟨by omega, Or.inl (by omega)⟩) (fun _ => ⟨by omega, Or.inr (by omega)⟩))
    (fun ho => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (h4 ho))
theorem edits_vault_frozen {op : UInt8} {ap e r k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r))
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (he : dbOwner c e = L.progId)
    (hr : op = 2 ∨ op = 4 → k ≠ r) (off : Nat) (hof : off < 64 ∨ 72 ≤ off) :
    byteArrayRead (dbData d k) off = byteArrayRead (dbData c k) off :=
  have hc := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hv := inv.accounting.binding.not_vault he
  edits_byte_at fr (hk.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun h => False.elim (hk.elim (fun h1 => hc.1 (h.symm.trans h1))
      (fun h1 => hc.2 (h.symm.trans h1))))
    (fun h => False.elim (hk.elim (fun h1 => hv.1 (h.symm.trans h1)) (fun h1 => hv.2 (h.symm.trans h1))))
    (fun h ho => hr ho h)
theorem edits_qv_same {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (heOwn : dbOwner c e = L.progId)
    (h34 : op ≠ 3 ∧ op ≠ 4) (hr : op = 2 ∨ op = 4 → r ≠ L.quoteVaultKey) :
    bal d L.quoteVaultKey = bal c L.quoteVaultKey :=
  have hc := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hv := inv.accounting.binding.not_vault heOwn
  congrArg (fun x => (byteArrayReadU64 x 64).toNat) (fr.same fun _ hw =>
    hw.elim (fun ⟨_, h1, _⟩ => h1 rfl) (Or.elim · (fun ⟨h1, _⟩ => h1.elim h34.1 h34.2)
      (Or.elim · (fun ⟨_, h1, _⟩ => inv.custody.distinct h1) (Or.elim · (fun ⟨h1, _⟩ => hc.1 h1.symm)
        (Or.elim · (fun ⟨h1, _⟩ => hv.1 h1.symm) (fun ⟨h1, h24⟩ => hr h24 h1.symm))))))
theorem edits_custody {op : UInt8} {ap e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv ap L c) (fr : Frame c d (edits L c op e r)) (act? : Option Pubkey) (actR : List Pubkey)
    (sett : Rows) (hce : L.cfgKey ≠ e) (hcr : op = 2 ∨ op = 4 → L.cfgKey ≠ r) (he : dbOwner c e = L.progId)
    (hr : op = 2 ∨ op = 4 → r ≠ L.quoteVaultKey ∧ r ≠ L.targetEscrowKey) :
    RewardDbCustody ap { L with activeEpoch? := act?, activeReceipts := actR, settledEpochs := sett } d :=
  custody_rebuild inv.custody act? actR sett (fr.owner _)
    (fun off ho => edits_cfg_bytes inv fr hce.symm (fun hop => (hcr hop).symm) off
      (fun _ => Or.inl (by omega)) (fun _ => by omega) (fun _ => Or.inl (by omega)))
    (edits_vault_frozen inv fr (Or.inl rfl) he (fun hop => (hr hop).1.symm))
    (edits_vault_frozen inv fr (Or.inr rfl) he (fun hop => (hr hop).2.symm))
theorem binding_of_own {a : Pubkey} {L : RewardDbLayout} (L' : RewardDbLayout) {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (hOwn : ∀ k, dbOwner d k = dbOwner c k) (hP : L'.progId = L.progId)
    (hC : L'.cfgKey = L.cfgKey) (hQv : L'.quoteVaultKey = L.quoteVaultKey)
    (hTe : L'.targetEscrowKey = L.targetEscrowKey) (hAO : ∀ ep', L'.activeEpoch? = some ep' → dbOwner c ep' = L.progId)
    (hSO : ∀ p ∈ L'.settledEpochs, dbOwner c p.1 = L.progId) (hRO : ∀ k ∈ L'.receipts, dbOwner d k = L.progId)
    (hQk : dbPubkey d L.cfgKey RewOff.quoteVault = dbPubkey c L.cfgKey RewOff.quoteVault)
    (hTk : dbPubkey d L.cfgKey RewOff.targetEscrow = dbPubkey c L.cfgKey RewOff.targetEscrow) : RewardDbBinding L' d :=
  let b := inv.accounting.binding
  ⟨hP ▸ b.notToken, hP ▸ b.notToken2022, hP ▸ hC ▸ (hOwn _).trans b.cfgOwner, hQv ▸ (hOwn _).trans b.quoteOwner,
    hTe ▸ (hOwn _) ▸ b.targetOwner, fun ep' h => hP ▸ (hOwn _).trans (hAO ep' h),
    fun p h => hP ▸ (hOwn _).trans (hSO p h), fun k h => hP ▸ hRO k h,
    hC ▸ hQv ▸ hQk.trans b.quoteKey, hC ▸ hTe ▸ hTk.trans b.targetKey⟩
theorem settled_ep_of_data {L L' : RewardDbLayout} {c d : AccountDb} {row : Pubkey × List Pubkey}
    (hOwn : dbOwner d row.1 = dbOwner c row.1) (hData : dbData d row.1 = dbData c row.1)
    (hP : L'.progId = L.progId) (hC : L'.cfgKey = L.cfgKey)
    (h : dbOwner c row.1 = L.progId ∧ (dbWord c row.1 EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
    dbPubkey c row.1 EpochOff.cfg = L.cfgKey ∧ dbByte c row.1 EpochOff.settled ≠ 0) :
    dbOwner d row.1 = L'.progId ∧ (dbWord d row.1 EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
    dbPubkey d row.1 EpochOff.cfg = L'.cfgKey ∧ dbByte d row.1 EpochOff.settled ≠ 0 := by
  simpa only [dbWord, dbPubkey, dbByte, hData, hOwn, hP, hC] using h
theorem active_ep_of_data {L L' : RewardDbLayout} {c d : AccountDb} {ep : Pubkey}
    (hOwn : dbOwner d ep = dbOwner c ep) (hData : dbData d ep = dbData c ep)
    (hP : L'.progId = L.progId) (hC : L'.cfgKey = L.cfgKey)
    (hFst : L'.settledEpochs.map Prod.fst = L.settledEpochs.map Prod.fst)
    (hActKey : dbPubkey d L'.cfgKey RewOff.activeEpochAcc = dbPubkey c L.cfgKey RewOff.activeEpochAcc)
    (h : dbOwner c ep = L.progId ∧ (dbWord c ep EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
    dbPubkey c ep EpochOff.cfg = L.cfgKey ∧ dbByte c ep EpochOff.settled = 0 ∧
    ep ∉ L.settledEpochs.map Prod.fst ∧ dbPubkey c L.cfgKey RewOff.activeEpochAcc = ep) :
    dbOwner d ep = L'.progId ∧ (dbWord d ep EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
    dbPubkey d ep EpochOff.cfg = L'.cfgKey ∧ dbByte d ep EpochOff.settled = 0 ∧
    ep ∉ L'.settledEpochs.map Prod.fst ∧ dbPubkey d L'.cfgKey RewOff.activeEpochAcc = ep := by
  rw [hActKey, hC, hFst]
  simpa only [dbWord, dbPubkey, dbByte, hData, hOwn, hP] using h
theorem rows_eq_of_data {c d : AccountDb} {xs : Rows}
    (h : ∀ p ∈ xs, dbData d p.1 = dbData c p.1 ∧ ∀ k ∈ p.2, dbData d k = dbData c k) :
    (∀ p ∈ xs, dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 ∧ dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled) ∧
    (xs.map (Epoch.remaining ∘ fun p => dbEpoch d p.1 p.2)).sum =
    (xs.map (Epoch.remaining ∘ fun p => dbEpoch c p.1 p.2)).sum :=
  let hep (p : Pubkey × List Pubkey) (hp : p ∈ xs) : dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := by
    obtain ⟨h1, h2⟩ := h p hp
    unfold dbEpoch
    simp only [dbWord, h1]
    exact congrArg _ (List.map_congr_left fun k hk => by simp only [h2 k hk])
  ⟨fun p hp => ⟨hep p hp, by simp only [dbByte, (h p hp).1]⟩,
    congrArg List.sum (List.map_congr_left fun p hp => congrArg Epoch.remaining (hep p hp))⟩
theorem receipt1_of_frame {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (hOwnAll : ∀ k, dbOwner d k = dbOwner c k)
    (hCfg : ∀ i, i < 8 → byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i)
    (hOther : ∀ k, dbOwner c k = L.progId → k ≠ L.cfgKey → k ≠ e → dbData d k = dbData c k)
    (hBlank : magic c e = 0) (hEpMg : magic d e = MAGIC_EPOCH) :
    ∀ k x j, RewardReceiptBound (L.start e) d k x j ↔ RewardReceiptBound L c k x j := fun k x j => by
  by_cases hc : k = L.cfgKey
  · exact hc ▸ receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic) (not_magic_bid (magic_of_word
      (byteArrayReadU64_eq_of_bytes fun i hi => (Nat.zero_add i).symm ▸ hCfg i hi) inv.epochs.cfgMagic))
  · by_cases he : k = e
    · subst he
      exact receiptBound_iff_of_badMagic (not_magic_bid hBlank) (not_magic_bid hEpMg)
    · unfold RewardReceiptBound
      rw [hOwnAll]
      exact if ho : dbOwner c k = L.progId then by simp only [RewardDbLayout.start, dbPubkey, dbWord, hOther k ho hc he]
        else by simp [ho, RewardDbLayout.start]
theorem op1_preserves_of_pull {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
    (hOwnAll : ∀ k, dbOwner d k = dbOwner c k)
    (hCfg : ∀ i, (i < 296 ∨ 376 ≤ i) → byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i)
    (hOther : ∀ k, dbOwner c k = L.progId → k ≠ L.cfgKey → k ≠ e → dbData d k = dbData c k)
    (hVault : ∀ k, (k = L.quoteVaultKey ∨ k = L.targetEscrowKey) → ∀ i, (i < 64 ∨ 72 ≤ i) →
    byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i)
    (hEpOwn : dbOwner c e = L.progId) (hBlank : magic c e = 0) (hEpMg : magic d e = MAGIC_EPOCH)
    (hEpCfg : dbPubkey d e EpochOff.cfg = L.cfgKey) (hEpSet : dbByte d e EpochOff.settled = 0)
    (hActKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = e) (hPot : N d e EpochOff.quotePot = A L d)
    (hTot0 : N d e EpochOff.totalBids = 0) (hClB0 : N d e EpochOff.claimedBids = 0)
    (hClQ0 : N d e EpochOff.claimedQuote = 0)
    (hCons : A L d + R L d + bal c L.quoteVaultKey = R L c + bal d L.quoteVaultKey) :
    CompleteRewardDbInv a (L.start e) d := by
  have hCfgMg := magic_of_word (byteArrayReadU64_eq_of_bytes (off := 0)
    fun i hi => (Nat.zero_add i).symm ▸ hCfg i (Or.inl (Nat.lt_trans hi (by decide)))) inv.epochs.cfgMagic
  have hPend : dbWord d L.cfgKey RewOff.pendingClaims = dbWord c L.cfgKey RewOff.pendingClaims :=
    byteArrayReadU64_eq_of_bytes fun i hi => hCfg (376 + i) (Or.inr (by omega))
  have hOldAct : A L c = 0 := (congrArg UInt64.toNat (inv.accounting.inactive idle)).trans UInt64.toNat_zero
  have hSett : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 ∧ ∀ rc ∈ p.2, dbData d rc = dbData c rc := fun p hp =>
    let hEp := inv.epochs.settled p hp
    ⟨hOther p.1 hEp.1 (ne_of_magic_ne hEp.2.1 inv.epochs.cfgMagic (by decide))
      (fun h => fresh (List.mem_map.mpr ⟨p, hp, h⟩)),
      fun rc hrc => let hB := ((inv.receipts.settled p hp).2 rc).mp hrc
        hOther rc hB.1 (ne_of_magic_ne hB.2.1 inv.epochs.cfgMagic (by decide))
          (ne_of_magic_ne hB.2.1 hBlank (by decide))⟩
  obtain ⟨hEpEq, hLiab⟩ := rows_eq_of_data hSett
  have cfgPk (off : UInt64) (fit : off.toNat + 32 ≤ 296) :=
    prefixPubkey L.cfgKey 296 (fun i hi => hCfg i (Or.inl hi)) off fit (by decide)
  have hBind := binding_of_own (L.start e) inv hOwnAll rfl rfl rfl rfl (fun _ hEq => Option.some.inj hEq ▸ hEpOwn)
    inv.accounting.binding.settledOwner (fun rc hrc => (hOwnAll _).trans (inv.accounting.binding.receiptOwner rc
      (List.mem_append_right _ hrc))) (cfgPk RewOff.quoteVault (by decide)) (cfgPk RewOff.targetEscrow (by decide))
  have hQ : A L c + R L c + (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤ bal c L.quoteVaultKey :=
    inv.accounting.quoteBacking
  have hOldP : L.liability c ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat := inv.accounting.pendingBacking
  unfold RewardDbLayout.liability RewardDbLayout.epochs at hOldP
  have hd := inv.accounting.receiptDistinct
  rw [RewardDbLayout.receipts, inv.receipts.inactive idle, List.nil_append] at hd
  have hAcc : RewardDbInv (L.start e) d :=
    ⟨(by
        change A L d + R L d + (dbWord d L.cfgKey RewOff.pendingClaims).toNat ≤ bal d L.quoteVaultKey
        rw [hPend]
        omega),
      fun _ hEq => Option.some.inj hEq ▸ (hTot0 ▸ Nat.zero_le _ : N d e EpochOff.totalBids ≤ _),
      fun _ hEq => Option.some.inj hEq ▸ hEpSet, fun _ hEq => Option.some.inj hEq ▸ ⟨hPot, hClB0, hClQ0, hTot0.symm⟩,
      (fun h => by cases h), fun p hp => (hEpEq p hp).1 ▸ (hEpEq p hp).2 ▸ inv.accounting.epochs p hp,
      (by
        unfold RewardDbLayout.liability RewardDbLayout.epochs
        simp only [RewardDbLayout.start, List.map_map] at hOldP ⊢
        exact hLiab ▸ hPend ▸ hOldP),
      List.nodup_cons.mpr ⟨fresh, inv.epochs.settledDistinct⟩,
      (by simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append] using hd),
      (fun h => by cases h), hBind⟩
  have hR := receipt1_of_frame inv hOwnAll (fun i hi => hCfg i (Or.inl (by omega))) hOther hBlank hEpMg
  have hUntrack : L.activeEpoch? ≠ some e := idle ▸ Ne.symm (Option.some_ne_none e)
  have hRec : RewardReceiptExact (L.start e) d :=
    ⟨fun _ hEq rc => Option.some.inj hEq ▸ ⟨fun hm => False.elim (List.not_mem_nil hm),
        fun hB => False.elim (inv.receipts.untracked e hUntrack fresh rc _ ((hR rc e _).mp hB))⟩,
      fun _ hEq rc epId hB => by
        cases Option.some.inj hEq
        exact False.elim (inv.receipts.untracked e hUntrack fresh rc epId ((hR rc e epId).mp hB)),
      (fun h => by cases h), fun p hp => ⟨(inv.receipts.settled p hp).1, fun rc => by
        simp only [dbWord, (hSett p hp).1, hR]
        exact (inv.receipts.settled p hp).2 rc⟩,
      fun p hp rc epId hB => inv.receipts.settledComplete p hp rc epId ((hR rc p.1 epId).mp hB),
      fun ep' _ hNotS rc epId hB => inv.receipts.untracked ep'
        (fun h => Option.some_ne_none ep' (h.symm.trans idle)) hNotS rc epId ((hR rc ep' epId).mp hB)⟩
  have hEps : RewardEpochBinding (L.start e) d :=
    ⟨hCfgMg, fun _ hEq => Option.some.inj hEq ▸ ⟨(hOwnAll _).trans hEpOwn, hEpMg, hEpCfg, hEpSet, fresh, hActKey⟩,
      fun p hp => settled_ep_of_data (hOwnAll _) (hSett p hp).1 rfl rfl (inv.epochs.settled p hp),
      inv.epochs.settledDistinct⟩
  exact ⟨hAcc, hRec, hEps, custody_rebuild inv.custody (some e) [] L.settledEpochs (hOwnAll _)
    (fun off h => hCfg off (Or.inl (by omega))) (hVault _ (Or.inl rfl)) (hVault _ (Or.inr rfl))⟩
theorem edits_receipt_same {op : UInt8} {a e r k x : Pubkey} {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c op e r)) (hP : L'.progId = L.progId)
    (hC : L'.cfgKey = L.cfgKey) (hCfg : magic d L.cfgKey = MAGIC_REWARD) (hEpC : magic c e = MAGIC_EPOCH)
    (hEpD : magic d e = MAGIC_EPOCH) (hr : op = 2 ∨ op = 4 → k ≠ r) (j : UInt64) :
    RewardReceiptBound L' d k x j ↔ RewardReceiptBound L c k x j := by
  by_cases hc : k = L.cfgKey
  · exact hc ▸ receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic) (not_magic_bid hCfg)
  · by_cases he : k = e
    · exact he ▸ receiptBound_iff_of_badMagic (not_magic_bid hEpC) (not_magic_bid hEpD)
    · by_cases hv : k = L.quoteVaultKey ∨ k = L.targetEscrowKey
      · exact receiptBound_iff_of_foreign hP (fr.owner _)
          (hv.elim (fun h => h ▸ inv.vault_owners.1) (fun h => h ▸ inv.vault_owners.2))
      · unfold RewardReceiptBound
        rw [hP, hC, fr.owner]
        exact if ho : dbOwner c k = L.progId then by simp only [dbPubkey, dbWord, edits_other_same inv fr ho hc he hr]
          else by simp [ho]
theorem edits_row_same {op : UInt8} {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c op e r)) (hEpMg : magic c e = MAGIC_EPOCH)
    (p : Pubkey × List Pubkey) (hp : p ∈ L.settledEpochs) (hne : p.1 ≠ e)
    (hr1 : op = 2 ∨ op = 4 → p.1 ≠ r) (hr2 : op = 2 ∨ op = 4 → r ∉ p.2) :
    dbData d p.1 = dbData c p.1 ∧ ∀ k ∈ p.2, dbData d k = dbData c k :=
  let hSp := inv.epochs.settled p hp
  ⟨edits_other_same inv fr hSp.1 (ne_of_magic_ne hSp.2.1 inv.epochs.cfgMagic (by decide)) hne hr1,
    fun k hk => let hB := ((inv.receipts.settled p hp).2 k).mp hk
      edits_other_same inv fr hB.1 (ne_of_magic_ne hB.2.1 inv.epochs.cfgMagic (by decide))
        (ne_of_magic_ne hB.2.1 hEpMg (by decide)) (fun hop hEq => hr2 hop (hEq ▸ hk))⟩
end Percolator.Verify.AbstractRewardDbPres
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbPres."
