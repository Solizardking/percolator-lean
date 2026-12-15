import Percolator.Verify.TypedRewardDbOp1Exec

/-!
Pure invariant reconstruction for `op1` (`startEpoch`) from `Frame c d (edits L c 1 e e)` and
`D1 L c d e` (and generalized to arbitrary `pulled` via `op1_preserves_of_pull`), closing `op1`
with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp1Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp1Exec

private theorem pk_of_bytes {d c : AccountDb} {k : Pubkey} {off : UInt64} {hi : Nat}
    (hfit : off.toNat + 32 ≤ hi) (hnw : off.toNat + 32 < 2 ^ 64)
    (hB : ∀ i < hi, byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i) :
    dbPubkey d k off = dbPubkey c k off := by
  have w (n : UInt64) (hn : n.toNat + 8 ≤ hi) : dbWord d k n = dbWord c k n :=
    byteArrayReadU64_eq_of_bytes fun i hlt => hB (n.toNat + i) (by omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have h16 : (off + 16).toNat = off.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have h24 : (off + 24).toNat = off.toNat + 24 := u64_add_toNat_noWrap (by omega)
  unfold dbPubkey
  rw [w off (by omega), w (off + 8) (by omega), w (off + 16) (by omega), w (off + 24) (by omega)]

/-- Generic receipt-binding equivalence for `StartEpoch` (`op1`, both unlinked and linked). -/
theorem receipt1_of_frame {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c)
    (hOwnAll : ∀ k, dbOwner d k = dbOwner c k)
    (hCfg : ∀ i, i < 8 → byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i)
    (hOther : ∀ k, dbOwner c k = L.progId → k ≠ L.cfgKey → k ≠ e → dbData d k = dbData c k)
    (hBlank : magic c e = 0) (hEpMg : magic d e = MAGIC_EPOCH) :
    ∀ k x j, RewardReceiptBound (L.start e) d k x j ↔ RewardReceiptBound L c k x j := by
  intro k x j
  by_cases hc : k = L.cfgKey
  · subst hc
    have hMg : dbWord d L.cfgKey 0 = dbWord c L.cfgKey 0 :=
      byteArrayReadU64_eq_of_bytes fun i hi => hCfg (0 + i) (by omega)
    have hC1 : (dbWord c L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = RewOff.magic from rfl, inv.epochs.cfgMagic]
      decide
    have hD1 : (dbWord d L.cfgKey BidOff.magic).toUInt32 ≠ MAGIC_BID := by
      rw [show BidOff.magic = 0 from rfl, hMg, show (0 : UInt64) = RewOff.magic from rfl,
        inv.epochs.cfgMagic]
      decide
    exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
  · by_cases he : k = e
    · subst k
      have hC1 : (dbWord c e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        change magic c e ≠ MAGIC_BID
        rw [hBlank]
        decide
      have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        change magic d e ≠ MAGIC_BID
        rw [hEpMg]
        decide
      exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
    · unfold RewardReceiptBound
      rw [hOwnAll]
      by_cases ho : dbOwner c k = L.progId
      · simp only [RewardDbLayout.start, dbPubkey, dbWord, hOther k ho hc he]
      · simp [ho, RewardDbLayout.start]

/-- Unified `StartEpoch` (`op1`) invariant preservation covering both `pulled = 0` (`op1`) and
real-funding `pulled ≥ 0` (`op1_linked_preserves_inv`). -/
theorem op1_preserves_of_pull {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
    (hOwnAll : ∀ k, dbOwner d k = dbOwner c k)
    (hCfg : ∀ i, (i < 296 ∨ 376 ≤ i) →
      byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i)
    (hOther : ∀ k, dbOwner c k = L.progId → k ≠ L.cfgKey → k ≠ e → dbData d k = dbData c k)
    (hVault : ∀ k, (k = L.quoteVaultKey ∨ k = L.targetEscrowKey) → ∀ i, (i < 64 ∨ 72 ≤ i) →
      byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i)
    (hEpOwn : dbOwner c e = L.progId) (hBlank : magic c e = 0) (hEpMg : magic d e = MAGIC_EPOCH)
    (hEpCfg : dbPubkey d e EpochOff.cfg = L.cfgKey) (hEpSet : dbByte d e EpochOff.settled = 0)
    (hActKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = e)
    (hPot : N d e EpochOff.quotePot = A L d) (hTot0 : N d e EpochOff.totalBids = 0)
    (hClB0 : N d e EpochOff.claimedBids = 0) (hClQ0 : N d e EpochOff.claimedQuote = 0)
    (hCons : A L d + R L d + bal c L.quoteVaultKey = R L c + bal d L.quoteVaultKey) :
    CompleteRewardDbInv a (L.start e) d := by
  have cfgPk (off : UInt64) (fit : off.toNat + 32 ≤ 296) :
      dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off :=
    pk_of_bytes fit (by omega) fun _ hlt => hCfg _ (Or.inl hlt)
  have hCfgMg : (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD := by
    have h0 : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic :=
      byteArrayReadU64_eq_of_bytes fun i hi => hCfg (RewOff.magic.toNat + i) (Or.inl (by
        have : RewOff.magic.toNat = 0 := rfl
        omega))
    rw [h0]
    exact inv.epochs.cfgMagic
  have hPend : dbWord d L.cfgKey RewOff.pendingClaims = dbWord c L.cfgKey RewOff.pendingClaims :=
    byteArrayReadU64_eq_of_bytes fun i hi =>
      hCfg (RewOff.pendingClaims.toNat + i) (Or.inr (by
        have : RewOff.pendingClaims.toNat = 376 := rfl
        omega))
  have hOldAct : A L c = 0 := by
    change (dbWord c L.cfgKey RewOff.activeQuote).toNat = 0
    rw [inv.accounting.inactive idle]
    rfl
  have hSett : ∀ p ∈ L.settledEpochs, dbData d p.1 = dbData c p.1 ∧
      ∀ rc ∈ p.2, dbData d rc = dbData c rc := by
    intro p hp
    have hEp := inv.epochs.settled p hp
    refine ⟨hOther p.1 hEp.1
      (fun hEq => (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) (inv.epochs.cfgMagic.symm.trans (hEq ▸ hEp.2.1)))
      (fun hEq => fresh (List.mem_map.mpr ⟨p, hp, hEq⟩)), fun rc hrc => ?_⟩
    have hB := ((inv.receipts.settled p hp).2 rc).mp hrc
    exact hOther rc hB.1
      (fun hEq => (by decide : MAGIC_REWARD ≠ MAGIC_BID) (inv.epochs.cfgMagic.symm.trans (hEq ▸ hB.2.1)))
      (fun hEq => (by decide : (0 : UInt32) ≠ MAGIC_BID) (hBlank.symm.trans (hEq ▸ hB.2.1)))
  have hEpEq : ∀ p ∈ L.settledEpochs, dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 := fun p hp => by
    obtain ⟨hP, hR⟩ := hSett p hp
    unfold dbEpoch
    simp only [dbWord, hP]
    exact congrArg _ (List.map_congr_left fun rc hrc => by simp only [hR rc hrc])
  have hLiab : (L.start e).liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    simp only [RewardDbLayout.start, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp =>
      congrArg TypedRewardTraceInv.Epoch.remaining (hEpEq p hp))
  have hBind : RewardDbBinding (L.start e) d :=
    ⟨inv.accounting.binding.notToken, inv.accounting.binding.notToken2022,
      (hOwnAll _).trans inv.accounting.binding.cfgOwner,
      (hOwnAll _).trans inv.accounting.binding.quoteOwner,
      inv.accounting.binding.targetOwner.elim (fun h => Or.inl ((hOwnAll _).trans h))
        (fun h => Or.inr ((hOwnAll _).trans h)),
      fun _ hEq => Option.some.inj hEq ▸ (hOwnAll _).trans hEpOwn,
      fun p hp => (hOwnAll _).trans (inv.accounting.binding.settledOwner p hp),
      fun rc hrc => (hOwnAll _).trans (inv.accounting.binding.receiptOwner rc (List.mem_append_right _ hrc)),
      (cfgPk RewOff.quoteVault (by decide)).trans inv.accounting.binding.quoteKey,
      (cfgPk RewOff.targetEscrow (by decide)).trans inv.accounting.binding.targetKey⟩
  have hAcc : RewardDbInv (L.start e) d := by
    refine ⟨?_, ?_, ?_, ?_, (fun h => by cases h), ?_, ?_, ?_, ?_, (fun h => by cases h), hBind⟩
    · change A L d + R L d + (dbWord d L.cfgKey RewOff.pendingClaims).toNat ≤ bal d L.quoteVaultKey
      have hQ : A L c + R L c + (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤
          bal c L.quoteVaultKey := inv.accounting.quoteBacking
      rw [hPend]
      omega
    · intro ep' hEq
      cases Option.some.inj hEq
      change N d e EpochOff.totalBids ≤ _
      rw [hTot0]
      exact Nat.zero_le _
    · intro ep' hEq
      cases Option.some.inj hEq
      exact hEpSet
    · intro ep' hEq
      cases Option.some.inj hEq
      exact ⟨hPot, hClB0, hClQ0, hTot0.symm⟩
    · intro p hp
      rw [hEpEq p hp, show dbByte d p.1 EpochOff.settled = dbByte c p.1 EpochOff.settled by
        simp only [dbByte, (hSett p hp).1]]
      exact inv.accounting.epochs p hp
    · change (L.start e).liability d ≤ (dbWord d L.cfgKey RewOff.pendingClaims).toNat
      rw [hLiab, hPend]
      exact inv.accounting.pendingBacking
    · simpa only [RewardDbLayout.start, Option.toList_some, List.singleton_append,
        List.nodup_cons] using And.intro fresh inv.epochs.settledDistinct
    · simpa only [RewardDbLayout.receipts, RewardDbLayout.start, List.nil_append,
        inv.receipts.inactive idle] using inv.accounting.receiptDistinct
  have hR := receipt1_of_frame inv hOwnAll (fun i hi => hCfg i (Or.inl (by omega))) hOther hBlank hEpMg
  have hNoFresh (rc : Pubkey) (epId : UInt64) : ¬ RewardReceiptBound L c rc e epId :=
    inv.receipts.untracked e (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
      fresh rc epId
  have hRec : RewardReceiptExact (L.start e) d := by
    refine ⟨?_, ?_, (fun h => by cases h), ?_, ?_, ?_⟩
    · intro ep' hEq rc
      cases Option.some.inj hEq
      simp only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      exact fun hb => hNoFresh rc _ ((hR rc e _).mp hb)
    · intro ep' hEq rc epId hb
      cases Option.some.inj hEq
      exact False.elim (hNoFresh rc epId ((hR rc e epId).mp hb))
    · intro p hp
      refine ⟨(inv.receipts.settled p hp).1, fun rc => ?_⟩
      rw [hR, show dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId by
        simp only [dbWord, (hSett p hp).1]]
      exact (inv.receipts.settled p hp).2 rc
    · intro p hp rc epId hb
      exact inv.receipts.settledComplete p hp rc epId ((hR rc p.1 epId).mp hb)
    · intro ep' _ hU rc epId hb
      exact inv.receipts.untracked ep'
        (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true]) hU rc epId
        ((hR rc ep' epId).mp hb)
  have hEpBind : RewardEpochBinding (L.start e) d :=
    ⟨hCfgMg,
      fun ep' hEq => Option.some.inj hEq ▸
        ⟨(hOwnAll _).trans hEpOwn, hEpMg, hEpCfg, hEpSet, fresh, hActKey⟩,
      fun p hp => by
        simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, (hSett p hp).1, hOwnAll]
          using inv.epochs.settled p hp,
      inv.epochs.settledDistinct⟩
  exact ⟨hAcc, hRec, hEpBind,
    AbstractRewardAccountOpStart.custody_rebuild inv.custody (some e) [] L.settledEpochs (hOwnAll L.targetEscrowKey)
      (fun off ho => hCfg off (Or.inl ho)) (hVault _ (Or.inl rfl)) (hVault _ (Or.inr rfl))⟩

private theorem op1_cfg_frozen {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (fr : Frame c d (edits L c 1 e e)) (inv : CompleteRewardDbInv a L c) (obs : D1 L c d e)
    (i : Nat) (hi : i < 296 ∨ 376 ≤ i) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i := by
  apply fr.byte
  intro hw
  have hNeE : L.cfgKey ≠ e := fun hEq =>
    (by decide : MAGIC_REWARD ≠ 0) (inv.epochs.cfgMagic.symm.trans (hEq ▸ obs.2.1))
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hC⟩ | ⟨hE, _⟩ | ⟨_, hR⟩
  · exact h1 inv.accounting.binding.cfgOwner
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · rcases hC with ⟨_, a1, a2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · omega
    · exact (by decide : (1 : UInt8) ≠ 3) h1
    · exact (by decide : (1 : UInt8) ≠ 4) h1
  · exact hNeE hE
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) hR

private theorem op1_not_edited {L : RewardDbLayout} {c d : AccountDb} {e k : Pubkey}
    (fr : Frame c d (edits L c 1 e e))
    (hOwn : dbOwner c k = L.progId) (hNeC : k ≠ L.cfgKey) (hNeE : k ≠ e) :
    dbData d k = dbData c k := by
  apply fr.same
  intro _ hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact h1 hOwn
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · exact hNeC h1
  · exact hNeE h1
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) h1

theorem receipt1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e) :
    ∀ k x j, RewardReceiptBound (L.start e) d k x j ↔ RewardReceiptBound L c k x j :=
  receipt1_of_frame inv fr.owner (fun i hi => op1_cfg_frozen fr inv obs i (Or.inl (by omega)))
    (fun _ hO hC hE => op1_not_edited fr hO hC hE) obs.2.1 obs.2.2.1

private theorem op1_vault_same {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits L c 1 e e)) (obs : D1 L c d e)
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) :
    dbData d k = dbData c k := by
  have hNeQ := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault obs.1
  apply fr.same
  intro _ hw
  rcases hw with ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
  · exact hk.elim h1 h2
  · exact (by decide : ¬ ((1 : UInt8) = 3 ∨ (1 : UInt8) = 4)) h1
  · exact h1 rfl
  · exact hk.elim (fun h => hNeQ.1 (h1.symm.trans h)) (fun h => hNeQ.2 (h1.symm.trans h))
  · exact hk.elim (fun h => hNeE.1 (h1.symm.trans h)) (fun h => hNeE.2 (h1.symm.trans h))
  · exact (by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 4)) h1

theorem op1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    (h : Run a L c d t 1) (ep : AtKey t 1 e)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst) :
    CompleteRewardDbInv a (L.start e) d := by
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask1_and_obs1 h ep ok eq
  have hQv := op1_vault_same h.1 fr obs (Or.inl rfl)
  have hCons : A L d + R L d + bal c L.quoteVaultKey = R L c + bal d L.quoteVaultKey := by
    have hEq : bal d L.quoteVaultKey = bal c L.quoteVaultKey := by simp only [bal, N, dbWord, hQv]
    have hAR := obs.2.2.2.2.2.2.2.2.2.2
    omega
  exact op1_preserves_of_pull h.1 idle fresh fr.owner
    (op1_cfg_frozen fr h.1 obs) (fun _ hO hC hE => op1_not_edited fr hO hC hE)
    (fun k hk i _ => by rw [op1_vault_same h.1 fr obs hk])
    obs.1 obs.2.1 obs.2.2.1 obs.2.2.2.1 obs.2.2.2.2.1 obs.2.2.2.2.2.1
    obs.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.2.1 hCons

end Percolator.Verify.TypedRewardDbOp1Pres

#print axioms Percolator.Verify.TypedRewardDbOp1Pres.receipt1
#print axioms Percolator.Verify.TypedRewardDbOp1Pres.op1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp1Pres."
