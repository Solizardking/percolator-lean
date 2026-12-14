import Percolator.Verify.TypedRewardLinkedOp1Mask

/-!
Pure invariant reconstruction for linked `op1` (`handleStartEpoch` under `serializeLinked`)
from `Frame c d (edits1Linked L c e)` and `D1Linked L c d e`, proving `CompleteRewardDbInv`
is preserved across real `pulled > 0` trading-fee pulls from compiled `Core.dispatch`.
-/
namespace Percolator.Verify.TypedRewardLinkedOp1Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedOp1Slots
open Percolator.Verify.TypedRewardLinkedOp1Mask

private theorem cfg_frozen {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (fr : Frame c d (edits1Linked L c e)) (inv : CompleteRewardDbInv a L c) (obs : D1Linked L c d e)
    (i : Nat) (hi : i < 296 ∨ 376 ≤ i) :
    byteArrayRead (dbData d L.cfgKey) i = byteArrayRead (dbData c L.cfgKey) i := by
  apply fr.byte
  intro hw
  have hCfgOwn := inv.accounting.binding.cfgOwner
  have hNeV := inv.accounting.binding.not_vault hCfgOwn
  have hNeE : L.cfgKey ≠ e := by
    rintro rfl
    have h1 := inv.epochs.cfgMagic
    have h2 : magic c L.cfgKey = 0 := obs.2.1
    rw [show magic c L.cfgKey = (dbWord c L.cfgKey RewOff.magic).toUInt32 from rfl, h1] at h2
    exact (by decide : MAGIC_REWARD ≠ 0) h2
  rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, a1, a2⟩ | hE
  · exact h1 hCfgOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · omega
  · exact hNeE hE

private theorem not_edited {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e))
    (hOwn : dbOwner c k = L.progId) (hNeC : k ≠ L.cfgKey) (hNeE : k ≠ e) :
    dbData d k = dbData c k := by
  have hNeV := inv.accounting.binding.not_vault hOwn
  apply fr.same
  intro _ hw
  rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ | h1
  · exact h1 hOwn
  · exact hNeV.1 h1
  · exact hNeV.2 h1
  · exact hNeC h1
  · exact hNeE h1

private theorem vault_byte_outside_amt {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e)
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) {i : Nat} (hi : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i := by
  have hNeC := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault obs.1
  apply fr.byte
  intro hw
  rcases hw with (⟨_, h1, h2⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩) | ⟨h1, _⟩ | h1
  · exact hk.elim h1 h2
  · omega
  · omega
  · exact hk.elim (fun h => hNeC.1 (h1.symm.trans h)) (fun h => hNeC.2 (h1.symm.trans h))
  · exact hk.elim (fun h => hNeE.1 (h1.symm.trans h)) (fun h => hNeE.2 (h1.symm.trans h))

private theorem vault_u32_outside {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e)
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (off : Nat) (ho : off + 4 ≤ 64 ∨ 72 ≤ off) :
    byteArrayReadU32 (dbData d k) off = byteArrayReadU32 (dbData c k) off := by
  unfold byteArrayReadU32
  have hb (m : Nat) (hm : m < 4) :
      byteArrayRead (dbData d k) (off + m) = byteArrayRead (dbData c k) (off + m) :=
    vault_byte_outside_amt inv fr obs hk (ho.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  rw [show off = off + 0 from rfl, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

private theorem pk_of_bytes {d c : AccountDb} {k : Pubkey} {off : UInt64} {hi : Nat}
    (hfit : off.toNat + 32 ≤ hi) (hnw : off.toNat + 32 < 2 ^ 64)
    (hB : ∀ i < hi, byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i) :
    dbPubkey d k off = dbPubkey c k off := by
  have w (n : UInt64) (hn : n.toNat + 8 ≤ hi) : dbWord d k n = dbWord c k n :=
    byteArrayReadU64_eq_of_bytes fun i hlt => hB (n.toNat + i) (by omega)
  have h8 : (off + 8).toNat = off.toNat + 8 :=
    u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  have h16 : (off + 16).toNat = off.toNat + 16 :=
    u64_add_toNat_noWrap (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
  have h24 : (off + 24).toNat = off.toNat + 24 :=
    u64_add_toNat_noWrap (by
      have : (24 : UInt64).toNat = 24 := rfl
      omega)
  unfold dbPubkey
  rw [w off (by omega), w (off + 8) (by omega), w (off + 16) (by omega), w (off + 24) (by omega)]

private theorem vault_pk_outside {a e k : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e)
    (hk : k = L.quoteVaultKey ∨ k = L.targetEscrowKey) (off : UInt64) (ho : off.toNat + 32 ≤ 64) :
    dbPubkey d k off = dbPubkey c k off :=
  pk_of_bytes ho (by omega) fun _ hlt => vault_byte_outside_amt inv fr obs hk (Or.inl hlt)

private theorem cfg_magic {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e) :
    dbWord d L.cfgKey 0 = dbWord c L.cfgKey 0 :=
  byteArrayReadU64_eq_of_bytes fun i hi => cfg_frozen fr inv obs (0 + i) (Or.inl (by omega))

private theorem cfg_pubkey {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e)
    (off : UInt64) (fit : off.toNat + 32 ≤ 296) :
    dbPubkey d L.cfgKey off = dbPubkey c L.cfgKey off :=
  pk_of_bytes fit (by omega) fun _ hlt => cfg_frozen fr inv obs _ (Or.inl hlt)

private theorem receipt1_linked {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv a L c) (fr : Frame c d (edits1Linked L c e)) (obs : D1Linked L c d e) :
    ∀ k x j, RewardReceiptBound (L.start e) d k x j ↔ RewardReceiptBound L c k x j := by
  intro k x j
  by_cases hc : k = L.cfgKey
  · subst hc
    have hMg := cfg_magic inv fr obs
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
        rw [obs.2.1]
        decide
      have hD1 : (dbWord d e BidOff.magic).toUInt32 ≠ MAGIC_BID := by
        change magic d e ≠ MAGIC_BID
        rw [obs.2.2.1]
        decide
      exact ⟨fun h => False.elim (hD1 h.2.1), fun h => False.elim (hC1 h.2.1)⟩
    · unfold RewardReceiptBound
      rw [fr.owner]
      by_cases ho : dbOwner c k = L.progId
      · have hEq := not_edited inv fr ho hc he
        simp only [RewardDbLayout.start, dbPubkey, dbWord, hEq]
      · simp [ho, RewardDbLayout.start]

/-- Real-funding `StartEpoch` (`op1` under `serializeLinked`) preserves `CompleteRewardDbInv`. -/
theorem op1_linked_preserves_inv {a e coreProgId : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1) (ep : AtKey t 1 e)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
    (ok : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.start e) d := by
  obtain ⟨_, u, hDisp, eq⟩ := ok
  obtain ⟨fr, obs⟩ := mask1_and_obs1_linked inv hDist hb ho ep hDisp eq
  have hPend : dbWord d L.cfgKey RewOff.pendingClaims = dbWord c L.cfgKey RewOff.pendingClaims :=
    byteArrayReadU64_eq_of_bytes fun i hi =>
      cfg_frozen fr inv obs (RewOff.pendingClaims.toNat + i)
        (Or.inr (by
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
    refine ⟨not_edited inv fr hEp.1
      (fun hEq => (by decide : MAGIC_REWARD ≠ MAGIC_EPOCH) (inv.epochs.cfgMagic.symm.trans (hEq ▸ hEp.2.1)))
      (fun hEq => fresh (List.mem_map.mpr ⟨p, hp, hEq⟩)), fun rc hrc => ?_⟩
    have hB := ((inv.receipts.settled p hp).2 rc).mp hrc
    exact not_edited inv fr hB.1
      (fun hEq => (by decide : MAGIC_REWARD ≠ MAGIC_BID) (inv.epochs.cfgMagic.symm.trans (hEq ▸ hB.2.1)))
      (fun hEq => (by decide : (0 : UInt32) ≠ MAGIC_BID) (obs.2.1.symm.trans (hEq ▸ hB.2.1)))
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
      (fr.owner _).trans inv.accounting.binding.cfgOwner,
      (fr.owner _).trans inv.accounting.binding.quoteOwner,
      inv.accounting.binding.targetOwner.elim (fun h => Or.inl ((fr.owner _).trans h))
        (fun h => Or.inr ((fr.owner _).trans h)),
      fun _ hEq => Option.some.inj hEq ▸ (fr.owner _).trans obs.1,
      fun p hp => (fr.owner _).trans (inv.accounting.binding.settledOwner p hp),
      fun rc hrc => (fr.owner _).trans (inv.accounting.binding.receiptOwner rc (List.mem_append_right _ hrc)),
      (cfg_pubkey inv fr obs RewOff.quoteVault (by decide)).trans inv.accounting.binding.quoteKey,
      (cfg_pubkey inv fr obs RewOff.targetEscrow (by decide)).trans inv.accounting.binding.targetKey⟩
  have hAcc : RewardDbInv (L.start e) d := by
    refine ⟨?_, ?_, ?_, ?_, (fun h => by cases h), ?_, ?_, ?_, ?_, (fun h => by cases h), hBind⟩
    · change A L d + R L d + (dbWord d L.cfgKey RewOff.pendingClaims).toNat ≤ bal d L.quoteVaultKey
      have hQ : A L c + R L c + (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤
          bal c L.quoteVaultKey := inv.accounting.quoteBacking
      have hCons := obs.2.2.2.2.2.2.2.2.2.2.2
      rw [hPend]
      omega
    · intro ep' hEq
      cases Option.some.inj hEq
      rw [show (dbWord d e EpochOff.totalBids).toNat = 0 from obs.2.2.2.2.2.2.2.1]
      exact Nat.zero_le _
    · intro ep' hEq
      cases Option.some.inj hEq
      exact obs.2.2.2.2.1
    · intro ep' hEq
      cases Option.some.inj hEq
      exact ⟨obs.2.2.2.2.2.2.1, obs.2.2.2.2.2.2.2.2.1, obs.2.2.2.2.2.2.2.2.2.1,
        obs.2.2.2.2.2.2.2.1.symm⟩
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
  have hRec : RewardReceiptExact (L.start e) d := by
    have hR := receipt1_linked inv fr obs
    have hNoFresh (rc : Pubkey) (epId : UInt64) : ¬ RewardReceiptBound L c rc e epId :=
      inv.receipts.untracked e (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true])
        fresh rc epId
    refine ⟨?_, ?_, (fun h => by cases h), ?_, ?_, ?_⟩
    · intro ep' hEq rc
      cases Option.some.inj hEq
      simp only [RewardDbLayout.start, List.not_mem_nil, false_iff]
      exact fun hb' => hNoFresh rc _ ((hR rc e _).mp hb')
    · intro ep' hEq rc epId hb'
      cases Option.some.inj hEq
      exact False.elim (hNoFresh rc epId ((hR rc e epId).mp hb'))
    · intro p hp
      refine ⟨(inv.receipts.settled p hp).1, fun rc => ?_⟩
      rw [hR]
      have hId : dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId := by
        simp only [dbWord, (hSett p hp).1]
      rw [hId]
      exact (inv.receipts.settled p hp).2 rc
    · intro p hp rc epId hb'
      exact inv.receipts.settledComplete p hp rc epId ((hR rc p.1 epId).mp hb')
    · intro ep' _ hU rc epId hb'
      exact inv.receipts.untracked ep'
        (by simp only [idle, ne_eq, reduceCtorEq, not_false_eq_true]) hU rc epId
        ((hR rc ep' epId).mp hb')
  have hCfgMg : (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD := by
    rw [show RewOff.magic = 0 from rfl, cfg_magic inv fr obs]
    exact inv.epochs.cfgMagic
  have hEpBind : RewardEpochBinding (L.start e) d := by
    refine ⟨hCfgMg, ?_, ?_, inv.epochs.settledDistinct⟩
    · intro ep' hEq
      cases Option.some.inj hEq
      exact ⟨(fr.owner _).trans obs.1, obs.2.2.1, obs.2.2.2.1, obs.2.2.2.2.1, fresh,
        obs.2.2.2.2.2.1⟩
    · intro p hp
      simpa only [RewardDbLayout.start, dbWord, dbPubkey, dbByte, (hSett p hp).1, fr.owner]
        using inv.epochs.settled p hp
  have hBump : dbByte d L.cfgKey RewOff.pdaBump = dbByte c L.cfgKey RewOff.pdaBump :=
    cfg_frozen fr inv obs 4 (Or.inl (by decide))
  have hCust : RewardDbCustody a (L.start e) d := by
    refine ⟨by simpa only [RewardDbLayout.start, hBump] using inv.custody.derived, inv.custody.offCurve,
      (vault_pk_outside inv fr obs (Or.inl rfl) 32 (by decide)).trans inv.custody.quoteAuthority,
      (vault_pk_outside inv fr obs (Or.inr rfl) 32 (by decide)).trans inv.custody.targetAuthority,
      (vault_u32_outside inv fr obs (Or.inl rfl) 72 (Or.inr (by decide))).trans inv.custody.quoteDelegate,
      (vault_u32_outside inv fr obs (Or.inr rfl) 72 (Or.inr (by decide))).trans inv.custody.targetDelegate,
      (vault_u32_outside inv fr obs (Or.inl rfl) 129 (Or.inr (by decide))).trans inv.custody.quoteCloseAuthority,
      (vault_u32_outside inv fr obs (Or.inr rfl) 129 (Or.inr (by decide))).trans inv.custody.targetCloseAuthority,
      (vault_byte_outside_amt inv fr obs (Or.inl rfl) (Or.inr (by decide))).trans inv.custody.quoteInitialized,
      (vault_byte_outside_amt inv fr obs (Or.inr rfl) (Or.inr (by decide))).trans inv.custody.targetInitialized,
      inv.custody.distinct,
      (vault_pk_outside inv fr obs (Or.inl rfl) 0 (by decide)).trans
        (inv.custody.quoteMint.trans (cfg_pubkey inv fr obs RewOff.quoteMint (by decide)).symm),
      (vault_pk_outside inv fr obs (Or.inr rfl) 0 (by decide)).trans
        (inv.custody.targetMint.trans (cfg_pubkey inv fr obs RewOff.targetMint (by decide)).symm),
      (fr.owner L.targetEscrowKey).trans
        (inv.custody.targetProgram.trans (cfg_pubkey inv fr obs RewOff.targetTokProg (by decide)).symm)⟩
  exact ⟨hAcc, hRec, hEpBind, hCust⟩

end Percolator.Verify.TypedRewardLinkedOp1Pres

#print axioms Percolator.Verify.TypedRewardLinkedOp1Pres.op1_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp1Pres."
