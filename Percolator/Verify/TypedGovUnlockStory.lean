import Percolator.Verify.TypedGovUnlockExists
import Percolator.Verify.TypedGovUnlockSlotTrace
import Percolator.Verify.TypedGovWitnessSteps

/-!
# End-to-End Governance Unlock Liveness Story & Concrete Multi-Step Witness

Closes Percolator issue `#155` (including canonical-PDA and full lifecycle witness):
1. `gov_lock_vote_wait_unlock_liveness`: composes the compiled multi-step history bound
   (`TypedGovUnlockSlotTrace.gov_escrow_trace_unlockSlot_le_max_voted`) with the constructive
   `UnlockVoteCoins` / `GovernanceModule.dispatch` liveness proof
   (`TypedGovUnlockExists.gov_dispatch_unlockVoteCoins_exists`).
2. `gov_lock_vote_wait_unlock_witness`: concrete multi-step compiled witness with canonical escrow
   authority PDA (`bump = 255`) executing all 4 lifecycle phases from genesis (`magic = 0`):
   - Step 1: Fresh `LockVoteCoins` (op 1, `100` tokens, authentic SPL `TransferChecked`):
     `escrow` initializes (`0 → GOV_ESCROW_MAGIC`, `amount = 100`, `unlockSlot = 0`),
     `vault : 0 → 100`, `ownerTok : 150 → 50`.
   - Step 2: `CastVote` (op 4, canonical `VoteRecord` PDA `bump = 254`) on live `witnessProp`
     (`votingEndSlot = 200`), raising `escrow.unlockSlot : 0 → 200`, `prop.yesVotes : 0 → 100`,
     and recording `votedEnds = [200]`.
   - Step 3: `slotTick 250` advancing past `votingEndSlot = 200`.
   - Step 4: `UnlockVoteCoins` (op 2, `40` tokens, authentic PDA-signed SPL `TransferChecked`):
     `escrow.amount : 100 → 60`, `vault : 100 → 60`, `ownerTok : 50 → 90`.
-/

namespace Percolator.Verify.TypedGovUnlockStory

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockExists
open Percolator.Verify.TypedGovDispatchStep Percolator.Verify.TypedGovUnlockSlotTrace
open Percolator.Verify.TypedGovFreshLockPrefix Percolator.Verify.TypedGovFreshLockExists
open Percolator.Verify.TypedGovCastVoteRun Percolator.Verify.TypedGovCastVoteExists
open Percolator.Verify.TypedGovWitnessFixture Percolator.Verify.TypedGovWitnessSteps

/-- **Headline End-to-End Lock → Vote → Wait → Unlock Liveness Theorem**:
    From any genesis chain `c0` with `escrowUnlockSlot c0 escrowKey = 0`, after any compiled
    `GovEscrowTrace` reaching a live state `c` whose slot has passed `listMaxNat votedEnds`
    (the maximum `votingEndSlot` over proposals on which `ownerKey` signed `CastVote` on
    `escrowKey`), any vault-backed positive withdrawal `0 < amount ≤ escrow.amount` succeeds under
    real compiled `handleUnlockVoteCoins` AND `GovernanceModule.dispatch` (with authentic SPL
    `TransferChecked`), debits `escrow.amount` by exact `amount`, transfers exact `amount` from
    `cfg.vaultKey` to `ownerTokKey`, and extends the compiled history trace without adding to
    `votedEnds`. -/
theorem gov_lock_vote_wait_unlock_liveness {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c0 c : Chain} {votedEnds : List Nat} {amount : UInt64}
    (hWf : cfg.WellFormed)
    (hInit : escrowUnlockSlot c0 escrowKey = 0)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds)
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hWait : listMaxNat votedEnds ≤ c.slot.toNat)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := unlockMetas cfg escrowKey ownerKey ownerTokKey
    let ix := unlockIx amount
    let s0 := serializeTx c metas [ownerKey] ix cfg.govProg
    (escrowUnlockSlot c escrowKey).toNat ≤ listMaxNat votedEnds ∧
    (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat ∧
    ∃ sPost,
      handleUnlockVoteCoins ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix = c' ∧
      escrowRecord c' escrowKey =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } ∧
      (escrowAmount c' escrowKey).toNat = (escrowAmount c escrowKey).toNat - amount.toNat ∧
      (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - amount.toNat ∧
      (splTokenAmount c' ownerTokKey).toNat = (splTokenAmount c ownerTokKey).toNat + amount.toNat ∧
      GovEscrowTrace cfg escrowKey ownerKey c0 c' votedEnds := by
  have hBound : (escrowUnlockSlot c escrowKey).toNat ≤ listMaxNat votedEnds :=
    gov_escrow_trace_unlockSlot_le_max_voted hWf hTr hInit
  have hSlot : (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat :=
    Nat.le_trans hBound hWait
  obtain ⟨sPost, hHandle, hDisp, hExec, hEsc, hAmt, hVault, hDest⟩ :=
    gov_dispatch_unlockVoteCoins_exists hWf hR hE hD hDist hSz hPos hLe hSlot hVaultBal hDestFit
  have hB : AgaveTxBounds c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) := unlockBounds hR hE hD hSz amount
  have hNoCast : castVoteEnd? c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      escrowKey ownerKey (unlockIx amount) = none := by
    unfold castVoteEnd?
    have hOp2 : byteArrayRead (unlockIx amount) 0 = 2 := by
      unfold unlockIx mkIxU8U64 byteArrayRead
      rfl
    have hNe : ¬ (ownerKey ∈ [ownerKey] ∧ 1 ≤ (unlockIx amount).size ∧
        byteArrayRead (unlockIx amount) 0 = 4 ∧
        (unlockMetas cfg escrowKey ownerKey ownerTokKey)[1]?.map TxAccMeta.key = some escrowKey ∧
        (unlockMetas cfg escrowKey ownerKey ownerTokKey)[3]?.map TxAccMeta.key = some ownerKey) := by
      intro h
      rw [hOp2] at h
      exact absurd h.2.2.1 (by decide)
    simp only [hNe, ↓reduceIte]
  have hStep : GovEscrowStep cfg escrowKey ownerKey c
      (commitTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey] sPost) none := by
    rw [← hNoCast]
    exact GovEscrowStep.govDispatch c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) sPost hE hB hDisp
  exact ⟨hBound, hSlot, sPost, hHandle, hDisp, hExec, hEsc, hAmt, hVault, hDest,
    GovEscrowTrace.step hTr hStep⟩

/-- **Concrete 4-Step Lock → CastVote → Wait → Unlock Non-Vacuity Witness (Canonical Bump `255`)**:
    Starting from fresh genesis `witnessChain0` (`escrow.magic = 0`, `vault = 0`, `ownerTok = 150`,
    `slot = 100`), executes real compiled `GovernanceModule.dispatch` through:
    1. Fresh `LockVoteCoins` (`100` tokens): `vault = 100`, `ownerTok = 50`, `escrow.amount = 100`,
    2. `CastVote` on `witnessProp` (`votingEndSlot = 200`): `unlockSlot = 200`, `yesVotes = 100`,
       `votedEnds = [200]`,
    3. `slotTick 250` (`250 ≥ 200`),
    4. `UnlockVoteCoins` (`40` tokens): `escrow.amount = 60`, `vault = 60`, `ownerTok = 90`,
    inhabiting `GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 c4 [200]`. -/
theorem gov_lock_vote_wait_unlock_witness :
    ∃ (c1 c2 c3 c4 : Chain) (sLock sVote sUnl : SvmState),
      let lockM := lockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok
      let lockSg := [witnessOwner, witnessEscrow]
      let voteM := castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner
      let unlM := unlockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok
      GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx witnessChain0 lockM lockSg (lockIx 100) witnessCfg.govProg) = .ok () sLock ∧
      c1 = commitTx witnessChain0 lockM lockSg sLock ∧
      GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c1 voteM [witnessOwner] castVoteIx witnessCfg.govProg) = .ok () sVote ∧
      c2 = commitTx c1 voteM [witnessOwner] sVote ∧
      c3 = { c2 with slot := 250 } ∧
      GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c3 unlM [witnessOwner] (unlockIx 40) witnessCfg.govProg) = .ok () sUnl ∧
      c4 = commitTx c3 unlM [witnessOwner] sUnl ∧
      (escrowUnlockSlot c2 witnessEscrow).toNat = 200 ∧
      (escrowAmount c4 witnessEscrow).toNat = 60 ∧
      (splTokenAmount c4 witnessCfg.vaultKey).toNat = 60 ∧
      (splTokenAmount c4 witnessOwnerTok).toNat = 90 ∧
      GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 c4 [200] := by
  obtain ⟨m⟩ := witness_lock_and_castVote
  have hStep1 : GovEscrowStep witnessCfg witnessEscrow witnessOwner witnessChain0 m.c1 none := by
    rw [m.hC1]
    exact GovEscrowStep.govDispatchFreshLock witnessChain0 _ _ _ m.sLock witnessRealm_live0 m.hB1
      rfl rfl rfl (by decide +kernel) ⟨by decide, by decide⟩ m.hDisp1
  have hTr1 : GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 m.c1 [] :=
    GovEscrowTrace.step (GovEscrowTrace.nil witnessChain0) hStep1
  have hStep2 : GovEscrowStep witnessCfg witnessEscrow witnessOwner m.c1 m.c2 (some 200) := by
    rw [m.hC2, ← m.hCastEnd]
    exact GovEscrowStep.govDispatch m.c1 _ _ _ m.sVote m.hPost1.escrowLive m.hB2 m.hDisp2
  have hTr2 : GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 m.c2 [200] :=
    GovEscrowTrace.step hTr1 hStep2
  let c3 : Chain := { m.c2 with slot := 250 }
  have hTr3 : GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 c3 [200] :=
    GovEscrowTrace.step hTr2 (GovEscrowStep.slotTick m.c2 250 (by
      rw [m.hSlot2]
      decide))
  have hR3 : GovRealmLive witnessCfg c3 :=
    ⟨m.hR2.realmExists, m.hR2.realmOwner, m.hR2.realmSize, m.hR2.realmMagic, m.hR2.realmMint,
     m.hR2.realmVault, m.hR2.realmBump, m.hR2.realmPeriodPos, m.hR2.mintExists, m.hR2.mintOwner,
     m.hR2.mintSize, m.hR2.mintInit, m.hR2.mintDecimals, m.hR2.mintNoFreeze, m.hR2.vaultExists,
     m.hR2.vaultOwner, m.hR2.vaultSize, m.hR2.vaultInit, m.hR2.vaultMint, m.hR2.vaultAuth,
     m.hR2.vaultNoDelegate, m.hR2.vaultNonNative, m.hR2.vaultNoClose⟩
  have hEL3 : GovEscrowLive witnessCfg witnessEscrow witnessOwner c3 :=
    ⟨m.hEL2.exists_, m.hEL2.ownerProg, m.hEL2.size, m.hEL2.magic, m.hEL2.realm, m.hEL2.owner⟩
  have hD3 : GovDestTokenLive witnessCfg witnessOwnerTok c3 :=
    ⟨m.hD2.exists_, m.hD2.ownerProg, m.hD2.size, m.hD2.initialized, m.hD2.mint,
     m.hD2.nonNative, m.hD2.neVault⟩
  have hSz3 : UnlockSizeBounds witnessCfg witnessOwner c3 :=
    ⟨by change (m.c2.acctOrEmpty witnessOwner).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [m.hOwn2Eq]
        decide +kernel,
     by change (m.c2.acctOrEmpty witnessEscAuth).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [m.hAuth2Eq]
        decide +kernel,
     by change (m.c2.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH
        unfold Chain.acctOrEmpty
        rw [m.hTok2Eq]
        decide +kernel⟩
  have hEAmt3 : (escrowAmount c3 witnessEscrow).toNat = 100 := m.hEAmt2
  have hVAmt3 : (splTokenAmount c3 witnessCfg.vaultKey).toNat = 100 := m.hVAmt2
  have hDAmt3 : (splTokenAmount c3 witnessOwnerTok).toNat = 50 := m.hDAmt2
  obtain ⟨-, -, sUnl, -, hDisp4, -, -, hAmt4, hV4, hDest4, hTr4⟩ :=
    gov_lock_vote_wait_unlock_liveness (amount := 40) witnessCfg_wf (by decide +kernel) hTr3
      hR3 hEL3 hD3 witnessUnlockKeys_distinct hSz3
      (by change listMaxNat [200] ≤ (250 : UInt64).toNat
          decide)
      (by decide)
      (by rw [hEAmt3]
          decide)
      (by rw [hVAmt3]
          decide)
      (by rw [hDAmt3]
          decide)
  refine ⟨m.c1, m.c2, c3, commitTx c3 _ [witnessOwner] sUnl, m.sLock, m.sVote, sUnl,
    m.hDisp1, m.hC1, m.hDisp2, m.hC2, rfl, hDisp4, rfl, m.hUnl2, ?_, ?_, ?_, hTr4⟩
  · rw [hAmt4, hEAmt3]
    rfl
  · rw [hV4, hVAmt3]
    rfl
  · rw [hDest4, hDAmt3]
    rfl

end Percolator.Verify.TypedGovUnlockStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockStory."
