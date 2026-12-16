import Percolator.Verify.AbstractGovUnlockSlotTrace
import Percolator.Verify.TypedGovWitnessFixture

/-!
# Shared Compiled Witness Prefix: Fresh `LockVoteCoins` (100) → `CastVote` (`votingEndSlot = 200`)

Executes the first two compiled `GovernanceModule.dispatch` transactions starting from canonical
`bump = 255` genesis `witnessChain0`:
1. Fresh `LockVoteCoins` (op 1, `100` tokens, authentic SPL `TransferChecked`):
   `escrow : 0 → 100`, `vault : 0 → 100`, `ownerTok : 150 → 50`.
2. `CastVote` (op 4, canonical `VoteRecord` PDA `bump = 254`) on `witnessProp` (`votingEndSlot = 200`):
   `yesVotes : 0 → 100`, `escrow.unlockSlot : 0 → 200`.

Reused by both `AbstractGovUnlockStory` (4-step `#155` lifecycle witness) and `AbstractGovSafetyWitness`
(5-step `#154` escrow solvency + `FinalizeProposal` authorization witness).
-/

namespace Percolator.Verify.TypedGovWitnessSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockSlotTrace
open Percolator.Verify.AbstractGovFreshLockPrefix Percolator.Verify.AbstractGovFreshLockCommit
open Percolator.Verify.AbstractGovFreshLockExists
open Percolator.Verify.TypedGovCastVoteRun Percolator.Verify.TypedGovCastVoteExists
open Percolator.Verify.TypedGovWitnessFixture

/-- Bundled state and verified properties after executing compiled `LockVoteCoins` (100) and
    `CastVote` (`votingEndSlot = 200`) from `witnessChain0`. -/
structure WitnessLockVoteMid where
  c1 : Chain
  c2 : Chain
  sLock : SvmState
  sVote : SvmState
  hDisp1 : GovernanceModule.dispatch ACC_MEM_LO
    (serializeTx witnessChain0 (lockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
      [witnessOwner, witnessEscrow] (lockIx 100) witnessCfg.govProg) = .ok () sLock
  hC1 : c1 = commitTx witnessChain0 (lockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
    [witnessOwner, witnessEscrow] sLock
  hB1 : AgaveTxBounds witnessChain0 (lockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
    [witnessOwner, witnessEscrow] (lockIx 100)
  hPost1 : FreshLockPost witnessCfg witnessEscrow witnessOwner witnessOwnerTok 100 witnessChain0 c1
  hDisp2 : GovernanceModule.dispatch ACC_MEM_LO
    (serializeTx c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
      [witnessOwner] castVoteIx witnessCfg.govProg) = .ok () sVote
  hC2 : c2 = commitTx c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
    [witnessOwner] sVote
  hB2 : AgaveTxBounds c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
    [witnessOwner] castVoteIx
  hSlot1 : c1.slot = 100
  hSlot2 : c2.slot = 100
  hCastEnd : castVoteEnd? c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
    [witnessOwner] witnessEscrow witnessOwner castVoteIx = some 200
  hR2 : GovRealmLive witnessCfg c2
  hEL2 : GovEscrowLive witnessCfg witnessEscrow witnessOwner c2
  hD2 : GovDestTokenLive witnessCfg witnessOwnerTok c2
  hEAmt2 : (escrowAmount c2 witnessEscrow).toNat = 100
  hUnl2 : (escrowUnlockSlot c2 witnessEscrow).toNat = 200
  hVAmt2 : (splTokenAmount c2 witnessCfg.vaultKey).toNat = 100
  hDAmt2 : (splTokenAmount c2 witnessOwnerTok).toNat = 50
  hPEx2 : (c2.accts witnessProp).isSome = true
  hPOwn2 : (c2.acctOrEmpty witnessProp).owner = witnessCfg.govProg
  hPSz2 : (c2.acctOrEmpty witnessProp).data.size = GovProposal.size.toNat
  hProp2 : GovProposal.readBytes (c2.acctOrEmpty witnessProp).data =
    { GovProposal.readBytes (witnessChain0.acctOrEmpty witnessProp).data with yesVotes := 100 }
  hR2A : c2.acctOrEmpty witnessRealm = witnessChain0.acctOrEmpty witnessRealm
  hM2A : c2.acctOrEmpty witnessMint = witnessChain0.acctOrEmpty witnessMint
  hOwn2Eq : c2.accts witnessOwner = witnessChain0.accts witnessOwner
  hAuth2Eq : c2.accts witnessEscAuth = witnessChain0.accts witnessEscAuth
  hTok2Eq : c2.accts splTokenProgId = witnessChain0.accts splTokenProgId

/-- Constructive 2-step compiled prefix `witnessChain0 → c1 (LockVoteCoins 100) → c2 (CastVote)`. -/
theorem witness_lock_and_castVote : Nonempty WitnessLockVoteMid := by
  obtain ⟨sLock, -, hDisp1, -, hPost1⟩ :=
    gov_dispatch_freshLock_exists (amount := 100) witnessCfg_wf witnessRealm_live0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      witnessLockSrc_live0 witnessLockKeys_distinct (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
  let c1 := commitTx witnessChain0 (lockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok)
    [witnessOwner, witnessEscrow] sLock
  have hB1 := lockBounds witnessLockKeys_distinct witnessRealm_live0 (by decide +kernel)
    witnessLockSrc_live0 (by decide +kernel) (by decide +kernel) 100
  have hR1 : GovRealmLive witnessCfg c1 :=
    realmLive_of_freshLock witnessRealm_live0 hPost1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hD1 : GovDestTokenLive witnessCfg witnessOwnerTok c1 :=
    destLive_of_freshLock witnessLockSrc_live0.destLive hPost1
  have hProp1Eq := hPost1.cleanOther witnessProp (by decide) (by decide) (by decide)
  have hVRec1Eq := hPost1.cleanOther witnessVoteRec (by decide) (by decide) (by decide)
  have hOwn1Eq := hPost1.cleanOther witnessOwner (by decide) (by decide) (by decide)
  have hP1A : c1.acctOrEmpty witnessProp = witnessChain0.acctOrEmpty witnessProp := by
    unfold Chain.acctOrEmpty
    rw [hProp1Eq]
  have hV1A : c1.acctOrEmpty witnessVoteRec = witnessChain0.acctOrEmpty witnessVoteRec := by
    unfold Chain.acctOrEmpty
    rw [hVRec1Eq]
  have hO1A : c1.acctOrEmpty witnessOwner = witnessChain0.acctOrEmpty witnessOwner := by
    unfold Chain.acctOrEmpty
    rw [hOwn1Eq]
  have hSlot1 : c1.slot = 100 := rfl
  have hEAmt1 : escrowAmount c1 witnessEscrow = 100 := congrArg VoteEscrow.amount hPost1.escrowRec
  obtain ⟨sVote, -, hDisp2, hB2, hEsc2, hProp2Raw, hEL2, hPEx2, hPOwn2, hPSz2, hClean2⟩ :=
    gov_dispatch_castVote_exists (cfg := witnessCfg) (c := c1) (vBump := 254)
      witnessCastKeys_distinct
      (by rw [hP1A]
          decide +kernel)
      (by rw [hProp1Eq]
          decide +kernel)
      (by rw [hP1A]
          decide +kernel)
      (by rw [hP1A]
          decide +kernel)
      (by rw [hP1A]
          decide +kernel)
      hPost1.escrowLive
      (by rw [hV1A]
          decide +kernel)
      (by rw [hV1A]
          decide +kernel)
      (by rw [hV1A]
          decide +kernel)
      witnessVotePda
      (by rw [hO1A]
          decide +kernel)
      (by rw [hSlot1, hP1A]
          decide +kernel)
      (by rw [hEAmt1]
          decide)
      (by rw [hP1A, hEAmt1]
          decide +kernel)
  let c2 := commitTx c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
    [witnessOwner] sVote
  have hCastEnd : castVoteEnd? c1 (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)
      [witnessOwner] witnessEscrow witnessOwner castVoteIx = some 200 := by
    unfold castVoteEnd?
    have hC : witnessOwner ∈ [witnessOwner] ∧ 1 ≤ castVoteIx.size ∧ byteArrayRead castVoteIx 0 = 4 ∧
        (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)[1]?.map TxAccMeta.key =
          some witnessEscrow ∧
        (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)[3]?.map TxAccMeta.key =
          some witnessOwner := by decide
    simp only [hC]
    have hM0 : (castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner)[0]?.map TxAccMeta.key =
        some witnessProp := rfl
    rw [hM0]
    change some (byteArrayReadU64 (c1.acctOrEmpty witnessProp).data 120).toNat = some 200
    rw [hP1A]
    decide +kernel
  have hR2 : GovRealmLive witnessCfg c2 :=
    realmLive_of_accts hR1 (hClean2 witnessRealm (by decide) (by decide) (by decide))
      (hClean2 witnessMint (by decide) (by decide) (by decide))
      (hClean2 witnessVault (by decide) (by decide) (by decide))
  have hD2 : GovDestTokenLive witnessCfg witnessOwnerTok c2 :=
    destLive_of_acct hD1 (hClean2 witnessOwnerTok (by decide) (by decide) (by decide))
  have hEAmt2 : (escrowAmount c2 witnessEscrow).toNat = 100 := by
    unfold escrowAmount
    rw [hEsc2]
    change (escrowAmount c1 witnessEscrow).toNat = 100
    rw [hEAmt1]
    rfl
  have hUnl2 : (escrowUnlockSlot c2 witnessEscrow).toNat = 200 := by
    unfold escrowUnlockSlot
    rw [hEsc2]
    have hU1 : escrowUnlockSlot c1 witnessEscrow = 0 := congrArg VoteEscrow.unlockSlot hPost1.escrowRec
    change (maxU64 (escrowUnlockSlot c1 witnessEscrow)
      (GovProposal.readBytes (c1.acctOrEmpty witnessProp).data).votingEndSlot).toNat = 200
    rw [hU1, hP1A]
    decide +kernel
  have hVAmt2 : (splTokenAmount c2 witnessCfg.vaultKey).toNat = 100 := by
    have hV2 : c2.accts witnessCfg.vaultKey = c1.accts witnessCfg.vaultKey :=
      hClean2 witnessVault (by decide) (by decide) (by decide)
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hV2]
    change (splTokenAmount c1 witnessCfg.vaultKey).toNat = 100
    rw [hPost1.vaultBal]
    decide +kernel
  have hDAmt2 : (splTokenAmount c2 witnessOwnerTok).toNat = 50 := by
    have hD2Eq : c2.accts witnessOwnerTok = c1.accts witnessOwnerTok :=
      hClean2 witnessOwnerTok (by decide) (by decide) (by decide)
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hD2Eq]
    change (splTokenAmount c1 witnessOwnerTok).toNat = 50
    rw [hPost1.srcBal]
    decide +kernel
  have hProp2 : GovProposal.readBytes (c2.acctOrEmpty witnessProp).data =
      { GovProposal.readBytes (witnessChain0.acctOrEmpty witnessProp).data with yesVotes := 100 } := by
    rw [hProp2Raw, hP1A, hEAmt1]
    decide +kernel
  have hR2A : c2.acctOrEmpty witnessRealm = witnessChain0.acctOrEmpty witnessRealm := by
    unfold Chain.acctOrEmpty
    rw [hClean2 witnessRealm (by decide) (by decide) (by decide),
      hPost1.cleanOther witnessRealm (by decide) (by decide) (by decide)]
  have hM2A : c2.acctOrEmpty witnessMint = witnessChain0.acctOrEmpty witnessMint := by
    unfold Chain.acctOrEmpty
    rw [hClean2 witnessMint (by decide) (by decide) (by decide),
      hPost1.cleanOther witnessMint (by decide) (by decide) (by decide)]
  exact ⟨⟨c1, c2, sLock, sVote, hDisp1, rfl, hB1, hPost1, hDisp2, rfl, hB2, hSlot1, rfl,
    hCastEnd, hR2, hEL2, hD2, hEAmt2, hUnl2, hVAmt2, hDAmt2, hPEx2, hPOwn2, hPSz2, hProp2, hR2A, hM2A,
    (hClean2 witnessOwner (by decide) (by decide) (by decide)).trans hOwn1Eq,
    (hClean2 witnessEscAuth (by decide) (by decide) (by decide)).trans
      (hPost1.cleanOther witnessEscAuth (by decide) (by decide) (by decide)),
    (hClean2 splTokenProgId (by decide) (by decide) (by decide)).trans
      (hPost1.cleanOther splTokenProgId (by decide) (by decide) (by decide))⟩⟩

end Percolator.Verify.TypedGovWitnessSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovWitnessSteps."
