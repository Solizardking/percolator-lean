import Percolator.Verify.TypedGovUnlockExists
import Percolator.Verify.TypedGovUnlockSlotTrace

/-!
# End-to-End Governance Unlock Liveness Story & Concrete Non-Vacuity Witness

Closes Percolator issue `#155`:
1. `gov_lock_vote_wait_unlock_liveness`: composes the compiled multi-step history bound
   (`TypedGovUnlockSlotTrace.gov_escrow_trace_unlockSlot_le_max_voted`) with the constructive
   `UnlockVoteCoins` / `GovernanceModule.dispatch` liveness proof
   (`TypedGovUnlockExists.gov_dispatch_unlockVoteCoins_exists`). After any reachable history from
   genesis (`unlockSlot = 0`), once `c.slot ≥ listMaxNat votedEnds` over the proposals on which
   `ownerKey` actually signed `CastVote`, the owner can unlock any backed `0 < amount ≤ escrow.amount`
   via compiled `GovernanceModule.dispatch` under authentic `defaultCpiHandler` SPL `TransferChecked`.
2. `gov_lock_vote_wait_unlock_witness`: concrete non-vacuity witness with a real off-curve escrow
   PDA (`bump = 1`) and `amount = 40 > 0` executing compiled `GovernanceModule.dispatch` and moving
   `40` tokens from `vault (100 → 60)` to `ownerTok (50 → 90)` while debiting `escrow (100 → 60)`.
-/

namespace Percolator.Verify.TypedGovUnlockStory

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockExists
open Percolator.Verify.TypedGovDispatchStep Percolator.Verify.TypedGovUnlockSlotTrace

/-- **Headline End-to-End Lock → Vote → Wait → Unlock Liveness Theorem**:
    From any genesis chain `c0` with `escrowUnlockSlot c0 escrowKey = 0`, after any compiled
    `GovEscrowTrace` reaching a live state `c` whose slot has passed `listMaxNat votedEnds`
    (the maximum `votingEndSlot` over proposals on which `ownerKey` signed `CastVote`), any
    vault-backed positive withdrawal `0 < amount ≤ escrow.amount` succeeds under real compiled
    `handleUnlockVoteCoins` AND `GovernanceModule.dispatch` (with authentic SPL `TransferChecked`),
    debits `escrow.amount` by exact `amount`, transfers exact `amount` from `cfg.vaultKey` to
    `ownerTokKey`, and extends the compiled history trace without adding to `votedEnds`. -/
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
      ownerKey (unlockIx amount) = none := by
    unfold castVoteEnd?
    have hOp2 : byteArrayRead (unlockIx amount) 0 = 2 := by
      unfold unlockIx mkIxU8U64 byteArrayRead
      rfl
    have hNe : ¬ (ownerKey ∈ [ownerKey] ∧ 1 ≤ (unlockIx amount).size ∧
        byteArrayRead (unlockIx amount) 0 = 4) := by
      intro h
      rw [hOp2] at h
      exact absurd h.2.2 (by decide)
    simp only [hNe, ↓reduceIte]
  have hStep : GovEscrowStep cfg escrowKey ownerKey c
      (commitTx c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey] sPost) none := by
    rw [← hNoCast]
    exact GovEscrowStep.govDispatch c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) sPost hE hB hDisp
  exact ⟨hBound, hSlot, sPost, hHandle, hDisp, hExec, hEsc, hAmt, hVault, hDest,
    GovEscrowTrace.step hTr hStep⟩

/-! ### Concrete Non-Vacuity Witness -/

private def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1,
    u64Byte v.toUInt64 2, u64Byte v.toUInt64 3]

private def wU64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

private def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

private def wPubkey (k : Pubkey) : ByteArray :=
  wU64 k.w0 ++ wU64 k.w1 ++ wU64 k.w2 ++ wU64 k.w3

def witnessGovProg : Pubkey := ⟨1, 0, 0, 0⟩
def witnessRealm : Pubkey := ⟨2, 0, 0, 0⟩
def witnessMint : Pubkey := ⟨3, 0, 0, 0⟩
def witnessVault : Pubkey := ⟨4, 0, 0, 0⟩
def witnessEscrow : Pubkey := ⟨5, 0, 0, 0⟩
def witnessOwner : Pubkey := ⟨6, 0, 0, 0⟩
def witnessOwnerTok : Pubkey := ⟨7, 0, 0, 0⟩

/-- Concrete off-curve PDA derived from `[TAG_GOV_ESCROW, witnessRealm, 1]` under `witnessGovProg`. -/
def witnessEscAuth : Pubkey :=
  ⟨3647741291800343739, 13265318307543036672, 2661405444049489786, 14526379052797969079⟩

def witnessCfg : GovRealmCfg where
  govProg := witnessGovProg
  realmKey := witnessRealm
  mintKey := witnessMint
  vaultKey := witnessVault
  escAuthKey := witnessEscAuth
  decimals := 6
  bump := 1

private def witnessRealmData : ByteArray :=
  wU32 GOV_REALM_MAGIC ++ ByteArray.mk #[1, 1, 0, 0] ++
    wPubkey witnessMint ++ wU64 100 ++ wU64 0 ++ wPubkey witnessVault

private def witnessMintData : ByteArray :=
  wZeros 44 ++ ByteArray.mk #[6, 1] ++ wZeros 36

private def witnessSplTokData (tokOwner : Pubkey) (bal : UInt64) : ByteArray :=
  wPubkey witnessMint ++ wPubkey tokOwner ++ wU64 bal ++
    wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

private def witnessEscrowData : ByteArray :=
  wU32 GOV_ESCROW_MAGIC ++ wZeros 4 ++ wPubkey witnessRealm ++
    wPubkey witnessOwner ++ wU64 100 ++ wU64 0

private def witnessAccts : List ChainAcct :=
  [⟨witnessRealm, witnessGovProg, 1000000, witnessRealmData, false⟩,
   ⟨witnessMint, splTokenProgId, 1000000, witnessMintData, false⟩,
   ⟨witnessVault, splTokenProgId, 1000000, witnessSplTokData witnessEscAuth 100, false⟩,
   ⟨witnessEscrow, witnessGovProg, 1000000, witnessEscrowData, false⟩,
   ⟨witnessOwnerTok, splTokenProgId, 1000000, witnessSplTokData witnessOwner 50, false⟩]

def witnessChain0 : Chain where
  accts := fun k => witnessAccts.find? (fun a => a.key == k)
  slot := 100
  keysConsistent := by
    intro k a h
    simpa only [beq_iff_eq] using List.find?_some h

def witnessChain1 : Chain := { witnessChain0 with slot := 250 }

private theorem witnessCfg_wf : witnessCfg.WellFormed := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · change ed25519IsOffCurve witnessEscAuth = true
    decide +kernel

private theorem witnessRealm_live : GovRealmLive witnessCfg witnessChain1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem witnessEscrow_live :
    GovEscrowLive witnessCfg witnessEscrow witnessOwner witnessChain1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem witnessDest_live : GovDestTokenLive witnessCfg witnessOwnerTok witnessChain1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem witnessKeys_distinct :
    UnlockKeysDistinct witnessCfg witnessEscrow witnessOwner witnessOwnerTok := by
  unfold UnlockKeysDistinct unlockMetas mkMetas
  decide +kernel

private theorem witnessSizes_ok : UnlockSizeBounds witnessCfg witnessOwner witnessChain1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals decide +kernel

/-- **Concrete Non-Vacuity Witness for Issue `#155`**:
    All premises of `gov_lock_vote_wait_unlock_liveness` are jointly satisfiable: on concrete
    `witnessChain0 → witnessChain1` with `amount = 40 > 0`, compiled `handleUnlockVoteCoins` AND
    `GovernanceModule.dispatch` succeed under authentic SPL `TransferChecked`, debiting
    `escrow.amount` (`100 → 60`), debiting `vault` (`100 → 60`), crediting `ownerTok` (`50 → 90`),
    and extending the compiled `GovEscrowTrace`. -/
theorem gov_lock_vote_wait_unlock_witness :
    let metas := unlockMetas witnessCfg witnessEscrow witnessOwner witnessOwnerTok
    let ix := unlockIx 40
    let s0 := serializeTx witnessChain1 metas [witnessOwner] ix witnessCfg.govProg
    ∃ sPost,
      handleUnlockVoteCoins ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx witnessChain1 metas [witnessOwner] sPost
      executeChainTxn witnessChain1 witnessCfg.govProg GovernanceModule.dispatch
        metas [witnessOwner] ix = c' ∧
      (escrowAmount c' witnessEscrow).toNat = 60 ∧
      (splTokenAmount c' witnessCfg.vaultKey).toNat = 60 ∧
      (splTokenAmount c' witnessOwnerTok).toNat = 90 ∧
      GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 c' [] := by
  have hTr : GovEscrowTrace witnessCfg witnessEscrow witnessOwner witnessChain0 witnessChain1 [] :=
    GovEscrowTrace.step (GovEscrowTrace.nil witnessChain0)
      (GovEscrowStep.slotTick witnessChain0 250 (by decide))
  have hInit : escrowUnlockSlot witnessChain0 witnessEscrow = 0 := by decide +kernel
  have hEAmt : (escrowAmount witnessChain1 witnessEscrow).toNat = 100 := by decide +kernel
  have hVAmt : (splTokenAmount witnessChain1 witnessCfg.vaultKey).toNat = 100 := by decide +kernel
  have hDAmt : (splTokenAmount witnessChain1 witnessOwnerTok).toNat = 50 := by decide +kernel
  have hLe : (40 : UInt64).toNat ≤ (escrowAmount witnessChain1 witnessEscrow).toNat := by
    rw [hEAmt]
    decide
  have hVB : (40 : UInt64).toNat ≤ (splTokenAmount witnessChain1 witnessCfg.vaultKey).toNat := by
    rw [hVAmt]
    decide
  have hDF : (splTokenAmount witnessChain1 witnessOwnerTok).toNat + (40 : UInt64).toNat < 2 ^ 64 := by
    rw [hDAmt]
    decide
  obtain ⟨-, -, sPost, hH, hD, hEx, -, hAmt, hV, hDest, hTr'⟩ :=
    gov_lock_vote_wait_unlock_liveness witnessCfg_wf hInit hTr
      witnessRealm_live witnessEscrow_live witnessDest_live witnessKeys_distinct witnessSizes_ok
      (by decide) (by decide) hLe hVB hDF
  refine ⟨sPost, hH, hD, hEx, ?_, ?_, ?_, hTr'⟩
  · rw [hAmt, hEAmt]
    rfl
  · rw [hV, hVAmt]
    rfl
  · rw [hDest, hDAmt]
    rfl

end Percolator.Verify.TypedGovUnlockStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockStory."
