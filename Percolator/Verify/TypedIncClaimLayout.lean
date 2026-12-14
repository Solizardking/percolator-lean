import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedGovUnlockLayout
import Percolator.Verify.TypedIncClaimMath

/-!
# Incentives Claim Layout, Pool/Checkpoint Predicates, and Serialized Bundle

Defines deployment identity (`IncPoolCfg`, `IncPoolCfg.WellFormed` using canonical `tryFindPda`),
pure chain readbacks (`cfgRecord`, `poolRecord`, `chkRecord`, `splMintSupply`, `splTokenAmount`),
live account predicates (`IncCfgLive`, `IncPoolLive`, `IncChkLive`, `IncMintLive`,
`IncDestTokenLive`), live-checkpoint enumeration (`ChkEnumeration`, `unclaimedScoreSum`,
`liveClaimedScoreSum`, `liveScoreSum`), and the canonical 8-account `ClaimEpoch` transaction
builder (`claimMetas`, `claimIx`, `claimBundle`).
-/

namespace Percolator.Verify.TypedIncClaimLayout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimMath

/-- Deployment identity of one epoch pool `(cfgKey, targetKey, epoch)` and its canonical PDAs. -/
structure IncPoolCfg where
  incProg : Pubkey
  cfgKey : Pubkey
  targetKey : Pubkey
  poolKey : Pubkey
  mintKey : Pubkey
  incAuthKey : Pubkey
  epoch : UInt64
  bump : UInt8

/-- Pure deployment facts: program isolation + canonical `tryFindPda` mint authority & pool PDAs. -/
structure IncPoolCfg.WellFormed (cfg : IncPoolCfg) : Prop where
  incNeSpl : cfg.incProg ≠ splTokenProgId
  incNeSys : cfg.incProg ≠ systemProgId
  mintAuthPda : tryFindPda (u32ToLeBytes TAG_INC_MINT ++ pubkeyToBytes cfg.cfgKey)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes cfg.incAuthKey, cfg.bump)
  poolPda : ∃ pbump, tryFindPda
    (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes cfg.targetKey ++ u64ToLeBytes cfg.epoch)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes cfg.poolKey, pbump)

/-- Canonical `tryFindPda` mint authority satisfies `pdaDerive` for the 3-seed PDA signer. -/
theorem IncPoolCfg.WellFormed.pdaMatch {cfg : IncPoolCfg} (hWf : cfg.WellFormed) :
    pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg) =
      pubkeyToBytes cfg.incAuthKey := by
  obtain ⟨_, _, hHash, _, _, _⟩ := tryFindPda_some_spec _ _ hWf.mintAuthPda
  unfold pdaDerive pda3SeedsBytes
  exact hHash.symm

/-- Canonical `tryFindPda` mint authority is guaranteed Ed25519 off-curve. -/
theorem IncPoolCfg.WellFormed.offCurve {cfg : IncPoolCfg} (hWf : cfg.WellFormed) :
    ConcreteIsOffCurvePda cfg.incAuthKey := by
  obtain ⟨_, _, _, _, hOff, _⟩ := tryFindPda_some_spec _ _ hWf.mintAuthPda
  exact (concreteIsOffCurvePda_iff_isOffCurveBytes cfg.incAuthKey).mpr hOff

/-- Read an `IncentiveConfig` record directly from chain account bytes. -/
def cfgRecord (c : Chain) (cfgKey : Pubkey) : IncentiveConfig :=
  IncentiveConfig.readBytes (c.acctOrEmpty cfgKey).data

/-- Read an `EpochPool` record directly from chain account bytes. -/
def poolRecord (c : Chain) (poolKey : Pubkey) : EpochPool :=
  EpochPool.readBytes (c.acctOrEmpty poolKey).data

/-- Read a `ReceiptCheckpoint` record directly from chain account bytes. -/
def chkRecord (c : Chain) (chkKey : Pubkey) : ReceiptCheckpoint :=
  ReceiptCheckpoint.readBytes (c.acctOrEmpty chkKey).data

/-- Read classic SPL Token v1 mint `supply` (`u64` at offset 36) from chain account bytes. -/
def splMintSupply (c : Chain) (mintKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mintKey).data 36

/-- Read classic SPL Token v1 token account `owner` (`Pubkey` at offset 32) from chain account bytes. -/
def splTokenOwner (c : Chain) (tokKey : Pubkey) : Pubkey :=
  byteArrayReadPubkey (c.acctOrEmpty tokKey).data 32

/-- Live `EpochPool` account owned by `incProg`. -/
def isLiveEpochPool (incProg : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  ∃ a, c.accts k = some a ∧ a.owner = incProg ∧ a.data.size = EpochPool.size.toNat ∧
    (EpochPool.readBytes a.data).magic = INC_POOL_MAGIC

/-- Live `ReceiptCheckpoint` bound to `(cfg.cfgKey, cfg.targetKey, cfg.epoch)`. -/
def isLiveChkFor (cfg : IncPoolCfg) (c : Chain) (k : Pubkey) : Prop :=
  ∃ a, c.accts k = some a ∧ a.owner = cfg.incProg ∧ a.data.size = ReceiptCheckpoint.size.toNat ∧
    (ReceiptCheckpoint.readBytes a.data).magic = INC_CHK_MAGIC ∧
    (ReceiptCheckpoint.readBytes a.data).cfg = cfg.cfgKey ∧
    (ReceiptCheckpoint.readBytes a.data).target = cfg.targetKey ∧
    (ReceiptCheckpoint.readBytes a.data).lastEpoch = cfg.epoch

/-- Sound and complete finite enumeration of all live checkpoints bound to `(cfg, target, epoch)`. -/
structure ChkEnumeration (cfg : IncPoolCfg) (keys : List Pubkey) (c : Chain) : Prop where
  nodup : keys.Nodup
  sound : ∀ k ∈ keys, isLiveChkFor cfg c k
  complete : ∀ k, isLiveChkFor cfg c k → k ∈ keys

/-- Checkpoint score if unclaimed (`hasClaimed = 0`), else `0`. -/
def unclaimedScoreOf (c : Chain) (k : Pubkey) : Nat :=
  if (chkRecord c k).hasClaimed = 0 then (chkRecord c k).epochScore.toNat else 0

/-- Checkpoint score if claimed (`hasClaimed ≠ 0`), else `0`. -/
def claimedScoreOf (c : Chain) (k : Pubkey) : Nat :=
  if (chkRecord c k).hasClaimed = 0 then 0 else (chkRecord c k).epochScore.toNat

/-- Sum of `epochScore` over all live unclaimed checkpoints in `keys`. -/
def unclaimedScoreSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (unclaimedScoreOf c)).sum

/-- Sum of `epochScore` over all live already-claimed checkpoints in `keys`. -/
def liveClaimedScoreSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (claimedScoreOf c)).sum

/-- Total `epochScore` across all live checkpoints in `keys` (unclaimed + claimed). -/
def liveScoreSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (fun k => (chkRecord c k).epochScore.toNat)).sum

theorem liveScoreSum_eq_split (c : Chain) (keys : List Pubkey) :
    liveScoreSum c keys = unclaimedScoreSum c keys + liveClaimedScoreSum c keys := by
  unfold liveScoreSum unclaimedScoreSum liveClaimedScoreSum
  rw [← sumMap_add]
  refine sumMap_congr fun k _ => ?_
  unfold unclaimedScoreOf claimedScoreOf
  by_cases h : (chkRecord c k).hasClaimed = 0
  · simp [h]
  · simp [h]

/-- Exact claim-open slot of `cfg.epoch` read from `cfg.cfgKey` on chain `c`. -/
def cfgClaimOpenSlot (cfg : IncPoolCfg) (c : Chain) : Nat :=
  claimOpenSlotNat (cfgRecord c cfg.cfgKey).genesisSlot.toNat
    (cfgRecord c cfg.cfgKey).epochLenSlots.toNat cfg.epoch.toNat

/-- On-chain live state of the `IncentiveConfig` account (birth-frozen fields). -/
structure IncCfgLive (cfg : IncPoolCfg) (c : Chain) : Prop where
  exists_ : (c.accts cfg.cfgKey).isSome = true
  ownerProg : (c.acctOrEmpty cfg.cfgKey).owner = cfg.incProg
  size : (c.acctOrEmpty cfg.cfgKey).data.size = IncentiveConfig.size.toNat
  magic : (cfgRecord c cfg.cfgKey).magic = INC_CFG_MAGIC
  mint : (cfgRecord c cfg.cfgKey).mint = cfg.mintKey
  bump : (cfgRecord c cfg.cfgKey).pdaBump = cfg.bump
  epochLenGe2 : 2 ≤ (cfgRecord c cfg.cfgKey).epochLenSlots.toNat
  claimOpenFit : cfgClaimOpenSlot cfg c < 2 ^ 64

/-- On-chain live state of the tracked `EpochPool` account. -/
structure IncPoolLive (cfg : IncPoolCfg) (c : Chain) : Prop where
  exists_ : (c.accts cfg.poolKey).isSome = true
  ownerProg : (c.acctOrEmpty cfg.poolKey).owner = cfg.incProg
  size : (c.acctOrEmpty cfg.poolKey).data.size = EpochPool.size.toNat
  magic : (poolRecord c cfg.poolKey).magic = INC_POOL_MAGIC
  cfgMatch : (poolRecord c cfg.poolKey).cfg = cfg.cfgKey
  targetMatch : (poolRecord c cfg.poolKey).target = cfg.targetKey
  epochMatch : (poolRecord c cfg.poolKey).epoch = cfg.epoch
  capLeTerminal : (poolRecord c cfg.poolKey).epochMintCap.toNat ≤
    (cfgRecord c cfg.cfgKey).terminalEpochMint.toNat

/-- On-chain live state of one `ReceiptCheckpoint` bound to `(cfg, ownerKey)`. -/
structure IncChkLive (cfg : IncPoolCfg) (chkKey ownerKey : Pubkey) (c : Chain) : Prop where
  exists_ : (c.accts chkKey).isSome = true
  ownerProg : (c.acctOrEmpty chkKey).owner = cfg.incProg
  size : (c.acctOrEmpty chkKey).data.size = ReceiptCheckpoint.size.toNat
  magic : (chkRecord c chkKey).magic = INC_CHK_MAGIC
  cfgMatch : (chkRecord c chkKey).cfg = cfg.cfgKey
  targetMatch : (chkRecord c chkKey).target = cfg.targetKey
  ownerMatch : (chkRecord c chkKey).owner = ownerKey
  epochMatch : (chkRecord c chkKey).lastEpoch = cfg.epoch

theorem IncChkLive.to_isLiveChkFor {cfg : IncPoolCfg} {chkKey ownerKey : Pubkey} {c : Chain}
    (hK : IncChkLive cfg chkKey ownerKey c) : isLiveChkFor cfg c chkKey := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hK.exists_
  have hAo : c.acctOrEmpty chkKey = a := by simp [Chain.acctOrEmpty, ha]
  refine ⟨a, ha, hAo ▸ hK.ownerProg, hAo ▸ hK.size, ?_, ?_, ?_, ?_⟩
  · simpa [chkRecord, hAo] using hK.magic
  · simpa [chkRecord, hAo] using hK.cfgMatch
  · simpa [chkRecord, hAo] using hK.targetMatch
  · simpa [chkRecord, hAo] using hK.epochMatch

/-- On-chain live SPL Token v1 mint with mint authority set to `cfg.incAuthKey`. -/
structure IncMintLive (cfg : IncPoolCfg) (c : Chain) : Prop where
  exists_ : (c.accts cfg.mintKey).isSome = true
  ownerProg : (c.acctOrEmpty cfg.mintKey).owner = splTokenProgId
  size : (c.acctOrEmpty cfg.mintKey).data.size = 82
  mintAuthOpt : byteArrayReadU32 (c.acctOrEmpty cfg.mintKey).data 0 = 1
  mintAuth : byteArrayReadPubkey (c.acctOrEmpty cfg.mintKey).data 4 = cfg.incAuthKey
  initialized : byteArrayRead (c.acctOrEmpty cfg.mintKey).data 45 = 1

/-- On-chain live SPL Token v1 destination token account for `cfg.mintKey`. -/
structure IncDestTokenLive (cfg : IncPoolCfg) (destTokKey : Pubkey) (c : Chain) : Prop where
  exists_ : (c.accts destTokKey).isSome = true
  ownerProg : (c.acctOrEmpty destTokKey).owner = splTokenProgId
  size : (c.acctOrEmpty destTokKey).data.size = 165
  mint : byteArrayReadPubkey (c.acctOrEmpty destTokKey).data 0 = cfg.mintKey
  initialized : byteArrayRead (c.acctOrEmpty destTokKey).data 108 = 1

/-- Canonical 8-account meta list for `ClaimEpoch` (op 3):
    `[cfg, pool(W), chk(W), owner(S), mint(W), destTok(W), incAuth, tokProg]`. -/
def claimMetas (cfg : IncPoolCfg) (chkKey ownerKey destTokKey : Pubkey) : List TxAccMeta :=
  mkMetas [
    (cfg.cfgKey, false),
    (cfg.poolKey, true),
    (chkKey, true),
    (ownerKey, false),
    (cfg.mintKey, true),
    (destTokKey, true),
    (cfg.incAuthKey, false),
    (splTokenProgId, false)
  ]

/-- Canonical 1-byte instruction data `[3]` for `ClaimEpoch`. -/
def claimIx : ByteArray := ByteArray.mk #[3]

/-- All 8 account keys in `claimMetas` are pairwise distinct. -/
def ClaimKeysDistinct (cfg : IncPoolCfg) (chkKey ownerKey destTokKey : Pubkey) : Prop :=
  ((claimMetas cfg chkKey ownerKey destTokKey).map TxAccMeta.key).Nodup

/-- Data size bounds for the three non-data-checked accounts (`owner`, `incAuth`, `tokProg`). -/
structure ClaimSizeBounds (cfg : IncPoolCfg) (ownerKey : Pubkey) (c : Chain) : Prop where
  ownerSize : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  incAuthSize : (c.acctOrEmpty cfg.incAuthKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  tokProgSize : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH

theorem claimMetas_length (cfg : IncPoolCfg) (chkKey ownerKey destTokKey : Pubkey) :
    (claimMetas cfg chkKey ownerKey destTokKey).length = 8 := rfl

theorem claimIx_size : claimIx.size = 1 := rfl

theorem claimBounds {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hSz : ClaimSizeBounds cfg ownerKey c) :
    AgaveTxBounds c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx := by
  refine agaveTxBounds_of_slot_sizes (by
    rw [claimMetas_length]
    decide) (by decide) ?_
  intro m hm
  simp only [claimMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hC.size]
    decide
  · rw [hP.size]
    decide
  · rw [hK.size]
    decide
  · exact hSz.ownerSize
  · rw [hM.size]
    decide
  · rw [hD.size]
    decide
  · exact hSz.incAuthSize
  · exact hSz.tokProgSize

/-- Verified 8-slot `TxSlotBundle` for the canonical `ClaimEpoch` transaction. -/
noncomputable def claimBundle {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c) :
    TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8 :=
  mkBundle hDist (by
    rw [claimMetas_length]
    decide) (by decide) (by
    intro m hm
    simp only [claimMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hC.size]
      decide
    · rw [hP.size]
      decide
    · rw [hK.size]
      decide
    · exact hSz.ownerSize
    · rw [hM.size]
      decide
    · rw [hD.size]
      decide
    · exact hSz.incAuthSize
    · exact hSz.tokProgSize)

theorem claimBundle_nonDup {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c) (i : Fin 8) :
    (claimBundle hC hP hK hM hD hDist hSz).nonDup i = true := rfl

end Percolator.Verify.TypedIncClaimLayout

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimLayout."
