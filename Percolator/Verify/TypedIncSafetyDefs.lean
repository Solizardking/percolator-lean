import Percolator.Verify.AbstractIncentivesSpecs
import Percolator.Verify.TypedGovSlotFrame
import Percolator.Verify.AbstractIncMintCpi

/-! # Incentives Safety Predicates, Dispatch Prefix/Route Split, and Struct Readback Helpers -/

namespace Percolator.Verify.TypedIncSafetyDefs

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame

/-- Deployment identity of one `IncentivesModule` distributor and its canonical mint authority PDA. -/
structure IncCfg where
  incProg : Pubkey
  cfgKey : Pubkey
  mintKey : Pubkey
  incAuthKey : Pubkey
  govProg : Pubkey
  govRealm : Pubkey
  initEpochMint : UInt64
  rampStep : UInt64
  terminalEpochMint : UInt64
  epochLenSlots : UInt64
  genesisSlot : UInt64
  activationDelayEpochs : UInt64
  maxTargets : UInt64
  bump : UInt8

/-- Pure deployment facts for an `IncentivesModule` distributor (program isolation + canonical off-curve PDA). -/
structure IncCfg.WellFormed (cfg : IncCfg) : Prop where
  incNeSpl : cfg.incProg ≠ splTokenProgId
  incNeSys : cfg.incProg ≠ systemProgId
  initPos : 0 < cfg.initEpochMint.toNat
  initLeTerminal : cfg.initEpochMint.toNat ≤ cfg.terminalEpochMint.toNat
  epochLenGe2 : 2 ≤ cfg.epochLenSlots.toNat
  delayGe1 : 1 ≤ cfg.activationDelayEpochs.toNat
  maxTargetsPos : 1 ≤ cfg.maxTargets.toNat
  maxTargetsLe : cfg.maxTargets.toNat ≤ MAX_TARGETS.toNat
  pdaMatch : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump)
    (pubkeyToBytes cfg.incProg) = pubkeyToBytes cfg.incAuthKey
  canonicalPda : tryFindPda (u32ToLeBytes TAG_INC_MINT ++ pubkeyToBytes cfg.cfgKey)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes cfg.incAuthKey, cfg.bump)
  offCurve : ConcreteIsOffCurvePda cfg.incAuthKey

def incCfgRecord (c : Chain) (k : Pubkey) : IncentiveConfig :=
  IncentiveConfig.readBytes (c.acctOrEmpty k).data

def incPoolRecord (c : Chain) (k : Pubkey) : EpochPool :=
  EpochPool.readBytes (c.acctOrEmpty k).data

def incChkRecord (c : Chain) (k : Pubkey) : ReceiptCheckpoint :=
  ReceiptCheckpoint.readBytes (c.acctOrEmpty k).data

/-- Read classic SPL Token v1 `Mint.supply` (`offset 36`) from chain account bytes. -/
def splMintSupply (c : Chain) (mintKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mintKey).data 36

/-- On-chain live state of an `IncentivesModule` distributor config (all birth-frozen parameters)
    and its SPL Token v1 reward mint whose authority is the distributor's canonical PDA. -/
structure IncCfgLive (cfg : IncCfg) (c : Chain) : Prop where
  cfgExists : (c.accts cfg.cfgKey).isSome = true
  cfgOwner : (c.acctOrEmpty cfg.cfgKey).owner = cfg.incProg
  cfgSize : (c.acctOrEmpty cfg.cfgKey).data.size = 208
  cfgMagic : (incCfgRecord c cfg.cfgKey).magic = INC_CFG_MAGIC
  cfgBump : (incCfgRecord c cfg.cfgKey).pdaBump = cfg.bump
  cfgMint : (incCfgRecord c cfg.cfgKey).mint = cfg.mintKey
  cfgGovProg : (incCfgRecord c cfg.cfgKey).govProgram = cfg.govProg
  cfgGovRealm : (incCfgRecord c cfg.cfgKey).govRealm = cfg.govRealm
  cfgInitMint : (incCfgRecord c cfg.cfgKey).initEpochMint = cfg.initEpochMint
  cfgRamp : (incCfgRecord c cfg.cfgKey).rampStep = cfg.rampStep
  cfgTerminal : (incCfgRecord c cfg.cfgKey).terminalEpochMint = cfg.terminalEpochMint
  cfgEpochLen : (incCfgRecord c cfg.cfgKey).epochLenSlots = cfg.epochLenSlots
  cfgGenesis : (incCfgRecord c cfg.cfgKey).genesisSlot = cfg.genesisSlot
  cfgDelay : (incCfgRecord c cfg.cfgKey).activationDelayEpochs = cfg.activationDelayEpochs
  cfgMaxTargets : (incCfgRecord c cfg.cfgKey).maxTargets = cfg.maxTargets
  mintExists : (c.accts cfg.mintKey).isSome = true
  mintOwner : (c.acctOrEmpty cfg.mintKey).owner = splTokenProgId
  mintSize : (c.acctOrEmpty cfg.mintKey).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty cfg.mintKey).data 45 = 1
  mintAuthSome : byteArrayReadU32 (c.acctOrEmpty cfg.mintKey).data 0 = 1
  mintAuth : byteArrayReadPubkey (c.acctOrEmpty cfg.mintKey).data 4 = cfg.incAuthKey

/-- On-chain live state of an `EpochPool` belonging to distributor `cfg`. -/
structure IncPoolLive (cfg : IncCfg) (poolKey : Pubkey) (c : Chain) : Prop where
  ownerProg : (c.acctOrEmpty poolKey).owner = cfg.incProg
  size : (c.acctOrEmpty poolKey).data.size = 104
  magic : (incPoolRecord c poolKey).magic = INC_POOL_MAGIC
  cfgMatch : (incPoolRecord c poolKey).cfg = cfg.cfgKey

/-- On-chain live state of a `ReceiptCheckpoint` owned by `ownerKey` under distributor `cfg`. -/
structure IncChkLive (cfg : IncCfg) (chkKey ownerKey : Pubkey) (c : Chain) : Prop where
  ownerProg : (c.acctOrEmpty chkKey).owner = cfg.incProg
  size : (c.acctOrEmpty chkKey).data.size = 160
  magic : (incChkRecord c chkKey).magic = INC_CHK_MAGIC
  cfgMatch : (incChkRecord c chkKey).cfg = cfg.cfgKey
  owner : (incChkRecord c chkKey).owner = ownerKey

/-- True when a live checkpoint's bound external receipt still records `ownerKey` at its owner field
    (offset 40 for 152-byte vault receipts, offset 48 for 136-byte insurance/buffer receipts). -/
def ReceiptOwnerMatches (c : Chain) (chkKey ownerKey : Pubkey) : Prop :=
  let rData := (c.acctOrEmpty (incChkRecord c chkKey).receiptKey).data
  (rData.size = 152 → byteArrayReadPubkey rData 40 = ownerKey) ∧
  (rData.size = 136 → byteArrayReadPubkey rData 48 = ownerKey)

/-- Live minted total of `poolKey` under `cfg` (`0` if not a live `EpochPool` of `cfg`). -/
def livePoolMinted (cfg : IncCfg) (c : Chain) (poolKey : Pubkey) : Nat :=
  let p := incPoolRecord c poolKey
  if (c.acctOrEmpty poolKey).owner = cfg.incProg ∧
      (c.acctOrEmpty poolKey).data.size = 104 ∧
      p.magic = INC_POOL_MAGIC ∧ p.cfg = cfg.cfgKey then
    p.totalMinted.toNat
  else 0

/-- Live cap of `poolKey` under `cfg` (`0` if not a live `EpochPool` of `cfg`). -/
def livePoolCap (cfg : IncCfg) (c : Chain) (poolKey : Pubkey) : Nat :=
  let p := incPoolRecord c poolKey
  if (c.acctOrEmpty poolKey).owner = cfg.incProg ∧
      (c.acctOrEmpty poolKey).data.size = 104 ∧
      p.magic = INC_POOL_MAGIC ∧ p.cfg = cfg.cfgKey then
    p.epochMintCap.toNat
  else 0

/-- Per-pool cap & schedule safety invariant for every live `EpochPool` of `cfg`. -/
def IncPoolsSafe (cfg : IncCfg) (c : Chain) : Prop :=
  ∀ poolKey : Pubkey, IncPoolLive cfg poolKey c →
    let p := incPoolRecord c poolKey
    p.totalMinted.toNat ≤ p.epochMintCap.toNat ∧
    p.epochMintCap.toNat ≤ baseEpochMintNat cfg.initEpochMint.toNat
      cfg.rampStep.toNat cfg.terminalEpochMint.toNat p.epoch.toNat ∧
    p.epochMintCap.toNat ≤ cfg.terminalEpochMint.toNat

theorem incCfgLive_of_same_accts {cfg : IncCfg} {c c' : Chain} (hC : IncCfgLive cfg c)
    (hCEx : (c'.accts cfg.cfgKey).isSome = true)
    (hCO : (c'.acctOrEmpty cfg.cfgKey).owner = (c.acctOrEmpty cfg.cfgKey).owner)
    (hCD : (c'.acctOrEmpty cfg.cfgKey).data = (c.acctOrEmpty cfg.cfgKey).data)
    (hMEx : (c'.accts cfg.mintKey).isSome = true)
    (hMO : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMD : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data) :
    IncCfgLive cfg c' := by
  have hCR : incCfgRecord c' cfg.cfgKey = incCfgRecord c cfg.cfgKey := by
    unfold incCfgRecord
    rw [hCD]
  exact ⟨hCEx, hCO.trans hC.cfgOwner, hCD ▸ hC.cfgSize, hCR ▸ hC.cfgMagic, hCR ▸ hC.cfgBump,
    hCR ▸ hC.cfgMint, hCR ▸ hC.cfgGovProg, hCR ▸ hC.cfgGovRealm, hCR ▸ hC.cfgInitMint,
    hCR ▸ hC.cfgRamp, hCR ▸ hC.cfgTerminal, hCR ▸ hC.cfgEpochLen, hCR ▸ hC.cfgGenesis,
    hCR ▸ hC.cfgDelay, hCR ▸ hC.cfgMaxTargets, hMEx, hMO.trans hC.mintOwner, hMD ▸ hC.mintSize,
    hMD ▸ hC.mintInit, hMD ▸ hC.mintAuthSome, hMD ▸ hC.mintAuth⟩

theorem incCfgLive_of_frozen_same_mint {cfg : IncCfg} {c c' : Chain} (hC : IncCfgLive cfg c)
    (hCEx : (c'.accts cfg.cfgKey).isSome = true)
    (hCO : (c'.acctOrEmpty cfg.cfgKey).owner = cfg.incProg)
    (hCS : (c'.acctOrEmpty cfg.cfgKey).data.size = 208)
    (hCMag : (incCfgRecord c' cfg.cfgKey).magic = INC_CFG_MAGIC)
    (hFr : Frozen (incCfgRecord c cfg.cfgKey) (incCfgRecord c' cfg.cfgKey))
    (hMEx : (c'.accts cfg.mintKey).isSome = true)
    (hMO : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMD : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data) :
    IncCfgLive cfg c' := by
  rcases hFr with ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨hCEx, hCO, hCS, hCMag, h3.trans hC.cfgBump, h4.trans hC.cfgMint,
    h5.trans hC.cfgGovProg, h6.trans hC.cfgGovRealm, h7.trans hC.cfgInitMint,
    h8.trans hC.cfgRamp, h9.trans hC.cfgTerminal, h10.trans hC.cfgEpochLen,
    h11.trans hC.cfgGenesis, h12.trans hC.cfgDelay, h13.trans hC.cfgMaxTargets,
    hMEx, hMO.trans hC.mintOwner, hMD ▸ hC.mintSize, hMD ▸ hC.mintInit,
    hMD ▸ hC.mintAuthSome, hMD ▸ hC.mintAuth⟩

theorem incPoolLive_of_owner_data {cfg : IncCfg} {k : Pubkey} {c c' : Chain}
    (hL : IncPoolLive cfg k c) (hO : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hD : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : IncPoolLive cfg k c' :=
  ⟨hO.trans hL.ownerProg, hD ▸ hL.size, by
    unfold incPoolRecord
    rw [hD]
    exact hL.magic, by
    unfold incPoolRecord
    rw [hD]
    exact hL.cfgMatch⟩

theorem incChkLive_of_owner_data {cfg : IncCfg} {k ownerKey : Pubkey} {c c' : Chain}
    (hL : IncChkLive cfg k ownerKey c) (hO : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hD : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : IncChkLive cfg k ownerKey c' :=
  ⟨hO.trans hL.ownerProg, hD ▸ hL.size, by
    unfold incChkRecord
    rw [hD]
    exact hL.magic, by
    unfold incChkRecord
    rw [hD]
    exact hL.cfgMatch, by
    unfold incChkRecord
    rw [hD]
    exact hL.owner⟩

/-- Dispatch prefix of `IncentivesModule.dispatch` reading the 1-byte opcode. -/
def incOpPrefix (input : Ptr) : SolanaM UInt8 := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  loadU8 ix.ptr 0

/-- 9-way opcode router of `IncentivesModule.dispatch`. -/
def incRoute (input : Ptr) (op : UInt8) : SolanaM Unit :=
  if op == 0 then handleInitWithGenesisTargets input
  else if op == 1 then handleInitEpochPool input
  else if op == 2 then handleSubmitReceipt input
  else if op == 3 then handleClaimEpoch input
  else if op == 4 then handleApplyGovProposal input
  else if op == 5 then handleAllocRecord input
  else if op == 6 then handleCloseReceiptCheckpoint input
  else if op == 7 then handleCloseAppliedProposal input
  else if op == 8 then handleVetoPendingActivation input
  else SolanaM.fail IErr.badOp

theorem inc_dispatch_eq_prefix_route (input : Ptr) :
    IncentivesModule.dispatch input = (incOpPrefix input >>= incRoute input) := by
  funext s
  unfold IncentivesModule.dispatch incOpPrefix incRoute
  simp only [bind_assoc]

theorem incOpPrefix_serializeTx {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost) :
    1 ≤ ix.size ∧ incRoute ACC_MEM_LO (byteArrayRead ix 0) (serializeTx c metas sg ix pid) = .ok () sPost := by
  rw [inc_dispatch_eq_prefix_route] at hDisp
  obtain ⟨op, s1, hPre, hRoute⟩ := (bind_ok_iff ..).mp hDisp
  unfold incOpPrefix at hPre
  obtain ⟨v, sP, hParse, hRest⟩ := (bind_ok_iff ..).mp hPre
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  obtain ⟨_, sR, hReq, hLd⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hGe, hEqS⟩ := (require_ok_iff ..).mp hReq
  subst hEqS
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
  have hLen1 : 1 ≤ ix.size := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    change 1 ≤ (UInt64.ofNat ix.size).toNat at h1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  unfold loadU8 at hLd
  cases hLd
  have hOp : (serializeTx c metas sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = byteArrayRead ix 0 :=
    serializeTx_ix_byte c metas sg ix pid hNW (i := 0) (by omega)
  dsimp only [SvmState.readU8] at hRoute
  rw [hOp] at hRoute
  exact ⟨hLen1, hRoute⟩

theorem incRoute_cases {input : Ptr} {op : UInt8} {s sPost : SvmState}
    (h : incRoute input op s = .ok () sPost) :
    (op = 0 ∧ handleInitWithGenesisTargets input s = .ok () sPost) ∨
    (op = 1 ∧ handleInitEpochPool input s = .ok () sPost) ∨
    (op = 2 ∧ handleSubmitReceipt input s = .ok () sPost) ∨
    (op = 3 ∧ handleClaimEpoch input s = .ok () sPost) ∨
    (op = 4 ∧ handleApplyGovProposal input s = .ok () sPost) ∨
    (op = 5 ∧ handleAllocRecord input s = .ok () sPost) ∨
    (op = 6 ∧ handleCloseReceiptCheckpoint input s = .ok () sPost) ∨
    (op = 7 ∧ handleCloseAppliedProposal input s = .ok () sPost) ∨
    (op = 8 ∧ handleVetoPendingActivation input s = .ok () sPost) := by
  unfold incRoute at h
  split at h
  · exact Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩
  split at h
  · exact Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩)
  split at h
  · exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩)))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩))))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩)))))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩))))))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, h⟩)))))))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp ‹_›, h⟩)))))))
  cases h

/-- Live `EpochPool` identity & cap immutability: live pools stay live with fixed `epoch` and `epochMintCap`. -/
def IncPoolFrozen (cfg : IncCfg) (c c' : Chain) : Prop :=
  ∀ k, IncPoolLive cfg k c → IncPoolLive cfg k c' ∧
    (incPoolRecord c' k).epoch = (incPoolRecord c k).epoch ∧
    (incPoolRecord c' k).epochMintCap = (incPoolRecord c k).epochMintCap

theorem incPoolFrozen_at_of_owner_data {cfg : IncCfg} {k : Pubkey} {c c' : Chain}
    (hL : IncPoolLive cfg k c) (hO : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hD : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLive cfg k c' ∧ (incPoolRecord c' k).epoch = (incPoolRecord c k).epoch ∧
    (incPoolRecord c' k).epochMintCap = (incPoolRecord c k).epochMintCap :=
  ⟨incPoolLive_of_owner_data hL hO hD, congrArg (fun d => (EpochPool.readBytes d).epoch) hD,
    congrArg (fun d => (EpochPool.readBytes d).epochMintCap) hD⟩

end Percolator.Verify.TypedIncSafetyDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyDefs."
