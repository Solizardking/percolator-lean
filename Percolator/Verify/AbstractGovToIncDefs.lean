import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.TypedIncSafetyDefs

/-!
# Shared Definitions for Compiled Governance-to-Incentives Witness

Preserves the exact compiled-trace and proposal-authorization predicates (`CompiledGovStep`,
`CompiledGovTrace`, `PropActionPayload`, `GovPropLive`, `PropFinalizeWitness`) alongside the
`ApplyGovProposal` (Op 4, `actionKind = 2`) bundle preconditions (`ApplyGovRatePre`,
`applyGovMetas`, `applyGovIx`, `applyGovBounds`).
-/

namespace Percolator.Verify.AbstractGovToIncDefs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedIncSafetyDefs

/-- One step of a compiled Agave Governance trace:
    - `govDispatch`: real compiled `GovernanceModule.dispatch` committed via `commitTx`,
    - `slotTick`: monotonic advancement of the Agave slot clock,
    - `externalNonGovTx`: non-governance program tx (`progId ≠ cfg.govProg`), preserving
      `cfg.govProg`-owned accounts, `GovRealmLive cfg`, monotonic slot, and non-decreasing vault. -/
inductive CompiledGovStep (cfg : GovRealmCfg) : Chain → Chain → Prop where
  | govDispatch (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hB : AgaveTxBounds c metas sg ix)
      (hNoPdaSig : cfg.escAuthKey ∉ sg)
      (hUniq : byteArrayRead ix 0 = 2 → metas[0]?.map TxAccMeta.key ≠ some cfg.realmKey →
        PdaTargetSeedUnique cfg.escAuthKey
          (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump) (pubkeyToBytes cfg.govProg))
      (hDisp : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
      CompiledGovStep cfg c (commitTx c metas sg sPost)
  | slotTick (c : Chain) (newSlot : UInt64) (hMono : c.slot.toNat ≤ newSlot.toNat) :
      CompiledGovStep cfg c { c with slot := newSlot }
  | externalNonGovTx (c c' : Chain) (progId : Pubkey)
      (hNonGov : progId ≠ cfg.govProg)
      (hMono : c.slot.toNat ≤ c'.slot.toNat)
      (hRLive : GovRealmLive cfg c')
      (hGovOwnPres : ∀ k, (c.acctOrEmpty k).owner = cfg.govProg ∨ (c'.acctOrEmpty k).owner = cfg.govProg →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
      (hVaultNonDec : (splTokenAmount c cfg.vaultKey).toNat ≤ (splTokenAmount c' cfg.vaultKey).toNat) :
      CompiledGovStep cfg c c'

/-- Multi-step compiled Agave Governance trace from `c0` to `c`. -/
inductive CompiledGovTrace (cfg : GovRealmCfg) : Chain → Chain → Prop where
  | nil (c : Chain) : CompiledGovTrace cfg c c
  | step {c0 c1 c2 : Chain} (hTr : CompiledGovTrace cfg c0 c1) (hS : CompiledGovStep cfg c1 c2) :
      CompiledGovTrace cfg c0 c2

/-- Immutable action identity and parameters of a `GovProposal` fixed at `CreateProposal`. -/
structure PropActionPayload where
  actionKind : UInt8
  targetKind : UInt8
  realm : Pubkey
  proposalId : UInt64
  targetKey : Pubkey
  receiptProgram : Pubkey
  newValue : UInt64
  votingEndSlot : UInt64
  snapshotSupply : UInt64

/-- Extract the immutable action payload of a decoded `GovProposal`. -/
def propPayload (p : GovProposal) : PropActionPayload :=
  ⟨p.actionKind, p.targetKind, p.realm, p.proposalId, p.targetKey,
   p.receiptProgram, p.newValue, p.votingEndSlot, p.snapshotSupply⟩

/-- Decode the `GovProposal` record stored at `propKey` on `c`. -/
def propRecord (c : Chain) (propKey : Pubkey) : GovProposal :=
  GovProposal.readBytes (c.acctOrEmpty propKey).data

/-- On-chain live state of a `GovProposal` bound to `cfg`. -/
structure GovPropLive (cfg : GovRealmCfg) (propKey : Pubkey) (c : Chain) : Prop where
  ownerProg : (c.acctOrEmpty propKey).owner = cfg.govProg
  size : (c.acctOrEmpty propKey).data.size = 144
  magic : (propRecord c propKey).magic = GOV_PROP_MAGIC
  realm : (propRecord c propKey).realm = cfg.realmKey

/-- Read the live SPL Token mint `supply` field (offset `36`) from `c`. -/
def govMintSupply (c : Chain) (mintKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mintKey).data 36

/-- Non-vacuous authorization witness proving a live non-veto proposal passed via an actual
    compiled `GovernanceModule.dispatch` / `handleFinalizeProposal` execution on a trace-reachable
    state `cPre` (`CompiledGovTrace cfg c0 cPre`), transitioning `passed : 0 → 1` inside the
    finalization window with strict coin-weighted majority against `cPre`'s on-chain realm/mint. -/
inductive PropFinalizeWitness (cfg : GovRealmCfg) (c0 : Chain) (propKey : Pubkey)
    (payload : PropActionPayload) : Prop where
  | mk (cPre : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (traceToPre : CompiledGovTrace cfg c0 cPre)
      (bounds : AgaveTxBounds cPre metas sg ix)
      (dispOk : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx cPre metas sg ix cfg.govProg) = .ok () sPost)
      (handleOk : handleFinalizeProposal ACC_MEM_LO
        (serializeTx cPre metas sg ix cfg.govProg) = .ok () sPost)
      (propLivePre : GovPropLive cfg propKey cPre)
      (prePassedZero : (propRecord cPre propKey).passed = 0)
      (postPassedOne : (propRecord (commitTx cPre metas sg sPost) propKey).passed = 1)
      (payloadEq : propPayload (propRecord cPre propKey) = payload)
      (actionNonVeto : payload.actionKind ≠ 3)
      (withinWindow : cPre.slot.toNat <
        payload.votingEndSlot.toNat +
          (GovRealm.readBytes (cPre.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat)
      (strictMaj : max payload.snapshotSupply.toNat (govMintSupply cPre cfg.mintKey).toNat <
        2 * (propRecord cPre propKey).yesVotes.toNat)
      (strictMajHalf : max payload.snapshotSupply.toNat (govMintSupply cPre cfg.mintKey).toNat / 2 <
        (propRecord cPre propKey).yesVotes.toNat) :
      PropFinalizeWitness cfg c0 propKey payload

/-- Canonical 4-account meta list for `ApplyGovProposal` (op 4). -/
def applyGovMetas (cfgKey propKey appliedKey targetKey : Pubkey) : List TxAccMeta :=
  mkMetas [(cfgKey, true), (propKey, false), (appliedKey, true), (targetKey, true)]

/-- Canonical 1-byte instruction data `[4]` for `ApplyGovProposal`. -/
def applyGovIx : ByteArray := ByteArray.mk #[4]

/-- Preconditions for constructive Op-4 `ApplyGovProposal` (`actionKind = 2`, SetMintRate). -/
structure ApplyGovRatePre (cfg : IncCfg) (propKey appliedKey targetKey : Pubkey)
    (c : Chain) (appBump : UInt8) : Prop where
  dist : ((applyGovMetas cfg.cfgKey propKey appliedKey targetKey).map TxAccMeta.key).Nodup
  cfgLive : IncCfgLive cfg c
  propOwn : (c.acctOrEmpty propKey).owner = cfg.govProg
  propSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat
  propMag : (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC
  propRealm : (GovProposal.readBytes (c.acctOrEmpty propKey).data).realm = cfg.govRealm
  propPassed : (GovProposal.readBytes (c.acctOrEmpty propKey).data).passed = 1
  propKind : (GovProposal.readBytes (c.acctOrEmpty propKey).data).actionKind = 2
  propValLe : (GovProposal.readBytes (c.acctOrEmpty propKey).data).newValue ≤ BPS_DEN
  appOwn : (c.acctOrEmpty appliedKey).owner = cfg.incProg
  appSz : (c.acctOrEmpty appliedKey).data.size = AppliedProposal.size.toNat
  appFresh : (AppliedProposal.readBytes (c.acctOrEmpty appliedKey).data).applied = 0
  appPda : tryFindPda (u32ToLeBytes TAG_INC_APPLIED ++ pubkeyToBytes cfg.cfgKey ++
      pubkeyToBytes propKey) (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes appliedKey, appBump)
  tgtSzLe : (c.acctOrEmpty targetKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  epochLenPos : 0 < cfg.epochLenSlots.toNat
  nowGeGen : cfg.genesisSlot.toNat ≤ c.slot.toNat
  delayGe1 : 1 ≤ cfg.activationDelayEpochs.toNat
  delayAdd2Fit : cfg.activationDelayEpochs.toNat + 2 < 2 ^ 64
  winMulFit : (cfg.activationDelayEpochs.toNat + 2) * cfg.epochLenSlots.toNat < 2 ^ 64
  deadlineFit : (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (cfg.activationDelayEpochs.toNat + 2) * cfg.epochLenSlots.toNat < 2 ^ 64
  beforeDeadline : c.slot.toNat <
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (cfg.activationDelayEpochs.toNat + 2) * cfg.epochLenSlots.toNat
  actEpochFit : ((c.slot - cfg.genesisSlot) / cfg.epochLenSlots).toNat +
      cfg.activationDelayEpochs.toNat < 2 ^ 64
  promotableOk :
    let cRec := incCfgRecord c cfg.cfgKey
    let cur := (c.slot - cfg.genesisSlot) / cfg.epochLenSlots
    let graceOver := (c.slot - cfg.genesisSlot) % cfg.epochLenSlots >= submitGraceSlots cfg.epochLenSlots
    promotable cRec.pendingMintActivateEpoch cur graceOver = true

def applyGovBundle {cfg : IncCfg} {propKey appliedKey targetKey : Pubkey} {c : Chain}
    {appBump : UInt8} (h : ApplyGovRatePre cfg propKey appliedKey targetKey c appBump) :
    TxSlotBundle c (applyGovMetas cfg.cfgKey propKey appliedKey targetKey) [] applyGovIx cfg.incProg 4 :=
  mkBundle h.dist (by simp [applyGovMetas, mkMetas, MAX_TX_ACCOUNTS]) (by decide) fun m hm => by
    simp only [applyGovMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h.cfgLive.cfgSize ▸ by decide
    · exact h.propSz ▸ by decide
    · exact h.appSz ▸ by decide
    · exact h.tgtSzLe

/-- Agave transaction bounds for `applyGovMetas` and `applyGovIx`. -/
theorem applyGovBounds {cfg : IncCfg} {propKey appliedKey targetKey : Pubkey} {c : Chain}
    {appBump : UInt8} (h : ApplyGovRatePre cfg propKey appliedKey targetKey c appBump) :
    AgaveTxBounds c (applyGovMetas cfg.cfgKey propKey appliedKey targetKey) [] applyGovIx :=
  (applyGovBundle h).hB

theorem checkedMul64_ok {a b : UInt64} {s : SvmState}
    (hFit : a.toNat * b.toNat < 2 ^ 64) :
    checkedMul64 a b s = .ok (a * b) s := by
  unfold checkedMul64
  by_cases ha : a == 0
  · have h0 : a = 0 := beq_iff_eq.mp ha
    subst h0
    simp
  · have haNe : a ≠ 0 := fun h0 => ha (beq_iff_eq.mpr h0)
    have haPos : 0 < a.toNat := Nat.pos_of_ne_zero fun h0 =>
      haNe (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
    have hDiv : (a * b / a == b) = true := by
      rw [beq_iff_eq]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (a * b / a).toNat = b.toNat
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hFit, Nat.mul_div_cancel_left _ haPos]
    simp [ha, SolanaM.require, hDiv]
    rfl

theorem applyDeadlineSlot_ok {vEnd delay epochLen : UInt64} {s : SvmState}
    (h1 : delay.toNat + 2 < 2 ^ 64)
    (h2 : (delay.toNat + 2) * epochLen.toNat < 2 ^ 64)
    (h3 : vEnd.toNat + (delay.toNat + 2) * epochLen.toNat < 2 ^ 64) :
    applyDeadlineSlot vEnd delay epochLen s = .ok (vEnd + (delay + 2) * epochLen) s := by
  unfold applyDeadlineSlot
  have h2Nat : (2 : UInt64).toNat = 2 := rfl
  have hA1 : checkedAdd64 delay 2 s = .ok (delay + 2) s := checkedAdd64_ok (h2Nat ▸ h1)
  have hD2 : (delay + 2).toNat = delay.toNat + 2 := by
    rw [UInt64.toNat_add, h2Nat, Nat.mod_eq_of_lt h1]
  have hM : checkedMul64 (delay + 2) epochLen s = .ok ((delay + 2) * epochLen) s :=
    checkedMul64_ok (hD2 ▸ h2)
  have hDM : ((delay + 2) * epochLen).toNat = (delay.toNat + 2) * epochLen.toNat := by
    rw [UInt64.toNat_mul, hD2, Nat.mod_eq_of_lt h2]
  have hA2 : checkedAdd64 vEnd ((delay + 2) * epochLen) s =
      .ok (vEnd + (delay + 2) * epochLen) s := checkedAdd64_ok (hDM ▸ h3)
  exact bind_step hA1 (bind_step hM hA2)

theorem slot_dataSpan_valid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {w : UInt64}
    (hw : w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    SpanValid (AccountView.dataPtr (slotOf c metas sg j)) w := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩
theorem slots_dataSpan_disj {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {wi wj : UInt64}
    (hwi : wi.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hwj : wj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (slotOf c metas sg i)) wi
      (AccountView.dataPtr (slotOf c metas sg j)) wj := by
  have hD := serializeTx_nonDup_disj_slots c metas sg ix pid hB hi hj hne hndi hndj
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas sg ix pid hB hi hndi).2.1
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas sg ix pid hB hj hndj).2.1
  have hPi := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  have hPj := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  unfold spansDisjoint
  rcases hD with h | h
  · left
    dsimp only [slotOf] at hPi hPj ⊢
    omega
  · right
    dsimp only [slotOf] at hPi hPj ⊢
    omega

end Percolator.Verify.AbstractGovToIncDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovToIncDefs."
