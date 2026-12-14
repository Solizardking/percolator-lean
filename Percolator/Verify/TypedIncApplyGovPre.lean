import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.TypedIncSafetyDefs

/-!
# Preconditions & Arithmetic Helpers for Constructive Op-4 `ApplyGovProposal` (`actionKind = 2`)

Defines `applyGovMetas`, `applyGovIx`, `ApplyGovRatePre`, `applyGovBounds`, and pure arithmetic
execution helpers (`checkedAdd64_ok`, `checkedMul64_ok`, `applyDeadlineSlot_ok`).
-/

namespace Percolator.Verify.TypedIncApplyGovPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs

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

theorem checkedAdd64_ok {a b : UInt64} {s : SvmState}
    (hFit : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := by
  unfold checkedAdd64
  have hLe : a ≤ a + b := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hFit]
    omega)
  simp [SolanaM.require, hLe]
  rfl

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
  apply bind_step hA1
  apply bind_step hM
  exact hA2

end Percolator.Verify.TypedIncApplyGovPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncApplyGovPre."
