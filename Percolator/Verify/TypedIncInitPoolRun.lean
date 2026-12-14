import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.TypedIncSafetyDefs

/-!
# Constructive `InitEpochPool` (Op 1) Helpers & Step Core

Provides `initPoolMetas`, `initPoolIx`, `initPool_writes_exec`, and `initPool_step_core` for
constructive execution of compiled `IncentivesModule.handleInitEpochPool`.
-/

namespace Percolator.Verify.TypedIncInitPoolRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs

/-- Canonical 3-account meta list for `InitEpochPool` (op 1). -/
def initPoolMetas (cfgKey targetKey poolKey : Pubkey) : List TxAccMeta :=
  mkMetas [(cfgKey, false), (targetKey, false), (poolKey, true)]

/-- Canonical 9-byte instruction data `[1, epoch : u64]` for `InitEpochPool`. -/
def initPoolIx (epoch : UInt64) : ByteArray := mkIxU8U64 1 epoch

/-- Execute the 7 `EpochPool` initialization writes and prove exact readback & memory frame. -/
theorem initPool_writes_exec {sPre sM2 : SvmState} {d2 k0 k1 epoch targetCap : UInt64}
    {cfgKey targetKey : Pubkey}
    (hSp2 : SpanValid d2 EpochPool.size)
    (hD20 : spansDisjoint d2 EpochPool.size k0 32)
    (hD21 : spansDisjoint d2 EpochPool.size k1 32)
    (hk0Lo : STACK_MEM_HI.toNat ≤ k0.toNat) (hk0Fit : k0.toNat + 32 ≤ 2 ^ 64)
    (hk1Lo : STACK_MEM_HI.toNat ≤ k1.toNat) (hk1Fit : k1.toNat + 32 ≤ 2 ^ 64)
    (hk0 : readPubkey sM2 k0 = cfgKey) (hk1 : readPubkey sM2 k1 = targetKey)
    (hFrM2 : MemStackOr sPre sM2 (fun _ => False)) :
    ∃ s1 s2 s3 s4 s5 s6 sPost,
      EpochPool.set_magic d2 INC_POOL_MAGIC sM2 = .ok () s1 ∧
      EpochPool.copy_cfg d2 k0 s1 = .ok () s2 ∧
      EpochPool.set_epoch d2 epoch s2 = .ok () s3 ∧
      EpochPool.set_epochMintCap d2 targetCap s3 = .ok () s4 ∧
      EpochPool.set_totalScore d2 0 s4 = .ok () s5 ∧
      EpochPool.set_totalMinted d2 0 s5 = .ok () s6 ∧
      EpochPool.copy_target d2 k1 s6 = .ok () sPost ∧
      MemStackOr sPre sPost (inSpan d2 EpochPool.size) ∧
      EpochPool.read sPost d2 =
        { magic := INC_POOL_MAGIC, cfg := cfgKey, epoch := epoch, epochMintCap := targetCap,
          totalScore := 0, totalMinted := 0, target := targetKey } := by
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h8 : EpochPool.cfgOff.toNat = 8 := rfl
  have h72 : EpochPool.targetOff.toNat = 72 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hS := hSp2.2
  let s1 := sM2.writeU32 (d2 + EpochPool.magicOff) INC_POOL_MAGIC
  obtain ⟨s2, hs2⟩ := pubkeyCopy_ok (d2 + EpochPool.cfgOff) k0 s1
  let s3 := s2.writeU64 (d2 + EpochPool.epochOff) epoch
  let s4 := s3.writeU64 (d2 + EpochPool.epochMintCapOff) targetCap
  let s5 := s4.writeU64 (d2 + EpochPool.totalScoreOff) 0
  let s6 := s5.writeU64 (d2 + EpochPool.totalMintedOff) 0
  obtain ⟨sPost, hs7⟩ := pubkeyCopy_ok (d2 + EpochPool.targetOff) k1 s6
  have hIn : ∀ {off src : UInt64} {st st' : SvmState}, off.toNat + 32 ≤ 104 →
      pubkeyCopy (d2 + off) src st = .ok () st' → MemStackOr st st' (inSpan d2 EpochPool.size) := by
    intro off src st st' hfit hcopy
    have ha := u64_add_toNat_noWrap (a := d2) (b := off) (by omega)
    exact pubkeyCopy_memStackOr_sub (fun x hx => by
      unfold inSpan at hx ⊢
      rw [ha, h32] at hx
      omega) (by omega) hcopy
  have hFr1 : MemStackOr sM2 s1 (inSpan d2 EpochPool.size) := memStackOr_writeU32_in hSp2 (by decide)
  have hFr2 : MemStackOr s1 s2 (inSpan d2 EpochPool.size) := hIn (by decide) hs2
  have hFr3 : MemStackOr s2 s3 (inSpan d2 EpochPool.size) := memStackOr_writeU64_in hSp2 (by decide)
  have hFr4 : MemStackOr s3 s4 (inSpan d2 EpochPool.size) := memStackOr_writeU64_in hSp2 (by decide)
  have hFr5 : MemStackOr s4 s5 (inSpan d2 EpochPool.size) := memStackOr_writeU64_in hSp2 (by decide)
  have hFr6 : MemStackOr s5 s6 (inSpan d2 EpochPool.size) := memStackOr_writeU64_in hSp2 (by decide)
  have hFr7 : MemStackOr s6 sPost (inSpan d2 EpochPool.size) := hIn (by decide) hs7
  have hFr16 : MemStackOr sM2 s6 (inSpan d2 EpochPool.size) :=
    memStackOr_trans_same hFr1 (memStackOr_trans_same hFr2 (memStackOr_trans_same hFr3
      (memStackOr_trans_same hFr4 (memStackOr_trans_same hFr5 hFr6))))
  have hFrAll : MemStackOr sPre sPost (inSpan d2 EpochPool.size) :=
    memStackOr_trans_same (hFrM2.weaken fun _ => False.elim) (memStackOr_trans_same hFr16 hFr7)
  have haC := u64_add_toNat_noWrap (a := d2) (b := EpochPool.cfgOff) (by omega)
  have haT := u64_add_toNat_noWrap (a := d2) (b := EpochPool.targetOff) (by omega)
  have hDisjC : spansDisjoint (d2 + EpochPool.cfgOff) 32 k0 32 := by
    unfold spansDisjoint at hD20 ⊢
    rw [haC, h32]
    omega
  have hDisjT : spansDisjoint (d2 + EpochPool.targetOff) 32 k1 32 := by
    unfold spansDisjoint at hD21 ⊢
    rw [haT, h32]
    omega
  have hk0s1 : readPubkey s1 k0 = cfgKey :=
    (readPubkey_eq_of_mem_agree hk0Fit fun x hx => hFr1 x fun hBad => hBad.elim
      (fun hSt => by
        unfold inSpanNat at hx
        omega)
      (fun hIn2 => by
        unfold spansDisjoint at hD20
        unfold inSpanNat at hx
        unfold inSpan at hIn2
        omega)).trans hk0
  have hk1s6 : readPubkey s6 k1 = targetKey :=
    (readPubkey_eq_of_mem_agree hk1Fit fun x hx => hFr16 x fun hBad => hBad.elim
      (fun hSt => by
        unfold inSpanNat at hx
        omega)
      (fun hIn2 => by
        unfold spansDisjoint at hD21
        unfold inSpanNat at hx
        unfold inSpan at hIn2
        omega)).trans hk1
  have hR1 : EpochPool.read s1 d2 = { EpochPool.read sM2 d2 with magic := INC_POOL_MAGIC } :=
    EpochPool.set_magic_read d2 INC_POOL_MAGIC hSp2
      (show EpochPool.set_magic d2 INC_POOL_MAGIC sM2 = .ok () s1 from rfl)
  have hR2 : EpochPool.read s2 d2 = { EpochPool.read s1 d2 with cfg := cfgKey } :=
    hk0s1 ▸ (EpochPool.read_after_copy_cfg d2 k0 s1 s2 hSp2 hDisjC hk0Fit hs2).1
  have hR3 : EpochPool.read s3 d2 = { EpochPool.read s2 d2 with epoch := epoch } :=
    EpochPool.set_epoch_read d2 epoch hSp2 (show EpochPool.set_epoch d2 epoch s2 = .ok () s3 from rfl)
  have hR4 : EpochPool.read s4 d2 = { EpochPool.read s3 d2 with epochMintCap := targetCap } :=
    EpochPool.set_epochMintCap_read d2 targetCap hSp2
      (show EpochPool.set_epochMintCap d2 targetCap s3 = .ok () s4 from rfl)
  have hR5 : EpochPool.read s5 d2 = { EpochPool.read s4 d2 with totalScore := 0 } :=
    EpochPool.set_totalScore_read d2 0 hSp2 (show EpochPool.set_totalScore d2 0 s4 = .ok () s5 from rfl)
  have hR6 : EpochPool.read s6 d2 = { EpochPool.read s5 d2 with totalMinted := 0 } :=
    EpochPool.set_totalMinted_read d2 0 hSp2
      (show EpochPool.set_totalMinted d2 0 s5 = .ok () s6 from rfl)
  have hR7 : EpochPool.read sPost d2 = { EpochPool.read s6 d2 with target := targetKey } :=
    hk1s6 ▸ (EpochPool.read_after_copy_target d2 k1 s6 sPost hSp2 hDisjT hk1Fit hs7).1
  refine ⟨s1, s2, s3, s4, s5, s6, sPost, rfl, hs2, rfl, rfl, rfl, rfl, hs7, hFrAll, ?_⟩
  rw [hR7, hR6, hR5, hR4, hR3, hR2, hR1]

/-- Abstract state-level step composition for `IncentivesModule.handleInitEpochPool`. -/
theorem initPool_step_core {s sPda sClk sM1 sM2 s1 s2 s3 s4 s5 s6 sPost : SvmState}
    {input n : UInt64} {r0 r1 r2 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {initMint ramp terminal epochLen genesis active pending activate epoch : UInt64}
    {tActive tPending tActivate nowSlot epochBudget targetCap : UInt64}
    (hParse : LeanSVM.Input.parseIxOnly input s = .ok (n, r0, ix, progId) s)
    (hN : (n >= 3 && ix.len >= 9) = true)
    (h01 : AccountView.nextCursor r0 s = .ok r1 s) (h12 : AccountView.nextCursor r1 s = .ok r2 s)
    (hChk0 : checkRec r0 progId IncentiveConfig.size INC_CFG_MAGIC s = .ok () s)
    (hChk1 : checkRec r1 progId IncentiveTarget.size INC_TARGET_MAGIC s = .ok () s)
    (hChk2 : checkSized r2 progId EpochPool.size s = .ok () s)
    (hReqC : IncentiveTarget.require_cfg (AccountView.dataPtr r1) (AccountView.keyPtr r0) IErr.cfgMismatch s = .ok () s)
    (hMag : EpochPool.get_magic (AccountView.dataPtr r2) s = .ok 0 s)
    (hInitM : IncentiveConfig.get_initEpochMint (AccountView.dataPtr r0) s = .ok initMint s)
    (hRamp : IncentiveConfig.get_rampStep (AccountView.dataPtr r0) s = .ok ramp s)
    (hTerm : IncentiveConfig.get_terminalEpochMint (AccountView.dataPtr r0) s = .ok terminal s)
    (hELen : IncentiveConfig.get_epochLenSlots (AccountView.dataPtr r0) s = .ok epochLen s)
    (hGen : IncentiveConfig.get_genesisSlot (AccountView.dataPtr r0) s = .ok genesis s)
    (hAct : IncentiveConfig.get_activeMintBps (AccountView.dataPtr r0) s = .ok active s)
    (hPend : IncentiveConfig.get_pendingMintBps (AccountView.dataPtr r0) s = .ok pending s)
    (hActE : IncentiveConfig.get_pendingMintActivateEpoch (AccountView.dataPtr r0) s = .ok activate s)
    (hEp : loadU64 ix.ptr 1 s = .ok epoch s)
    (hTA : IncentiveTarget.get_activeWeight (AccountView.dataPtr r1) s = .ok tActive s)
    (hTP : IncentiveTarget.get_pendingWeight (AccountView.dataPtr r1) s = .ok tPending s)
    (hTE : IncentiveTarget.get_pendingActivateEpoch (AccountView.dataPtr r1) s = .ok tActivate s)
    (hPda : checkPdaKey r2 progId TAG_INC_POOL (AccountView.keyPtr r1) (ix.ptr + 1) 8 s = .ok () sPda)
    (hClk : getClockSlot sPda = .ok nowSlot sClk)
    (hOpen1 : (epochLen > 0 && nowSlot >= genesis) = true)
    (hOpen2 : (epoch == (nowSlot - genesis) / epochLen) = true)
    (hPrm1 : (initMint <= terminal && effValue active pending activate epoch <= BPS_DEN) = true)
    (hPrm2 : decide (effValue tActive tPending tActivate epoch <= BPS_DEN) = true)
    (hMul1 : Math.mulDiv64 (baseEpochMint initMint ramp terminal epoch)
      (effValue active pending activate epoch) BPS_DEN sClk = .ok epochBudget sM1)
    (hMul2 : Math.mulDiv64 epochBudget (effValue tActive tPending tActivate epoch)
      BPS_DEN sM1 = .ok targetCap sM2)
    (hW1 : EpochPool.set_magic (AccountView.dataPtr r2) INC_POOL_MAGIC sM2 = .ok () s1)
    (hW2 : EpochPool.copy_cfg (AccountView.dataPtr r2) (AccountView.keyPtr r0) s1 = .ok () s2)
    (hW3 : EpochPool.set_epoch (AccountView.dataPtr r2) epoch s2 = .ok () s3)
    (hW4 : EpochPool.set_epochMintCap (AccountView.dataPtr r2) targetCap s3 = .ok () s4)
    (hW5 : EpochPool.set_totalScore (AccountView.dataPtr r2) 0 s4 = .ok () s5)
    (hW6 : EpochPool.set_totalMinted (AccountView.dataPtr r2) 0 s5 = .ok () s6)
    (hW7 : EpochPool.copy_target (AccountView.dataPtr r2) (AccountView.keyPtr r1) s6 = .ok () sPost) :
    handleInitEpochPool input s = .ok () sPost := by
  unfold handleInitEpochPool
  apply bind_step hParse
  apply req_step hN
  apply bind_step h01
  apply bind_step h12
  apply bind_step hChk0
  apply bind_step hChk1
  apply bind_step hChk2
  apply bind_step hReqC
  apply bind_step hMag
  apply bind_step hInitM
  apply bind_step hRamp
  apply bind_step hTerm
  apply bind_step hELen
  apply bind_step hGen
  apply bind_step hAct
  apply bind_step hPend
  apply bind_step hActE
  apply bind_step hEp
  apply bind_step hTA
  apply bind_step hTP
  apply bind_step hTE
  apply bind_step hPda
  apply bind_step hClk
  apply req_step rfl
  apply req_step hOpen1
  apply req_step hOpen2
  apply req_step hPrm1
  apply req_step hPrm2
  apply bind_step hMul1
  apply bind_step hMul2
  apply bind_step hW1
  apply bind_step hW2
  apply bind_step hW3
  apply bind_step hW4
  apply bind_step hW5
  apply bind_step hW6
  exact hW7

/-- Bounds on `(ixSlice b).ptr + 1` for an instruction of length `≥ 9`. -/
theorem ixPtr_add1_bounds {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (hSz : 9 ≤ ix.size) :
    ACC_MEM_LO.toNat ≤ ((ixSlice b).ptr + 1).toNat ∧
    ((ixSlice b).ptr + 1).toNat + 8 < 2 ^ 64 := by
  have hB : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
  have hP : (ixSlice b).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    unfold ixSlice
    rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
  have hP1 : ((ixSlice b).ptr + 1).toNat = (ixSlice b).ptr.toNat + 1 :=
    u64_add_toNat_noWrap (by omega)
  omega

/-- Read 8 little-endian bytes from memory as `u64ToLeBytes`. -/
theorem memReadBytes_8_u64 {s : SvmState} {p v : UInt64} (h : s.readU64 p = v) :
    memReadBytes s.mem p 8 = u64ToLeBytes v := by
  rw [memReadBytes_8_eq_u64ToLeBytes]
  exact congrArg u64ToLeBytes h

/-- All 3 accounts in `initPoolMetas` are pairwise distinct. -/
def InitPoolKeysDistinct (cfgKey targetKey poolKey : Pubkey) : Prop :=
  ((initPoolMetas cfgKey targetKey poolKey).map TxAccMeta.key).Nodup

theorem initPoolIx_size (epoch : UInt64) : (initPoolIx epoch).size = 9 :=
  mkIxU8U64_size 1 epoch

/-- Preconditions for constructive `InitEpochPool` (op 1) on a fresh `EpochPool`. -/
structure InitPoolPre (cfg : IncCfg) (targetKey poolKey : Pubkey) (c : Chain)
    (epoch : UInt64) (pBump : UInt8) : Prop where
  dist : InitPoolKeysDistinct cfg.cfgKey targetKey poolKey
  cfgLive : IncCfgLive cfg c
  tgtOwn : (c.acctOrEmpty targetKey).owner = cfg.incProg
  tgtSz : (c.acctOrEmpty targetKey).data.size = IncentiveTarget.size.toNat
  tgtMag : (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).magic = INC_TARGET_MAGIC
  tgtCfg : (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).cfg = cfg.cfgKey
  poolEx : (c.accts poolKey).isSome = true
  poolOwn : (c.acctOrEmpty poolKey).owner = cfg.incProg
  poolSz : (c.acctOrEmpty poolKey).data.size = EpochPool.size.toNat
  poolFresh : (incPoolRecord c poolKey).magic = 0
  poolPda : tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes targetKey ++ u64ToLeBytes epoch)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes poolKey, pBump)
  epochLenPos : 0 < cfg.epochLenSlots.toNat
  slotGeGen : cfg.genesisSlot.toNat ≤ c.slot.toNat
  curEpoch : epoch = (c.slot - cfg.genesisSlot) / cfg.epochLenSlots
  initLeTerm : cfg.initEpochMint.toNat ≤ cfg.terminalEpochMint.toNat
  bpsLe : (effValue (incCfgRecord c cfg.cfgKey).activeMintBps
    (incCfgRecord c cfg.cfgKey).pendingMintBps
    (incCfgRecord c cfg.cfgKey).pendingMintActivateEpoch epoch).toNat ≤ BPS_DEN.toNat
  weightLe : (effValue (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).activeWeight
    (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).pendingWeight
    (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).pendingActivateEpoch epoch).toNat ≤
    BPS_DEN.toNat

/-- Expected `epochMintCap` (as `Nat`) computed by `handleInitEpochPool`. -/
def initPoolCapNat (cfg : IncCfg) (targetKey : Pubkey) (c : Chain) (epoch : UInt64) : Nat :=
  let cRec := incCfgRecord c cfg.cfgKey
  let tRec := IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data
  let bps := effValue cRec.activeMintBps cRec.pendingMintBps cRec.pendingMintActivateEpoch epoch
  let tW := effValue tRec.activeWeight tRec.pendingWeight tRec.pendingActivateEpoch epoch
  let base := baseEpochMint cfg.initEpochMint cfg.rampStep cfg.terminalEpochMint epoch
  floorMulDiv (floorMulDiv base.toNat bps.toNat BPS_DEN.toNat) tW.toNat BPS_DEN.toNat

end Percolator.Verify.TypedIncInitPoolRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncInitPoolRun."
