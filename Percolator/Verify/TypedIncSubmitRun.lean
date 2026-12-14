import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.TypedIncSafetyDefs

/-!
# Constructive `SubmitReceipt` (Op 2) Helpers & Step Core

Provides `submitMetas`, `submitIx`, `submit_writes_exec`, and `submit_step_core` for constructive
execution of compiled `IncentivesModule.handleSubmitReceipt` on a fresh vault receipt (`kind = 0`).
-/

namespace Percolator.Verify.TypedIncSubmitRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedIncSafetyDefs

/-- Canonical 6-account meta list for `SubmitReceipt` (op 2). -/
def submitMetas (cfgKey targetKey poolKey chkKey rcptKey ownerKey : Pubkey) : List TxAccMeta :=
  mkMetas [(cfgKey, false), (targetKey, false), (poolKey, true),
    (chkKey, true), (rcptKey, false), (ownerKey, false)]

/-- Canonical 2-byte instruction data `[2, forfeitPrev]` for `SubmitReceipt`. -/
def submitIx (forfeitPrev : UInt8) : ByteArray := ByteArray.mk #[2, forfeitPrev]

theorem submitIx_size (f : UInt8) : (submitIx f).size = 2 := rfl

/-- Execute the 10 `ReceiptCheckpoint` writes + 1 `EpochPool.totalScore` write with exact readback. -/
theorem submit_writes_exec {sPre sM : SvmState}
    {dP dK kCfg kTgt kRcpt rOwn epoch nextCounted newScore newTotal : UInt64}
    {cfgKey targetKey rcptKey ownerKey : Pubkey}
    (hSpP : SpanValid dP EpochPool.size) (hSpK : SpanValid dK ReceiptCheckpoint.size)
    (hDPK : spansDisjoint dP EpochPool.size dK ReceiptCheckpoint.size)
    (hD0 : spansDisjoint dK ReceiptCheckpoint.size kCfg 32)
    (hD1 : spansDisjoint dK ReceiptCheckpoint.size kTgt 32)
    (hD2 : spansDisjoint dK ReceiptCheckpoint.size kRcpt 32)
    (hD3 : spansDisjoint dK ReceiptCheckpoint.size rOwn 32)
    (hLo0 : STACK_MEM_HI.toNat ≤ kCfg.toNat) (hFit0 : kCfg.toNat + 32 ≤ 2 ^ 64)
    (hLo1 : STACK_MEM_HI.toNat ≤ kTgt.toNat) (hFit1 : kTgt.toNat + 32 ≤ 2 ^ 64)
    (hLo2 : STACK_MEM_HI.toNat ≤ kRcpt.toNat) (hFit2 : kRcpt.toNat + 32 ≤ 2 ^ 64)
    (hLo3 : STACK_MEM_HI.toNat ≤ rOwn.toNat) (hFit3 : rOwn.toNat + 32 ≤ 2 ^ 64)
    (hK0 : readPubkey sM kCfg = cfgKey) (hK1 : readPubkey sM kTgt = targetKey)
    (hK2 : readPubkey sM kRcpt = rcptKey) (hK3 : readPubkey sM rOwn = ownerKey)
    (hFrM : MemStackOr sPre sM (fun _ => False)) :
    ∃ s1 s2 s3 s4 s5 s6 s7 s8 s9 sPost,
      ReceiptCheckpoint.set_magic dK INC_CHK_MAGIC sM = .ok () s1 ∧
      ReceiptCheckpoint.set_hasClaimed dK 0 s1 = .ok () s2 ∧
      ReceiptCheckpoint.copy_cfg dK kCfg s2 = .ok () s3 ∧
      ReceiptCheckpoint.copy_target dK kTgt s3 = .ok () s4 ∧
      ReceiptCheckpoint.copy_receiptKey dK kRcpt s4 = .ok () s5 ∧
      ReceiptCheckpoint.copy_owner dK rOwn s5 = .ok () s6 ∧
      ReceiptCheckpoint.set_lastEpoch dK epoch s6 = .ok () s7 ∧
      ReceiptCheckpoint.set_lastCountedSlot dK nextCounted s7 = .ok () s8 ∧
      ReceiptCheckpoint.set_epochScore dK newScore s8 = .ok () s9 ∧
      EpochPool.set_totalScore dP newTotal s9 = .ok () sPost ∧
      MemStackOr sPre sPost (fun x => inSpan dP EpochPool.size x ∨ inSpan dK ReceiptCheckpoint.size x) ∧
      EpochPool.read sPost dP = { EpochPool.read sPre dP with totalScore := newTotal } ∧
      ReceiptCheckpoint.read sPost dK =
        { magic := INC_CHK_MAGIC, hasClaimed := 0, cfg := cfgKey, target := targetKey,
          receiptKey := rcptKey, owner := ownerKey, lastEpoch := epoch,
          lastCountedSlot := nextCounted, epochScore := newScore } := by
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hSK := hSpK.2
  let s1 := sM.writeU32 (dK + ReceiptCheckpoint.magicOff) INC_CHK_MAGIC
  let s2 := s1.writeU8 (dK + ReceiptCheckpoint.hasClaimedOff) 0
  obtain ⟨s3, hs3⟩ := pubkeyCopy_ok (dK + ReceiptCheckpoint.cfgOff) kCfg s2
  obtain ⟨s4, hs4⟩ := pubkeyCopy_ok (dK + ReceiptCheckpoint.targetOff) kTgt s3
  obtain ⟨s5, hs5⟩ := pubkeyCopy_ok (dK + ReceiptCheckpoint.receiptKeyOff) kRcpt s4
  obtain ⟨s6, hs6⟩ := pubkeyCopy_ok (dK + ReceiptCheckpoint.ownerOff) rOwn s5
  let s7 := s6.writeU64 (dK + ReceiptCheckpoint.lastEpochOff) epoch
  let s8 := s7.writeU64 (dK + ReceiptCheckpoint.lastCountedSlotOff) nextCounted
  let s9 := s8.writeU64 (dK + ReceiptCheckpoint.epochScoreOff) newScore
  let sPost := s9.writeU64 (dP + EpochPool.totalScoreOff) newTotal
  have hInK : ∀ {off src : UInt64} {st st' : SvmState}, off.toNat + 32 ≤ 160 →
      pubkeyCopy (dK + off) src st = .ok () st' → MemStackOr st st' (inSpan dK ReceiptCheckpoint.size) := by
    intro off src st st' hfit hcopy
    have ha := u64_add_toNat_noWrap (a := dK) (b := off) (by omega)
    exact pubkeyCopy_memStackOr_sub (fun x hx => by
      unfold inSpan at hx ⊢
      rw [ha, h32] at hx
      omega) (by omega) hcopy
  have hFr1 : MemStackOr sM s1 (inSpan dK ReceiptCheckpoint.size) := memStackOr_writeU32_in hSpK (by decide)
  have hFr2 : MemStackOr s1 s2 (inSpan dK ReceiptCheckpoint.size) := memStackOr_writeU8_in hSpK (by decide)
  have hFr3 : MemStackOr s2 s3 (inSpan dK ReceiptCheckpoint.size) := hInK (by decide) hs3
  have hFr4 : MemStackOr s3 s4 (inSpan dK ReceiptCheckpoint.size) := hInK (by decide) hs4
  have hFr5 : MemStackOr s4 s5 (inSpan dK ReceiptCheckpoint.size) := hInK (by decide) hs5
  have hFr6 : MemStackOr s5 s6 (inSpan dK ReceiptCheckpoint.size) := hInK (by decide) hs6
  have hFr7 : MemStackOr s6 s7 (inSpan dK ReceiptCheckpoint.size) := memStackOr_writeU64_in hSpK (by decide)
  have hFr8 : MemStackOr s7 s8 (inSpan dK ReceiptCheckpoint.size) := memStackOr_writeU64_in hSpK (by decide)
  have hFr9 : MemStackOr s8 s9 (inSpan dK ReceiptCheckpoint.size) := memStackOr_writeU64_in hSpK (by decide)
  have hFr12 := memStackOr_trans_same hFr1 hFr2
  have hFr13 := memStackOr_trans_same hFr12 hFr3
  have hFr14 := memStackOr_trans_same hFr13 hFr4
  have hFr15 := memStackOr_trans_same hFr14 hFr5
  have hFr19 := memStackOr_trans_same (memStackOr_trans_same (memStackOr_trans_same hFr15 hFr6) hFr7)
    (memStackOr_trans_same hFr8 hFr9)
  have hFrP : MemStackOr s9 sPost (inSpan dP EpochPool.size) := memStackOr_writeU64_in hSpP (by decide)
  have hFrAll : MemStackOr sPre sPost (fun x => inSpan dP EpochPool.size x ∨ inSpan dK ReceiptCheckpoint.size x) :=
    memStackOr_trans_same (hFrM.weaken fun _ => False.elim)
      (memStackOr_trans_same (hFr19.weaken fun _ h => Or.inr h) (hFrP.weaken fun _ h => Or.inl h))
  have hKeepPk : ∀ {st : SvmState} {p : UInt64} {v : Pubkey},
      MemStackOr sM st (inSpan dK ReceiptCheckpoint.size) →
      spansDisjoint dK ReceiptCheckpoint.size p 32 →
      STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey sM p = v → readPubkey st p = v := fun hFr hD hLo hFit hEq =>
    (readPubkey_eq_of_mem_agree hFit fun x hx => hFr x fun hBad => hBad.elim
      (fun hSt => by
        unfold inSpanNat at hx
        omega)
      (fun hIn => by
        unfold spansDisjoint at hD
        unfold inSpanNat at hx
        unfold inSpan at hIn
        omega)).trans hEq
  have hDisjSub : ∀ (off p : UInt64), off.toNat + 32 ≤ 160 →
      spansDisjoint dK ReceiptCheckpoint.size p 32 → spansDisjoint (dK + off) 32 p 32 := fun off p hfit hD => by
    have ha := u64_add_toNat_noWrap (a := dK) (b := off) (by omega)
    unfold spansDisjoint at hD ⊢
    rw [ha, h32]
    omega
  have hR1 : ReceiptCheckpoint.read s1 dK = { ReceiptCheckpoint.read sM dK with magic := INC_CHK_MAGIC } :=
    ReceiptCheckpoint.set_magic_read dK INC_CHK_MAGIC hSpK rfl
  have hR2 : ReceiptCheckpoint.read s2 dK = { ReceiptCheckpoint.read s1 dK with hasClaimed := 0 } :=
    ReceiptCheckpoint.set_hasClaimed_read dK 0 hSpK rfl
  have hR3 : ReceiptCheckpoint.read s3 dK = { ReceiptCheckpoint.read s2 dK with cfg := cfgKey } :=
    (hKeepPk hFr12 hD0 hLo0 hFit0 hK0) ▸
      (ReceiptCheckpoint.read_after_copy_cfg dK kCfg s2 s3 hSpK (hDisjSub _ _ (by decide) hD0) hFit0 hs3).1
  have hR4 : ReceiptCheckpoint.read s4 dK = { ReceiptCheckpoint.read s3 dK with target := targetKey } :=
    (hKeepPk hFr13 hD1 hLo1 hFit1 hK1) ▸
      (ReceiptCheckpoint.read_after_copy_target dK kTgt s3 s4 hSpK (hDisjSub _ _ (by decide) hD1) hFit1 hs4).1
  have hR5 : ReceiptCheckpoint.read s5 dK = { ReceiptCheckpoint.read s4 dK with receiptKey := rcptKey } :=
    (hKeepPk hFr14 hD2 hLo2 hFit2 hK2) ▸
      (ReceiptCheckpoint.read_after_copy_receiptKey dK kRcpt s4 s5 hSpK (hDisjSub _ _ (by decide) hD2) hFit2 hs5).1
  have hR6 : ReceiptCheckpoint.read s6 dK = { ReceiptCheckpoint.read s5 dK with owner := ownerKey } :=
    (hKeepPk hFr15 hD3 hLo3 hFit3 hK3) ▸
      (ReceiptCheckpoint.read_after_copy_owner dK rOwn s5 s6 hSpK (hDisjSub _ _ (by decide) hD3) hFit3 hs6).1
  have hR7 : ReceiptCheckpoint.read s7 dK = { ReceiptCheckpoint.read s6 dK with lastEpoch := epoch } :=
    ReceiptCheckpoint.set_lastEpoch_read dK epoch hSpK rfl
  have hR8 : ReceiptCheckpoint.read s8 dK = { ReceiptCheckpoint.read s7 dK with lastCountedSlot := nextCounted } :=
    ReceiptCheckpoint.set_lastCountedSlot_read dK nextCounted hSpK rfl
  have hR9 : ReceiptCheckpoint.read s9 dK = { ReceiptCheckpoint.read s8 dK with epochScore := newScore } :=
    ReceiptCheckpoint.set_epochScore_read dK newScore hSpK rfl
  have hRKPost : ReceiptCheckpoint.read sPost dK = ReceiptCheckpoint.read s9 dK :=
    ReceiptCheckpoint.read_congr hSpK fun x hx => hFrP x fun hBad => hBad.elim
      (fun hSt => by
        have := hSpK.1
        unfold inSpan at hx
        omega)
      (fun hInP => by
        unfold spansDisjoint at hDPK
        unfold inSpan at hx hInP
        omega)
  have hRP9 : EpochPool.read s9 dP = EpochPool.read sPre dP :=
    EpochPool.read_congr hSpP fun x hx =>
      (memStackOr_trans_same (hFrM.weaken fun _ => False.elim) hFr19) x fun hBad => hBad.elim
        (fun hSt => by
          have := hSpP.1
          unfold inSpan at hx
          omega)
        (fun hInK => by
          unfold spansDisjoint at hDPK
          unfold inSpan at hx hInK
          omega)
  have hRPPost : EpochPool.read sPost dP = { EpochPool.read sPre dP with totalScore := newTotal } :=
    hRP9 ▸ EpochPool.set_totalScore_read dP newTotal hSpP rfl
  refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, sPost, rfl, rfl, hs3, hs4, hs5, hs6, rfl, rfl, rfl, rfl,
    hFrAll, hRPPost, ?_⟩
  rw [hRKPost, hR9, hR8, hR7, hR6, hR5, hR4, hR3, hR2, hR1]

/-- Preconditions for constructive `SubmitReceipt` (op 2) on a fresh vault receipt (`kind = 0`). -/
structure SubmitPre (cfg : IncCfg) (targetKey poolKey chkKey rcptKey ownerKey : Pubkey)
    (c : Chain) (tBump cBump : UInt8) (delta : UInt64) : Prop where
  dist : ((submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey).map TxAccMeta.key).Nodup
  cfgLive : IncCfgLive cfg c
  tgtOwn : (c.acctOrEmpty targetKey).owner = cfg.incProg
  tgtSz : (c.acctOrEmpty targetKey).data.size = IncentiveTarget.size.toNat
  tgtMag : (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).magic = INC_TARGET_MAGIC
  tgtCfg : (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).cfg = cfg.cfgKey
  tgtKind0 : (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).targetKind = 0
  poolEx : (c.accts poolKey).isSome = true
  poolLive : IncPoolLive cfg poolKey c
  poolTgt : (incPoolRecord c poolKey).target = targetKey
  poolCapPos : 0 < (incPoolRecord c poolKey).epochMintCap.toNat
  chkEx : (c.accts chkKey).isSome = true
  chkOwn : (c.acctOrEmpty chkKey).owner = cfg.incProg
  chkSz : (c.acctOrEmpty chkKey).data.size = ReceiptCheckpoint.size.toNat
  chkFresh : (incChkRecord c chkKey).magic = 0
  rcptOwn : (c.acctOrEmpty rcptKey).owner =
    (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).receiptProgram
  rcptSz : (c.acctOrEmpty rcptKey).data.size = 152
  rcptMag : byteArrayReadU32 (c.acctOrEmpty rcptKey).data 0 = VAULT_RECEIPT_MAGIC
  rcptTgt : byteArrayReadPubkey (c.acctOrEmpty rcptKey).data 8 =
    (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).targetKey
  rcptOwner : byteArrayReadPubkey (c.acctOrEmpty rcptKey).data 40 = ownerKey
  ownSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  tgtPda : tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes cfg.cfgKey ++
      pubkeyToBytes (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).targetKey)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes targetKey, tBump)
  chkPda : tryFindPda (u32ToLeBytes TAG_INC_CHK ++ pubkeyToBytes cfg.cfgKey ++
      pubkeyToBytes rcptKey)
    (pubkeyToBytes cfg.incProg) = some (pubkeyToBytes chkKey, cBump)
  epochLenPos : 0 < cfg.epochLenSlots.toNat
  epochFit : (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat < 2 ^ 64
  eStartFit : cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat < 2 ^ 64
  eEndFit : cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
      cfg.epochLenSlots.toNat < 2 ^ 64
  cOpenFit : cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
      cfg.epochLenSlots.toNat + cfg.epochLenSlots.toNat / 2 < 2 ^ 64
  beforeOpen : c.slot.toNat < cfg.genesisSlot.toNat +
      (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
      cfg.epochLenSlots.toNat + cfg.epochLenSlots.toNat / 2
  deltaEq : delta.toNat = floorMulDiv
    (activeShares (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 72)
      (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 88)).toNat
    (uncountedSlots (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 104)
      (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots) 0 c.slot
      (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots + cfg.epochLenSlots)
      (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 112)).toNat
    cfg.epochLenSlots.toNat
  totalFit : (incPoolRecord c poolKey).totalScore.toNat + delta.toNat < 2 ^ 64

/-- Construct `TxSlotBundle` for `SubmitReceipt` (op 2). -/
def submitBundle {cfg : IncCfg} {targetKey poolKey chkKey rcptKey ownerKey : Pubkey}
    {c : Chain} {tBump cBump : UInt8} {delta : UInt64}
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    TxSlotBundle c (submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey)
      [ownerKey] (submitIx 0) cfg.incProg 6 :=
  mkBundle h.dist (by simp [submitMetas, mkMetas, MAX_TX_ACCOUNTS])
    (by
      rw [submitIx_size]
      decide) fun m hm => by
    simp only [submitMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.cfgLive.cfgSize ▸ by decide
    · exact h.tgtSz ▸ by decide
    · exact h.poolLive.size ▸ by decide
    · exact h.chkSz ▸ by decide
    · exact h.rcptSz ▸ by decide
    · exact h.ownSz

/-- Agave transaction bounds for `submitMetas` and `submitIx 0`. -/
theorem submitBounds {cfg : IncCfg} {targetKey poolKey chkKey rcptKey ownerKey : Pubkey}
    {c : Chain} {tBump cBump : UInt8} {delta : UInt64}
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    AgaveTxBounds c (submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey)
      [ownerKey] (submitIx 0) :=
  (submitBundle h).hB

end Percolator.Verify.TypedIncSubmitRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSubmitRun."
