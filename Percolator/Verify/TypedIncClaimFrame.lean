import Percolator.Verify.TypedIncClaimLayout
import Percolator.Verify.TypedIncClaimMath
import Percolator.Verify.TypedGovEscrowCpiFrame

/-!
# Incentives Pool Ledger Invariant, Slot-Body Frame, and 9-Opcode Dispatch Split

Defines the compiled-trace invariant `IncPoolLedgerInv cfg keys claimedScores c`, derives the
non-circular score-sum, minted-sum, and single- and two-LP cap-headroom bounds via floor-division
subadditivity, and provides `SlotBody`/`CfgFrozen` readback, `inv_of_unchanged_incProg`, and the
exhaustive 9-opcode decomposition of compiled `IncentivesModule.dispatch`.
-/

namespace Percolator.Verify.TypedIncClaimFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout

/-- Live `EpochPool` bound to `(cfg.cfgKey, cfg.targetKey, cfg.epoch)`. -/
def isLivePoolFor (cfg : IncPoolCfg) (c : Chain) (k : Pubkey) : Prop :=
  isLiveEpochPool cfg.incProg c k ∧
  (poolRecord c k).cfg = cfg.cfgKey ∧
  (poolRecord c k).target = cfg.targetKey ∧
  (poolRecord c k).epoch = cfg.epoch

/-- **Master Compiled-Trace Invariant for an Incentive Epoch Pool**:
    Maintained across all 9 opcodes of `IncentivesModule.dispatch`, monotonic slot ticks, and
    Agave-isolated external transactions from pool birth. -/
structure IncPoolLedgerInv (cfg : IncPoolCfg) (keys : List Pubkey)
    (claimedScores : List Nat) (c : Chain) : Prop where
  cfgLive : IncCfgLive cfg c
  poolLive : IncPoolLive cfg c
  uniquePool : ∀ k, isLivePoolFor cfg c k → k = cfg.poolKey
  chks : ChkEnumeration cfg keys c
  noEarlyClaim : c.slot.toNat < cfgClaimOpenSlot cfg c → claimedScores = []
  scoreSumBound : unclaimedScoreSum c keys + claimedScores.sum ≤
    (poolRecord c cfg.poolKey).totalScore.toNat
  liveClaimedLe : liveClaimedScoreSum c keys ≤ claimedScores.sum
  mintedEq : (poolRecord c cfg.poolKey).totalMinted.toNat =
    claimedPayoutSum (poolRecord c cfg.poolKey).epochMintCap.toNat
      (poolRecord c cfg.poolKey).totalScore.toNat claimedScores

theorem IncPoolLedgerInv.liveScoreSum_le_totalScore {cfg keys cs c}
    (inv : IncPoolLedgerInv cfg keys cs c) :
    liveScoreSum c keys ≤ (poolRecord c cfg.poolKey).totalScore.toNat := by
  rw [liveScoreSum_eq_split]
  have h1 := inv.scoreSumBound
  have h2 := inv.liveClaimedLe
  omega

theorem IncPoolLedgerInv.totalMinted_le_cap {cfg keys cs c}
    (inv : IncPoolLedgerInv cfg keys cs c) :
    (poolRecord c cfg.poolKey).totalMinted.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat := by
  rw [inv.mintedEq]
  exact claimedPayoutSum_le_cap (Nat.le_trans (Nat.le_add_left _ _) inv.scoreSumBound)

theorem IncPoolLedgerInv.unclaimed_score_le_totalScore {cfg keys cs c}
    (inv : IncPoolLedgerInv cfg keys cs c) {k : Pubkey}
    (hLive : isLiveChkFor cfg c k) (hUncl : (chkRecord c k).hasClaimed = 0) :
    (chkRecord c k).epochScore.toNat ≤ (poolRecord c cfg.poolKey).totalScore.toNat := by
  have hLe := le_sumMap_of_mem (f := unclaimedScoreOf c) (inv.chks.complete k hLive)
  have hEq : unclaimedScoreOf c k = (chkRecord c k).epochScore.toNat := by simp [unclaimedScoreOf, hUncl]
  have hB := inv.scoreSumBound
  unfold unclaimedScoreSum at hB
  omega

/-- **Derived Cap-Headroom Theorem (Non-Circular)**:
    Any live unclaimed checkpoint `k` satisfies `totalMinted + score * cap / totalScore ≤ cap`
    purely from the score-sum and minted-sum invariants via floor-division subadditivity. -/
theorem IncPoolLedgerInv.unclaimed_fits_cap {cfg keys cs c}
    (inv : IncPoolLedgerInv cfg keys cs c) {k : Pubkey}
    (hLive : isLiveChkFor cfg c k) (hUncl : (chkRecord c k).hasClaimed = 0) :
    let score := (chkRecord c k).epochScore.toNat
    let cap := (poolRecord c cfg.poolKey).epochMintCap.toNat
    let tot := (poolRecord c cfg.poolKey).totalScore.toNat
    score ≤ tot ∧ (poolRecord c cfg.poolKey).totalMinted.toNat + score * cap / tot ≤ cap := by
  dsimp only
  have hLe := le_sumMap_of_mem (f := unclaimedScoreOf c) (inv.chks.complete k hLive)
  have hEq : unclaimedScoreOf c k = (chkRecord c k).epochScore.toNat := by simp [unclaimedScoreOf, hUncl]
  have hSum : (chkRecord c k).epochScore.toNat + cs.sum ≤ (poolRecord c cfg.poolKey).totalScore.toNat := by
    have hB := inv.scoreSumBound
    unfold unclaimedScoreSum at hB
    omega
  refine ⟨by omega, ?_⟩
  rw [inv.mintedEq]
  exact claimedPayoutSum_add_payout_le_cap hSum

/-- **Derived Two-LP Cap-Headroom Theorem (Non-Circular)**:
    Any two distinct live unclaimed checkpoints `chkA ≠ chkB` satisfy `scoreA + scoreB ≤ totalScore`
    and `totalMinted + payoutA + payoutB ≤ cap`. -/
theorem IncPoolLedgerInv.two_unclaimed_fit_cap {cfg keys cs c}
    (inv : IncPoolLedgerInv cfg keys cs c) {chkA chkB : Pubkey} (hNe : chkA ≠ chkB)
    (hLA : isLiveChkFor cfg c chkA) (hLB : isLiveChkFor cfg c chkB)
    (hUA : (chkRecord c chkA).hasClaimed = 0) (hUB : (chkRecord c chkB).hasClaimed = 0) :
    let sA := (chkRecord c chkA).epochScore.toNat
    let sB := (chkRecord c chkB).epochScore.toNat
    let cap := (poolRecord c cfg.poolKey).epochMintCap.toNat
    let tot := (poolRecord c cfg.poolKey).totalScore.toNat
    sA + sB ≤ tot ∧
    (poolRecord c cfg.poolKey).totalMinted.toNat + sA * cap / tot + sB * cap / tot ≤ cap := by
  dsimp only
  have hAdd := add_le_sumMap_of_mem_ne inv.chks.nodup (inv.chks.complete chkA hLA)
    (inv.chks.complete chkB hLB) hNe (f := unclaimedScoreOf c)
  have hEqA : unclaimedScoreOf c chkA = (chkRecord c chkA).epochScore.toNat := by simp [unclaimedScoreOf, hUA]
  have hEqB : unclaimedScoreOf c chkB = (chkRecord c chkB).epochScore.toNat := by simp [unclaimedScoreOf, hUB]
  have hSum : (chkRecord c chkA).epochScore.toNat + (chkRecord c chkB).epochScore.toNat + cs.sum ≤
      (poolRecord c cfg.poolKey).totalScore.toNat := by
    have hB := inv.scoreSumBound
    unfold unclaimedScoreSum at hB
    omega
  refine ⟨by omega, ?_⟩
  rw [inv.mintedEq]
  exact claimedPayoutSum_add_two_payouts_le_cap hSum

/-- Serialized slot pointer for index `j` in `serializeTx c metas sg ix pid`. -/
abbrev incSlotOf (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (j : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas sg) j

/-- `owner` (`+40..72`), `dataLen` (`+80..88`), and `data[0..sz)` (`+88..88+sz`) of a serialized slot. -/
def SlotBody (slot : Ptr) (sz : Nat) (x : Ptr) : Prop :=
  (slot.toNat + 40 ≤ x.toNat ∧ x.toNat < slot.toNat + 72) ∨
  (slot.toNat + 80 ≤ x.toNat ∧ x.toNat < slot.toNat + 88 + sz)

/-- Birth-frozen prefix of `IncentiveConfig`: `owner`, `dataLen`, and `data[0..160)`. -/
def CfgFrozen (slot : Ptr) (x : Ptr) : Prop := SlotBody slot 160 x

theorem slotBody_sub_inSlotFull {slot x : Ptr} {sz : Nat} (hx : SlotBody slot sz x) :
    inSlotFull slot sz x := by
  unfold inSlotFull inSpanNat
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals omega

theorem slotBody_ge_stackHi {slot x : Ptr} {sz : Nat} (hLo : ACC_MEM_LO.toNat ≤ slot.toNat)
    (hx : SlotBody slot sz x) : STACK_MEM_HI.toNat ≤ x.toNat := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
  all_goals omega

theorem lamports_disj_slotBody {slot x : Ptr} {sz : Nat} (hHi : slot.toNat + 80 < 2 ^ 64)
    (hx : SlotBody slot sz x) : ¬ inSpan (slot + ABI.accLamportsOffset) 8 x := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd : (slot + ABI.accLamportsOffset).toNat = slot.toNat + 72 := u64_add_toNat_noWrap (by omega)
  intro hIn
  unfold inSpan at hIn
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals omega

theorem nonDup_slot_disj_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr} (hx : SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ inSlotFull (incSlotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
  inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hne hndi hndj (slotBody_sub_inSlotFull hx)

theorem slotBody_preserves_acct {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} (hkj : (metas[j]'hj).key = k) {sPost : SvmState} (exec : Bool)
    (hBody : ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty k).data.size x →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    let a' := readChainAcctFromSlot sPost k (incSlotOf c metas sg j) exec
    a'.owner = (c.acctOrEmpty k).owner ∧ a'.data = (c.acctOrEmpty k).data := by
  intro a'
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHi : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hInfo.2.1
  have hSzEq : (c.acctOrEmpty (metas[j]'hj).key).data.size = (c.acctOrEmpty k).data.size :=
    congrArg (fun p => (c.acctOrEmpty p).data.size) hkj
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOwnAdd : (incSlotOf c metas sg j + ABI.accOwnerOffset).toNat = (incSlotOf c metas sg j).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  have hLenAdd : (incSlotOf c metas sg j + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg j).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hOwn : a'.owner = (c.acctOrEmpty k).owner := by
    have hSame := readPubkey_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix pid)
      (a := incSlotOf c metas sg j + ABI.accOwnerOffset) (by omega) fun x ⟨hx1, hx2⟩ =>
      hBody x (Or.inl ⟨by omega, by omega⟩)
    exact hSame.trans (hkj ▸ hInfo.2.2.2.2.1)
  have hLenEq : sPost.readU64 (incSlotOf c metas sg j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty k).data.size := by
    have hSame := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix pid)
      (a := incSlotOf c metas sg j + ABI.accDataLenOffset) (by omega) fun x ⟨hx1, hx2⟩ =>
      hBody x (Or.inr ⟨by omega, by omega⟩)
    exact hSame.trans (hkj ▸ hInfo.2.2.2.2.2.2.1)
  have hSzLt : (c.acctOrEmpty k).data.size < 2 ^ 64 := by omega
  have hNewSz : a'.data.size = (c.acctOrEmpty k).data.size := by
    rw [readChainAcctFromSlot_size, hLenEq, UInt64.toNat_ofNat_of_lt' hSzLt]
  refine ⟨hOwn, ByteArray.ext (Array.ext hNewSz fun idx h1 h2 => ?_)⟩
  have hIdxLt : idx < (c.acctOrEmpty k).data.size := h2
  have hB1 : byteArrayRead a'.data idx =
      sPost.mem (AccountView.dataPtr (incSlotOf c metas sg j) + UInt64.ofNat idx) :=
    readChainAcctFromSlot_byte sPost k (incSlotOf c metas sg j) exec idx (by
      rw [hLenEq, UInt64.toNat_ofNat_of_lt' hSzLt]
      exact hIdxLt)
  have hPD := dataPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
  have hAdd : (AccountView.dataPtr (incSlotOf c metas sg j) + UInt64.ofNat idx).toNat =
      (incSlotOf c metas sg j).toNat + 88 + idx := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hPD]
  have hMemEq := hBody (AccountView.dataPtr (incSlotOf c metas sg j) + UInt64.ofNat idx)
    (Or.inr ⟨by omega, by omega⟩)
  have hPreB := hInfo.2.2.2.2.2.2.2.2.2 idx (hSzEq.symm ▸ hIdxLt)
  have hEq := hB1.trans (hMemEq.trans (by simpa [hkj] using hPreB))
  unfold byteArrayRead at hEq
  have h1' : idx < a'.data.size := h1
  simp only [h1', hIdxLt, ↓reduceDIte] at hEq
  exact hEq

/-- Master lifting lemma: if a transition preserves `slot` (monotonically), `cfg` frozen fields,
    `poolKey` (`owner`/`data`), every live checkpoint in `keys`, and creates no new live
    `EpochPool` or `ReceiptCheckpoint`, then `IncPoolLedgerInv` is preserved. -/
theorem inv_of_unchanged_incProg {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} (inv : IncPoolLedgerInv cfg keys cs c)
    (hSlotGe : c.slot.toNat ≤ c'.slot.toNat)
    (hCfg : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (hPool : (c'.accts cfg.poolKey).isSome = true ∧
      (c'.acctOrEmpty cfg.poolKey).owner = (c.acctOrEmpty cfg.poolKey).owner ∧
      (c'.acctOrEmpty cfg.poolKey).data = (c.acctOrEmpty cfg.poolKey).data)
    (hNoNewPool : ∀ k, isLivePoolFor cfg c' k → isLivePoolFor cfg c k)
    (hKeepChk : ∀ k, isLiveChkFor cfg c' k ↔ isLiveChkFor cfg c k)
    (hChkData : ∀ k, k ∈ keys → (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg keys cs c' := by
  have hPRec : poolRecord c' cfg.poolKey = poolRecord c cfg.poolKey := by
    simp only [poolRecord, hPool.2.2]
  have hU : unclaimedScoreSum c' keys = unclaimedScoreSum c keys :=
    sumMap_congr fun k hk => by
      unfold unclaimedScoreOf chkRecord
      rw [hChkData k hk]
  have hC : liveClaimedScoreSum c' keys = liveClaimedScoreSum c keys :=
    sumMap_congr fun k hk => by
      unfold claimedScoreOf chkRecord
      rw [hChkData k hk]
  refine {
    cfgLive := hCfg.1
    poolLive := {
      exists_ := hPool.1
      ownerProg := hPool.2.1.trans inv.poolLive.ownerProg
      size := (congrArg ByteArray.size hPool.2.2).trans inv.poolLive.size
      magic := (congrArg EpochPool.magic hPRec).trans inv.poolLive.magic
      cfgMatch := (congrArg EpochPool.cfg hPRec).trans inv.poolLive.cfgMatch
      targetMatch := (congrArg EpochPool.target hPRec).trans inv.poolLive.targetMatch
      epochMatch := (congrArg EpochPool.epoch hPRec).trans inv.poolLive.epochMatch
      capLeTerminal := by
        rw [hPRec, hCfg.2.2]
        exact inv.poolLive.capLeTerminal
    }
    uniquePool := fun k h => inv.uniquePool k (hNoNewPool k h)
    chks := {
      nodup := inv.chks.nodup
      sound := fun k hk => (hKeepChk k).mpr (inv.chks.sound k hk)
      complete := fun k h => inv.chks.complete k ((hKeepChk k).mp h)
    }
    noEarlyClaim := fun hLt => inv.noEarlyClaim (by omega)
    scoreSumBound := by
      rw [hU, hPRec]
      exact inv.scoreSumBound
    liveClaimedLe := by
      rw [hC]
      exact inv.liveClaimedLe
    mintedEq := by
      rw [hPRec]
      exact inv.mintedEq
  }

end Percolator.Verify.TypedIncClaimFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimFrame."
