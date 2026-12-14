import Percolator.Verify.TypedIncSubmitRun
import LeanSVM.Verify.Token2022Specs

/-! # Constructive Step-by-Step Execution of `IncentivesModule.claimPrefix` -/

namespace Percolator.Verify.TypedIncClaimCore

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncSubmitRun

def claimMetas (cfgKey poolKey chkKey ownerKey mintKey destTokKey incAuthKey tokProgKey : Pubkey) :
    List TxAccMeta :=
  mkMetas [(cfgKey, false), (poolKey, true), (chkKey, true), (ownerKey, false),
    (mintKey, true), (destTokKey, true), (incAuthKey, false), (tokProgKey, false)]

def claimIx : ByteArray := ByteArray.mk #[3]

structure ClaimPre (cfg : IncCfg) (poolKey chkKey ownerKey destTokKey : Pubkey)
    (c : Chain) (payout : UInt64) : Prop where
  cfgLive : IncCfgLive cfg c
  poolLive : IncPoolLive cfg poolKey c
  chkLive : IncChkLive cfg chkKey ownerKey c
  poolTgt : (incPoolRecord c poolKey).target = (incChkRecord c chkKey).target
  chkEp : (incChkRecord c chkKey).lastEpoch = (incPoolRecord c poolKey).epoch
  chkUncl : (incChkRecord c chkKey).hasClaimed = 0
  scorePos : 0 < (incChkRecord c chkKey).epochScore.toNat
  totalPos : 0 < (incPoolRecord c poolKey).totalScore.toNat
  capPos : 0 < (incPoolRecord c poolKey).epochMintCap.toNat
  capLeTerm : (incPoolRecord c poolKey).epochMintCap.toNat ≤ (incCfgRecord c cfg.cfgKey).terminalEpochMint.toNat
  epLenPos : 0 < cfg.epochLenSlots.toNat
  epOpenFit : cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
      cfg.epochLenSlots.toNat + (submitGraceSlots cfg.epochLenSlots).toNat < 2 ^ 64
  slotGeOpen : cfg.genesisSlot.toNat + (incPoolRecord c poolKey).epoch.toNat * cfg.epochLenSlots.toNat +
      cfg.epochLenSlots.toNat + (submitGraceSlots cfg.epochLenSlots).toNat ≤ c.slot.toNat
  payoutEq : ((incChkRecord c chkKey).epochScore.toNat * (incPoolRecord c poolKey).epochMintCap.toNat) /
      (incPoolRecord c poolKey).totalScore.toNat = payout.toNat
  mintedFit : (incPoolRecord c poolKey).totalMinted.toNat + payout.toNat < 2 ^ 64
  mintedLeCap : (incPoolRecord c poolKey).totalMinted.toNat + payout.toNat ≤
      (incPoolRecord c poolKey).epochMintCap.toNat
  mintSupFit : (splMintSupply c cfg.mintKey).toNat + payout.toNat < 2 ^ 64
  destOwn : (c.acctOrEmpty destTokKey).owner = splTokenProgId
  destSz : (c.acctOrEmpty destTokKey).data.size = 165
  destMint : byteArrayReadPubkey (c.acctOrEmpty destTokKey).data 0 = cfg.mintKey
  destState : byteArrayRead (c.acctOrEmpty destTokKey).data 108 = 1
  destAmtFit : (byteArrayReadU64 (c.acctOrEmpty destTokKey).data 64).toNat + payout.toNat < 2 ^ 64
  authDer : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg) =
      pubkeyToBytes cfg.incAuthKey
  authOff : ConcreteIsOffCurvePda cfg.incAuthKey
  poolEx : (c.accts poolKey).isSome = true
  chkEx : (c.accts chkKey).isSome = true
  ownerEx : (c.accts ownerKey).isSome = true
  destEx : (c.accts destTokKey).isSome = true
  authEx : (c.accts cfg.incAuthKey).isSome = true
  tokEx : (c.accts splTokenProgId).isSome = true
  nodup : [cfg.cfgKey, poolKey, chkKey, ownerKey, cfg.mintKey, destTokKey, cfg.incAuthKey, splTokenProgId].Nodup

theorem claim_prefix_core {s sClk sM s1 s2 : SvmState}
    {n : UInt64} {r0 r1 r2 r3 r4 r5 r6 r7 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {epoch cap totalScore minted lastEpoch score epochLen genesis terminal nowSlot es ee claimOpen payout : UInt64}
    {claimed bump : UInt8}
    (hParse : parseIxOnly ACC_MEM_LO s = .ok (n, r0, ix, progId) s)
    (hN8 : decide (n >= 8) = true)
    (h01 : AccountView.nextCursor r0 s = .ok r1 s)
    (h12 : AccountView.nextCursor r1 s = .ok r2 s)
    (h23 : AccountView.nextCursor r2 s = .ok r3 s)
    (h34 : AccountView.nextCursor r3 s = .ok r4 s)
    (h45 : AccountView.nextCursor r4 s = .ok r5 s)
    (h56 : AccountView.nextCursor r5 s = .ok r6 s)
    (h67 : AccountView.nextCursor r6 s = .ok r7 s)
    (hChk0 : checkRec r0 progId IncentiveConfig.size INC_CFG_MAGIC s = .ok () s)
    (hChk1 : checkRec r1 progId EpochPool.size INC_POOL_MAGIC s = .ok () s)
    (hChk2 : checkRec r2 progId ReceiptCheckpoint.size INC_CHK_MAGIC s = .ok () s)
    (hNd3 : AccountView.requireNonDup r3 IErr.badParams s = .ok () s)
    (hNd4 : AccountView.requireNonDup r4 IErr.badParams s = .ok () s)
    (hNd5 : AccountView.requireNonDup r5 IErr.badParams s = .ok () s)
    (hNd6 : AccountView.requireNonDup r6 IErr.badParams s = .ok () s)
    (hNd7 : AccountView.requireNonDup r7 IErr.badParams s = .ok () s)
    (hSig3 : AccountView.isSigner r3 s = .ok true s)
    (hW1 : AccountView.isWritable r1 s = .ok true s)
    (hW2 : AccountView.isWritable r2 s = .ok true s)
    (hTok : LeanSVM.CPI.checkTokenProg r7 s = .ok () s)
    (hPC : EpochPool.require_cfg (AccountView.dataPtr r1) (AccountView.keyPtr r0) IErr.cfgMismatch s = .ok () s)
    (hPT : EpochPool.require_target (AccountView.dataPtr r1)
      (AccountView.dataPtr r2 + ReceiptCheckpoint.targetOff) IErr.cfgMismatch s = .ok () s)
    (hKC : ReceiptCheckpoint.require_cfg (AccountView.dataPtr r2) (AccountView.keyPtr r0) IErr.cfgMismatch s = .ok () s)
    (hKO : ReceiptCheckpoint.require_owner (AccountView.dataPtr r2) (AccountView.keyPtr r3) IErr.notOwner s = .ok () s)
    (hCM : IncentiveConfig.require_mint (AccountView.dataPtr r0) (AccountView.keyPtr r4) IErr.authMismatch s = .ok () s)
    (hEp : EpochPool.get_epoch (AccountView.dataPtr r1) s = .ok epoch s)
    (hCap : EpochPool.get_epochMintCap (AccountView.dataPtr r1) s = .ok cap s)
    (hTS : EpochPool.get_totalScore (AccountView.dataPtr r1) s = .ok totalScore s)
    (hMnt : EpochPool.get_totalMinted (AccountView.dataPtr r1) s = .ok minted s)
    (hKLE : ReceiptCheckpoint.get_lastEpoch (AccountView.dataPtr r2) s = .ok lastEpoch s)
    (hKClm : ReceiptCheckpoint.get_hasClaimed (AccountView.dataPtr r2) s = .ok claimed s)
    (hKScr : ReceiptCheckpoint.get_epochScore (AccountView.dataPtr r2) s = .ok score s)
    (hEL : IncentiveConfig.get_epochLenSlots (AccountView.dataPtr r0) s = .ok epochLen s)
    (hGen : IncentiveConfig.get_genesisSlot (AccountView.dataPtr r0) s = .ok genesis s)
    (hTerm : IncentiveConfig.get_terminalEpochMint (AccountView.dataPtr r0) s = .ok terminal s)
    (hBump : IncentiveConfig.get_pdaBump (AccountView.dataPtr r0) s = .ok bump s)
    (hClk : getClockSlot s = .ok nowSlot sClk)
    (hOpen : claimOpenSlot genesis epochLen epoch sClk = .ok (es, ee, claimOpen) sClk)
    (hGeOpen : decide (nowSlot >= claimOpen) = true)
    (hUnclaimed : (lastEpoch == epoch && claimed == 0) = true)
    (hPos : (decide (score > 0) && decide (totalScore > 0) && decide (cap > 0)) = true)
    (hCapTerm : decide (cap <= terminal) = true)
    (hMul : LeanSVM.Math.mulDiv64 score cap totalScore sClk = .ok payout sM)
    (hAdd : checkedAdd64 minted payout sM = .ok (minted + payout) sM)
    (hLeCap : decide (minted + payout <= cap) = true)
    (hWChk : ReceiptCheckpoint.set_hasClaimed (AccountView.dataPtr r2) 1 sM = .ok () s1)
    (hWPool : EpochPool.set_totalMinted (AccountView.dataPtr r1) (minted + payout) s1 = .ok () s2) :
    claimPrefix ACC_MEM_LO s = .ok (r7, r4, r5, r6, payout, AccountView.keyPtr r0, bump) s2 := by
  unfold claimPrefix
  apply bind_step hParse
  apply req_step hN8
  apply bind_step h01
  apply bind_step h12
  apply bind_step h23
  apply bind_step h34
  apply bind_step h45
  apply bind_step h56
  apply bind_step h67
  apply bind_step hChk0
  apply bind_step hChk1
  apply bind_step hChk2
  apply bind_step hNd3
  apply bind_step hNd4
  apply bind_step hNd5
  apply bind_step hNd6
  apply bind_step hNd7
  apply bind_step hSig3
  apply req_step rfl
  apply bind_step hW1
  apply req_step rfl
  apply bind_step hW2
  apply req_step rfl
  apply bind_step hTok
  apply bind_step hPC
  apply bind_step hPT
  apply bind_step hKC
  apply bind_step hKO
  apply bind_step hCM
  apply bind_step hEp
  apply bind_step hCap
  apply bind_step hTS
  apply bind_step hMnt
  apply bind_step hKLE
  apply bind_step hKClm
  apply bind_step hKScr
  apply bind_step hEL
  apply bind_step hGen
  apply bind_step hTerm
  apply bind_step hBump
  apply bind_step hClk
  apply bind_step hOpen
  apply req_step hGeOpen
  apply req_step hUnclaimed
  apply req_step hPos
  apply req_step hCapTerm
  apply bind_step hMul
  apply bind_step hAdd
  apply req_step hLeCap
  apply bind_step hWChk
  apply bind_step hWPool
  rfl

theorem claim_writes_exec {sPre sM : SvmState} {pData kData newMinted : UInt64}
    (hSpP : SpanValid pData EpochPool.size) (hSpK : SpanValid kData ReceiptCheckpoint.size)
    (hDPK : spansDisjoint pData EpochPool.size kData ReceiptCheckpoint.size)
    (hFrM : MemStackOr sPre sM (fun _ => False)) :
    ∃ s1 s2,
      ReceiptCheckpoint.set_hasClaimed kData 1 sM = .ok () s1 ∧
      EpochPool.set_totalMinted pData newMinted s1 = .ok () s2 ∧
      MemStackOr sPre s2 (fun x => inSpan pData EpochPool.size x ∨ inSpan kData ReceiptCheckpoint.size x) ∧
      EpochPool.read s2 pData = { EpochPool.read sPre pData with totalMinted := newMinted } ∧
      s2.stackSp = sM.stackSp ∧ s2.cpiHandler = sM.cpiHandler ∧
      s2.cpiBaselineMem = sM.cpiBaselineMem ∧ s2.txDataAllocated = sM.txDataAllocated ∧
      s2.linkedCalleeProgs = sM.linkedCalleeProgs ∧ s2.callerProgramId = sM.callerProgramId ∧
      s2.callerSlotPrivileges = sM.callerSlotPrivileges := by
  let s1 := sM.writeU8 (kData + ReceiptCheckpoint.hasClaimedOff) 1
  have h1 : ReceiptCheckpoint.set_hasClaimed kData 1 sM = .ok () s1 := rfl
  let s2 := s1.writeU64 (pData + EpochPool.totalMintedOff) newMinted
  have h2 : EpochPool.set_totalMinted pData newMinted s1 = .ok () s2 := rfl
  have hF1 : MemStackOr sM s1 (inSpan kData ReceiptCheckpoint.size) := memStackOr_writeU8_in hSpK (by decide)
  have hF2 : MemStackOr s1 s2 (inSpan pData EpochPool.size) := memStackOr_writeU64_in hSpP (by decide)
  have hFr : MemStackOr sPre s2 (fun x => inSpan pData EpochPool.size x ∨ inSpan kData ReceiptCheckpoint.size x) :=
    memStackOr_trans_same (hFrM.weaken fun _ => False.elim)
      (memStackOr_trans_same (hF1.weaken fun _ h => Or.inr h) (hF2.weaken fun _ h => Or.inl h))
  have hP1 : EpochPool.read s1 pData = EpochPool.read sPre pData :=
    EpochPool.read_congr hSpP fun x hx => by
      have hX : s1.mem x = sM.mem x := hF1 x fun hBad => hBad.elim
        (fun hLt => by
          have := hSpP.1
          unfold inSpan at hx
          omega)
        (fun hIn => by
          unfold inSpan at hx hIn
          rcases hDPK with h | h
          · omega
          · omega)
      exact hX.trans (hFrM x fun hBad => hBad.elim
        (fun hLt => by
          have := hSpP.1
          unfold inSpan at hx
          omega) False.elim)
  have hP2 : EpochPool.read s2 pData = { EpochPool.read sPre pData with totalMinted := newMinted } := by
    rw [← hP1]
    exact EpochPool.set_totalMinted_read pData newMinted hSpP rfl
  exact ⟨s1, s2, h1, h2, hFr, hP2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedIncClaimCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimCore."
