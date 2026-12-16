import Percolator.Verify.AbstractIncSubmitRun

/-! # Abstract Step Composition for `IncentivesModule.handleSubmitReceipt` (Op 2) -/

namespace Percolator.Verify.AbstractIncSubmitCore

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockPrims Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.AbstractIncSubmitRun

/-- Abstract state-level step composition for `handleSubmitReceipt` on a fresh vault receipt (`kind = 0`). -/
theorem submit_step_core {s sPda1 sPda2 sClk sM1 s1 s2 s3 s4 s5 s6 s7 s8 s9 sPost : SvmState}
    {input n : UInt64} {r0 r1 r2 r3 r4 r5 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {shares pend startS reqS epochLen genesis epoch totalScore cap lastEp counted score : UInt64}
    {claimed forfeitPrev : UInt8} {sameC sameR sameT : Bool} {nowSlot eStart eEnd claimOpen delta newTotal : UInt64}
    (hParse : LeanSVM.Input.parseIxOnly input s = .ok (n, r0, ix, progId) s)
    (hN5 : (n >= 5 && ix.len >= 2) = true)
    (h01 : AccountView.nextCursor r0 s = .ok r1 s) (h12 : AccountView.nextCursor r1 s = .ok r2 s)
    (h23 : AccountView.nextCursor r2 s = .ok r3 s) (h34 : AccountView.nextCursor r3 s = .ok r4 s)
    (hChk0 : checkRec r0 progId IncentiveConfig.size INC_CFG_MAGIC s = .ok () s)
    (hChk1 : checkRec r1 progId IncentiveTarget.size INC_TARGET_MAGIC s = .ok () s)
    (hChk2 : checkRec r2 progId EpochPool.size INC_POOL_MAGIC s = .ok () s)
    (hChk3 : checkSized r3 progId ReceiptCheckpoint.size s = .ok () s)
    (hNd4 : AccountView.requireNonDup r4 IErr.receiptBad s = .ok () s)
    (hW2 : AccountView.isWritable r2 s = .ok true s)
    (hTC : IncentiveTarget.require_cfg (AccountView.dataPtr r1) (AccountView.keyPtr r0) IErr.cfgMismatch s = .ok () s)
    (hPC : EpochPool.require_cfg (AccountView.dataPtr r2) (AccountView.keyPtr r0) IErr.cfgMismatch s = .ok () s)
    (hPT : EpochPool.require_target (AccountView.dataPtr r2) (AccountView.keyPtr r1) IErr.cfgMismatch s = .ok () s)
    (hROwn : pubkeyEq (AccountView.ownerPtr r4)
      (AccountView.dataPtr r1 + IncentiveTarget.receiptProgramOff) s = .ok true s)
    (hKind : IncentiveTarget.get_targetKind (AccountView.dataPtr r1) s = .ok 0 s)
    (hRLen : AccountView.dataLen r4 s = .ok 152 s)
    (hRMag : loadU32 (AccountView.dataPtr r4) 0 s = .ok VAULT_RECEIPT_MAGIC s)
    (hRTgt : pubkeyEq (AccountView.dataPtr r4 + 8)
      (AccountView.dataPtr r1 + IncentiveTarget.targetKeyOff) s = .ok true s)
    (hSh : loadU64 (AccountView.dataPtr r4) 72 s = .ok shares s)
    (hPend : loadU64 (AccountView.dataPtr r4) 88 s = .ok pend s)
    (hStS : loadU64 (AccountView.dataPtr r4) 104 s = .ok startS s)
    (hRqS : loadU64 (AccountView.dataPtr r4) 112 s = .ok reqS s)
    (hEL : IncentiveConfig.get_epochLenSlots (AccountView.dataPtr r0) s = .ok epochLen s)
    (hGen : IncentiveConfig.get_genesisSlot (AccountView.dataPtr r0) s = .ok genesis s)
    (hEp : EpochPool.get_epoch (AccountView.dataPtr r2) s = .ok epoch s)
    (hTS : EpochPool.get_totalScore (AccountView.dataPtr r2) s = .ok totalScore s)
    (hCap : EpochPool.get_epochMintCap (AccountView.dataPtr r2) s = .ok cap s)
    (hKMag : ReceiptCheckpoint.get_magic (AccountView.dataPtr r3) s = .ok 0 s)
    (hKLE : ReceiptCheckpoint.get_lastEpoch (AccountView.dataPtr r3) s = .ok lastEp s)
    (hKCnt : ReceiptCheckpoint.get_lastCountedSlot (AccountView.dataPtr r3) s = .ok counted s)
    (hKScr : ReceiptCheckpoint.get_epochScore (AccountView.dataPtr r3) s = .ok score s)
    (hKClm : ReceiptCheckpoint.get_hasClaimed (AccountView.dataPtr r3) s = .ok claimed s)
    (hForf : loadU8 ix.ptr 1 s = .ok forfeitPrev s)
    (hSC : pubkeyEq (AccountView.dataPtr r3 + ReceiptCheckpoint.cfgOff) (AccountView.keyPtr r0) s = .ok sameC s)
    (hSR : pubkeyEq (AccountView.dataPtr r3 + ReceiptCheckpoint.receiptKeyOff) (AccountView.keyPtr r4) s = .ok sameR s)
    (hST : pubkeyEq (AccountView.dataPtr r3 + ReceiptCheckpoint.targetOff) (AccountView.keyPtr r1) s = .ok sameT s)
    (hN6 : decide (n >= 6) = true)
    (h45 : AccountView.nextCursor r4 s = .ok r5 s)
    (hNd5 : AccountView.requireNonDup r5 IErr.notOwner s = .ok () s)
    (hSig5 : AccountView.isSigner r5 s = .ok true s)
    (hOwnEq : pubkeyEq (AccountView.keyPtr r5) (AccountView.dataPtr r4 + 40) s = .ok true s)
    (hPda1 : checkPdaKey r1 progId TAG_INC_TARGET (AccountView.keyPtr r0)
      (AccountView.dataPtr r1 + IncentiveTarget.targetKeyOff) 32 s = .ok () sPda1)
    (hPda2 : checkPdaKey r3 progId TAG_INC_CHK (AccountView.keyPtr r0)
      (AccountView.keyPtr r4) 32 sPda1 = .ok () sPda2)
    (hClk : getClockSlot sPda2 = .ok nowSlot sClk)
    (hOpen : claimOpenSlot genesis epochLen epoch sClk = .ok (eStart, eEnd, claimOpen) sClk)
    (hELPos : decide (epochLen > 0) = true) (hBefore : decide (nowSlot < claimOpen) = true)
    (hCapPos : decide (cap > 0) = true)
    (hMul : mulDiv64 (activeShares shares pend)
      (uncountedSlots startS eStart 0 nowSlot eEnd reqS) epochLen sClk = .ok delta sM1)
    (hAdd1 : checkedAdd64 0 delta sM1 = .ok delta sM1)
    (hAdd2 : checkedAdd64 totalScore delta sM1 = .ok newTotal sM1)
    (hW1 : ReceiptCheckpoint.set_magic (AccountView.dataPtr r3) INC_CHK_MAGIC sM1 = .ok () s1)
    (hW2' : ReceiptCheckpoint.set_hasClaimed (AccountView.dataPtr r3) 0 s1 = .ok () s2)
    (hW3 : ReceiptCheckpoint.copy_cfg (AccountView.dataPtr r3) (AccountView.keyPtr r0) s2 = .ok () s3)
    (hW4 : ReceiptCheckpoint.copy_target (AccountView.dataPtr r3) (AccountView.keyPtr r1) s3 = .ok () s4)
    (hW5 : ReceiptCheckpoint.copy_receiptKey (AccountView.dataPtr r3) (AccountView.keyPtr r4) s4 = .ok () s5)
    (hW6 : ReceiptCheckpoint.copy_owner (AccountView.dataPtr r3) (AccountView.dataPtr r4 + 40) s5 = .ok () s6)
    (hW7 : ReceiptCheckpoint.set_lastEpoch (AccountView.dataPtr r3) epoch s6 = .ok () s7)
    (hW8 : ReceiptCheckpoint.set_lastCountedSlot (AccountView.dataPtr r3)
      (if delta > 0 then maxU64 (minU64 nowSlot eEnd) 0 else 0) s7 = .ok () s8)
    (hW9 : ReceiptCheckpoint.set_epochScore (AccountView.dataPtr r3) delta s8 = .ok () s9)
    (hW10 : EpochPool.set_totalScore (AccountView.dataPtr r2) newTotal s9 = .ok () sPost) :
    handleSubmitReceipt input s = .ok () sPost := by
  unfold handleSubmitReceipt
  apply bind_step hParse
  apply req_step hN5
  apply bind_step h01
  apply bind_step h12
  apply bind_step h23
  apply bind_step h34
  apply bind_step hChk0
  apply bind_step hChk1
  apply bind_step hChk2
  apply bind_step hChk3
  apply bind_step hNd4
  apply bind_step hW2
  apply req_step rfl
  apply bind_step hTC
  apply bind_step hPC
  apply bind_step hPT
  apply bind_step hROwn
  apply req_step rfl
  apply bind_step hKind
  apply req_step (by decide)
  apply bind_step hRLen
  apply req_step (by decide)
  apply bind_step hRMag
  apply req_step (by decide)
  apply bind_step hRTgt
  apply req_step rfl
  apply bind_step hSh
  apply bind_step hPend
  apply bind_step hStS
  apply bind_step hRqS
  apply bind_step hEL
  apply bind_step hGen
  apply bind_step hEp
  apply bind_step hTS
  apply bind_step hCap
  apply bind_step hKMag
  apply bind_step hKLE
  apply bind_step hKCnt
  apply bind_step hKScr
  apply bind_step hKClm
  apply bind_step hForf
  apply bind_step hSC
  apply bind_step hSR
  apply bind_step hST
  apply req_step rfl
  apply req_step hN6
  apply bind_step h45
  apply bind_step hNd5
  apply bind_step hSig5
  apply req_step rfl
  apply bind_step hOwnEq
  apply req_step rfl
  apply bind_step hPda1
  apply bind_step hPda2
  apply bind_step hClk
  apply bind_step hOpen
  apply req_step hELPos
  apply req_step hBefore
  apply req_step rfl
  apply req_step rfl
  apply req_step rfl
  apply req_step hCapPos
  apply bind_step hMul
  apply bind_step hAdd1
  apply bind_step hAdd2
  apply bind_step hW1
  apply bind_step hW2'
  apply bind_step hW3
  apply bind_step hW4
  apply bind_step hW5
  apply bind_step hW6
  apply bind_step hW7
  apply bind_step hW8
  apply bind_step hW9
  exact hW10

end Percolator.Verify.AbstractIncSubmitCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSubmitCore."
