import Percolator.Verify.TypedWinnerFrontedMultiLegStepAux
import LeanSVM.Verify.Hygiene

/-!
Concrete Op 23 execution steps and `SettledMatcherTailReady` for Issue #168 Witness 1
(2-leg Long BTC + Short ETH, `takerIsLong = 1`, `execPrice = 1_000_000`, `fillQty = 1_000_000`).
Evaluates `OracleAmmMatcher.dispatch` in a single `decide +kernel` pass via `op23PostCpiChecks`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegStep

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23
open Percolator.Verify.TypedWinnerFrontedSetup Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegFixture
open Percolator.Verify.TypedWinnerFrontedMultiLegStepAux

def mFrontStep : SvmStep MatcherFront := matcherFront ACC_MEM_LO mFastState0
def mFront : MatcherFront :=
  match mFrontStep with
  | .ok f _ => f
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩
def mStateM : SvmState := match mFrontStep with | .ok _ s => s | .err _ s => s

def mCpiStep : SvmStep UInt64 := sysInvokeSignedC mFront.wire.1 mFront.wire.2.1 mFront.wire.2.2 0 0 mStateM
def mStateC : SvmState := match mCpiStep with | .ok _ s => s | .err _ s => s

def mSetupStep : SvmStep Unit := matcherBackSetup mFront mStateC
def mStateLoop : SvmState := match mSetupStep with | .ok _ s => s | .err _ s => s

def mReadStep : SvmStep MatcherOffer := matcherOfferRead mFront.ctxBuf 0 mStateLoop
def mOffer0 : MatcherOffer :=
  match mReadStep with
  | .ok o _ => o
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def mWriteStep : SvmStep Unit := matcherOfferWrite mOffer0 1000000 1000000 mStateLoop
def mStateCore : SvmState := match mWriteStep with | .ok _ s => s | .err _ s => s

theorem mChain0_cdb : ChainDataBounded mChain0 := by
  intro k a ha
  change mAccts.find? (fun x => x.key == k) = some a at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [mAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mDexAcct, fMktAcct, mPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct,
    mMatcherCtxAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct, mkAcct,
    baOfPieces_size, mDexPieces, fMktPieces, mEthMktPieces, mTakerPieces, fLpPieces, fLegPieces,
    mEthLegPieces, mAmmCtxPieces, fAmmSlot0Pieces, fFeedPieces, fTokPieces, fMintPieces,
    piecesLen, BufPiece.len, MAX_PERMITTED_DATA_LENGTH]

theorem mDistinct8 : [fDexKey, fPflWKey, fOwnerWKey, fLpPflKey, fMatcherProgKey,
    fMatcherCtxKey, fMktKey, fFeedKey].Nodup := by
  decide +kernel

def mBundle : TxSlotBundle mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId 8 :=
  op23Bundle (pid := fProgId) mChain0_cdb mDistinct8 (by decide)

theorem mFront_ok : matcherFront ACC_MEM_LO mFastState0 = .ok mFront mStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := mFrontStep) (by decide +kernel)
  unfold mFront mStateM
  change mFrontStep = _
  rw [h]

private theorem mCpi_and_post_ok :
    (match mCpiStep with
     | .ok rc sC => rc == 0 && op23PostCpiChecks mFront sC 1000000 1000000 1
         (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216)
     | .err _ _ => false) = true := by
  decide +kernel

theorem mCpi_ok :
    sysInvokeSignedC mFront.wire.1 mFront.wire.2.1 mFront.wire.2.2 0 0 mStateM = .ok 0 mStateC := by
  have h := mCpi_and_post_ok
  unfold mStateC
  change mCpiStep = _
  cases hC : mCpiStep with
  | err _ _ =>
    rw [hC] at h
    exact Bool.noConfusion h
  | ok rc sC =>
    rw [hC] at h
    have h0 : rc = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).1
    subst h0
    rfl

private theorem mPostChecks_true :
    op23PostCpiChecks mFront mStateC 1000000 1000000 1 (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216) = true := by
  have h := mCpi_and_post_ok
  have hC : mCpiStep = .ok 0 mStateC := mCpi_ok
  rw [hC] at h
  exact (Bool.and_eq_true _ _ |>.mp h).2

theorem mMcRet :
    mStateC.readU32 (mFront.mcData + AmmOff.magic) = MAGIC_MRET ∧
    mStateC.readU32 (mFront.mcData + AmmOff.status) = 0 ∧
    mStateC.readU64 (mFront.mcData + AmmOff.seq) = mFront.reqSeq ∧
    mStateC.readU64 (mFront.mcData + AmmOff.quotesBase) = 1000000 ∧
    mStateC.readU64 (mFront.mcData + (AmmOff.quotesBase + 8)) = 1000000 :=
  (op23PostCpiChecks_elim mPostChecks_true).1

theorem mSetup_ok : matcherBackSetup mFront mStateC = .ok () mStateLoop :=
  (op23PostCpiChecks_elim mPostChecks_true).2.1

theorem mRead_ok : matcherOfferRead mFront.ctxBuf 0 mStateLoop = .ok mOffer0 mStateLoop :=
  (op23PostCpiChecks_elim mPostChecks_true).2.2.1

theorem mWrite_ok : matcherOfferWrite mOffer0 1000000 1000000 mStateLoop = .ok () mStateCore :=
  (op23PostCpiChecks_elim mPostChecks_true).2.2.2.1

theorem mTailVals :
    80 ≤ mStateC.stackSp.toNat ∧ mStateC.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    mFront.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
    mStateLoop.slot = mStateC.slot ∧ mOffer0.mcData = mFront.mcData ∧ mOffer0.k = 1 ∧
    mStateLoop.stackSp.toNat ≤ mStateC.stackSp.toNat ∧
    752 ≤ mStateLoop.stackSp.toNat ∧ mStateLoop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    mStateLoop.stackSp.toNat % 8 = 0 ∧
    mStateC.stackSp.toNat ≤ mFront.ctxBuf.toNat ∧
    mOffer0.argsBuf.toNat + 40 ≤ mStateC.stackSp.toNat ∧
    mOffer0.argsBuf = mStateC.stackSp - 40 - 40 ∧
    mFront.dData = ACC_MEM_LO + 96 ∧
    AccountView.dataPtr mOffer0.mkt = ACC_MEM_LO + 66056 ∧
    offerLongPfl mFront.takerData mFront.lpData mOffer0.mode mOffer0.takerIsLong = ACC_MEM_LO + 10568 ∧
    offerShortPfl mFront.takerData mFront.lpData mOffer0.mode mOffer0.takerIsLong = ACC_MEM_LO + 32216 ∧
    mStateC.slot = 100 ∧ AccountView.keyPtr mOffer0.mkt = ACC_MEM_LO + 65976 :=
  (op23PostCpiChecks_elim mPostChecks_true).2.2.2.2.2

theorem mPtrs_eq :
    mFront.dData = mBundle.dataPtr 0 ∧ mFront.takerData = mBundle.dataPtr 1 ∧
    mFront.lpData = mBundle.dataPtr 3 ∧ mFront.mcData = mBundle.dataPtr 5 ∧
    AccountView.dataPtr mOffer0.mkt = mBundle.dataPtr 6 ∧
    mOffer0.mode = 1 ∧ mOffer0.takerIsLong = 1 ∧
    mOffer0.maxQty = 1000000 ∧ mOffer0.limitPrice = 0 := by
  have hB0 : mBundle.dataPtr 0 = ACC_MEM_LO + 96 := by decide +kernel
  have hB1 : mBundle.dataPtr 1 = ACC_MEM_LO + 10568 := by decide +kernel
  have hB3 : mBundle.dataPtr 3 = ACC_MEM_LO + 32216 := by decide +kernel
  have hB5 : mBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hB6 : mBundle.dataPtr 6 = ACC_MEM_LO + 66056 := by decide +kernel
  rw [hB0, hB1, hB3, hB5, hB6]
  exact (op23PostCpiChecks_elim mPostChecks_true).2.2.2.2.1

theorem mCpiFrame : MemStackOr mStateM mStateC (dirtyData mBundle [⟨5, by decide⟩]) := by
  have hFrontB : matcherFront ACC_MEM_LO
      (mBundle.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey mChain0.slot)) = .ok mFront mStateM := by
    change matcherFront ACC_MEM_LO
      (serializeTxWithCpi mChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi) = _
    rw [mSerialize_eq_fast]
    exact mFront_ok
  obtain ⟨_, _, cs', _, _, hCallEq⟩ := op23_callee_linked_amm_entry fKeys mBundle hFrontB mCpi_ok
  exact cpiFrame_of_allowed_gen mBundle (by decide +kernel) mCpi_ok hCallEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def mTailReady : SettledMatcherTailReady mFront mStateC 1000000 1000000 where
  sLoop := mStateLoop
  offer := mOffer0
  sCore := mStateCore
  setup := mSetup_ok
  frame := frameSetup_aux_gen mTailVals.1 mTailVals.2.1 mTailVals.2.2.1 mSetup_ok
  read := mRead_ok
  write := mWrite_ok
  slot := mTailVals.2.2.2.1
  context := mTailVals.2.2.2.2.1
  count := mTailVals.2.2.2.2.2.1
  modeOk := Or.inl mPtrs_eq.2.2.2.2.2.1
  stackLe := mTailVals.2.2.2.2.2.2.1
  room := ⟨mTailVals.2.2.2.2.2.2.2.1, mTailVals.2.2.2.2.2.2.2.2.1⟩
  align := mTailVals.2.2.2.2.2.2.2.2.2.1
  ctxAbove := mTailVals.2.2.2.2.2.2.2.2.2.2.1
  ctxHi := mTailVals.2.2.1
  argsBound := mTailVals.2.2.2.2.2.2.2.2.2.2.2.1
  argsBase := mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1
  quad := by
    rw [mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact quadFrame_val_gen

#print axioms mFront_ok
#print axioms mCpi_ok
#print axioms mCpiFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegStep."

end Percolator.Verify.TypedWinnerFrontedMultiLegStep
