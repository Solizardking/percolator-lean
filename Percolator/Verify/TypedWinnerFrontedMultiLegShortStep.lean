import Percolator.Verify.TypedWinnerFrontedMultiLegStep
import LeanSVM.Verify.Hygiene

/-!
Concrete Op 23 execution steps and `SettledMatcherTailReady` for Issue #168 Witness 2
(2-leg Short BTC + Long ETH, `takerIsLong = 0`, `execPrice = 1_000_000`, `fillQty = 1_000_000`).
Evaluates `OracleAmmMatcher.dispatch` in a single `decide +kernel` pass via `op23PostCpiChecks`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegShortStep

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
open Percolator.Verify.TypedWinnerFrontedMultiLegStep (mDistinct8)

def sFrontStep : SvmStep MatcherFront := matcherFront ACC_MEM_LO sFastState0
def sFront : MatcherFront :=
  match sFrontStep with
  | .ok f _ => f
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩
def sStateM : SvmState := match sFrontStep with | .ok _ s => s | .err _ s => s

def sCpiStep : SvmStep UInt64 := sysInvokeSignedC sFront.wire.1 sFront.wire.2.1 sFront.wire.2.2 0 0 sStateM
def sStateC : SvmState := match sCpiStep with | .ok _ s => s | .err _ s => s

def sSetupStep : SvmStep Unit := matcherBackSetup sFront sStateC
def sStateLoop : SvmState := match sSetupStep with | .ok _ s => s | .err _ s => s

def sReadStep : SvmStep MatcherOffer := matcherOfferRead sFront.ctxBuf 0 sStateLoop
def sOffer0 : MatcherOffer :=
  match sReadStep with
  | .ok o _ => o
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def sWriteStep : SvmStep Unit := matcherOfferWrite sOffer0 1000000 1000000 sStateLoop
def sStateCore : SvmState := match sWriteStep with | .ok _ s => s | .err _ s => s

theorem sChain0_cdb : ChainDataBounded sChain0 := by
  intro k a ha
  change sAccts.find? (fun x => x.key == k) = some a at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [sAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mDexAcct, sMktAcct, sPflWAcct, fOwnerWAcct, sLpPflAcct, fMatcherProgAcct,
    mMatcherCtxAcct, fFeedAcct, fTokWAcct, fMintAcct, mVaultAcct, mEthMktAcct, mkAcct,
    baOfPieces_size, mDexPieces, sMktPieces, mEthMktPieces, mTakerPieces, sLpPieces, fLegPieces,
    mEthLegPieces, mAmmCtxPieces, fAmmSlot0Pieces, fFeedPieces, fTokPieces, fMintPieces,
    piecesLen, BufPiece.len, MAX_PERMITTED_DATA_LENGTH]

def sBundle : TxSlotBundle sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId 8 :=
  op23Bundle (pid := fProgId) sChain0_cdb mDistinct8 (by decide)

theorem sFront_ok : matcherFront ACC_MEM_LO sFastState0 = .ok sFront sStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := sFrontStep) (by decide +kernel)
  unfold sFront sStateM
  change sFrontStep = _
  rw [h]

private theorem sCpi_and_post_ok :
    (match sCpiStep with
     | .ok rc sC => rc == 0 && op23PostCpiChecks sFront sC 1000000 1000000 0
         (ACC_MEM_LO + 32216) (ACC_MEM_LO + 10568)
     | .err _ _ => false) = true := by
  decide +kernel

theorem sCpi_ok :
    sysInvokeSignedC sFront.wire.1 sFront.wire.2.1 sFront.wire.2.2 0 0 sStateM = .ok 0 sStateC := by
  have h := sCpi_and_post_ok
  unfold sStateC
  change sCpiStep = _
  cases hC : sCpiStep with
  | err _ _ =>
    rw [hC] at h
    exact Bool.noConfusion h
  | ok rc sC =>
    rw [hC] at h
    have h0 : rc = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).1
    subst h0
    rfl

private theorem sPostChecks_true :
    op23PostCpiChecks sFront sStateC 1000000 1000000 0 (ACC_MEM_LO + 32216) (ACC_MEM_LO + 10568) = true := by
  have h := sCpi_and_post_ok
  have hC : sCpiStep = .ok 0 sStateC := sCpi_ok
  rw [hC] at h
  exact (Bool.and_eq_true _ _ |>.mp h).2

theorem sMcRet :
    sStateC.readU32 (sFront.mcData + AmmOff.magic) = MAGIC_MRET ∧
    sStateC.readU32 (sFront.mcData + AmmOff.status) = 0 ∧
    sStateC.readU64 (sFront.mcData + AmmOff.seq) = sFront.reqSeq ∧
    sStateC.readU64 (sFront.mcData + AmmOff.quotesBase) = 1000000 ∧
    sStateC.readU64 (sFront.mcData + (AmmOff.quotesBase + 8)) = 1000000 :=
  (op23PostCpiChecks_elim sPostChecks_true).1

theorem sSetup_ok : matcherBackSetup sFront sStateC = .ok () sStateLoop :=
  (op23PostCpiChecks_elim sPostChecks_true).2.1

theorem sRead_ok : matcherOfferRead sFront.ctxBuf 0 sStateLoop = .ok sOffer0 sStateLoop :=
  (op23PostCpiChecks_elim sPostChecks_true).2.2.1

theorem sWrite_ok : matcherOfferWrite sOffer0 1000000 1000000 sStateLoop = .ok () sStateCore :=
  (op23PostCpiChecks_elim sPostChecks_true).2.2.2.1

theorem sTailVals :
    80 ≤ sStateC.stackSp.toNat ∧ sStateC.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sFront.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
    sStateLoop.slot = sStateC.slot ∧ sOffer0.mcData = sFront.mcData ∧ sOffer0.k = 1 ∧
    sStateLoop.stackSp.toNat ≤ sStateC.stackSp.toNat ∧
    752 ≤ sStateLoop.stackSp.toNat ∧ sStateLoop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sStateLoop.stackSp.toNat % 8 = 0 ∧
    sStateC.stackSp.toNat ≤ sFront.ctxBuf.toNat ∧
    sOffer0.argsBuf.toNat + 40 ≤ sStateC.stackSp.toNat ∧
    sOffer0.argsBuf = sStateC.stackSp - 40 - 40 ∧
    sFront.dData = ACC_MEM_LO + 96 ∧
    AccountView.dataPtr sOffer0.mkt = ACC_MEM_LO + 66056 ∧
    offerLongPfl sFront.takerData sFront.lpData sOffer0.mode sOffer0.takerIsLong = ACC_MEM_LO + 32216 ∧
    offerShortPfl sFront.takerData sFront.lpData sOffer0.mode sOffer0.takerIsLong = ACC_MEM_LO + 10568 ∧
    sStateC.slot = 100 ∧ AccountView.keyPtr sOffer0.mkt = ACC_MEM_LO + 65976 :=
  (op23PostCpiChecks_elim sPostChecks_true).2.2.2.2.2

theorem sPtrs_eq :
    sFront.dData = sBundle.dataPtr 0 ∧ sFront.takerData = sBundle.dataPtr 1 ∧
    sFront.lpData = sBundle.dataPtr 3 ∧ sFront.mcData = sBundle.dataPtr 5 ∧
    AccountView.dataPtr sOffer0.mkt = sBundle.dataPtr 6 ∧
    sOffer0.mode = 1 ∧ sOffer0.takerIsLong = 0 ∧
    sOffer0.maxQty = 1000000 ∧ sOffer0.limitPrice = 0 := by
  have hB0 : sBundle.dataPtr 0 = ACC_MEM_LO + 96 := by decide +kernel
  have hB1 : sBundle.dataPtr 1 = ACC_MEM_LO + 10568 := by decide +kernel
  have hB3 : sBundle.dataPtr 3 = ACC_MEM_LO + 32216 := by decide +kernel
  have hB5 : sBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hB6 : sBundle.dataPtr 6 = ACC_MEM_LO + 66056 := by decide +kernel
  rw [hB0, hB1, hB3, hB5, hB6]
  exact (op23PostCpiChecks_elim sPostChecks_true).2.2.2.2.1

theorem sCpiFrame : MemStackOr sStateM sStateC (dirtyData sBundle [⟨5, by decide⟩]) := by
  have hFrontB : matcherFront ACC_MEM_LO
      (sBundle.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey sChain0.slot)) = .ok sFront sStateM := by
    change matcherFront ACC_MEM_LO
      (serializeTxWithCpi sChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi) = _
    rw [sSerialize_eq_fast]
    exact sFront_ok
  obtain ⟨_, _, cs', _, _, hCallEq⟩ := op23_callee_linked_amm_entry fKeys sBundle hFrontB sCpi_ok
  exact cpiFrame_of_allowed_gen sBundle (by decide +kernel) sCpi_ok hCallEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def sTailReady : SettledMatcherTailReady sFront sStateC 1000000 1000000 where
  sLoop := sStateLoop
  offer := sOffer0
  sCore := sStateCore
  setup := sSetup_ok
  frame := frameSetup_aux_gen sTailVals.1 sTailVals.2.1 sTailVals.2.2.1 sSetup_ok
  read := sRead_ok
  write := sWrite_ok
  slot := sTailVals.2.2.2.1
  context := sTailVals.2.2.2.2.1
  count := sTailVals.2.2.2.2.2.1
  modeOk := Or.inl sPtrs_eq.2.2.2.2.2.1
  stackLe := sTailVals.2.2.2.2.2.2.1
  room := ⟨sTailVals.2.2.2.2.2.2.2.1, sTailVals.2.2.2.2.2.2.2.2.1⟩
  align := sTailVals.2.2.2.2.2.2.2.2.2.1
  ctxAbove := sTailVals.2.2.2.2.2.2.2.2.2.2.1
  ctxHi := sTailVals.2.2.1
  argsBound := sTailVals.2.2.2.2.2.2.2.2.2.2.2.1
  argsBase := sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1
  quad := by
    rw [sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact quadFrame_val_swap

#print axioms sFront_ok
#print axioms sCpi_ok
#print axioms sCpiFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegShortStep."

end Percolator.Verify.TypedWinnerFrontedMultiLegShortStep
