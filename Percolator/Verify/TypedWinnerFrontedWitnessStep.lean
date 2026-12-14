import Percolator.Verify.TypedWinnerFrontedFixture
import Percolator.Verify.TypedVaultLpOracleAmmHandler
import LeanSVM.Verify.Hygiene

/-!
Concrete Op 23 execution steps (`matcherFront`, `OracleAmmMatcher.entrypoint`, `sysInvokeSignedC`,
`matcherBackSetup`, `matcherOfferRead`, `matcherOfferWrite`), CPI writeback frame, and
`SettledMatcherTailReady` for the Issue #162 fronting-enabled witness (`maxFrontBps = 5000`,
`insFronted = 10_000 > 0`, `execPrice = 999_500`, `fillQty = 1_000_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedWitnessStep

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWinnerFrontedFixture

def fFrontStep : SvmStep MatcherFront := matcherFront ACC_MEM_LO fFastState0
def fFront : MatcherFront :=
  match fFrontStep with
  | .ok f _ => f
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩
def fStateM : SvmState := match fFrontStep with | .ok _ s => s | .err _ s => s

def fCpiStep : SvmStep UInt64 := sysInvokeSignedC fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0 fStateM
def fStateC : SvmState := match fCpiStep with | .ok _ s => s | .err _ s => s

def fSetupStep : SvmStep Unit := matcherBackSetup fFront fStateC
def fStateLoop : SvmState := match fSetupStep with | .ok _ s => s | .err _ s => s

def fReadStep : SvmStep MatcherOffer := matcherOfferRead fFront.ctxBuf 0 fStateLoop
def fOffer0 : MatcherOffer :=
  match fReadStep with
  | .ok o _ => o
  | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def fWriteStep : SvmStep Unit := matcherOfferWrite fOffer0 999500 1000000 fStateLoop
def fStateCore : SvmState := match fWriteStep with | .ok _ s => s | .err _ s => s

theorem fChain0_cdb : ChainDataBounded fChain0 := by
  intro k a ha
  change fAccts.find? (fun x => x.key == k) = some a at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [fDexAcct, fMktAcct, fPflWAcct, fOwnerWAcct, fLpPflAcct, fMatcherProgAcct,
    fMatcherCtxAcct, fFeedAcct, fTokWAcct, fMintAcct, fVaultAcct, mkAcct, baOfPieces_size,
    fDexPieces, fMktPieces, fTakerPieces, fLpPieces, fLegPieces, fAmmCtxPieces, fAmmSlot0Pieces,
    fFeedPieces, fTokPieces, fMintPieces, piecesLen, BufPiece.len, MAX_PERMITTED_DATA_LENGTH]

theorem fDistinct12 : [fKeys.dexKey, fKeys.mktKey, fKeys.pflWKey, fKeys.ownerWKey, fKeys.lpPflKey,
    fKeys.matcherProgKey, fKeys.matcherCtxKey, fKeys.feedKey, fKeys.tokWKey, fKeys.mintKey,
    fKeys.vaultKey, fKeys.tokProgKey].Nodup := by
  decide +kernel

theorem fDistinct8 : [fDexKey, fPflWKey, fOwnerWKey, fLpPflKey, fMatcherProgKey,
    fMatcherCtxKey, fMktKey, fFeedKey].Nodup := by
  decide +kernel

def fBundle : TxSlotBundle fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId 8 :=
  op23Bundle (pid := fProgId) fChain0_cdb fDistinct8 (by decide)

theorem fFront_ok : matcherFront ACC_MEM_LO fFastState0 = .ok fFront fStateM := by
  obtain ⟨f, sM, h⟩ := of_stepOk_val (step := fFrontStep) (by decide +kernel)
  unfold fFront fStateM
  change fFrontStep = _
  rw [h]

theorem fCpi_ok :
    sysInvokeSignedC fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0 fStateM = .ok 0 fStateC := by
  obtain ⟨rc, sC, h, h0⟩ := of_stepOkPred (step := fCpiStep) (pred := fun rc _ => rc == 0) (by decide +kernel)
  have hEq : rc = 0 := beq_iff_eq.mp h0
  subst hEq
  unfold fStateC
  change fCpiStep = _
  rw [h]

theorem fSetup_ok : matcherBackSetup fFront fStateC = .ok () fStateLoop := by
  obtain ⟨sL, h⟩ := of_stepOk (step := fSetupStep) (by decide +kernel)
  unfold fStateLoop
  change fSetupStep = _
  rw [h]

theorem fRead_ok : matcherOfferRead fFront.ctxBuf 0 fStateLoop = .ok fOffer0 fStateLoop := by
  have hOk : (match fReadStep with | .ok _ _ => true | .err _ _ => false) = true := by decide +kernel
  unfold fOffer0
  change fReadStep = _
  cases h : fReadStep with
  | ok o s' =>
    have hPure : ∀ ctx i s o' s'', matcherOfferRead ctx i s = .ok o' s'' → s'' = s := by
      intro ctx i s o' s'' hr
      unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at hr
      simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hr
      injection hr with _ hs'
      exact hs'.symm
    have hs : s' = fStateLoop := hPure _ _ _ _ _ h
    subst hs
    rfl
  | err _ _ =>
    rw [h] at hOk
    exact Bool.noConfusion hOk

theorem fWrite_ok : matcherOfferWrite fOffer0 999500 1000000 fStateLoop = .ok () fStateCore := by
  obtain ⟨sK, h⟩ := of_stepOk (step := fWriteStep) (by decide +kernel)
  unfold fStateCore
  change fWriteStep = _
  rw [h]

theorem fMcRet :
    fStateC.readU32 (fFront.mcData + AmmOff.magic) = MAGIC_MRET ∧
    fStateC.readU32 (fFront.mcData + AmmOff.status) = 0 ∧
    fStateC.readU64 (fFront.mcData + AmmOff.seq) = fFront.reqSeq ∧
    fStateC.readU64 (fFront.mcData + AmmOff.quotesBase) = 999500 ∧
    fStateC.readU64 (fFront.mcData + (AmmOff.quotesBase + 8)) = 1000000 := by
  decide +kernel

theorem fPtrs_eq :
    fFront.dData = fBundle.dataPtr 0 ∧ fFront.takerData = fBundle.dataPtr 1 ∧
    fFront.lpData = fBundle.dataPtr 3 ∧ fFront.mcData = fBundle.dataPtr 5 ∧
    AccountView.dataPtr fOffer0.mkt = fBundle.dataPtr 6 ∧
    fOffer0.mode = 1 ∧ fOffer0.takerIsLong = 1 ∧
    fOffer0.maxQty = 1000000 ∧ fOffer0.limitPrice = 0 := by
  have hB0 : fBundle.dataPtr 0 = ACC_MEM_LO + 96 := by decide +kernel
  have hB1 : fBundle.dataPtr 1 = ACC_MEM_LO + 10568 := by decide +kernel
  have hB3 : fBundle.dataPtr 3 = ACC_MEM_LO + 32216 := by decide +kernel
  have hB5 : fBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hB6 : fBundle.dataPtr 6 = ACC_MEM_LO + 66056 := by decide +kernel
  rw [hB0, hB1, hB3, hB5, hB6]
  decide +kernel

private theorem cpiFrame_of_allowed {sM sC cs' : SvmState} {f : MatcherFront}
    (hSys : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCallEq :
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.cpiHandler sM.mem inv = (0, fun x =>
        if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
          commitCpiCalleeWritable sM.mem inv cs' x
        else sM.mem x))
    (hWrBounds :
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      inv.infos.all (fun info =>
        !cpiMetaAllowsWrite sM.mem inv info ||
        (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true)
    (hB5 : fBundle.dataPtr 5 = ACC_MEM_LO + 53864)
    (hSz5 : (fBundle.acct ⟨5, by decide⟩).data.size = 1856) :
    MemStackOr sM sC (dirtyData fBundle [⟨5, by decide⟩]) := by
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  obtain ⟨_, _, _, proposal, hCall, _, _, _, _, hWb, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC hSys
  have hPropEq : proposal = fun x =>
      if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
        commitCpiCalleeWritable sM.mem inv cs' x
      else sM.mem x :=
    (Prod.mk.inj (hCall.symm.trans hCallEq)).2
  intro x hx
  have hNotDirty : ¬ dirtyData fBundle [⟨5, by decide⟩] x := (not_or.mp hx).2
  have hNotAllow : TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x = false := by
    unfold TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed
    rw [List.any_eq_false]
    intro info hMem hT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    dsimp only at hWrBounds
    have hAll := List.all_eq_true.mp hWrBounds info hMem
    change (!cpiMetaAllowsWrite sM.mem inv info ||
      (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true at hAll
    simp only [hT.1.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAll
    apply hNotDirty
    refine ⟨⟨5, by decide⟩, List.mem_cons_self, rfl, ?_⟩
    unfold inSpanNat at hT ⊢
    rw [hB5, hSz5]
    rw [hAll.1, hAll.2] at hT
    exact hT.2
  rw [hWb]
  split
  · rw [hPropEq]
    dsimp only
    rw [hNotAllow]
    rfl
  · rfl

theorem fCpiFrame : MemStackOr fStateM fStateC (dirtyData fBundle [⟨5, by decide⟩]) := by
  have hFrontB : matcherFront ACC_MEM_LO
      (fBundle.sPreCpi (oracleAmmCpiHandler fKeys.matcherProgKey fChain0.slot)) = .ok fFront fStateM := by
    change matcherFront ACC_MEM_LO
      (serializeTxWithCpi fChain0 fMetas23 [fOwnerWKey] fOp23Ix fProgId fRealOracleAmmCpi) = _
    rw [fSerialize_eq_fast]
    exact fFront_ok
  obtain ⟨_, _, cs', _, _, hCallEq⟩ := op23_callee_linked_amm_entry fKeys fBundle hFrontB fCpi_ok
  exact cpiFrame_of_allowed fCpi_ok hCallEq (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem fFrameSetup_aux {f : MatcherFront} {sC sL : SvmState}
    (h1 : 80 ≤ sC.stackSp.toNat) (h2 : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h3 : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hSetup : matcherBackSetup f sC = .ok () sL) :
    MemStackOr sC sL (fun _ => False) :=
  fun x hx =>
    (TypedVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem h1 h2 h3 hSetup).1 x
      (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))

private theorem fQuadFrame_val :
    QuadFrame (ACC_MEM_LO + 96) (ACC_MEM_LO + 66056) (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216) :=
  ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   Or.inl (by decide)⟩

theorem fTailVals :
    80 ≤ fStateC.stackSp.toNat ∧ fStateC.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    fFront.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
    fStateLoop.slot = fStateC.slot ∧ fOffer0.mcData = fFront.mcData ∧ fOffer0.k = 1 ∧
    fStateLoop.stackSp.toNat ≤ fStateC.stackSp.toNat ∧
    752 ≤ fStateLoop.stackSp.toNat ∧ fStateLoop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    fStateLoop.stackSp.toNat % 8 = 0 ∧
    fStateC.stackSp.toNat ≤ fFront.ctxBuf.toNat ∧
    fOffer0.argsBuf.toNat + 40 ≤ fStateC.stackSp.toNat ∧
    fOffer0.argsBuf = fStateC.stackSp - 40 - 40 ∧
    fFront.dData = ACC_MEM_LO + 96 ∧
    AccountView.dataPtr fOffer0.mkt = ACC_MEM_LO + 66056 ∧
    offerLongPfl fFront.takerData fFront.lpData fOffer0.mode fOffer0.takerIsLong = ACC_MEM_LO + 10568 ∧
    offerShortPfl fFront.takerData fFront.lpData fOffer0.mode fOffer0.takerIsLong = ACC_MEM_LO + 32216 ∧
    fStateC.slot = 100 ∧ AccountView.keyPtr fOffer0.mkt = ACC_MEM_LO + 65976 := by
  decide +kernel

def fTailReady : SettledMatcherTailReady fFront fStateC 999500 1000000 where
  sLoop := fStateLoop
  offer := fOffer0
  sCore := fStateCore
  setup := fSetup_ok
  frame := fFrameSetup_aux fTailVals.1 fTailVals.2.1 fTailVals.2.2.1 fSetup_ok
  read := fRead_ok
  write := fWrite_ok
  slot := fTailVals.2.2.2.1
  context := fTailVals.2.2.2.2.1
  count := fTailVals.2.2.2.2.2.1
  modeOk := Or.inl fPtrs_eq.2.2.2.2.2.1
  stackLe := fTailVals.2.2.2.2.2.2.1
  room := ⟨fTailVals.2.2.2.2.2.2.2.1, fTailVals.2.2.2.2.2.2.2.2.1⟩
  align := fTailVals.2.2.2.2.2.2.2.2.2.1
  ctxAbove := fTailVals.2.2.2.2.2.2.2.2.2.2.1
  ctxHi := fTailVals.2.2.1
  argsBound := fTailVals.2.2.2.2.2.2.2.2.2.2.2.1
  argsBase := fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1
  quad := by
    rw [fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact fQuadFrame_val

#print axioms fFront_ok
#print axioms fCpi_ok
#print axioms fMcRet
#print axioms fCpiFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedWitnessStep."

end Percolator.Verify.TypedWinnerFrontedWitnessStep
