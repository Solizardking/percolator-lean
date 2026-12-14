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
open Percolator.Verify.TypedOp23LpGrowWitnessFixture (gCopyRangeMem)
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23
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

def fAmmState0Val : SvmState :=
  let inv := decodeCpiInvocation fStateM.mem fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0
    fStateM.callerProgramId fStateM.txDataAllocated fStateM.callerSlotPrivileges
  match inv.infos with
  | ctxInfo :: _ :: lpInfo :: _ =>
    fAmmState0 fStateM.mem ctxInfo.dataPtr lpInfo.dataPtr inv.dataPtr inv.dataLen
  | _ => SvmState.empty

def fAmmState1Val : SvmState := (OracleAmmMatcher.entrypoint ACC_MEM_LO fAmmState0Val).2
def fAmmCtxV : Ptr := ACC_MEM_LO + 96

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

theorem fAmmEntry_ok : OracleAmmMatcher.entrypoint ACC_MEM_LO fAmmState0Val = (0, fAmmState1Val) := by
  have h0 : (OracleAmmMatcher.entrypoint ACC_MEM_LO fAmmState0Val).1 = 0 := by decide +kernel
  exact Prod.ext h0 rfl

theorem fRetAgree_and_hdr :
    (fStateC.readU32 (fFront.mcData + AmmOff.magic) = fAmmState1Val.readU32 (fAmmCtxV + AmmOff.magic) ∧
     fStateC.readU32 (fFront.mcData + AmmOff.status) = fAmmState1Val.readU32 (fAmmCtxV + AmmOff.status) ∧
     fStateC.readU64 (fFront.mcData + AmmOff.seq) = fAmmState1Val.readU64 (fAmmCtxV + AmmOff.seq) ∧
     fStateC.readU64 (fFront.mcData + AmmOff.quotesBase) = 999500 ∧
     fStateC.readU64 (fFront.mcData + (AmmOff.quotesBase + 8)) = 1000000) ∧
    (fAmmState1Val.readU32 (fAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
     fAmmState1Val.readU32 (fAmmCtxV + AmmOff.status) = 0 ∧
     fAmmState1Val.readU64 (fAmmCtxV + AmmOff.seq) = fFront.reqSeq ∧
     fAmmState1Val.readU64 (fAmmCtxV + AmmOff.quotesBase) = 999500 ∧
     fAmmState1Val.readU64 (fAmmCtxV + (AmmOff.quotesBase + 8)) = 1000000) := by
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

theorem fCpiFrame : MemStackOr fStateM fStateC (dirtyData fBundle [⟨5, by decide⟩]) := by
  obtain ⟨_, _, _, proposal, hCall, _, _, _, _, hWb, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ fStateM fStateC fCpi_ok
  have hCpiEq : fStateM.cpiHandler = fRealOracleAmmCpi :=
    (TypedVaultLpOracleAmmFront.matcherFront_wire fBundle.hB (by decide)
      (fSerialize_eq_fast.symm ▸ fFront_ok)).1
  have hInfo :
      ∃ ctxI feedI lpI rest,
        (decodeCpiInvocation fStateM.mem fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0
          fStateM.callerProgramId fStateM.txDataAllocated fStateM.callerSlotPrivileges).infos =
          ctxI :: feedI :: lpI :: rest ∧
        ctxI.dataPtr = ACC_MEM_LO + 53864 := by
    have hChk :
        (match (decodeCpiInvocation fStateM.mem fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0
          fStateM.callerProgramId fStateM.txDataAllocated fStateM.callerSlotPrivileges).infos with
        | cI :: _ :: _ :: _ => cI.dataPtr == ACC_MEM_LO + 53864
        | _ => false) = true := by decide +kernel
    cases h : (decodeCpiInvocation fStateM.mem fFront.wire.1 fFront.wire.2.1 fFront.wire.2.2 0 0
      fStateM.callerProgramId fStateM.txDataAllocated fStateM.callerSlotPrivileges).infos with
    | nil =>
      rw [h] at hChk
      cases hChk
    | cons cI t1 =>
      cases t1 with
      | nil =>
        rw [h] at hChk
        cases hChk
      | cons fI t2 =>
        cases t2 with
        | nil =>
          rw [h] at hChk
          cases hChk
        | cons lI rest =>
          rw [h] at hChk
          exact ⟨cI, fI, lI, rest, rfl, beq_iff_eq.mp hChk⟩
  obtain ⟨ctxI, feedI, lpI, rest, hInfos, hCtxPtr⟩ := hInfo
  have hB5 : fBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hSz5 : (fBundle.acct ⟨5, by decide⟩).data.size = 1856 := by decide +kernel
  have hPropOut : ∀ x : Ptr, ¬ (ctxI.dataPtr.toNat ≤ x.toNat ∧ x.toNat < ctxI.dataPtr.toNat + 1856) →
      proposal x = fStateM.mem x := by
    intro x hOut
    rw [hCpiEq] at hCall
    unfold fRealOracleAmmCpi at hCall
    rw [hInfos] at hCall
    dsimp only at hCall
    split at hCall
    · have hEq := (Prod.mk.inj hCall).2
      rw [← hEq]
      unfold gCopyRangeMem
      exact ite_eq_right (by simpa [AmmOff.size] using hOut)
    · exact congrFun (Prod.mk.inj hCall).2.symm x
  intro x hx
  have hNotDirty : ¬ dirtyData fBundle [⟨5, by decide⟩] x := (not_or.mp hx).2
  have hOut : ¬ (ctxI.dataPtr.toNat ≤ x.toNat ∧ x.toNat < ctxI.dataPtr.toNat + 1856) := by
    intro hIn
    apply hNotDirty
    refine ⟨⟨5, by decide⟩, ?_, rfl, ?_⟩
    · exact List.mem_cons_self
    · unfold inSpanNat
      rw [hB5, hSz5, ← hCtxPtr]
      omega
  rw [hWb]
  split
  · exact hPropOut x hOut
  · rfl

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
#print axioms fAmmEntry_ok
#print axioms fCpiFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedWitnessStep."

end Percolator.Verify.TypedWinnerFrontedWitnessStep
