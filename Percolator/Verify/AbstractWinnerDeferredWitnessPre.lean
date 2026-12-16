import Percolator.Verify.AbstractWinnerDeferredChain
import Percolator.Verify.AbstractWinnerFastCpiData
import Percolator.Verify.AbstractWinnerFrontedWitnessBase
import Percolator.Verify.AbstractOp23SettledWitnessOffer
import LeanSVM.Verify.Hygiene

/-!
`Op23ClosePre` witness construction (`dOp23Pre`) for the Issue #172 Short-taker underfunded
deferred-realization witness via `fastFront_marshal_sysInvoke` and `fastPostCpi_tail`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerDeferredWitnessPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto Percolator Percolator.OracleAmmMatcher
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedMatcherBatchLoop (offerLimitOk offerLongPfl offerShortPfl)
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledOracleAmmHyps
open Percolator.Verify.AbstractOp23SettledWitnessOffer Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractVaultLpOracleAmmFront (matcherFront_wire)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup
open Percolator.Verify.AbstractWinnerFrontedDirectChain Percolator.Verify.AbstractWinnerFrontedFixture
open Percolator.Verify.AbstractWinnerFrontedHarness Percolator.Verify.AbstractWinnerFastCpiBase
open Percolator.Verify.AbstractWinnerFastCpi Percolator.Verify.AbstractWinnerFastCpiTail
  Percolator.Verify.AbstractWinnerFastCpiData

def dLoserKey : Pubkey := ⟨214, 0, 0, 0⟩
def dLoserOwnKey : Pubkey := ⟨215, 0, 0, 0⟩
def dDexPieces : List BufPiece := mkDexPieces 3 915000 900000 15000
def dMktPieces : List BufPiece :=
  [.word (MAGIC_MARKET.toUInt64 ||| ((5000 : UInt64) <<< 48)), .word 1, .pub fDexKey, .pub fOracleKey,
   .word 1000000, .word 99, .word 0, .word 100, .word 1000, .word 0, .word 1000, .word 500, .word 0,
   .word 0, .word 1000, .word 10000000, .word 0, .word 5000, .word 0, .word 0, .word 2000000,
   .word 2000000, .word 2000000, .word 2000000, .word ADL_ONE, .word ADL_ONE,
   .word (Percolator.K_ZERO - 50000000), .word (Percolator.K_ZERO + 50000000), .word 0, .word 0,
   .word 3, .word 1000, .word 0, .pub fRewardRecip, .word 0, .word 0, .word 15000, .zeros 32,
   .word 0, .zeros 32, .word 15000, .word 0, .word 0]
def dLoserPieces : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)), .word 3, .word 50000, .pub fDexKey,
   .pub dLoserOwnKey, .word 200000, .word 50000, .word 100000, .zeros 32] ++
  mkLegPieces 1 fMktKey SIDE_LONG ++ [.zeros (7 * 104)]

def dD0Val : Dex := mkDexVal 3 915000 900000 15000
def dM0Val : Market :=
  { sM0Val with
    insurance := 5000, insFronted := 15000, cumFronted := 15000, oiLong := 2000000,
    oiShort := 2000000, rawBasisLong := 2000000, rawBasisShort := 2000000, activeLegs := 3 }
def dDexAcct : ChainAcct := mkAcct fDexKey fProgId 1000000 (baOfPieces dDexPieces)
def dMktAcct : ChainAcct := mkAcct fMktKey fProgId 1000000 (baOfPieces dMktPieces)
def dLoserAcct : ChainAcct := mkAcct dLoserKey fProgId 1000000 (baOfPieces dLoserPieces)
def dVaultAcct : ChainAcct :=
  mkAcct fVaultKey splTokenProgId 1000000 (baOfPieces (fTokPieces fVaultKey 915000))
def dAccts : List ChainAcct :=
  [dDexAcct, sPflWAcct, fOwnerWAcct, sLpPflAcct, fMatcherProgAcct, mMatcherCtxAcct,
   dMktAcct, fFeedAcct, fTokWAcct, fMintAcct, dVaultAcct, mEthMktAcct, dLoserAcct]
def dChain0 : Chain := mkChain 100 dAccts
def dDpairs23 :=
  mkDpairs23 dDexPieces (mTakerPieces SIDE_SHORT SIDE_LONG) (mkLpPieces SIDE_LONG)
    (mkAmmCtxPieces 5 5) dMktPieces
def dFastState0 : SvmState :=
  fastSerializeTxWithCpi dChain0 fSpecs23 dDpairs23 8 (totalAccsBytes fSpecs23) sOp23Ix fProgId
    fRealOracleAmmCpi

theorem dSerialize_eq_fast :
    serializeTxWithCpi dChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi = dFastState0 := by
  refine fastSerializeMem_eq_serializeTxWithCpi dChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId
    fRealOracleAmmCpi fSpecs23 dDpairs23 8 (totalAccsBytes fSpecs23) (by decide +kernel) rfl
    (fun j h1 h2 => ?_) rfl rfl
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨rfl, rfl, rfl⟩
  | j + 8 =>
    have : dDpairs23.length = 8 := rfl
    omega

theorem dChain0_cdb : ChainDataBounded dChain0 :=
  cdb_of_forall_mem fun a ha => by
    simp only [dAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def dBundle := op23Bundle (pid := fProgId) (ix := sOp23Ix) dChain0_cdb fDistinct8 (by decide)
private def dCpiIx : ByteArray :=
  baOfPieces [.word 258, .word 300000, .word 100, .word 1, .word 1, .word 1, .word 1000000,
    .word 0, .word 1000000, .word 500]
private def dPidV : Ptr :=
  ACC_MEM_LO + UInt64.ofNat (8 + totalAccsBytes fSpecs23 + 8 + sOp23Ix.size)
private def dAmmDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(mkAmmCtxPieces 5 5, 1856, fSpec5), (fFeedPieces, 32, fSpec7), (mkLpPieces SIDE_LONG, 976, fSpec3Ro)]
private def dAmm0 : SvmState := ammFastState dAmmDpairs dCpiIx
private def dAmmRun := OracleAmmMatcher.dispatch ACC_MEM_LO dAmm0
private def dAmm1 : SvmState := match dAmmRun with | .ok _ s => s | .err _ s => s

private theorem dAmm_ok : OracleAmmMatcher.dispatch ACC_MEM_LO dAmm0 = .ok () dAmm1 := by
  obtain ⟨u, s, h⟩ := of_stepOk_val (step := dAmmRun) (by decide +kernel)
  cases u
  unfold dAmm1
  change dAmmRun = .ok () s at h
  rw [h]
  exact h

private theorem dAmmHdr_ok :
    dAmm1.readU32 (ACC_MEM_LO + 96 + AmmOff.magic) = MAGIC_MRET ∧
    dAmm1.readU32 (ACC_MEM_LO + 96 + AmmOff.status) = 0 ∧
    dAmm1.readU64 (ACC_MEM_LO + 96 + AmmOff.seq) = 1 ∧
    dAmm1.readU64 (ACC_MEM_LO + 96 + AmmOff.quotesBase) = 1000000 ∧
    dAmm1.readU64 (ACC_MEM_LO + 96 + (AmmOff.quotesBase + 8)) = 1000000 := by decide +kernel

private theorem dFront_ok : fastFrontCheck dFastState0 dCpiIx 1 0 1000000 8 dPidV = true := by
  decide +kernel

private theorem dRoom_of_sp {s sC : SvmState} {o : MatcherOffer} {f : MatcherFront}
    (h : s.stackSp = 12884900976) (hC : sC.stackSp = 12884901056)
    (hCtx : f.ctxBuf = 12884901312) (hoArgs : o.argsBuf = 12884900976) :
    StackRoom s 752 ∧ s.stackSp.toNat % 8 = 0 ∧ s.stackSp.toNat ≤ sC.stackSp.toNat ∧
    o.argsBuf.toNat + 40 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ f.ctxBuf.toNat :=
  ⟨⟨by
    rw [h]
    decide, by
    rw [h]
    decide⟩, by
    rw [h]
    decide, by
    rw [h, hC]
    decide, by
    rw [hoArgs, hC]
    decide, by
    rw [hC, hCtx]
    decide⟩

theorem dOp23Pre :
    ∃ P : Op23ClosePre fKeys dChain0 dDexAcct dMktAcct sPflWAcct sLpPflAcct sOp23Ix 1000000 1000000,
      P.H.D = dD0Val ∧ P.H.M = dM0Val ∧ P.H.HL = fHS0Val ∧ P.H.HS = mHL0Val ∧
      P.H.LL = fLL0Val ∧ P.H.LS = fLS0Val ∧ P.H.slotL = 0 ∧ P.H.slotS = 0 ∧
      P.tail.sCore.slot = 100 ∧ P.tail.offer.takerIsLong = 0 := by
  have hLen8 : 6 ≤ fMetas23.length := by decide
  have hNd := mkNonDup8 dBundle (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hDataEq :
      (∀ k : Fin 1856, dFastState0.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k.val) =
        readPieces dAmmDpairs[0].1 k.val) ∧
      (∀ k : Fin 32, dFastState0.mem (ACC_MEM_LO + 76856 + UInt64.ofNat k.val) =
        readPieces dAmmDpairs[1].1 k.val) ∧
      (∀ k : Fin 976, dFastState0.mem (ACC_MEM_LO + 32216 + UInt64.ofNat k.val) =
        readPieces dAmmDpairs[2].1 k.val) :=
    fastSerialize23_dataEq dDexPieces (mTakerPieces SIDE_SHORT SIDE_LONG)
      (mkLpPieces SIDE_LONG) (mkAmmCtxPieces 5 5) dMktPieces [] 8 (totalAccsBytes fSpecs23)
      sOp23Ix (by decide)
  obtain ⟨f, sM, sC, hFront, _, _, hCtx, hD, hTk, hLp, hMc, hK, _, _, _, hReq,
      hMkt, hMkt0, hIxLo, hIxHi, hIxM, hIxS, hIxQ, hIxLm, _, hSys, hSpC, hSlotC, hCOut, hCMc⟩ :=
    fastFront_marshal_sysInvoke (ammDpairs := dAmmDpairs) dBundle.hB hLen8 dSerialize_eq_fast
      dFront_ok rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hDataEq dAmm_ok
  have hMemAbv' : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x =
      (serializeTxWithCpi dChain0 fMetas23 [fOwnerWKey] sOp23Ix fProgId fRealOracleAmmCpi).mem x :=
    (matcherFront_wire dBundle.hB hLen8
      (dSerialize_eq_fast.symm ▸ hFront)).2.2.2.2.2.2.2.2.2.2.2.1
  rw [dSerialize_eq_fast] at hMemAbv'
  obtain ⟨sL, o, sK, hRet, hSetup, hSetupFrame, hSpL, hSlotL, hRead, ho, hWrite, _, hSlotK,
      hSpK, hArgs, _, hKMem⟩ :=
    fastPostCpi_tail hMemAbv' hSpC hSlotC hCtx hMc hK hMkt hMkt0 hIxLo hIxHi hIxM hIxS hIxQ hIxLm
      hCOut hCMc ⟨dAmmHdr_ok.1, dAmmHdr_ok.2.1, hReq ▸ dAmmHdr_ok.2.2.1,
        dAmmHdr_ok.2.2.2.1, dAmmHdr_ok.2.2.2.2⟩
  have hCpiFrame : MemStackOr sM sC (dirtyData dBundle [⟨5, by decide⟩]) := fun x hx =>
    hCOut x fun hIn => hx (Or.inr ⟨⟨5, by decide⟩, List.mem_cons_self, hNd ⟨5, by decide⟩, by
      unfold inSpanNat at hIn ⊢
      rw [(by decide +kernel : dBundle.dataPtr 5 = ACC_MEM_LO + 53864),
        (by decide +kernel : (dBundle.acct ⟨5, by decide⟩).data.size = 1856)]
      exact ⟨hIn.1, Nat.lt_of_lt_of_le hIn.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩⟩)
  have hCore (p : Ptr) (sz : UInt64) (hLo : STACK_MEM_HI.toNat ≤ p.toNat)
      (hNw : p.toNat + sz.toNat < 2 ^ 64)
      (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
        (ACC_MEM_LO + 53864).toNat + 1856 ≤ p.toNat) :
      ∀ x, inSpan p sz x → dFastState0.mem x = sK.mem x := fun x hx =>
    (hKMem x (by
      unfold inSpan at hx
      omega) (fun hIn => by
      unfold inSpan at hx
      unfold inSpanNat at hIn
      omega)).symm
  have hB6 : dBundle.dataPtr 6 = ACC_MEM_LO + 66056 := by decide +kernel
  have hRdD : Dex.read sK f.dData = dD0Val := hD.symm ▸ (Dex.read_eq_of_mem_agree (by decide)
    (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hRdM : Market.read sK (AccountView.dataPtr o.mkt) = dM0Val := by
    rw [ho, show AccountView.dataPtr (ACC_MEM_LO + 65968) = ACC_MEM_LO + 66056 from rfl]
    exact (Market.read_eq_of_mem_agree (by decide)
      (hCore _ _ (by decide) (by decide) (Or.inr (by decide)))).trans (by decide +kernel)
  have hRdHL : PortfolioHeader.read sK f.lpData = fHS0Val := hLp.symm ▸
    (PortfolioHeader.read_eq_of_mem_agree (by decide)
      (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hRdHS : PortfolioHeader.read sK f.takerData = mHL0Val := hTk.symm ▸
    (PortfolioHeader.read_eq_of_mem_agree (by decide)
      (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hRdLL : Leg.read sK (legPtrAt f.lpData 0) = fLL0Val := hLp.symm ▸ by
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inr rfl) (j := 0) (by decide)
    exact (Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩
      (hCore _ _ hHi hLt (Or.inl hOu))).trans (by decide +kernel)
  have hRdLS : Leg.read sK (legPtrAt f.takerData 0) = fLS0Val := hTk.symm ▸ by
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inl rfl) (j := 0) (by decide)
    exact (Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩
      (hCore _ _ hHi hLt (Or.inl hOu))).trans (by decide +kernel)
  have hRdKey : readPubkey sK (ACC_MEM_LO + 65976) = fMktKey :=
    (readPubkey_eq_of_mem_agree (by decide)
      (fun x hx => (hCore _ 32 (by decide) (by decide) (Or.inr (by decide)) x hx).symm)).trans
      (by decide +kernel)
  have hQ : QuadFrame f.dData (ACC_MEM_LO + 66056) f.lpData f.takerData :=
    hD.symm ▸ hTk.symm ▸ hLp.symm ▸ quadFrame_val_swap
  have hTbL := dRoom_of_sp hSpL hSpC hCtx (congrArg MatcherOffer.argsBuf ho)
  have hTbK := dRoom_of_sp hSpK hSpC hCtx (congrArg MatcherOffer.argsBuf ho)
  let tail : SettledMatcherTailReady f sC 1000000 1000000 :=
    { sLoop := sL, offer := o, sCore := sK, setup := hSetup, read := hRead, write := hWrite,
      frame := hSetupFrame, slot := hSlotL.trans hSlotC.symm, context := ho ▸ rfl,
      count := ho ▸ rfl, modeOk := Or.inl (ho ▸ rfl), stackLe := hTbL.2.2.1, room := hTbL.1,
      align := hTbL.2.1, ctxAbove := hTbL.2.2.2.2, ctxHi := hCtx ▸ (by decide),
      argsBound := hTbL.2.2.2.1, argsBase := ho ▸ hSpC ▸ rfl, quad := by
        rw [ho]
        exact hQ }
  have hLongP : offerLongPfl f.takerData f.lpData 1 o.takerIsLong = f.lpData :=
    (congrArg (offerLongPfl f.takerData f.lpData 1 ·) (congrArg MatcherOffer.takerIsLong ho)).trans rfl
  have hShortP : offerShortPfl f.takerData f.lpData 1 o.takerIsLong = f.takerData :=
    (congrArg (offerShortPfl f.takerData f.lpData 1 ·) (congrArg MatcherOffer.takerIsLong ho)).trans rfl
  let H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr o.mkt)
      (offerLongPfl f.takerData f.lpData 1 o.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 o.takerIsLong) o.argsBuf sK :=
    { D := dD0Val, M := dM0Val, HL := fHS0Val, HS := mHL0Val, LL := fLL0Val, LS := fLS0Val,
      slotL := 0, slotS := 0, mktKey := ACC_MEM_LO + 65976, qty := 1000000,
      execPrice := 1000000, freshCtx := 12884901016, allowWide := 0,
      hiL := by decide, hiS := by decide,
      room := hTbK.1, align := hTbK.2.1, modeRead := fun _ => hArgs.2.1,
      argsRead := ⟨hArgs.1, hArgs.2.2.1, hArgs.2.2.2.1, hArgs.2.2.2.2.1, hArgs.2.2.2.2.2⟩,
      cL := ⟨hRdD, hRdM, hLongP.symm ▸ hRdHL, hLongP.symm ▸ hRdLL, MemStackOr.refl _ _⟩,
      cS := ⟨hRdD, hRdM, hShortP.symm ▸ hRdHS, hShortP.symm ▸ hRdLS, MemStackOr.refl _ _⟩,
      statusOk := Or.inl rfl,
      findL := hLongP.symm ▸ findLegLoop_slot0 hRdLL (by decide) (by decide),
      findS := hShortP.symm ▸ findLegLoop_slot0 hRdLS (by decide) (by decide),
      mktKeyL := hRdKey.symm, mktKeyS := hRdKey.symm, mktKeyValid := by decide,
      mktKeyNotStack := fun _ hx => Nat.le_trans (by decide) hx.1,
      actL := by decide, actS := by decide, sideL := by decide, sideS := by decide,
      oiLPos := by decide, oiSPos := by decide, adlL := by decide, adlS := by decide,
      mktL := by decide, mktS := by decide, qtyPos := by decide, leL := by decide,
      leS := by decide, remPosL := by decide, remPosS := by decide,
      cntL := fun _ => by decide, cntS := fun _ => by decide,
      settleL := by decide +kernel, settleS := by decide +kernel,
      fullMmL := fun _ => hSlotK.symm ▸ by decide, fullImL := fun _ => hSlotK.symm ▸ by decide,
      fullMmS := fun _ => hSlotK.symm ▸ by decide, fullImS := fun _ => hSlotK.symm ▸ by decide,
      fitsRedL := hSlotK.symm ▸ by decide +kernel,
      fitsRedS := hSlotK.symm ▸ by decide +kernel,
      clampOk := fun _ _ hNe => absurd (by decide : (1000000 : UInt64) = dM0Val.markPrice) hNe,
      sprBound := by decide, payS := fun _ h => absurd h (by decide),
      recvL := fun _ h => absurd h (by decide), payL := fun _ h => absurd h (by decide),
      recvS := fun _ h => absurd h (by decide), freshNz := fun _ _ h0 => absurd h0 (by decide),
      multiGateL := fun _ hLt => absurd hLt (by decide),
      multiGateS := fun _ hGt => absurd hGt (by decide) }
  let P : Op23ClosePre fKeys dChain0 dDexAcct dMktAcct sPflWAcct sLpPflAcct sOp23Ix 1000000 1000000 :=
    { sM := sM, sC := sC, f := f, b := dBundle, hNd := hNd, hDistinct := fDistinct12,
      hc0 := dChain0_cdb, hIxSz := by decide, hd0 := rfl, hm0 := rfl, hfW0 := rfl, hfLp0 := rfl,
      hOwn := ⟨rfl, rfl, rfl⟩,
      hSz := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      hMcSz := by decide +kernel, hLen := by decide, hOp := rfl,
      front := by
        change matcherFront ACC_MEM_LO (serializeTxWithCpi dChain0 fMetas23 [fOwnerWKey]
          sOp23Ix fProgId fRealOracleAmmCpi) = .ok f sM
        rw [dSerialize_eq_fast]
        exact hFront,
      syscall := hSys, hCpiFrame := hCpiFrame,
      mcRet := ⟨hRet.1.trans dAmmHdr_ok.1, hRet.2.1.trans dAmmHdr_ok.2.1,
        (hRet.2.2.1.trans dAmmHdr_ok.2.2.1).trans hReq.symm, hRet.2.2.2.1, hRet.2.2.2.2⟩,
      tail := tail, hMode := congrArg MatcherOffer.mode ho,
      hSide := Or.inr (congrArg MatcherOffer.takerIsLong ho),
      hMkt := by
        dsimp only [tail]
        rw [ho]
        exact hB6.symm,
      hQuoteOk := ⟨by decide, by decide, by decide,
        (congrArg (fun x => (1000000 : UInt64).toNat ≤ x.maxQty.toNat) ho).mpr (Nat.le_refl _),
        (congrArg (fun x => offerLimitOk 1000000 x.limitPrice 1 x.takerIsLong) ho).mpr (by
          unfold offerLimitOk
          simp)⟩,
      H := H,
      hD0Meta := ⟨rfl, rfl, rfl,
        (by decide +kernel : dD0Val.decimals = (Dex.readBytes dDexAcct.data).decimals),
        (by decide +kernel : dD0Val.vaultBump = (Dex.readBytes dDexAcct.data).vaultBump)⟩,
      hM0Meta := ⟨rfl, rfl, rfl⟩,
      hH0Meta := (congrArg (fun x => (if x.takerIsLong = 1 then fHS0Val else mHL0Val).magic =
        MAGIC_PORTFOLIO ∧ (if x.takerIsLong = 1 then fHS0Val else mHL0Val).dex = fKeys.dexKey ∧
        (if x.takerIsLong = 1 then fHS0Val else mHL0Val).owner = fKeys.ownerWKey) ho).mpr
        ⟨rfl, rfl, rfl⟩ }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSlotK, congrArg MatcherOffer.takerIsLong ho⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerDeferredWitnessPre."
end Percolator.Verify.AbstractWinnerDeferredWitnessPre
