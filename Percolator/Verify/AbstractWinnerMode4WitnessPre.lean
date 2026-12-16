import Percolator.Verify.AbstractWinnerFastCpiData
import Percolator.Verify.AbstractWinnerMode4Lock
import Percolator.Verify.AbstractWinnerFrontedWitnessBase
import Percolator.Verify.AbstractOp23LpGrowWitnessStep
import LeanSVM.Verify.Hygiene

/-!
`Mode4Op23Pre` witness construction (`m4Op23Pre`) for the Issue #173 concrete `mode = 4`
LP-growing non-vacuity trace, via `fastFront_marshal_sysInvoke` and `fastPostCpi_tail`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4WitnessPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.TypedMatcherBatchLoop (offerLimitOk)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractVaultLpOracleAmmFront
open Percolator.Verify.AbstractOp23LpGrowModel Percolator.Verify.AbstractOp23LpGrowHyps
open Percolator.Verify.AbstractOp23LpGrowPreHyps Percolator.Verify.AbstractOp23LpGrowMatcher
open Percolator.Verify.AbstractOp23LpGrowWitnessCommon Percolator.Verify.AbstractOp23LpGrowWitnessStep
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedFixture
open Percolator.Verify.AbstractWinnerFrontedWitnessBase
open Percolator.Verify.AbstractWinnerFastCpiBase Percolator.Verify.AbstractWinnerFastCpi
open Percolator.Verify.AbstractWinnerFastCpiTail Percolator.Verify.AbstractWinnerFastCpiData
open Percolator.Verify.AbstractWinnerMode4Setup
open Percolator.Verify.AbstractWinnerMode4Fixture Percolator.Verify.AbstractWinnerMode4Lock

private theorem m4Room_of_sp {s sC : SvmState} {o : MatcherOffer} {f : MatcherFront}
    (h : s.stackSp = 12884900976) (hC : sC.stackSp = 12884901056)
    (hCtx : f.ctxBuf = 12884901312) (hoArgs : o.argsBuf = 12884900976) :
    StackRoom s 1040 ∧ s.stackSp.toNat % 8 = 0 ∧ s.stackSp.toNat ≤ gArgsBufV.toNat ∧
    s.stackSp.toNat ≤ sC.stackSp.toNat ∧ o.argsBuf.toNat + 40 ≤ sC.stackSp.toNat ∧
    sC.stackSp.toNat ≤ f.ctxBuf.toNat :=
  ⟨⟨by
    rw [h]
    decide, by
    rw [h]
    decide⟩, by
    rw [h]
    decide, by
    rw [h]
    decide, by
    rw [h, hC]
    decide, by
    rw [hoArgs, hC]
    decide, by
    rw [hC, hCtx]
    decide⟩

theorem m4Op23Pre :
    ∃ P : Mode4Op23Pre fKeys m4Chain0 m4DexAcct m4MktAcct m4PflWAcct m4LpPflAcct [mEthMktKey]
        m4Op23Ix 996800 400000 .unalloc 0,
      P.H.D = m4D0Val ∧ P.H.M = m4M0Val ∧ P.H.HSell = m4HT0Val ∧ P.H.HBuy = m4HL0Val ∧
      P.H.LSell = m4LT0Val ∧ P.H.LBuy = m4LL0Val ∧ P.H.slotSell = 0 ∧ P.H.slotBuy = 0 ∧
      P.tail.sCore.slot = 100 := by
  have hLen9 : 6 ≤ m4Metas23.length := by decide
  have hDataEq := fastSerialize23_dataEq m4DexPieces m4TakerPieces m4LpPieces
    (mkAmmCtxPieces 20 10) m4MktPieces [(mEthMktPieces, 464, m4Spec8)] 9
    (totalAccsBytes m4Specs9) m4Op23Ix (by decide)
  obtain ⟨f, sM, sC, hFront, _, _, hCtx, hD, hTk, hLp, hMc, hK, hN, hAfter, hProgP, hReq,
      hMkt, hMkt0, hIxLo, hIxHi, hIxM, hIxS, hIxQ, hIxLm, hCallee, hSys, hSpC, hSlotC, hCOut, hCMc⟩ :=
    fastFront_marshal_sysInvoke (ammDpairs := m4AmmDpairs) m4Bundle.hB hLen9 m4Serialize_eq_fast
      m4Front_ok rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hDataEq m4Amm_ok
  have hMemAbv := (matcherFront_wire m4Bundle.hB hLen9
    (m4Serialize_eq_fast.symm ▸ hFront)).2.2.2.2.2.2.2.2.2.2.2.1
  rw [m4Serialize_eq_fast] at hMemAbv
  obtain ⟨sL, o, sK, hRet, hSetup, hSetupFrame, hSpL, hSlotL, hRead, ho, hWrite, _, hSlotK,
      hSpK, hArgs, hFr6, hKMem⟩ :=
    fastPostCpi_tail hMemAbv hSpC hSlotC hCtx hMc hK hMkt hMkt0 hIxLo hIxHi hIxM hIxS hIxQ hIxLm
      hCOut hCMc ⟨m4AmmHdr_ok.1, m4AmmHdr_ok.2.1, hReq ▸ m4AmmHdr_ok.2.2.1,
        m4AmmHdr_ok.2.2.2.1, m4AmmHdr_ok.2.2.2.2⟩
  have hCpiFrame : MemStackOr sM sC (dirtyData m4Bundle [⟨5, by decide⟩]) := fun x hx =>
    hCOut x fun hIn => hx (Or.inr ⟨⟨5, by decide⟩, List.mem_cons_self, m4Nd ⟨5, by decide⟩, by
      unfold inSpanNat at hIn ⊢
      rw [(by decide +kernel : m4Bundle.dataPtr 5 = ACC_MEM_LO + 53864),
        (by decide +kernel : (m4Bundle.acct ⟨5, by decide⟩).data.size = 1856)]
      exact ⟨hIn.1, Nat.lt_of_lt_of_le hIn.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩⟩)
  have hCore (p : Ptr) (sz : UInt64) (hLo : STACK_MEM_HI.toNat ≤ p.toNat)
      (hNw : p.toNat + sz.toNat < 2 ^ 64)
      (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
        (ACC_MEM_LO + 53864).toNat + 1856 ≤ p.toNat) :
      ∀ x, inSpan p sz x → m4FastState0.mem x = sK.mem x := fun x hx =>
    (hKMem x (by
      unfold inSpan at hx
      omega) (fun hIn => by
      unfold inSpan at hx
      unfold inSpanNat at hIn
      omega)).symm
  have hRdD : Dex.read sK f.dData = m4D0Val := hD.symm ▸ (Dex.read_eq_of_mem_agree (by decide)
    (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hB6 : m4Bundle.dataPtr 6 = gMkt1DataV := by decide +kernel
  have hRdM : Market.read sK (m4Bundle.dataPtr 6) = m4M0Val := hB6.symm ▸ (Market.read_eq_of_mem_agree
    (by decide) (hCore _ _ (by decide) (by decide) (Or.inr (by decide)))).trans (by decide +kernel)
  have hRdHT : PortfolioHeader.read sK f.takerData = m4HT0Val := hTk.symm ▸
    (PortfolioHeader.read_eq_of_mem_agree (by decide)
      (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hRdHL : PortfolioHeader.read sK f.lpData = m4HL0Val := hLp.symm ▸
    (PortfolioHeader.read_eq_of_mem_agree (by decide)
      (hCore _ _ (by decide) (by decide) (Or.inl (by decide)))).trans (by decide +kernel)
  have hRdLT : Leg.read sK (legPtrAt f.takerData 0) = m4LT0Val := hTk.symm ▸ by
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inl rfl) (j := 0) (by decide)
    exact (Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩
      (hCore _ _ hHi hLt (Or.inl hOu))).trans (by decide +kernel)
  have hRdLL : Leg.read sK (legPtrAt f.lpData 0) = m4LL0Val := hLp.symm ▸ by
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inr rfl) (j := 0) (by decide)
    exact (Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩
      (hCore _ _ hHi hLt (Or.inl hOu))).trans (by decide +kernel)
  have hRdKey : readPubkey sK (ACC_MEM_LO + 65976) = fMktKey :=
    (readPubkey_eq_of_mem_agree (by decide)
      (fun x hx => (hCore _ 32 (by decide) (by decide) (Or.inr (by decide)) x hx).symm)).trans
      (by decide +kernel)
  have hInLp : ∀ j : UInt64, j.toNat < 8 → (Leg.read sK (legPtrAt f.lpData j)).active = 0 := by
    intro j hj
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inr rfl) hj
    rw [hLp, Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩ (hCore _ _ hHi hLt (Or.inl hOu))]
    exact m4InLp0 j hj
  have hInTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      (Leg.read sK (legPtrAt f.takerData j)).active = 0 := by
    intro j hj h0 h1
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inl rfl) hj
    rw [hTk, Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩ (hCore _ _ hHi hLt (Or.inl hOu))]
    exact m4InTk0 j hj h0 h1
  have hSib1 : Leg.read sK (legPtrAt gTakerDataV 1) = m4SibVal := by
    obtain ⟨_, hHi, hOu, hLt⟩ := legPtrAt_bounds (Or.inl rfl) (j := 1) (by decide)
    exact (Leg.read_eq_of_mem_agree ⟨hHi, hLt⟩
      (hCore _ _ hHi hLt (Or.inl hOu))).trans (by decide +kernel)
  have hFr5 : sK.readU64 (gFreshCtxV + 32) = 2 := by
    unfold gFreshCtxV
    rw [hFr6.2.2.2.2.1, hN]
    decide
  have hMkt0K : sK.readU64 (gMktArrV + 0) = gMkt1AccV := by
    unfold gMktArrV gMkt1AccV
    rw [u64_add_0, ← hMkt]
    exact hFr6.2.2.2.2.2
  have hEnvK : m4StaticEnv sK := by
    have hM2 : Market.read sK gMkt2DataV = m4EthMktVal :=
      (Market.read_eq_of_mem_agree (by decide)
        (hCore _ _ (by decide) (by decide) (Or.inr (by decide)))).trans (by decide +kernel)
    have hPub {p : Ptr} (hL : STACK_MEM_HI.toNat ≤ p.toNat) (hN : p.toNat + 32 < 2 ^ 64)
        (hO : p.toNat + 32 ≤ (ACC_MEM_LO + 53864).toNat ∨
          (ACC_MEM_LO + 53864).toNat + 1856 ≤ p.toNat) :
        readPubkey sK p = readPubkey m4FastState0 p :=
      readPubkey_eq_of_mem_agree (Nat.le_of_lt hN) fun x hx => (hCore p 32 hL hN hO x hx).symm
    have hU64 {p : Ptr} (hL : STACK_MEM_HI.toNat ≤ p.toNat) (hN : p.toNat + 8 < 2 ^ 64)
        (hO : p.toNat + 8 ≤ (ACC_MEM_LO + 53864).toNat ∨
          (ACC_MEM_LO + 53864).toNat + 1856 ≤ p.toNat) :
        sK.readU64 p = m4FastState0.readU64 p :=
      readU64_eq_of_mem_agree (Nat.le_of_lt hN) fun x hx => (hCore p 8 hL hN hO x hx).symm
    refine ⟨hFr6.1.trans hProgP, hFr6.2.1.trans hMkt, hFr6.2.2.1, hFr6.2.2.2.1.trans hAfter,
      hFr5, hMkt0K,
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hU64 (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hCore gFeedAccV 1 (by decide) (by decide) (Or.inr (by decide)) gFeedAccV
        ⟨Nat.le_refl _, by decide⟩).symm.trans (by decide +kernel),
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hU64 (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hCore gMkt2AccV 1 (by decide) (by decide) (Or.inr (by decide)) gMkt2AccV
        ⟨Nat.le_refl _, by decide⟩).symm.trans (by decide +kernel),
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hPub (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel),
      (hU64 (by decide) (by decide) (Or.inr (by decide))).trans (by decide +kernel), hM2⟩
  have hQ : QuadFrame f.dData (AccountView.dataPtr o.mkt) f.takerData f.lpData := by
    rw [hD, ho, hTk, hLp]
    exact gQuadFrame_tkLp
  have hTbL := m4Room_of_sp hSpL hSpC hCtx (congrArg MatcherOffer.argsBuf ho)
  have hTbK := m4Room_of_sp hSpK hSpC hCtx (congrArg MatcherOffer.argsBuf ho)
  let tail : LpGrowTailReady 1040 f sC 996800 400000 :=
    { sLoop := sL, sCore := sK, offer := o, setup := hSetup, frame := hSetupFrame, read := hRead,
      count := ho ▸ rfl, modeEq := ho ▸ rfl, context := ho ▸ rfl, write := hWrite, quad := hQ,
      stackLe := hTbL.2.2.2.1, room := hTbL.1, align := hTbL.2.1, slot := hSlotL.trans hSlotC.symm,
      argsBound := hTbL.2.2.2.2.1, argsBase := ho ▸ hSpC ▸ rfl,
      ctxAbove := hTbL.2.2.2.2.2, ctxHi := hCtx ▸ (by decide) }
  let H : LpGrowCoreHyps 1040 .unalloc 2 f.dData (m4Bundle.dataPtr 6) f.takerData f.lpData
      tail.offer.argsBuf tail.sCore :=
    { D := m4D0Val, M := m4M0Val, HSell := m4HT0Val, HBuy := m4HL0Val, LSell := m4LT0Val,
      LBuy := m4LL0Val, slotSell := 0, slotBuy := 0, mktKey := ACC_MEM_LO + 65976,
      qty := 400000, execPrice := 996800, freshCtx := 12884901016,
      modeValid := Or.inl rfl, hiSell := by decide, hiBuy := by decide,
      room := hTbK.1, align := hTbK.2.1, modeRead := fun h => absurd h (by decide),
      argsRead := ⟨hArgs.1, hArgs.2.2.2.1, hArgs.2.2.2.2.1, hArgs.2.2.2.2.2⟩,
      cSell := ⟨hRdD, hRdM, hRdHT, hRdLT, MemStackOr.refl _ _⟩,
      cBuy := ⟨hRdD, hRdM, hRdHL, hRdLL, MemStackOr.refl _ _⟩,
      statusOk := Or.inl rfl, oracleFresh := fun _ => hSlotK ▸ (by decide),
      findSell := findLegLoop_slot0 hRdLT (by decide) (by decide),
      mktKeySell := hRdKey.symm, mktKeyValid := by decide,
      mktKeyNotStack := fun _ hx => by
        unfold inSpan at hx
        have : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 65976).toNat := by decide
        omega,
      mktKeyDisjBuy := hLp ▸ Or.inr (by decide),
      actSell := by decide, sideSell := by decide,
      lpAlloc := fun _ => ⟨fun j hj => Or.inl (hInLp j hj),
        fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩,
      lpHit := fun h => absurd rfl h, lpSide := trivial,
      oiPos := by decide, adlOk := by decide, mktSell := by decide,
      qtyPos := by decide, qtyLeCap := by decide, remPos := by decide,
      cntSell := fun _ => hRdKey.symm ▸ by decide,
      fullMmSell := fun _ => hSlotK.symm ▸ by decide,
      fullImSell := fun _ => hSlotK.symm ▸ by decide,
      fitsDebSell := hSlotK.symm ▸ hRdKey.symm ▸ by decide,
      settleSell := by decide, settleBuy := hRdKey.symm ▸ by decide,
      clampOk := fun _ _ => by decide, sprBound := by decide,
      sprPayBuy := fun _ _ => hRdKey.symm ▸ by decide,
      sprRecvSell := fun _ _ => hSlotK.symm ▸ hRdKey.symm ▸ by decide,
      sprPaySell := fun _ _ => hSlotK.symm ▸ hRdKey.symm ▸ by decide,
      sprRecvBuy := fun _ _ => hRdKey.symm ▸ by decide,
      feeNotBound := by decide, feeValBound := by decide,
      feeOk := fun _ => hRdKey.symm ▸ by decide,
      cntBuy := fun _ => hRdKey.symm ▸ by decide, rawBuyOvf := hRdKey.symm ▸ by decide,
      fitsCredBuy := hSlotK.symm ▸ hRdKey.symm ▸ by decide, freshNz := by decide,
      multiGateBuy := fun t hBel hH hL0 hM hSib => by
        have hStK : tail.sCore.stackSp.toNat ≤ gArgsBufV.toNat := hTbK.2.2.1
        have hT0 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
            (Leg.read t (legPtrAt gLpDataV j)).active = 0 := by
          intro j hj h0
          have hs := hSib j hj h0
          rw [hLp] at hs
          exact (congrArg Leg.active hs).trans (hLp ▸ hInLp j hj)
        have hE' := m4StaticEnv_pres hEnvK hStK (hD ▸ hTk ▸ hLp ▸ hB6 ▸ hBel)
        rw [hSlotK] at hH hL0 ⊢
        rw [hRdKey, hLp] at hH hL0 ⊢
        rw [hRdKey, hB6] at hM
        change _ ∧ _ ∧ LockedPortfolio gLpDataV gFreshCtxV 100 t
        refine ⟨by decide +kernel, by decide +kernel, m4Locked_lp_slot0 hE'
          (Nat.le_trans hBel.2 hStK) hH hL0 hM hT0
          ⟨rfl, rfl, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel, rfl,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel⟩⟩,
      multiGateSell := fun _ _ _ t hBel hH hL0 _ hSib => by
        have hStK : tail.sCore.stackSp.toNat ≤ gArgsBufV.toNat := hTbK.2.2.1
        have hE' := m4StaticEnv_pres hEnvK hStK (hD ▸ hTk ▸ hLp ▸ hB6 ▸ hBel)
        rw [hSlotK] at hH hL0 ⊢
        rw [hRdKey, hTk] at hH hL0 ⊢
        have hs1 : Leg.read t (legPtrAt gTakerDataV 1) = m4SibVal := by
          have hs := hSib 1 (by decide) (by decide)
          rw [hTk] at hs
          exact hs.trans hSib1
        refine ⟨by decide +kernel, by decide +kernel, m4Locked_taker_sib1 hE'
          (Nat.le_trans hBel.2 hStK) hH (Or.inr (by
            change (Leg.read t (legPtrAt (ACC_MEM_LO + 10568) 0)).side = SIDE_FLAT
            rw [hL0]
            decide +kernel)) hs1
          (fun j hj h0 h1 => by
            have hs := hSib j hj h0
            rw [hTk] at hs
            exact (congrArg Leg.active hs).trans (hTk ▸ hInTk j hj h0 h1))
          (by decide +kernel)⟩ }
  let P : Mode4Op23Pre fKeys m4Chain0 m4DexAcct m4MktAcct m4PflWAcct m4LpPflAcct [mEthMktKey]
      m4Op23Ix 996800 400000 .unalloc 0 :=
    { sM := sM, sC := sC, f := f, ammInput := ACC_MEM_LO, ammCtx := ACC_MEM_LO + 96,
      sAmm0 := m4Amm0, tAmm := m4Amm1, b := m4Bundle, hNd := m4Nd, hDistinct := by decide,
      hTrailNd := by decide, hTrailDisj := fun k hk => (List.mem_singleton.mp hk) ▸ by decide +kernel,
      hc0 := m4Chain0_cdb, hIxSz := by decide, hd0 := rfl, hm0 := rfl, hfW0 := rfl, hfLp0 := rfl,
      hOwn := ⟨rfl, rfl, rfl⟩,
      hSz := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      hMcSz := by decide +kernel, hLen := by decide, hOp := rfl,
      front := by
        change matcherFront ACC_MEM_LO (serializeTxWithCpi m4Chain0 m4Metas23 [fOwnerWKey]
          m4Op23Ix fProgId fRealOracleAmmCpi) = .ok f sM
        rw [m4Serialize_eq_fast]
        exact hFront,
      ammEntry := hCallee.2.2, syscall := hSys, hCpiFrame := hCpiFrame, retAgree := hRet,
      ammHdr := ⟨m4AmmHdr_ok.1, m4AmmHdr_ok.2.1, hReq ▸ m4AmmHdr_ok.2.2.1,
        m4AmmHdr_ok.2.2.2.1, m4AmmHdr_ok.2.2.2.2⟩,
      tail := tail, hSide := by
        dsimp only [tail]
        rw [ho],
      hMkt := by
        dsimp only [tail]
        rw [ho]
        exact hB6.symm,
      hQuoteOk := ⟨by decide, by decide, by decide,
        (congrArg (fun x => (400000 : UInt64).toNat ≤ x.maxQty.toNat) ho).mpr (Nat.le_refl _),
        (congrArg (fun x => offerLimitOk 996800 x.limitPrice 4 0) ho).mpr (by
          unfold offerLimitOk
          simp)⟩,
      H := H, hLegMkt := rfl,
      hD0Meta := ⟨rfl, rfl, rfl,
        (by decide +kernel : m4D0Val.decimals = (Dex.readBytes m4DexAcct.data).decimals),
        (by decide +kernel : m4D0Val.vaultBump = (Dex.readBytes m4DexAcct.data).vaultBump)⟩,
      hM0Meta := ⟨rfl, rfl, rfl⟩, hH0Meta := ⟨rfl, rfl, rfl⟩ }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSlotK⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4WitnessPre."

end Percolator.Verify.AbstractWinnerMode4WitnessPre
