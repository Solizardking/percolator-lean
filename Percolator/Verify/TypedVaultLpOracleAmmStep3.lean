import Percolator.Verify.TypedVaultLpOracleAmmBack

/-!
Phase 3 (`validateMatcherHeader` + `matcherBackSetup` + `settleMatcherOffersLoop` + `tradeCore`
via `tradeCore_mode1_adl_multi_exists` + `read_ctx_k_preserved`) of the closed compiled
`VaultLpStep.coreOracleAmmFill` witness (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmStep3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeCore Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFixture Percolator.Verify.TypedVaultLpOracleAmmStep1
open Percolator.Verify.TypedVaultLpOracleAmmCpiCongr Percolator.Verify.TypedVaultLpOracleAmmCpiAux
open Percolator.Verify.TypedVaultLpOracleAmmStep2 Percolator.Verify.TypedVaultLpOracleAmmBack

theorem amm_core_run_ok :
    ∃ post,
      handleTradeWithMatcher ACC_MEM_LO ammS0 = .ok () post ∧
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
        PortfolioHeader.size + Leg.rawBasisOff) = 0 := by
  obtain ⟨sM, sC, hFr, hSys, hCSp, hCSl, hMag, hSt, hSeq, hPx, hFq, hMktC, hCMem⟩ := amm_cpi_ok
  obtain ⟨sB, hBack, hBSp, hBSl, hBMem, hC0, hC8, hC16, hC24, hC32, hBFresh⟩ := amm_backSetup_ok hCSp hCSl
  have hBMkt : sB.readU64 ammF.mktArr = 17179935152 :=
    (readU64_shift fun j hj => hBMem _ (not_or.mpr ⟨by
      rw [UInt64.toNat_add, show ammF.mktArr.toNat = 12884901784 from rfl, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega, fun h => h⟩)).trans hMktC
  have hBHi (x : Ptr) (hHi : STACK_MEM_HI.toNat ≤ x.toNat)
      (hOut : x.toNat < 17179923000 ∨ 17179924904 ≤ x.toNat) : sB.mem x = ammS0Fast.mem x :=
    (hBMem x (not_or.mpr ⟨by
      have hS : STACK_MEM_HI.toNat = 12884901888 := rfl
      omega, fun h => h⟩)).trans (hCMem x hHi (ammWin0_false hHi hOut))
  obtain ⟨hStA, hMid1, hPxEq, hMkL, hMkS, hActL, hActS, hML1, hMS1, hSdL, hSdS, hEnL, hEnS,
    hPnL, hPnS, hOiLP, hOiSP, hAdL, hAdS, hMktL, hMktS, hLeL, hLeS, hRL, hRS, hCntL, hCntS,
    hFitL, hFitS, hFMmL, hFImL, hFMmS, hFImS, hRedL, hRedS, hSpr, hIxM, hIxT, hIxQ, hIxL⟩ := wFacts_dec
  have hIxEq (off : Nat) (hLo : off < 20) :
      sB.mem (17179956432 + UInt64.ofNat off) = ammS0Fast.mem (17179956432 + UInt64.ofNat off) :=
    hBHi _ (by
      rw [UInt64.toNat_add, show (17179956432 : UInt64).toNat = 17179956432 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change 12884901888 ≤ 17179956432 + off
      omega) (Or.inr (by
      rw [UInt64.toNat_add, show (17179956432 : UInt64).toNat = 17179956432 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega))
  have hOffRd : matcherOfferRead ammF.ctxBuf 0 sB = .ok ammOffer sB := by
    unfold matcherOfferRead loadU64 rawLoadU64 loadU8 rawLoadU8
    have hM0 : sB.readU64 (12884901784 + (0 : UInt64) * 8) = 17179935152 := by
      rw [show (0 : UInt64) * 8 = 0 from rfl, u64_add_0]
      exact hBMkt
    have hMd : sB.readU8 (17179956432 + 2) = 1 := (hIxEq 2 (by decide)).trans hIxM
    have hTl : sB.readU8 (17179956432 + 3) = 1 := (hIxEq 3 (by decide)).trans hIxT
    have hMq : sB.readU64 (17179956432 + 4) = 100000 :=
      (readU64_shift fun j hj => by
        rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_assoc, ← UInt64.ofNat_add]
        exact hIxEq (4 + j) (by omega)).trans hIxQ
    have hLm : sB.readU64 (17179956432 + 12) = 990000 :=
      (readU64_shift fun j hj => by
        rw [show (12 : UInt64) = UInt64.ofNat 12 from rfl, u64_add_assoc, ← UInt64.ofNat_add]
        exact hIxEq (12 + j) (by omega)).trans hIxL
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hC24, hC0, hC8, hC16, hC32,
      hM0, show (2 : UInt64) + 0 * 18 = 2 from rfl, show (2 : UInt64) + 1 = 3 from rfl,
      show (2 : UInt64) + 2 = 4 from rfl, show (2 : UInt64) + 10 = 12 from rfl,
      hMd, hTl, hMq, hLm]
    rfl
  have hBPx : sB.readU64 (ammOffer.mcData + 16) = 1000000 :=
    (readU64_shift fun j hj => hBMem _ (not_or.mpr ⟨by
      rw [UInt64.toNat_add, show (ammOffer.mcData + 16).toNat = 17179923064 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega, fun h => h⟩)).trans hPx
  have hBFq : sB.readU64 (ammOffer.mcData + 24) = 100000 :=
    (readU64_shift fun j hj => hBMem _ (not_or.mpr ⟨by
      rw [UInt64.toNat_add, show (ammOffer.mcData + 24).toNat = 17179923072 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega, fun h => h⟩)).trans hFq
  have hLegOk : validateMatcherLeg (ammOffer.mcData + 16 + 0 * 16) ammOffer.maxQty
      ammOffer.limitPrice (if offerTakerBuys ammOffer.mode ammOffer.takerIsLong then 1 else 0) sB =
      .ok (1000000, 100000) sB := by
    have hV := validateMatcherLeg_general (mcData := ammOffer.mcData) (maxQty := 100000)
      (limitPrice := 990000) (mode := 1) (takerIsLong := 1) (i := 0) (s := sB)
      (by simp only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0, hBPx]
          decide)
      (by simp only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0, u64_add_assoc,
            show (16 : UInt64) + 8 = 24 from rfl, hBFq]
          decide)
      (fun _ => by
        simp only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0, hBPx]
        decide)
    simp only [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, hBPx, hBFq] at hV ⊢
    exact hV
  let sCore := ((((sB.writeU64 (ammOffer.argsBuf + 0) (AccountView.keyPtr ammOffer.mkt)).writeU64
    (ammOffer.argsBuf + 8) ammOffer.mode.toUInt64).writeU8 (ammOffer.argsBuf + 9) 1).writeU64
    (ammOffer.argsBuf + 16) 100000).writeU64 (ammOffer.argsBuf + 24) 1000000
  have hWr : matcherOfferWrite ammOffer 1000000 100000 sB = .ok () sCore := rfl
  obtain ⟨hWMem, hWSp, hWSl, hWMk, hWMd, hWAw, hWQy, hWPx, hWFc⟩ :=
    matcherOfferWrite_facts_general (bound := 12884901312) (by decide) (by decide) hWr
  have hCoreHi (x : Ptr) (hHi : STACK_MEM_HI.toNat ≤ x.toNat)
      (hOut : x.toNat < 17179923000 ∨ 17179924904 ≤ x.toNat) : sCore.mem x = ammS0Fast.mem x :=
    (hWMem x (not_or.mpr ⟨by
      have hS : STACK_MEM_HI.toNat = 12884901888 := rfl
      omega, fun h => h⟩)).trans (hBHi x hHi hOut)
  have hSpanEq (p sz : Ptr) (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNw : p.toNat + sz.toNat ≤ 2 ^ 64)
      (hOut : p.toNat + sz.toNat ≤ 17179923000 ∨ 17179924904 ≤ p.toNat) :
      ∀ x, inSpan p sz x → sCore.mem x = ammS0Fast.mem x := fun x hx =>
    hCoreHi x (by unfold inSpan at hx
                  omega) (by unfold inSpan at hx
                             omega)
  have hRD : Dex.read sCore ammF.dData = wDex :=
    Dex.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inl (by decide)))
  have hRM : Market.read sCore 17179935240 = wMkt :=
    Market.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inr (by decide)))
  have hRHL : PortfolioHeader.read sCore ammF.takerData = wHL :=
    PortfolioHeader.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inl (by decide)))
  have hRHS : PortfolioHeader.read sCore ammF.lpData = wHS :=
    PortfolioHeader.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inl (by decide)))
  have hRLL : Leg.read sCore (legPtrAt ammF.takerData 0) = wLL :=
    Leg.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inl (by decide)))
  have hRLS : Leg.read sCore (legPtrAt ammF.lpData 0) = wLS :=
    Leg.read_congr ⟨by decide, by decide⟩ (hSpanEq _ _ (by decide) (by decide) (Or.inl (by decide)))
  have hRMk : readPubkey sCore 17179935160 = readPubkey ammS0Fast 17179935160 :=
    memReadPubkey_congr fun j hj => hCoreHi _ (by
      rw [UInt64.toNat_add, show (17179935160 : UInt64).toNat = 17179935160 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change 12884901888 ≤ 17179935160 + j
      omega) (Or.inr (by
      rw [UInt64.toNat_add, show (17179935160 : UInt64).toNat = 17179935160 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega))
  have qf : QuadFrame ammF.dData 17179935240 ammF.takerData ammF.lpData :=
    ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
     ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
     Or.inl (by decide)⟩
  have hSlC : sCore.slot = 10 := hWSl.trans hBSl
  let H : AdlMultiMode1Hyps ammF.dData 17179935240 ammF.takerData ammF.lpData 12884900976 sCore :=
    { D := wDex, M := wMkt, HL := wHL, HS := wHS, LL := wLL, LS := wLS,
      slotL := 0, slotS := 0, mktKey := 17179935160, qty := 100000, execPrice := 1000000,
      freshCtx := 12884901016, allowWide := 1, hiL := by decide, hiS := by decide,
      room := by unfold StackRoom
                 rw [hWSp, hBSp]
                 exact ⟨by decide, by decide⟩,
      align := by rw [hWSp, hBSp]
                  decide,
      modeRead := fun _ => hWMd,
      argsRead := ⟨hWMk, hWAw, hWQy, hWPx, hWFc.trans hBFresh⟩,
      cL := ⟨hRD, hRM, hRHL, hRLL, MemStackOr.refl _ _⟩,
      cS := ⟨hRD, hRM, hRHS, hRLS, MemStackOr.refl _ _⟩,
      statusOk := Or.inl hStA,
      findL := hMid1 ▸ amm_findLeg0 (hRLL ▸ hActL) (hRLL ▸ hML1),
      findS := hMid1 ▸ amm_findLeg0 (hRLS ▸ hActS) (hRLS ▸ hMS1),
      mktKeyL := hMkL.trans hRMk.symm, mktKeyS := hMkS.trans hRMk.symm,
      mktKeyValid := ⟨by decide, by decide⟩,
      mktKeyNotStack := fun x hx => by unfold inSpan at hx
                                       simp only [UInt64.reduceToNat] at hx
                                       change 12884901888 ≤ x.toNat
                                       omega,
      actL := by rw [hActL]
                 decide,
      actS := by rw [hActS]
                 decide,
      sideL := hSdL, sideS := hSdS, entryL := hEnL, entryS := hEnS, pnlL := hPnL, pnlS := hPnS,
      oiLPos := hOiLP, oiSPos := hOiSP, adlL := hAdL, adlS := hAdS, mktL := hMktL, mktS := hMktS,
      qtyPos := by decide, leL := hLeL, leS := hLeS,
      remPosL := fun hGt => by rw [hRL, UInt64.sub_self] at hGt
                               exact absurd hGt (by decide),
      remPosS := fun hGt => by rw [hRS, UInt64.sub_self] at hGt
                               exact absurd hGt (by decide),
      cntL := fun _ => hCntL, cntS := fun _ => hCntS, fitsSettleL := hFitL, fitsSettleS := hFitS,
      fullMmL := fun _ => hSlC ▸ hFMmL, fullImL := fun _ => hSlC ▸ hFImL,
      fullMmS := fun _ => hSlC ▸ hFMmS, fullImS := fun _ => hSlC ▸ hFImS,
      fitsRedL := hSlC ▸ hRedL, fitsRedS := hSlC ▸ hRedS,
      clampOk := fun _ _ hNe => absurd hPxEq.symm hNe, sprBound := hSpr,
      payS := fun _ hGt => absurd (hPxEq ▸ hGt) (by decide),
      recvL := fun _ hGt => absurd (hPxEq ▸ hGt) (by decide),
      payL := fun _ hLt => absurd (hPxEq ▸ hLt) (by decide),
      recvS := fun _ hLt => absurd (hPxEq ▸ hLt) (by decide),
      freshNz := fun _ hNe => absurd hPxEq.symm hNe,
      multiGateL := fun _ hLt => absurd (hPxEq ▸ hLt) (by decide),
      multiGateS := fun _ hGt => absurd (hPxEq ▸ hGt) (by decide) }
  obtain ⟨post, hCoreRun, _, hBel, _, _, _, _, hLpZero, _⟩ := tradeCore_mode1_adl_multi_exists qf H
  have hPostK : post.readU64 (ammF.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved qf (by rw [hBSp]
                                 decide) (by decide) (by decide) hWr hBel).trans hC24
  have hLoop : settleMatcherOffersLoop ammF.dData ammF.takerData ammF.lpData ammF.ctxBuf 0 sB =
      .ok () post :=
    settleMatcherOffersLoop_step (by decide) (by decide) hOffRd (Or.inl rfl) hLegOk hWr hCoreRun
      (settleMatcherOffersLoop_done hPostK)
  have hFull : handleTradeWithMatcher ACC_MEM_LO ammS0 = .ok () post := by
    rw [handleTradeWithMatcher_factor]
    refine bind_step hFr (bind_step hSys (bind_step rfl
      (bind_step (validateMatcherHeader_of_oracleAmm hMag hSt hSeq)
        (bind_step hBack hLoop))))
  have hRb0 : (Leg.read post (legPtrAt ammF.lpData 0)).rawBasis = 0 :=
    congrArg Leg.rawBasis (hLpZero hRS)
  have hPtrEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs sampleDbAmm ammMetas ammSigners) 3) +
      PortfolioHeader.size + Leg.rawBasisOff = legPtrAt ammF.lpData 0 + Leg.rawBasisOff := by
    rw [ammTxSpecs_eq]
    decide
  rw [hPtrEq]
  exact ⟨post, hFull, hRb0⟩

#print axioms amm_core_run_ok

end Percolator.Verify.TypedVaultLpOracleAmmStep3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmStep3."
