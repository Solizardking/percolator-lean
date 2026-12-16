import Percolator.Verify.AbstractLiqMultiMode1E
namespace Percolator.Verify.AbstractLiqMultiMode1F
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedGeneralLiveness
  AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB
  TypedChainComposition AbstractLiqMultiExistsA AbstractLiqMultiExistsI LeanSVM.Verify.TxBuilderAuto
  LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMode1ChainA AbstractLiqMultiMode1A AbstractLiqMultiMode1C
  AbstractLiqMultiMode1D AbstractLiqMultiMode1E
open LeanSVM.Verify.FrameAuto (slotSize)
attribute [local irreducible] serializeTx
private def mwMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid, dex := mwDexKey,
    oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := mwSlot, windDownSlot := 0, exitWindow := 0,
    maxStaleness := 10, imBps := 200, mmBps := 100, liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0,
    realizedPool := 0, insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE, adlLong := ADL_ONE,
    adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE, resolvedNum := 0, resolvedDen := 0, activeLegs := 1,
    minMm := 100, rewardAccrued := 0, rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0,
    insFronted := 0, insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩, cumFronted := 0,
    cumRepaid := 0, cumBadDebtPaid := 0 }
private def mwHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 100, dex := mwDexKey,
    owner := mwOwnerKey, capital := 0, totalMm := 200, totalIm := 400, matcherCtx := ⟨0, 0, 0, 0⟩ }
def mwHKVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 2, totalLockedMm := 0, dex := mwDexKey,
    owner := mwKoKey, capital := 1000, totalMm := 0, totalIm := 0, matcherCtx := ⟨0, 0, 0, 0⟩ }
private def mwL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1, market := mwM0Key,
    rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0, cachedMm := 100, cachedIm := 200,
    lastRefreshSlot := mwSlot, lockedMm := 0 }
private def mwL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2, market := mwM1Key,
    rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0, cachedMm := 100, cachedIm := 200,
    lastRefreshSlot := mwSlot, lockedMm := 100 }
private theorem mwDex_read_eq : Dex.readBytes mwDexData = mwDVal := by decide +kernel
private theorem mwM0_read_eq : Market.readBytes (mwMktData 1) = mwMVal 1 := by decide +kernel
private theorem mwM1_read_eq : Market.readBytes (mwMktData 2) = mwMVal 2 := by decide +kernel
private theorem mwH_read_eq : PortfolioHeader.readBytes mwPflData = mwHVal := by decide +kernel
private theorem mwHK_read_eq : PortfolioHeader.readBytes mwKpData = mwHKVal := by decide +kernel
private theorem mwL0_read_eq : portfolioLayout.readSlotBytes mwPflData 0 = mwL0Val := by decide +kernel
private theorem mwL1_read_eq : portfolioLayout.readSlotBytes mwPflData 1 = mwL1Val := by decide +kernel
private theorem mwLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j → portfolioLayout.readSlotBytes mwPflData j = zeroLeg := by
  decide +kernel
private theorem mwKZ_read_eq : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes mwKpData j = zeroLeg := by
  decide +kernel
/-- End-to-end Mode 1 non-vacuity witness: a concrete 2-market, 2-leg cross-margined portfolio (`activeLegCount = 2`,
`equity = 100 < 200 = totalMm`) satisfying every `MultiLegMode1Conditions` field and `DexBucketsConserved`, on which
compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed: the target leg on market 1 is cleared
(`activeLegCount` drops from `2` to `1`, `totalMm` and the target `rawBasis` strictly drop), the sibling leg on the
trailing market 2 is untouched, the keeper holds the taken-over long leg, and the DEX buckets stay conserved. -/
theorem multiLeg_two_leg_mode1_witness :
    Nonempty (MultiLegMode1Conditions ACC_MEM_LO mwSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := mwSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok mwSlot clk ∧ activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      DexBucketsConserved (Dex.read clk (b.dataPtr 0)) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧ DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = POS_SCALE ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).side = SIDE_LONG := by
  let S := mwSetup
  let b := S.slots
  let C := mkTwoLegMode1Core S rfl rfl (D := mwDVal) (M0 := mwMVal 1) (M1 := mwMVal 2) (H := mwHVal)
    (HK := mwHKVal) (L0 := mwL0Val) (L1 := mwL1Val) (dexAcct := mwDexAcct) (m0Acct := mwM0Acct)
    (pflAcct := mwPflAcct) (kpAcct := mwKpAcct) (m1Acct := mwM1Acct) rfl rfl rfl rfl rfl rfl
    (fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 5 | 7 => rfl
      | 4 | 6 | 8 | 9 => exact absurd hj (by decide))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨mwDex_size, mwMkt_size 1, mwPfl_size, mwKp_size, mwMkt_size 2⟩
    mwDex_read_eq mwM0_read_eq mwM1_read_eq mwH_read_eq mwHK_read_eq mwL0_read_eq mwL1_read_eq mwLZ_read_eq
    mwKZ_read_eq ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, by decide, by decide, by decide, rfl⟩
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩
    ⟨by decide, rfl, rfl, by decide, rfl,
      by unfold TypedGeneralLiveness.kSideOf
         decide,
      by decide, by decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold SyncFits effNat newMarginNat marginAdlFloorNat
         decide⟩
  let hCond : MultiLegMode1Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7
    ko := b.slotPtr 8, ix := ixSlice b, pid := b.progIdPtr, sIn := C.clk, nAcc := 10
    trailStart := b.slotPtr 9, D := mwDVal, M := mwMVal 1, H := mwHVal, L := mwL0Val
    HK := mwHKVal, LK := zeroLeg, i := 0, k := 0, slot := mwSlot
    unpack := C.unpack, num := C.num, nine := by decide, mode := C.mode, qty := C.qty, checks := C.checks
    marketDex := C.marketDex, victimDex := C.victimDex, vaultMint := C.vaultMint, distinct := C.distinct
    statusRead := C.statusRead, clock := C.clock, oracle := C.oracle, scan := C.scan, marketKey := C.marketKey
    frame := C.qf, idx := by decide, kidx := by decide, reads := C.ctx, kreads := C.kctx
    room := ⟨C.spClk.symm ▸ by decide, C.spClk.symm ▸ by decide⟩
    guards := C.guards, pubkeys := C.pubkeys, nonzero := C.nonzero, keyValid := C.keyValid, keyDisj := C.keyDisj
    mktHdr := C.mktHdr, mktHdrValid := C.mktHdrValid, activeMarket := rfl, magic := rfl, fresh := by decide
    activeLeg := by decide, openLeg := Or.inl rfl, risk := by decide, liveOi := by decide
    entry := by
      unfold TypedGeneralLiveness.kSideOf
      decide
    noPnl := rfl, noCapital := rfl, noLock := rfl, noFee := rfl
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    mmFresh := by
      unfold newMarginNat effNat marginAdlFloorNat
      decide
    coherent := C.coherent, equityBreach := C.equityBreach
    sibCovered := fun j hj hne => by
      change (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).cachedMm.toNat ≤
        (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).lockedMm.toNat +
          (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).posPnl.toNat
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [C.leg1Eq]
        decide
      all_goals
        rw [C.legZ _ (by decide) (by decide)]
        decide
    multiLeg := C.cnt.symm ▸ Nat.le_refl 2
    count := by decide, mm := by decide, im := by decide, siblings := C.siblings, kfree := rfl
    kocc := fun _ hj => absurd hj (Nat.not_lt_zero _)
    kmiss := fun j hj => Or.inl (congrArg Leg.active (C.legsK j hj)), kother := fun j hj _ => C.hkLegs j hj
    kmm := by decide, kim := by decide, kcap := by decide, kcnt := by decide
    kfits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kback := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kcover := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    parse := C.parse, ixLen := C.ixLen, opcode := C.opcode }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode1_constructive hCond
  obtain ⟨_, _, hCntDrop, hDexPost, _, _, hMmDrop, _, hRawDrop, hSibs, ⟨_, _, _, _, hKeep⟩, _⟩ := hPost
  have hDexPost' : Dex.read sPost (b.dataPtr 0) = mwDVal := hDexPost
  have hcDrop : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount C.clk (b.dataPtr 2) := hCntDrop
  have hcnt : activeLegCount C.clk (b.dataPtr 2) = 2 := C.cnt
  have hcPost : activeLegCount sPost (b.dataPtr 2) = 1 := by omega
  refine ⟨⟨hCond⟩, C.clk, sPost, C.clock, C.cnt, C.coherent, C.equityBreach, by
      rw [C.ctx.rd]
      unfold DexBucketsConserved
      decide,
    hHandler, hDisp, by
      rw [hDexPost']
      unfold DexBucketsConserved
      decide,
    hcPost, by
      rw [C.ctx.rh]
      exact hMmDrop, by
      rw [C.ctx.rl]
      exact hRawDrop, hSibs,
    (congrArg Leg.rawBasis hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).2,
    (congrArg Leg.side hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).1⟩
end Percolator.Verify.AbstractLiqMultiMode1F
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1F."
