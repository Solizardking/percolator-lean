import Percolator.Verify.AbstractLiqMultiCoverF
namespace Percolator.Verify.AbstractLiqMultiCoverG
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedGeneralLiveness
  AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB
  TypedChainComposition AbstractLiqMultiExistsA AbstractLiqMultiMode1A AbstractLiqMultiMode1C AbstractLiqMultiMode1D
  AbstractLiqMultiMode1E AbstractLiqMultiMode1F LeanSVM.Verify.HandlerAuto LeanSVM.Verify.TxBuilderAuto
  LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMode1ChainA AbstractLiqMultiCoverA AbstractLiqMultiCoverC
  AbstractLiqMultiCoverD AbstractLiqMultiCoverE AbstractLiqMultiCoverF
open LeanSVM.Verify.FrameAuto (slotSize)
attribute [local irreducible] serializeTx
/-- End-to-end generalized Mode 1 non-vacuity witness: a concrete 2-market, 2-leg cross-margined
portfolio (`activeLegCount = 2`, `equity = 170 < 200 = totalMm`) with genuinely nonzero free capital
(`10`), target locked margin (`10`), pending PnL (`50`), liquidation fee bps (`100`, charged fee `0`
on the zero mark), and a losing target leg (`entryK = 20000 ≠ kSideOf = 10000`), satisfying every
`MultiLegMode1GeneralConditions` field and `DexBucketsConserved`, on which compiled
`Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed: the target leg on market 1 is
cleared (`activeLegCount` drops from `2` to `1`, `totalMm` and the target `rawBasis` strictly drop),
the sibling leg on the trailing market 2 is untouched, the keeper holds the taken-over long leg,
and the DEX buckets stay conserved. -/
theorem multiLeg_mode1_nonzero_witness :
    Nonempty (MultiLegMode1GeneralConditions ACC_MEM_LO AbstractLiqMultiCoverF.mwSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := AbstractLiqMultiCoverF.mwSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok mwSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      DexBucketsConserved (Dex.read clk (b.dataPtr 0)) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = POS_SCALE ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).side = SIDE_LONG ∧
      (PortfolioHeader.read clk (b.dataPtr 2)).capital = 10 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).lockedMm = 10 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).posPnl = 50 ∧
      (Market.read clk (b.dataPtr 1)).liqFeeBps = 100 ∧
      (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).entryK ≠
        TypedGeneralLiveness.kSideOf (Leg.read clk (legPtrAt (b.dataPtr 2) 0))
          (Market.read clk (b.dataPtr 1)) := by
  let S := AbstractLiqMultiCoverF.mwSetup
  let b := S.slots
  let C := mkTwoLegMode1Core S rfl rfl (D := AbstractLiqMultiCoverF.mwDVal) (M0 := mwMVal 1) (M1 := mwMVal 2)
    (H := mwHVal) (HK := mwHKVal) (L0 := mwL0Val) (L1 := mwL1Val) (dexAcct := AbstractLiqMultiCoverF.mwDexAcct)
    (m0Acct := AbstractLiqMultiCoverF.mwM0Acct) (pflAcct := AbstractLiqMultiCoverF.mwPflAcct)
    (kpAcct := AbstractLiqMultiCoverF.mwKpAcct) (m1Acct := AbstractLiqMultiCoverF.mwM1Acct)
    rfl rfl rfl rfl rfl rfl
    (fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 5 | 7 => rfl
      | 4 | 6 | 8 | 9 => exact absurd hj (by decide))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨AbstractLiqMultiCoverF.mwDex_size, AbstractLiqMultiCoverF.mwMkt_size 1,
        AbstractLiqMultiCoverF.mwPfl_size, AbstractLiqMultiCoverF.mwKp_size, AbstractLiqMultiCoverF.mwMkt_size 2⟩
    mwDex_read_eq mwM0_read_eq mwM1_read_eq mwH_read_eq mwHK_read_eq mwL0_read_eq mwL1_read_eq mwLZ_read_eq
    mwKZ_read_eq ⟨by decide +kernel, by decide +kernel, by decide +kernel, mwKp_magic⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, by decide, by decide, by decide, rfl⟩
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩
    ⟨by decide, rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
      show _ ∧ _ from by decide⟩
  let hCond : MultiLegMode1GeneralConditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7
    ko := b.slotPtr 8, ix := ixSlice b, pid := b.progIdPtr, sIn := C.clk, nAcc := 10
    trailStart := b.slotPtr 9, D := AbstractLiqMultiCoverF.mwDVal, M := mwMVal 1, H := mwHVal, L := mwL0Val
    HK := mwHKVal, LK := zeroLeg, i := 0, k := 0, slot := mwSlot
    unpack := C.unpack, num := C.num, nine := by decide, mode := C.mode, qty := C.qty
    checks := C.checks, marketDex := C.marketDex, victimDex := C.victimDex
    vaultMint := C.vaultMint, distinct := C.distinct, statusRead := C.statusRead
    clock := C.clock, oracle := C.oracle, scan := C.scan, marketKey := C.marketKey
    frame := C.qf, idx := by decide, kidx := by decide, reads := C.ctx, kreads := C.kctx
    room := ⟨C.spClk.symm ▸ by decide, C.spClk.symm ▸ by decide⟩
    guards := C.guards, pubkeys := C.pubkeys, nonzero := C.nonzero, keyValid := C.keyValid
    keyDisj := C.keyDisj, mktHdr := C.mktHdr, mktHdrValid := C.mktHdrValid
    activeMarket := rfl, magic := rfl, fresh := by decide, activeLeg := by decide
    openLeg := Or.inl rfl, risk := by decide, liveOi := by decide
    lossLePos := mw_loss ▸ by decide, posLeTot := by decide, totWinPool := mw_win ▸ by decide
    totLossPool := mw_loss ▸ by decide, posWinFit := mw_win ▸ by decide, posMidRes := mw_mid0 ▸ by decide
    capFit := mw_mid0 ▸ by decide, dCapFit := mw_mid0 ▸ by decide
    cachedPos := by decide, lockLe := by decide, feeBpsLe := by decide, availFit := by decide
    postBreach := by decide, fits := show _ ∧ _ from by decide, mmFresh := mw_nM ▸ by decide
    coherent := C.coherent, equityBreach := C.equityBreach, multiLeg := Nat.le_of_eq C.cnt.symm
    count := by decide, mm := by decide, im := by decide, siblings := C.siblings
    feeLive := fun u fee cw hfee => by
      obtain rfl : fee = 0 := UInt64.toNat_inj.mp (hfee.trans mw_fee0)
      exact ⟨u, rfl, ⟨cw.rd, cw.rm, cw.rh, cw.rl, cw.w⟩, rfl, MemBelowSpOr.refl _ _⟩
    kfree := rfl, kocc := fun _ hj => absurd hj (Nat.not_lt_zero _)
    kmiss := fun j hj => Or.inl (congrArg Leg.active (C.legsK j hj)), kother := fun j hj _ => C.hkLegs j hj
    kmm := by decide, kim := by decide, kcap := by decide, kcnt := by decide
    kfits := show _ ∧ _ from by decide, kback := by decide, kcover := by decide
    parse := C.parse, ixLen := C.ixLen, opcode := C.opcode }
  obtain ⟨sPost, hHandler, hDisp, _, _, hCntDrop, fee, hfeeNat, hDexPost, _, _, hMmDrop, _, hRawDrop, hSibs,
    ⟨_, _, _, _, hKeep⟩, _⟩ := multiLeg_mode1_general_constructive hCond
  obtain rfl : fee = 0 := UInt64.toNat_inj.mp (hfeeNat.trans mw_fee0)
  refine ⟨⟨hCond⟩, C.clk, sPost, C.clock, C.cnt, C.coherent, C.equityBreach, ?_, hHandler, hDisp, ?_,
    Nat.succ.inj (hCntDrop.trans C.cnt), ?_, ?_, hSibs,
    (congrArg Leg.rawBasis hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).2,
    (congrArg Leg.side hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).1,
    congrArg PortfolioHeader.capital C.ctx.rh, congrArg Leg.lockedMm C.ctx.rl,
    congrArg Leg.posPnl C.ctx.rl, congrArg Market.liqFeeBps C.ctx.rm, ?_⟩
  · rw [C.ctx.rd]
    exact show _ = _ from by decide
  · rw [show Dex.read sPost (b.dataPtr 0) = TypedLiqPhases.feeDex (coverD1 AbstractLiqMultiCoverF.mwDVal mwL0Val
      (mwMVal 1)) 0 from hDexPost, TypedLiqPhases.feeDex, coverD1, mw_mid0]
    exact show _ = _ from by decide
  · rw [C.ctx.rh]
    exact hMmDrop
  · rw [C.ctx.rl]
    exact hRawDrop
  · rw [C.ctx.rl, C.ctx.rm]
    decide
end Percolator.Verify.AbstractLiqMultiCoverG
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverG."
