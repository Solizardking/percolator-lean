import Percolator.Verify.AbstractLiqMultiFinalE
namespace Percolator.Verify.AbstractLiqMultiFinalF
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
  LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedGeneralLiveness
  AbstractLiqMultiExistsA AbstractLiqMultiExistsB AbstractLiqMultiCoverA
  AbstractLiqMultiCoverC AbstractLiqForwardHelpers
  AbstractWindDownAndLiveness AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiMode1A
  AbstractLiqMultiFinalA AbstractLiqMultiFinalB AbstractLiqMultiFinalC AbstractLiqMultiFinalD AbstractLiqMultiFinalE
private theorem side_ne {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) : h.L.side ≠ SIDE_FLAT := by
  rcases h.openLeg with e | e
  all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
/-- No settlement policy is hidden in the wire prefix. -/
theorem mode1_mtm_wire_prefix {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {t post : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (settle : settleAndRefreshLeg h.d h.m h.p h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t h.d h.m h.p (legPtrAt h.p h.i) D M H L)
    (next : mode1MtmNext h H L t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (lt_iff_toNat.mpr h.risk)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side Market.oiLongOff
    Market.oiShortOff h.M.oiLong h.M.oiShort (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode (bind_step (guard (by decide))
    (bind_step h.qty (bind_step h.checks (bind_step h.marketDex (bind_step h.victimDex
    (bind_step h.vaultMint (bind_step h.distinct (bind_step h.statusRead (bind_step (guard (by decide))
    (bind_step h.clock (bind_step h.oracle (bind_step (fieldRun Market.marketId h.reads.rm)
    (bind_step h.scan (bind_step (guard (decide_eq_true (lt_iff_toNat.mpr h.idx))) (bind_step h.marketKey
    (bind_step (fieldRun Leg.side h.reads.rl) (bind_step (fieldRun Leg.rawBasis h.reads.rl)
    (bind_step (guard (by simp [side_ne h, rawBool])) (bind_step oiRun
    (bind_step (guard (decide_eq_true (lt_iff_toNat.mpr h.liveOi))) (bind_step settle
    (bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl)
    ?_)))))))))))))))))))))))))))
  have congrRun {f g : SolanaM Unit} (eq : f = g) (run : g t = .ok () post) : f t = .ok () post := eq ▸ run
  refine congrRun ?_ next
  simp (config := {decide := true}) only [mode1MtmNext, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana, beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or,
    decide_false, UInt64.sub_self, ge_iff_le, gt_iff_lt]
  all_goals rfl
/-- Arithmetic and bucket resources for all three solvent settlement tiers and the gain branch. -/
structure SolventSettlementResources (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  side : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  active : M.status = STATUS_ACTIVE
  posLeTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  lockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  debitLe : (solventDebit H L M).toNat ≤ D.totalCapital.toNat
  insFit : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  totalInsFit : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  poolFit : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64
  resFit : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64
  fits : SyncFits (solventL H L M) (solventM H L M) (solventH H L M)
  totPool : (solventM H L M).totalPosPnl.toNat ≤ (solventM H L M).realizedPool.toNat
  pnlTot : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).totalPosPnl.toNat
  pnlPool : (L.posPnl - solventBurn L M).toNat ≤ (solventM H L M).realizedPool.toNat
  pnlRes : (L.posPnl - solventBurn L M).toNat ≤ (solventD D H L M).totalResidual.toNat
  capFit : (solventH H L M).capital.toNat + (L.posPnl - solventBurn L M).toNat + (solventH H L M).totalLockedMm.toNat <
    2 ^ 64
  dexCapFit : (solventD D H L M).totalCapital.toNat + (L.posPnl - solventBurn L M).toNat < 2 ^ 64
  syncFits : SyncFits L M H
  totWinPool : M.totalPosPnl.toNat + (winGain L M).toNat ≤ M.realizedPool.toNat
  totLossPool : M.totalPosPnl.toNat ≤ M.realizedPool.toNat + legLossNat L M
  pnlWinFit : L.posPnl.toNat + (winGain L M).toNat < 2 ^ 64
  pnlMidRes : (coverPosMid L M).toNat ≤ D.totalResidual.toNat
  gainCapFit : H.capital.toNat + (coverPosMid L M).toNat + H.totalLockedMm.toNat < 2 ^ 64
  gainDexCapFit : D.totalCapital.toNat + (coverPosMid L M).toNat < 2 ^ 64
  fresh : L.cachedMm.toNat ≤ newMarginNat L M M.mmBps
/-- SPL data, arithmetic bounds, and account separation for the exact computed fee. -/
structure FeeBlockResources (s : SvmState) (d m p lp : Ptr) (D : Dex) (H : PortfolioHeader) (L : Leg)
    (fee tp src mint dst seed : Ptr) : Prop where
  avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat
  locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  capital : fee.toNat ≤ D.totalCapital.toNat
  vault : fee.toNat ≤ D.vaultBalance.toNat
  ready : ∀ u, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () u →
      FeeTransferResources u tp src mint dst seed fee D.decimals D.vaultBump
  sourceFrame : Avoids (AccountView.dataPtr src + 64) 8 (FeeAccountingFootprint d p lp)
  destFrame : Avoids (AccountView.dataPtr dst + 64) 8 (FeeAccountingFootprint d p lp)
  dexDisj : Avoids d Dex.size (ConstructiveAuto.transferBalanceWrites src dst)
  mktDisj : Avoids m Market.size (ConstructiveAuto.transferBalanceWrites src dst)
  hdrDisj : Avoids p PortfolioHeader.size (ConstructiveAuto.transferBalanceWrites src dst)
  legDisj : Avoids lp Leg.size (ConstructiveAuto.transferBalanceWrites src dst)
/-- Sufficient data for the full eight-slot freshness loop after solvent settlement. -/
structure Mode1FreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (t : SvmState)
    (H : PortfolioHeader) (L : Leg) where
  kp : AccountView
  ko : AccountView
  trailStart : Ptr
  cursors : ∀ u, MemStackOr t u (fun _ => False) →
    AccountView.nextCursor h.tokProg u = .ok kp u ∧ AccountView.nextCursor kp u = .ok ko u ∧
    (if (if h.nAcc > 9 then h.nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) u = .ok trailStart u
  stamp : L.lastRefreshSlot = h.slot
  supplied : ∀ u, Below (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t) u
      (fun _ => False) → Nonempty (SuppliedLiveLeg h.p (legPtrAt h.p h.i)
      (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t).stackSp h.slot u)
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
    let lj := Leg.read h.sIn (legPtrAt h.p j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn
  sameMarket : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i → ∀ (sib : SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot
      trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn),
    sib.mkt_j = h.mkt → ∀ u, Below (freshSetupState h.mkt h.pid trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t)
      u (fun _ => False) → LiveMarketFacts h.p (legPtrAt h.p j) h.mkt h.pid h.slot u
  trailFit : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i → ∀ (sib : SiblingMarketAt h.d h.m h.p h.mkt h.pid h.slot
      trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) h.i j h.sIn), sib.mkt_j ≠ h.mkt →
    let Lj := Leg.read h.sIn (legPtrAt h.p j)
    let Mj := Market.read h.sIn (AccountView.dataPtr sib.mkt_j)
    (if H.totalMm ≥ Lj.cachedMm then H.totalMm - Lj.cachedMm else 0).toNat + newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
    (if H.totalIm ≥ Lj.cachedIm then H.totalIm - Lj.cachedIm else 0).toNat + newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
    Lj.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr h.mkt) 32 x ∨ inSpan (AccountView.ownerPtr h.mkt) 32 x ∨
      inSpan (h.mkt + ABI.accDataLenOffset) 8 x ∨ inSpan h.pid 32 x) →
    ¬ Op17Wall h.d h.m h.p (legPtrAt h.p h.i) x
  mktHdrValid : SpanValid (AccountView.keyPtr h.mkt) 32 ∧ SpanValid (AccountView.ownerPtr h.mkt) 32 ∧
    SpanValid (h.mkt + ABI.accDataLenOffset) 8 ∧ SpanValid h.pid 32
/-- Pure amount selected by the handler, using the collateral left by the complete waterfall. -/
def mtmFee (H : PortfolioHeader) (L Q : Leg) (M : Market) : UInt64 :=
  minU (UInt64.ofNat (coverMaxFeeNat Q M)) (H.capital + L.lockedMm)
/-- The post-fee takeover resources refer to the same instruction and target. -/
structure Mode1TakeoverAt {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (u : SvmState) where
  resources : TakeoverResources u
  dex : resources.dex = h.dex
  mkt : resources.mkt = h.mkt
  victim : resources.victim = h.victim
  tokProg : resources.tokProg = h.tokProg
  pid : resources.pid = h.pid
  nAcc : resources.nAcc = h.nAcc
  index : resources.i = h.i
  slot : resources.slot = h.slot
  marketId : resources.M.marketId = h.M.marketId
  side : resources.L.side = h.L.side
  raw : resources.L.rawBasis = h.L.rawBasis
  mmBound : resources.H.totalMm.toNat ≤ h.H.totalMm.toNat
  count : activeLegCount u h.p = activeLegCount h.sIn h.p
/-- The three constructed arithmetic steps fix the runtime metadata at the fee input. -/
def Mode1FeeMathTrace {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (b : SvmState) (M : Market)
    (w : SvmState) : Prop :=
  ∃ (eff notional maxFee : UInt64) (e v : SvmState),
    sideEffQty h.m h.L.side h.L.rawBasis b = .ok eff e ∧
    mulDiv64Ceil eff M.markPrice POS_SCALE e = .ok notional v ∧
    mulDiv64 notional M.liqFeeBps BPS_DEN v = .ok maxFee w
/-- Only data-level fee and takeover resources are requested at the computed arithmetic states. -/
structure Mode1PostFreshResources {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (b : SvmState)
    (ctx : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) where
  notionalFit : coverNotionalNat h.L M < 2 ^ 64
  feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat
  fee : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → Mode1FeeMathTrace h b M w →
    FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M) h.tokProg h.vault h.mint h.liqTok
      (AccountView.keyPtr h.dex)
  takeover : ∀ w u, MemStackOr b w (fun _ => False) → Mode1FeeMathTrace h b M w →
    TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
      h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u →
    Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
      (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) →
    Nonempty {r : Mode1TakeoverAt h u // r.resources.freshCtx = ctx}
/-- Execute the compiled fee arithmetic, SPL fee transfer, and post-fresh prefix, yielding the
post-fee state `u` and a closure gluing any compiled `liqTail` run into `liqPostFresh`. -/
theorem mode1_postFresh_prefix {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s)
    {b : SvmState} {ctx : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx h.sIn b h.d h.m h.p (legPtrAt h.p h.i) D M H L) (room : StackRoom b 1500)
    (breach : H.capital.toNat + L.lockedMm.toNat + L.posPnl.toNat < L.cachedMm.toNat)
    (notionalFit : coverNotionalNat h.L M < 2 ^ 64) (feeBps : M.liqFeeBps.toNat ≤ BPS_DEN.toNat)
    (feeRes : ∀ w, MemStackOr b w (fun _ => False) → StackRoom w 1400 → Mode1FeeMathTrace h b M w →
      FeeBlockResources w h.d h.m h.p (legPtrAt h.p h.i) D H L (mtmFee H L h.L M)
        h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex)) :
    ∃ w u, MemStackOr b w (fun _ => False) ∧ Mode1FeeMathTrace h b M w ∧
      TypedLiqPhases.liqFeeBlock h.d h.p (legPtrAt h.p h.i) H.capital L.lockedMm (mtmFee H L h.L M)
        h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) w = .ok () u ∧
      Ctx u u h.d h.m h.p (legPtrAt h.p h.i) (TypedLiqPhases.feeDex D (mtmFee H L h.L M)) M
        (feeHeader H (mtmFee H L h.L M)) (feeLeg H L (mtmFee H L h.L M)) ∧
      (∀ t, TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis h.slot
          h.M.marketId ctx h.i u = .ok () t →
        TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg (legPtrAt h.p h.i) L.posPnl
          h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side (TypedLiqPhases.liqTail h.dex h.mkt h.victim
            h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis h.slot h.M.marketId ctx h.i) b = .ok () t) := by
  have f := h.frame.leg h.idx
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists c.rm h.L (side_ne h) h.risk (room.mono (by omega))
  have ce := c.stackOnly f effStep.2.1
  have roomE : StackRoom e 1492 := effStep.1.room_after (room.mono (by omega))
  obtain ⟨notional, v, notRun, notVal, -, notStep, notMem, -⟩ := mulDiv64Ceil_succeeds_full eff M.markPrice
    POS_SCALE e (by decide) (effVal ▸ notionalFit) (roomE.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have roomV : StackRoom v 1484 := notStep.room_after (roomE.mono (by omega))
  have maxBound : coverMaxFeeNat h.L M < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_div_right
    (Nat.mul_le_mul_left (coverNotionalNat h.L M) feeBps)) (Nat.le_of_eq
    (Nat.mul_div_cancel _ (by decide : 0 < BPS_DEN.toNat)))) notionalFit
  obtain ⟨maxFee, w, maxRun, maxVal, -, maxStep, maxMem, -⟩ := mulDiv64_succeeds_full notional M.liqFeeBps BPS_DEN v
    (by decide) (notVal ▸ effVal ▸ maxBound) (roomV.mono (by omega))
  have cw := cv.stackOnly f (memStackOr_false_of_stack maxMem)
  have bw : MemStackOr b w (fun _ => False) :=
    (effStep.2.1.trans_same (memStackOr_false_of_stack notMem)).trans_same (memStackOr_false_of_stack maxMem)
  have maxEq : maxFee = UInt64.ofNat (coverMaxFeeNat h.L M) := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt maxBound, maxVal, notVal, effVal]
    rfl)
  have trace : Mode1FeeMathTrace h b M w := ⟨eff, notional, maxFee, e, v, effRun, notRun, maxRun⟩
  have fr := feeRes w bw ((maxStep.room_after (roomV.mono (by omega)) : StackRoom w 1476).mono (by omega)) trace
  obtain ⟨u, feeRun, cu, -, -, -, -⟩ := feeBlock_all_fees f ⟨cw.rd, cw.rm, cw.rh, cw.rl, MemStackOr.refl _ _⟩
    (mtmFee H L h.L M) h.tokProg h.vault h.mint h.liqTok (AccountView.keyPtr h.dex) fr.avail fr.locked fr.capital
    fr.vault fr.ready fr.sourceFrame fr.destFrame fr.dexDisj fr.mktDisj fr.hdrDisj fr.legDisj
  refine ⟨w, u, bw, trace, feeRun, cu, fun t tailRun => ?_⟩
  have check := core_isLiquidatable_check_true H.capital L.lockedMm L.posPnl L.cachedMm 0 b
    (Nat.lt_trans breach L.cachedMm.toNat_lt) (Or.inr breach)
  obtain ⟨a, v1, add1, rest⟩ := (bind_ok_iff ..).mp check
  obtain ⟨eq, v2, add2, guardRun⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨-, addEq, -, rfl⟩ := (checkedAdd64_ok_iff H.capital L.lockedMm a b v1).mp add1
  refine bind_step add1 (bind_step add2 (bind_step guardRun (bind_step (guard rfl)
    (bind_step (fieldRun Market.markPrice c.rm) (bind_step effRun (bind_step notRun
    (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step maxRun ?_))))))))
  simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte, addEq, maxEq]
  rw [TypedLiqPhases.liqFeeThen_eq]
  exact bind_step feeRun tailRun
end Percolator.Verify.AbstractLiqMultiFinalF
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalF."
