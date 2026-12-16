import Percolator.Verify.AbstractLiqMultiMode1B
namespace Percolator.Verify.AbstractLiqMultiMode1C
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
  AbstractLiqForwardHelpers AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB AbstractLiqMode1StackFrame TypedChainComposition AbstractLiqMultiExistsA
  AbstractLiqMultiExistsG AbstractLiqMultiExistsJ AbstractLiqMultiMode1A AbstractLiqMultiMode1B
  LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMode1ChainA
open LeanSVM.Verify.FrameAuto (slotSize)
/-- Constructive multi-leg Mode 1 liquidation (`mode = 1`) with the explicit `QuadWall` frame. -/
theorem multiLeg_mode1_constructive_framed {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost ∧ MemStackOr h.sIn sPost h.Q := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat :=
    h.reads.rl ▸ h.reads.rh ▸ (coherent_single_le_totals h.coherent h.idx).2.1
  have hPosCachedMm : 0 < h.L.cachedMm.toNat :=
    h.reads.rl ▸ (target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach).2.1
  have hnM0 : 0 < newMarginNat h.L h.M h.M.mmBps := h.mmFresh ▸ hPosCachedMm
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pfT h.idx h.slot false
    h.reads (h.room.mono (by omega)) h.activeMarket h.openLeg h.risk h.entry h.noPnl h.fits
  simp only [h.noLock, h.noCapital, lockRebal_noCap] at ct0
  have ct : Ctx h.sIn t _ _ _ (legPtrAt h.pT h.i) h.D h.M (PortfolioHeader.read t h.pT)
      (Leg.read t (legPtrAt h.pT h.i)) := ⟨ct0.rd, ct0.rm, rfl, rfl, ct0.w⟩
  have eL := ct0.rl
  have eH := ct0.rh
  generalize Leg.read t (legPtrAt h.pT h.i) = L1 at ct eL
  generalize PortfolioHeader.read t h.pT = H1 at ct eH
  have st1 : StackStep h.sIn t 56 :=
    ((AbstractTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  let a := freshSetupState h.mkt h.pid h.trailStart (if h.nAcc > 9 then h.nAcc - 9 else 0) t
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64 :=
    vM ▸ h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64 :=
    vI ▸ h.fits.2.2.2.2.2.2.1
  have hCap0 : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    rw [eH]
    simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2
  have hfitT : SyncFits L1 h.M H1 := syncFits_after h.fits (eL ▸ rfl) (eL ▸ rfl) vM vI (eL ▸ rfl)
    (eL ▸ rfl) (eH ▸ rfl) (eH ▸ rfl) (eL ▸ Nat.zero_le _) hCap0
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    refine ⟨eH ▸ diff_add_le_of_sum_le (h.reads.rl ▸ h.reads.rh ▸ h2.2.1) hfmFit,
      eH ▸ diff_add_le_of_sum_le (h.reads.rl ▸ h.reads.rh ▸ h2.2.2) hfiFit, ?_, hCap0⟩
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by simpa only [h.reads.rl, h.reads.rh] using h2.1
    rw [eH]
    dsimp only
    omega
  obtain ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, -, notRun, -, cb, cv, belowAV, vroom⟩ :=
    multiLeg_mode1_fresh_notional_exists qf h.idx h.reads.rm ct roomT h.nine
      (fun X hX => ⟨(h.guards X hX).1, (h.guards X hX).2.1, (h.guards X hX).2.2.1⟩)
      h.pubkeys h.nonzero h.mktHdr h.mktHdrValid
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨eL ▸ rfl, eL ▸ rfl, eL ▸ rfl, eL ▸ rfl, eL ▸ h.entry, eL ▸ rfl, eL ▸ rfl, eL ▸ vM⟩
      h.magic h.fresh sideNe h.risk h.fits.1 hfitT h1Bound h.siblings
  have wV := quadL qf h.idx (op17_wall_of_ctx fT cv)
  obtain ⟨u1, u2, u3, u4, nK, nIK, alloc, c1rl, settleK, credit, imRun, hK, hIK, c4, cT, roomU4⟩ :=
    mode1_keeper_takeover_exists qf h.idx h.kidx cv h.kreads roomT (vroom.mono (by omega))
      nz r0 r1 r2 r3 belowAV h.pubkeys h.nonzero h.keyValid h.keyDisj h.magic h.fresh sideNe h.risk
      h.kfree h.kocc h.kmiss h.kother h.kmm h.kim h.kcap h.kcnt h.kfits h.kback h.kcover
  have bm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := eH ▸ eL ▸ tot_back _ nM hfmFit
  have bmI : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := eH ▸ eL ▸ tot_back _ nI hfiFit
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ := debitFreeK_settled_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) (eL ▸ h.activeLeg) (eL ▸ h.noPnl) (eL ▸ rfl)
    (by
      have := h.kcnt
      have h1 : (1 : UInt64).toNat = 1 := rfl
      simp only [bumped, UInt64.toNat_add]
      omega)
    (bm ▸ h.mm) (bmI ▸ h.im) hCap0
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId a.stackSp h.i oi v = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun ((eL ▸ rfl : L1.rawBasis = h.L.rawBasis) ▸ debitRun)))))))
  obtain ⟨cu1, cu2, -, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards v (op17_wall_of_ctx fT cv)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis
      h.slot h.M.marketId a.stackSp h.i v = .ok () f := by
    unfold TypedLiqPhases.liqTail
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cv.rm) (rest _ (by simpa [hs] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cv.rm) (rest _ (by simpa [hs] using h.liveOi))
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using vM ▸ hnM0)
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true, ↓reduceIte,
      SolanaM.require]
    rfl
  have run : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () f := by
    unfold multiLegMode1Next
    refine bind_step setup (bind_step freshRun (bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) (bind_step (guard (by simp [hnMu])) (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice cb.rm)
        (bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_)))))))))
    rw [h.noFee]
    exact bind_step feeZero tail
  have wire := multiLeg_mode1_wire_prefix h settle ct (eH ▸ rfl) (eL ▸ rfl) (eL ▸ rfl) (eL ▸ h.noPnl) run
  have disp : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact wire
  have hdr3 : PortfolioHeader.read f h.pT = { h.H with
      totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
      totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } := by
    rw [hdrF, bm, bmI, eH]
    simp only [h.noCapital]
  have klegF := (foreign_leg qf h.idx h.kidx wallF).trans c4.rl
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr hMmLe
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read h.sIn (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cv]
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt h.pT h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  refine ⟨f, wire, disp, ⟨h.multiLeg, activeLegCount_le_8 h.sIn h.pT,
    activeLegCount_after_zero h.idx hOpenIn legF sibs, dexF, ?_, hdr3, ?_, legF, legF ▸ h.risk, sibs,
    ⟨nK, nIK, hK, hIK, klegF⟩, fun j hj ne => ?_⟩, ?_⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdr3, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    omega
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4,
      foreign_leg qf h.idx hj (op17_wall_of_ctx fT cv)]
  · exact (wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same (quadL qf h.idx wallF)
/-- Constructive multi-leg Mode 1 liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode1_constructive {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost :=
  let ⟨t, handler, disp, post, _⟩ := multiLeg_mode1_constructive_framed h
  ⟨t, handler, disp, post⟩
/-- The keeper's taken-over leg carries the liquidated side and `rawBasis` of the victim leg. -/
theorem keeperLeg_side_raw (LK : Leg) (M : Market) (key : Pubkey) (slot : UInt64) (side : UInt8)
    (raw nM nI : UInt64) (flag : UInt8) :
    let kl := creditedLeg (keeperSettled LK M key slot) M side raw
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).side = side ∧
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).rawBasis = raw := by
  simp [creditedLeg, keeperSettled, allocLeg]
/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Mode 1 Witness (Core `handleLiquidate` + `dispatch`) -/
def mwSlot : UInt64 := 100
def mwPid : Pubkey := ⟨10, 0, 0, 0⟩
def mwDexKey : Pubkey := ⟨1, 0, 0, 0⟩
def mwM0Key : Pubkey := ⟨2, 0, 0, 0⟩
def mwPflKey : Pubkey := ⟨3, 0, 0, 0⟩
def mwLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
def mwMintKey : Pubkey := ⟨5, 0, 0, 0⟩
def mwVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
def mwM1Key : Pubkey := ⟨8, 0, 0, 0⟩
def mwOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩
def mwKpKey : Pubkey := ⟨11, 0, 0, 0⟩
def mwKoKey : Pubkey := ⟨12, 0, 0, 0⟩
def mwDexData : ByteArray :=
  WitnessAuto.baOfPieces [.u32 MAGIC_DEX, .zeros 4, .pub mwMintKey, .pub mwVaultKey, .zeros 16,
    .word 1120, .word 1100, .zeros 24, .word 20]
def mwMktData (mid : UInt64) : ByteArray :=
  WitnessAuto.baOfPieces [.u32 MAGIC_MARKET, .zeros 4, .word mid, .pub mwDexKey, .zeros 32,
    .word 10000, .word mwSlot, .zeros 16, .word 10, .zeros 8, .word 200, .word 100, .zeros 64,
    .word POS_SCALE, .word POS_SCALE, .word POS_SCALE, .word POS_SCALE, .word ADL_ONE, .word ADL_ONE,
    .word K_SCALE, .word K_SCALE, .zeros 16, .word 1, .word 100, .zeros 96, .word 10, .zeros 56]
private def mwLegPs (side : UInt8) (mid : UInt64) (mktKey : Pubkey) (locked : UInt64) : List WitnessAuto.BufPiece :=
  [.u8 1, .u8 side, .u8 0, .u8 1, .zeros 4, .word mid, .pub mktKey, .word POS_SCALE,
   .word K_SCALE, .zeros 8, .word 100, .word 200, .word mwSlot, .word locked]
/-- Victim: leg 0 (market 1, long, settled, no locked margin) is the target, leg 1 (market 2, short) is a
sibling covered by its own `100` locked margin. Portfolio equity `0 + 100 + 0` is below `totalMm = 200`. -/
def mwPflData : ByteArray :=
  WitnessAuto.baOfPieces ([.u32 MAGIC_PORTFOLIO, .u8 2, .zeros 3, .word 1, .word 100,
    .pub mwDexKey, .pub mwOwnerKey, .word 0, .word 200, .word 400, .zeros 32] ++
    mwLegPs SIDE_LONG 1 mwM0Key 0 ++ mwLegPs SIDE_SHORT 2 mwM1Key 100 ++ [.zeros 624])
/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
def mwKpData : ByteArray :=
  WitnessAuto.baOfPieces [.u32 MAGIC_PORTFOLIO, .zeros 4, .word 2, .zeros 8,
    .pub mwDexKey, .pub mwKoKey, .word 1000, .zeros 880]
def mwDexAcct : ChainAcct := WitnessAuto.mkAcct mwDexKey mwPid 1 mwDexData
def mwM0Acct : ChainAcct := WitnessAuto.mkAcct mwM0Key mwPid 1 (mwMktData 1)
def mwM1Acct : ChainAcct := WitnessAuto.mkAcct mwM1Key mwPid 1 (mwMktData 2)
def mwPflAcct : ChainAcct := WitnessAuto.mkAcct mwPflKey mwPid 1 mwPflData
def mwKpAcct : ChainAcct := WitnessAuto.mkAcct mwKpKey mwPid 1 mwKpData
def mwEmptyAcct (k : Pubkey) : ChainAcct := WitnessAuto.mkAcct k splTokenProgId 1 ByteArray.empty
abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]
def mwChain : Chain :=
  WitnessAuto.mkChain mwSlot
    [mwDexAcct, mwM0Acct, mwPflAcct, mwEmptyAcct mwLiqTokKey, mwEmptyAcct mwMintKey,
     mwEmptyAcct mwVaultKey, mwEmptyAcct splTokenProgId, mwKpAcct, mwEmptyAcct mwKoKey, mwM1Acct]
theorem mwDex_size : mwDexData.size = Dex.size.toNat := by
  rw [mwDexData, WitnessAuto.baOfPieces_size]
  rfl
theorem mwMkt_size (mid : UInt64) : (mwMktData mid).size = Market.size.toNat := by
  rw [mwMktData, WitnessAuto.baOfPieces_size]
  simp [WitnessAuto.piecesLen, WitnessAuto.BufPiece.len, Market.size]
theorem mwPfl_size : mwPflData.size = portfolioLayout.totalSize.toNat := by
  rw [mwPflData, WitnessAuto.baOfPieces_size]
  rfl
theorem mwKp_size : mwKpData.size = portfolioLayout.totalSize.toNat := by
  rw [mwKpData, WitnessAuto.baOfPieces_size]
  rfl
theorem mwSetup : LocalTxSetup mwChain mwMetas [mwKoKey] liqMode1Ix mwPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mwDexAcct, mwM0Acct, mwM1Acct, mwPflAcct, mwKpAcct, mwEmptyAcct, WitnessAuto.mkAcct,
        mwDex_size, mwMkt_size, mwPfl_size, mwKp_size, ByteArray.size_empty]
      decide)
    (by decide) (by decide) (by decide)
end Percolator.Verify.AbstractLiqMultiMode1C
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1C."
