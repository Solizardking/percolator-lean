import Percolator.Verify.AbstractWindDownLosingLegE

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Wind-down `closeSingleLegSide` succeeds for any `rawB ≤ rawSide`, updating `oiSide`, `rawBasisSide`,
    and `adlSide` via `closeWdM`. -/
theorem close_wd_run_clean {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := close_oiRed_run oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _ (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)
  have readRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisLong f c₁ (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisShort f c₁ (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp₂.trans sp₁)
    obtain ⟨_, adl, fw⟩ := close_deriveAdl_run (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c₂.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      refine bind_step readOi (bind_step readRaw ?_)
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

/-! ### 5. Req 1: Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` Sibling Sequences) -/

def refreshSolIx : ByteArray := ⟨#[IxOp.refreshLeg, 0]⟩

private theorem freeLegIfEmpty_open_noop {s : SvmState} {p idx : UInt64} {L : Leg}
    (hL : Leg.read s (Core.Kernels.legPtrAt p idx) = L) (hSide : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p idx s = .ok () s := by
  refine bind_step (fieldRun Leg.active hL) ?_
  by_cases hA : (L.active != 0) = true
  · rw [ite_eq_left hA]
    refine bind_step (fieldRun Leg.side hL) (bind_step (fieldRun Leg.rawBasis hL)
      (bind_step (fieldRun Leg.posPnl hL) (bind_step (fieldRun Leg.lockedMm hL) ?_)))
    simp [beq_false_of_ne hSide]
  · simp [hA]

private theorem optFlag_byte_read {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c metas [] ix pid) {clk : SvmState} (hLen : 2 ≤ ix.size)
    (clockFrame : MemStackOr S.slots.sPre clk (fun _ => False)) (hByte : byteArrayRead ix 1 = v) :
    loadU8 (ixSlice S.slots).ptr 1 clk = .ok v clk := by
  have hLen' : (1 : UInt64).toNat + 1 ≤ (ixSlice S.slots).len.toNat := by
    change (1 : UInt64).toNat + 1 ≤ S.slots.ixSlice.len.toNat
    rw [S.slots.ixSlice_len_toNat]
    exact hLen
  exact (loadU8_ok_iff ..).mpr ⟨((clockFrame.readU8_outside S.slots.ixSpanValid hLen' (by simp)).trans
    ((S.ixByte 1 hLen).trans hByte)).symm, rfl⟩

theorem op10_refreshLeg_wd_core {c : Chain} {pid dexKey mktKey pflKey : Pubkey}
    {d m f : ChainAcct} (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    (D' : Dex) (M' : Market) (H' : UInt64 → UInt64 → PortfolioHeader) (L' : UInt64 → UInt64 → Leg)
    (hSettleEx : ∀ (dP mP pP : Ptr), PFrame dP mP pP → ∀ (clk : SvmState),
      Ctx clk clk dP mP pP (Core.Kernels.legPtrAt pP idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) →
      StackRoom clk 48 →
      ∃ sFin nM nI, Core.Kernels.settleAndRefreshLeg dP mP pP idx c.slot false clk = .ok 0 sFin ∧
        nM.toNat = newMarginNat (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (Market.readBytes m.data).mmBps ∧
        nI.toNat = newMarginNat (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (Market.readBytes m.data).imBps ∧
        Ctx clk sFin dP mP pP (Core.Kernels.legPtrAt pP idx) D' M' (H' nM nI) (L' nM nI) ∧
        (L' nM nI).side ≠ SIDE_FLAT) :
    let M0 := Market.readBytes m.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = D' ∧ Market.readBytes m'.data = M' ∧
        PortfolioHeader.readBytes f'.data = H' nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = L' nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := refreshSolIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first target
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample S.slots
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have hRoom48 : StackRoom clk 48 := by
    rw [StackRoom, hspv]
    decide
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, hSideFin⟩ := hSettleEx _ _ _ pf clk c0 hRoom48
  have hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () sFin := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) <|
      bind_step clock <| scan _ _ ?_
    refine bind_step (optFlag_byte_read S (v := 0) (by decide) clockFrame rfl) ?_
    exact bind_step (guard (by decide)) (bind_step hSettle (freeLegIfEmpty_open_noop cFin.rl hSideFin))
  refine ⟨sFin, nM, nI, hRun, (route_serialized bounds (by decide)).trans hRun, hnM, hnI, ?_⟩
  exact epi clk sFin clockFrame (op17_wall_of_ctx (pf.leg idxLt) cFin) fun _ _ _ eD eM eH eL eO =>
    ⟨eD.trans cFin.rd, eM.trans cFin.rm, eH.trans cFin.rh, eL.trans cFin.rl, eO⟩

/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for any non-losing open leg,
    regardless of open interest (`oiLong`/`oiShort ≥ 0`) or oracle staleness. -/
theorem op10_refreshLeg_winddown_nonlosing_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (notLosing : (portfolioLayout.readSlotBytes f.data idx.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        PortfolioHeader.readBytes f'.data = syncH H0 L0 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  let M1 := { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 }
  let L1 := { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
  refine op10_refreshLeg_wd_core bounds distinct hd hm hf owner size magic linked winddown idxLt first
    ⟨active, marketId, marketKey⟩ (Dex.readBytes d.data) M1 (fun nM nI => syncH H0 L0 nM nI)
    (fun nM nI => syncL L1 M0.lastOracleSlot H0 c.slot nM nI) fun _ _ _ pf clk c0 room => ?_
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_nonlosing_win_run pf idxLt c.slot false c0 room winddown openLeg positive notLosing syncFits
  exact ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, by simpa only [syncL, L1] using openLeg⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
