import Percolator.Verify.TypedTradeBundleMeta
import Percolator.Verify.TypedTradeCloseBody
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 2`) at the `AccountDb` /
`ProgramAgaveStep` level: closes a winning Long seller (`pflLKey`) to `SIDE_FLAT` with
**provably deferred** `posPnl = winGain LL M > 0` (`realizedPool = 0`, `maxFrontBps = 0`)
via Long→Long hand-off to an empty buyer (`pflCKey`), leaving all other accounts (including
the losing Short portfolio!) untouched.
-/

namespace Percolator.Verify.TypedTradeCloseChain

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradePrefixRun Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.TypedTradeCloseBody
open Percolator.Verify.TypedTradeBundleMeta Percolator.Verify.TypedOutageExit

private theorem op11_trade_close_of_bundle {c : Chain}
    {pid dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey : Pubkey}
    {d m fL fC : ChainAcct} {qty : UInt64}
    (b : TxSlotBundle c (tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey)
      [ownerLKey, ownerCKey] (tradeIx 2 qty (Market.readBytes m.data).markPrice) pid 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfC : c.accts pflCKey = some fC)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fC.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fC.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fC.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fC.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fC.data).owner = ownerCKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (restL : ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatC : ∀ j, j < 8 → portfolioLayout.readSlotBytes fC.data j = zeroLeg)
    (data : CloseMode2Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fC.data)
      (portfolioLayout.readSlotBytes fL.data 0) mktKey qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey
    let ix := tradeIx 2 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HC := PortfolioHeader.readBytes fC.data
    let LL := portfolioLayout.readSlotBytes fL.data 0
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerCKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerCKey ∧ ¬ isOffCurve ownerCKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerCKey] t) [ownerLKey, ownerCKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerCKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflCKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fC', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflCKey = some fC' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fC'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fC'.data.size = fC.data.size ∧
        Dex.readBytes d'.data = closedDex D fee ∧ Market.readBytes m'.data = closedMkt M LL fee ∧
        PortfolioHeader.readBytes fL'.data = closedSellerHdr HL LL ∧
        PortfolioHeader.readBytes fC'.data = openedHdr HC fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = closedSellerLeg LL M c.slot ∧
        portfolioLayout.readSlotBytes fC'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fC'.data j = zeroLeg) := by
  dsimp only
  let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey
  let ix := tradeIx 2 qty (Market.readBytes m.data).markPrice
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hm
  have a2 := slot_acct b (i := 2) hfL
  have a4 := slot_acct b (i := 4) hfC
  have g0 : Dex.size.toNat ≤ (b.acct 0).data.size :=
    Nat.le_of_eq (size.1.symm.trans (congrArg (fun a => a.data.size) a0.symm))
  have g1 : Market.size.toNat ≤ (b.acct 1).data.size :=
    Nat.le_of_eq (size.2.1.symm.trans (congrArg (fun a => a.data.size) a1.symm))
  have g2 : PflOff.size.toNat ≤ (b.acct 2).data.size :=
    Nat.le_of_eq (size.2.2.1.symm.trans (congrArg (fun a => a.data.size) a2.symm))
  have g4 : PflOff.size.toNat ≤ (b.acct 4).data.size :=
    Nat.le_of_eq (size.2.2.2.symm.trans (congrArg (fun a => a.data.size) a4.symm))
  have qf := trade_quadFrame b nd g0 g1 g2 g4
  obtain ⟨sArgs, hStArgs, hSpArgs, hSlotArgs, hMktArr, hFc0, hFc8, hFc16, -, -,
      hA0, hA8, hA9, hA16, hA24, hA32, hToHandler⟩ :=
    handleTrade_prefix_run b nd (by decide) pxCap hd hm hfL hfC owner size magic linked
  obtain ⟨hMktNz, hDataPtr, hMkSpan, -, hMkDisjC, hMeta⟩ :=
    trade_bundle_mkt_meta b nd hd hm hfL hfC owner.2.1 size hStArgs hSpArgs
  have preD : Dex.read sArgs (b.dataPtr 0) = Dex.readBytes d.data := by
    have hR := (slotFacts b (k := 0) (by decide) (nd 0)).readStruct (svm_codec Dex) g0
    rw [show b.acct ⟨0, by decide⟩ = d from a0] at hR
    exact (Dex.read_eq_of_memStackOr qf.pfL.vd hStArgs (by simp)).trans hR
  have preM : Market.read sArgs (b.dataPtr 1) = Market.readBytes m.data := by
    have hR := (slotFacts b (k := 1) (by decide) (nd 1)).readStruct (svm_codec Market) g1
    rw [show b.acct ⟨1, by decide⟩ = m from a1] at hR
    exact (Market.read_eq_of_memStackOr qf.pfL.vm hStArgs (by simp)).trans hR
  have preHL : PortfolioHeader.read sArgs (b.dataPtr 2) = PortfolioHeader.readBytes fL.data := by
    have hR := (slotFacts b (k := 2) (by decide) (nd 2)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) g2)
    rw [show b.acct ⟨2, by decide⟩ = fL from a2] at hR
    exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfL.vp.mono (by decide)) hStArgs (by simp)).trans hR
  have preHC : PortfolioHeader.read sArgs (b.dataPtr 4) = PortfolioHeader.readBytes fC.data := by
    have hR := (slotFacts b (k := 4) (by decide) (nd 4)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) g4)
    rw [show b.acct ⟨4, by decide⟩ = fC from a4] at hR
    exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.vp.mono (by decide)) hStArgs (by simp)).trans hR
  have preLegL0 : Leg.read sArgs (legPtrAt (b.dataPtr 2) 0) = portfolioLayout.readSlotBytes fL.data 0 := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd 2) g2 (by decide) (by decide : (0 : UInt64).toNat < 8)
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, a2] at hR
    exact (leg_read_of_frame qf.pfL.vp (by decide) hStArgs).trans hR
  have preLegLo (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) :
      Leg.read sArgs (legPtrAt (b.dataPtr 2) j) = zeroLeg := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd 2) g2 (by decide) hj
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, a2] at hR
    exact ((leg_read_of_frame qf.pfL.vp hj hStArgs).trans hR).trans
      (restL j.toNat hj fun h0 => hne (UInt64.toNat_inj.mp h0))
  have preLegC (j : UInt64) (hj : j.toNat < 8) : Leg.read sArgs (legPtrAt (b.dataPtr 4) j) = zeroLeg := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd 4) g4 (by decide) hj
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, a4] at hR
    exact ((leg_read_of_frame qf.pfS.vp hj hStArgs).trans hR).trans (flatC j.toNat hj)
  obtain ⟨t, hCore, hB, hDt, hMt, hHLt, hHCt, hLL0, hLC0, hLLo, hLCo⟩ :=
    tradeCore_close_long_handoff_exists qf hSpArgs hSlotArgs hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16
      hA0 hA8 hA9 hA16 hA24 hA32 hMkSpan hMkDisjC hMeta preD preM preHL preHC
      preLegL0 preLegLo preLegC magic.2.1 data
  have hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerCKey] ix pid) = .ok () t := by
    rw [route_serialized b.hB (by simp [tradeIx_size]), tradeIx_op]
    exact hToHandler t hCore
  have hDirty := trade_quad_dirty b nd g0 g1 g2 g4 hStArgs hSpArgs hB
  have hDirtyNat : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 4]) := hDirty
  have wr (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) : metaIsWritable metas (b.key i) = true := by
    apply metaIsWritable_of_getElem metas (Nat.lt_of_lt_of_le i.isLt b.hLen)
    match i with
    | 0 | 1 | 2 | 4 => rfl
    | 3 | 5 => exact absurd hi (by decide)
  obtain ⟨d', hd', dOwn, dSz, -, dRd⟩ :=
    Dex.readBytes_commitTx b rfl hDirty (nd 0) hd (Nat.le_of_eq size.1.symm) (wr 0 (by decide))
  obtain ⟨m', hm', mOwn, mSz, -, mRd⟩ :=
    Market.readBytes_commitTx b rfl hDirty (nd 1) hm (Nat.le_of_eq size.2.1.symm) (wr 1 (by decide))
  obtain ⟨fL', hfL', lOwn, lSz, -, lRd, lLegs, -⟩ :=
    portfolioLayout.readBytes_commitTx b rfl hDirtyNat (nd 2) hfL (Nat.le_of_eq size.2.2.1.symm) (wr 2 (by decide))
  obtain ⟨fC', hfC', cOwn, cSz, -, cRd, cLegs, -⟩ :=
    portfolioLayout.readBytes_commitTx b rfl hDirtyNat (nd 4) hfC (Nat.le_of_eq size.2.2.2.symm) (wr 4 (by decide))
  have hOfLt (j : Nat) (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide))]
    exact hj
  have hOfNe (j : Nat) (hj : j < 8) (hne : j ≠ 0) : UInt64.ofNat j ≠ 0 := by
    intro h0
    have h1 := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide)), UInt64.toNat_zero] at h1
    exact hne h1
  have hStep : ∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop),
      (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
      (allowedSigners ownerCKey ∧ ¬ isOffCurve ownerCKey) →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard c (commitTx c metas [ownerLKey, ownerCKey] t) [ownerLKey, ownerCKey] :=
    fun _ _ _ _ _ hL hC => agaveStep_of_dispatch_ok b.hB hDisp (by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hL
      · cases List.mem_singleton.mp hk
        exact hC)
  have hUnch : ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflCKey →
      (commitTx c metas [ownerLKey, ownerCKey] t).accts k = c.accts k :=
    fun k h0 h1 h2 h4 => commitTx_not_writable_eq _ _ _ _ (by
      simp [metas, tradeMetas, metaIsWritable, beq_false_of_ne (Ne.symm h0),
        beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h4)])
  exact ⟨t, hDisp, hStep, hUnch, d', m', fL', fC', hd', hm', hfL', hfC',
    dOwn.trans owner.1, mOwn.trans owner.2.1, lOwn.trans owner.2.2.1, cOwn.trans owner.2.2.2,
    dSz, mSz, lSz, cSz, dRd.trans hDt, mRd.trans hMt, lRd.trans hHLt, cRd.trans hHCt,
    (lLegs 0 (by decide)).trans hLL0, (cLegs 0 (by decide)).trans hLC0,
    fun j hj hne => (lLegs j hj).trans (hLLo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne)),
    fun j hj hne => (cLegs j hj).trans (hLCo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne))⟩

/-- Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 2`) on `AccountDb`:
closes winning Long `pflLKey` to `SIDE_FLAT` with deferred `posPnl = winGain LL M > 0`
(`realizedPool = 0`, `maxFrontBps = 0`) via hand-off to empty buyer `pflCKey`. -/
theorem op11_trade_close_long_handoff_constructive (c : Chain)
    (pid dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey : Pubkey)
    (d m fL fC : ChainAcct) (qty : UInt64)
    (bounds : AgaveTxBounds c (tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey)
      [ownerLKey, ownerCKey] (tradeIx 2 qty (Market.readBytes m.data).markPrice))
    (distinct : [dexKey, mktKey, pflLKey, ownerLKey, pflCKey, ownerCKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfC : c.accts pflCKey = some fC)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fC.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fC.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fC.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fC.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fC.data).owner = ownerCKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (restL : ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatC : ∀ j, j < 8 → portfolioLayout.readSlotBytes fC.data j = zeroLeg)
    (data : CloseMode2Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fC.data)
      (portfolioLayout.readSlotBytes fL.data 0) mktKey qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey
    let ix := tradeIx 2 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HC := PortfolioHeader.readBytes fC.data
    let LL := portfolioLayout.readSlotBytes fL.data 0
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerCKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerCKey ∧ ¬ isOffCurve ownerCKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerCKey] t) [ownerLKey, ownerCKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerCKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflCKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fC', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflCKey = some fC' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fC'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fC'.data.size = fC.data.size ∧
        Dex.readBytes d'.data = closedDex D fee ∧ Market.readBytes m'.data = closedMkt M LL fee ∧
        PortfolioHeader.readBytes fL'.data = closedSellerHdr HL LL ∧
        PortfolioHeader.readBytes fC'.data = openedHdr HC fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = closedSellerLeg LL M c.slot ∧
        portfolioLayout.readSlotBytes fC'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fC'.data j = zeroLeg) :=
  op11_trade_close_of_bundle
    (AgaveConstructiveStep.ofBounds bounds (by simpa [tradeMetas] using! distinct))
    (fun _ => rfl) hd hm hfL hfC owner size magic linked pxCap restL flatC data

#print axioms op11_trade_close_long_handoff_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseChain."

end Percolator.Verify.TypedTradeCloseChain
