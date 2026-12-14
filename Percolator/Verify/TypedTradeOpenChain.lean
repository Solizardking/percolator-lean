import Percolator.Verify.TypedTradeBundleMeta
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 0`) at the `AccountDb` /
`ProgramAgaveStep` level: opens a balanced Long/Short pair (`qty > 0`, `execPrice = M.markPrice`,
`fundingCfg = 0`) on an empty active market from two flat portfolios, charging `tradeFeeBps`
(`fee ≥ 0`) to both sides and locking `mm` into each leg's isolated margin firewall.
-/

namespace Percolator.Verify.TypedTradeOpenChain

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
open Percolator.Verify.TypedTradeOpenBody Percolator.Verify.TypedTradeBundleMeta
open Percolator.Verify.TypedOutageExit

private theorem op11_trade_open_of_bundle {c : Chain}
    {pid dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey}
    {d m fL fS : ChainAcct} {qty : UInt64}
    (b : TxSlotBundle c (tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey)
      [ownerLKey, ownerSKey] (tradeIx 0 qty (Market.readBytes m.data).markPrice) pid 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfS : c.accts pflSKey = some fS)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fS.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fS.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fS.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fS.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fS.data).owner = ownerSKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (flatL : ∀ j, j < 8 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatS : ∀ j, j < 8 → portfolioLayout.readSlotBytes fS.data j = zeroLeg)
    (data : OpenMode0Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fS.data) qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey
    let ix := tradeIx 0 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HS := PortfolioHeader.readBytes fS.data
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerSKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerSKey ∧ ¬ isOffCurve ownerSKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerSKey] t) [ownerLKey, ownerSKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerSKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflSKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fS', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflSKey = some fS' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fS'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fS'.data.size = fS.data.size ∧
        Dex.readBytes d'.data = openedDex D fee ∧ Market.readBytes m'.data = openedMkt M qty fee ∧
        PortfolioHeader.readBytes fL'.data = openedHdr HL fee mm im ∧
        PortfolioHeader.readBytes fS'.data = openedHdr HS fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        portfolioLayout.readSlotBytes fS'.data 0 = openedLeg M mktKey SIDE_SHORT qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fS'.data j = zeroLeg) := by
  dsimp only
  let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey
  let ix := tradeIx 0 qty (Market.readBytes m.data).markPrice
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hm
  have a2 := slot_acct b (i := 2) hfL
  have a4 := slot_acct b (i := 4) hfS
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
    handleTrade_prefix_run b nd (by decide) pxCap hd hm hfL hfS owner size magic linked
  obtain ⟨hMktNz, hDataPtr, hMkSpan, hMkDisjL, hMkDisjS, hMeta⟩ :=
    trade_bundle_mkt_meta b nd hd hm hfL hfS owner.2.1 size hStArgs hSpArgs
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
  have preHS : PortfolioHeader.read sArgs (b.dataPtr 4) = PortfolioHeader.readBytes fS.data := by
    have hR := (slotFacts b (k := 4) (by decide) (nd 4)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) g4)
    rw [show b.acct ⟨4, by decide⟩ = fS from a4] at hR
    exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.vp.mono (by decide)) hStArgs (by simp)).trans hR
  have preLegL (j : UInt64) (hj : j.toNat < 8) : Leg.read sArgs (legPtrAt (b.dataPtr 2) j) = zeroLeg := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd 2) g2 (by decide) hj
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, a2] at hR
    exact ((leg_read_of_frame qf.pfL.vp hj hStArgs).trans hR).trans (flatL j.toNat hj)
  have preLegS (j : UInt64) (hj : j.toNat < 8) : Leg.read sArgs (legPtrAt (b.dataPtr 4) j) = zeroLeg := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd 4) g4 (by decide) hj
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, a4] at hR
    exact ((leg_read_of_frame qf.pfS.vp hj hStArgs).trans hR).trans (flatS j.toNat hj)
  obtain ⟨t, hCore, hB, hDt, hMt, hHLt, hHSt, hLL0, hLS0, hLLo, hLSo⟩ :=
    tradeCore_open_mode0_exists qf hSpArgs hSlotArgs hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16
      hA0 hA8 hA9 hA16 hA24 hA32 hMkSpan hMkDisjL hMkDisjS hMeta preD preM preHL preHS
      preLegL preLegS magic.2.1 data
  have hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerSKey] ix pid) = .ok () t := by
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
  obtain ⟨fS', hfS', sOwn, sSz, -, sRd, sLegs, -⟩ :=
    portfolioLayout.readBytes_commitTx b rfl hDirtyNat (nd 4) hfS (Nat.le_of_eq size.2.2.2.symm) (wr 4 (by decide))
  have hOfLt (j : Nat) (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide))]
    exact hj
  have hOfNe (j : Nat) (hj : j < 8) (hne : j ≠ 0) : UInt64.ofNat j ≠ 0 := by
    intro h0
    have h1 := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide)), UInt64.toNat_zero] at h1
    exact hne h1
  have hL0Eq := (lLegs 0 (by decide)).trans hLL0
  have hS0Eq := (sLegs 0 (by decide)).trans hLS0
  have hLoEq (j : Nat) (hj : j < 8) (hne : j ≠ 0) : portfolioLayout.readSlotBytes fL'.data j = zeroLeg :=
    (lLegs j hj).trans (hLLo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne))
  have hSoEq (j : Nat) (hj : j < 8) (hne : j ≠ 0) : portfolioLayout.readSlotBytes fS'.data j = zeroLeg :=
    (sLegs j hj).trans (hLSo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne))
  have hStep : ∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop),
      (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
      (allowedSigners ownerSKey ∧ ¬ isOffCurve ownerSKey) →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard c (commitTx c metas [ownerLKey, ownerSKey] t) [ownerLKey, ownerSKey] :=
    fun _ _ _ _ _ hL hS => agaveStep_of_dispatch_ok b.hB hDisp (by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hL
      · cases List.mem_singleton.mp hk
        exact hS)
  have hUnch : ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflSKey →
      (commitTx c metas [ownerLKey, ownerSKey] t).accts k = c.accts k :=
    fun k h0 h1 h2 h4 => commitTx_not_writable_eq _ _ _ _ (by
      simp [metas, tradeMetas, metaIsWritable, beq_false_of_ne (Ne.symm h0),
        beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h4)])
  have hDSz : d'.data.size = d.data.size := dSz
  have hMSz : m'.data.size = m.data.size := mSz
  have hLSz : fL'.data.size = fL.data.size := lSz
  have hSSz : fS'.data.size = fS.data.size := sSz
  have hDOwn : d'.owner = pid := dOwn.trans owner.1
  have hMOwn : m'.owner = pid := mOwn.trans owner.2.1
  have hLOwn : fL'.owner = pid := lOwn.trans owner.2.2.1
  have hSOwn : fS'.owner = pid := sOwn.trans owner.2.2.2
  exact ⟨t, hDisp, hStep, hUnch, d', m', fL', fS', hd', hm', hfL', hfS',
    hDOwn, hMOwn, hLOwn, hSOwn, hDSz, hMSz, hLSz, hSSz,
    dRd.trans hDt, mRd.trans hMt, lRd.trans hHLt, sRd.trans hHSt, hL0Eq, hS0Eq, hLoEq, hSoEq⟩

/-- Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 0`) on `AccountDb`:
opens `qty` Long on `pflLKey` and `qty` Short on `pflSKey` at `execPrice = M.markPrice`,
charges `fee` to each side (`2 * fee` routed to `rewardAccrued` / `totalRewards`), and
locks `mm` into each leg's isolated firewall. -/
theorem op11_trade_open_constructive (c : Chain)
    (pid dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey)
    (d m fL fS : ChainAcct) (qty : UInt64)
    (bounds : AgaveTxBounds c (tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey)
      [ownerLKey, ownerSKey] (tradeIx 0 qty (Market.readBytes m.data).markPrice))
    (distinct : [dexKey, mktKey, pflLKey, ownerLKey, pflSKey, ownerSKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfS : c.accts pflSKey = some fS)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fS.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fS.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fS.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fS.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fS.data).owner = ownerSKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (flatL : ∀ j, j < 8 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatS : ∀ j, j < 8 → portfolioLayout.readSlotBytes fS.data j = zeroLeg)
    (data : OpenMode0Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fS.data) qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey
    let ix := tradeIx 0 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HS := PortfolioHeader.readBytes fS.data
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerSKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerSKey ∧ ¬ isOffCurve ownerSKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerSKey] t) [ownerLKey, ownerSKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerSKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflSKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fS', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflSKey = some fS' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fS'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fS'.data.size = fS.data.size ∧
        Dex.readBytes d'.data = openedDex D fee ∧ Market.readBytes m'.data = openedMkt M qty fee ∧
        PortfolioHeader.readBytes fL'.data = openedHdr HL fee mm im ∧
        PortfolioHeader.readBytes fS'.data = openedHdr HS fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        portfolioLayout.readSlotBytes fS'.data 0 = openedLeg M mktKey SIDE_SHORT qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fS'.data j = zeroLeg) :=
  op11_trade_open_of_bundle
    (AgaveConstructiveStep.ofBounds bounds (by simpa [tradeMetas] using! distinct))
    (fun _ => rfl) hd hm hfL hfS owner size magic linked pxCap flatL flatS data

#print axioms op11_trade_open_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenChain."

end Percolator.Verify.TypedTradeOpenChain
