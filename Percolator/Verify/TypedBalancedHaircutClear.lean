import Percolator.Verify.AbstractLiveWinnerHaircutStep
import Percolator.Verify.TypedExactTrace
import LeanSVM.Verify.Hygiene

/-!
Inductive permissionless wind-down clearing (`Op 13 ClearDeadLeg`, `signers = []`) over an
arbitrary finite list of distinct surviving open non-losing legs (`ClearNonLosingReady`),
preserving exact `CompiledTxSeq` dispatches, opcodes, commits, and empty signer lists.
-/

namespace Percolator.Verify.TypedBalancedHaircutClear

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedOutageExit (bounds_of_cdb cdb_update3)

/-- Exact market transition of one non-losing wind-down Op 13 `ClearDeadLeg`. -/
def clearNonLosingM (M : Market) (L : Leg) : Market :=
  { closeWdM { M with totalPosPnl := M.totalPosPnl + winGain L M } L.side L.rawBasis with
    activeLegs := M.activeLegs - 1 }

/-- Exact header transition of one non-losing wind-down Op 13 `ClearDeadLeg`. -/
def clearNonLosingH (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with
    totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    capital := H.capital + L.lockedMm
    totalLockedMm := H.totalLockedMm - L.lockedMm }

/-- Exact pro-rata floor payout for a cleared winner with `posPnl = winPnl` on market `M`. -/
def balancedHaircutPay (winPnl : UInt64) (M : Market) : UInt64 :=
  UInt64.ofNat (winPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat)

def liqMode0StepSpec (dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey : Pubkey) :
    List TxAccMeta × List Pubkey × ByteArray × UInt8 :=
  (liqMetas dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey [], [],
    liqMode0Ix, IxOp.liquidate)

def clearDeadStepSpec (dexKey mktKey pflKey : Pubkey) :
    List TxAccMeta × List Pubkey × ByteArray × UInt8 :=
  (op17Metas dexKey mktKey pflKey, [], clearDeadIx, IxOp.clearDeadLeg)

def resolveStepSpec (dexKey mktKey : Pubkey) : List TxAccMeta × List Pubkey × ByteArray × UInt8 :=
  (resolveMetas dexKey mktKey, [], resolveIx, IxOp.resolveMarket)

def claimStepSpec (dexKey mktKey pflKey : Pubkey) :
    List TxAccMeta × List Pubkey × ByteArray × UInt8 :=
  (op17Metas dexKey mktKey pflKey, [], op17Ix, IxOp.claimResolved)

/-- Pure record-level preconditions for one non-losing wind-down Op 13 `ClearDeadLeg`. -/
structure ClearNonLosingRec (dexKey mktKey : Pubkey) (M : Market) (f : ChainAcct)
    (idx : UInt64) : Prop where
  magic : (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (PortfolioHeader.readBytes f.data).dex = dexKey
  idxLt : idx.toNat < 8
  first : ∀ j < idx.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ M.marketId
  target : let L := portfolioLayout.readSlotBytes f.data idx.toNat
    L.active ≠ 0 ∧ L.marketId = M.marketId ∧ L.market = mktKey ∧
    L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat
  notLosing : (portfolioLayout.readSlotBytes f.data idx.toNat).entryK ≤
    kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) M
  rawFits : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤
    (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
      then M.rawBasisLong else M.rawBasisShort).toNat
  legsLeft : 0 < M.activeLegs.toNat
  syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) M
    (PortfolioHeader.readBytes f.data)

/-- Inductive batch of distinct surviving open non-losing legs on `STATUS_WINDDOWN`,
recording exact post-clear market state `Mend`. -/
inductive ClearNonLosingReady (pid dexKey mktKey : Pubkey) (c : Chain) :
    Market → List (Pubkey × UInt64) → Market → Prop where
  | nil (M : Market) : ClearNonLosingReady pid dexKey mktKey c M [] M
  | cons {Mcur Mfin : Market} {pflKey : Pubkey} {idx : UInt64} {f : ChainAcct}
      {rest : List (Pubkey × UInt64)}
      (hNeD : pflKey ≠ dexKey) (hNeM : pflKey ≠ mktKey) (hFresh : pflKey ∉ rest.map Prod.fst)
      (hLookup : c.accts pflKey = some f)
      (hOwn : f.owner = pid) (hSz : f.data.size = portfolioLayout.totalSize.toNat)
      (hRec : ClearNonLosingRec dexKey mktKey Mcur f idx)
      (hTail : ClearNonLosingReady pid dexKey mktKey c
        (clearNonLosingM Mcur (portfolioLayout.readSlotBytes f.data idx.toNat)) rest Mfin) :
      ClearNonLosingReady pid dexKey mktKey c Mcur ((pflKey, idx) :: rest) Mfin

theorem ClearNonLosingReady.congr_chain {pid dexKey mktKey : Pubkey} {c c' : Chain}
    {M Mend : Market} {legs : List (Pubkey × UInt64)}
    (h : ClearNonLosingReady pid dexKey mktKey c M legs Mend)
    (hEq : ∀ k ∈ legs.map Prod.fst, c'.accts k = c.accts k) :
    ClearNonLosingReady pid dexKey mktKey c' M legs Mend := by
  induction h with
  | nil M => exact .nil M
  | cons hNeD hNeM hFresh hLookup hOwn hSz hRec _ ih =>
    exact .cons hNeD hNeM hFresh ((hEq _ (by simp)).trans hLookup) hOwn hSz hRec
      (ih fun k hk => hEq k (by simp [hk]))

theorem clearNonLosingM_meta (M : Market) (L : Leg) :
    (clearNonLosingM M L).magic = M.magic ∧ (clearNonLosingM M L).dex = M.dex ∧
    (clearNonLosingM M L).status = M.status ∧ (clearNonLosingM M L).marketId = M.marketId ∧
    (clearNonLosingM M L).realizedPool = M.realizedPool := by
  unfold clearNonLosingM closeWdM
  by_cases hs : L.side = SIDE_LONG
  all_goals simp [hs]

theorem ClearNonLosingReady.ne_dex {pid dexKey mktKey : Pubkey} {c : Chain} {M Mend : Market}
    {ls : List (Pubkey × UInt64)} (h : ClearNonLosingReady pid dexKey mktKey c M ls Mend) :
    dexKey ∉ ls.map Prod.fst := by
  induction h with
  | nil => simp
  | cons hNeD _ _ _ _ _ _ _ ih => simp [Ne.symm hNeD, ih]

theorem ClearNonLosingReady.ne_mkt {pid dexKey mktKey : Pubkey} {c : Chain} {M Mend : Market}
    {ls : List (Pubkey × UInt64)} (h : ClearNonLosingReady pid dexKey mktKey c M ls Mend) :
    mktKey ∉ ls.map Prod.fst := by
  induction h with
  | nil => simp
  | cons _ hNeM _ _ _ _ _ _ ih => simp [Ne.symm hNeM, ih]

theorem ClearNonLosingReady.meta_eq {pid dexKey mktKey : Pubkey} {c : Chain} {M Mend : Market}
    {ls : List (Pubkey × UInt64)} (h : ClearNonLosingReady pid dexKey mktKey c M ls Mend) :
    Mend.magic = M.magic ∧ Mend.dex = M.dex ∧ Mend.status = M.status ∧
    Mend.marketId = M.marketId := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ ih =>
    exact ⟨ih.1.trans (clearNonLosingM_meta _ _).1,
      ih.2.1.trans (clearNonLosingM_meta _ _).2.1,
      ih.2.2.1.trans (clearNonLosingM_meta _ _).2.2.1,
      ih.2.2.2.trans (clearNonLosingM_meta _ _).2.2.2.1⟩

/-- Permissionless compiled Op 13 `ClearDeadLeg` trace over any finite list of distinct
surviving open non-losing legs on `STATUS_WINDDOWN`. -/
theorem clear_winddown_nonlosing_exact_trace
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (pid dexKey mktKey : Pubkey) (hdm : dexKey ≠ mktKey)
    {c : Chain} {d m : ChainAcct} {M Mend : Market} {legs : List (Pubkey × UInt64)}
    (hReady : ClearNonLosingReady pid dexKey mktKey c M legs Mend)
    (hc : ChainDataBounded c) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (owner : d.owner = pid ∧ m.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat)
    (hMag : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ M.magic = MAGIC_MARKET)
    (hDex : M.dex = dexKey) (hWd : M.status = STATUS_WINDDOWN)
    (hM : Market.readBytes m.data = M) :
    ∃ c' d' m',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (legs.map fun p => clearDeadStepSpec dexKey mktKey p.1) c c' ∧
      ChainDataBounded c' ∧ c'.slot = c.slot ∧
      c'.accts dexKey = some d' ∧ c'.accts mktKey = some m' ∧
      d'.owner = pid ∧ m'.owner = pid ∧
      d'.data.size = Dex.size.toNat ∧ m'.data.size = Market.size.toNat ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Mend ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ legs.map Prod.fst → c'.accts k = c.accts k := by
  induction legs generalizing c d m M with
  | nil =>
    cases hReady with
    | nil =>
      exact ⟨c, d, m, .nil c, hc, rfl, hd, hm, owner.1, owner.2, size.1, size.2, rfl, hM,
        fun _ _ _ _ => rfl⟩
  | cons entry rest ih =>
    rcases hReady with _ | ⟨hNeD, hNeM, hFresh, hLookup, hOwn, hSz, hRec, hTail⟩
    rename_i pflKey idx f
    have hDist : [dexKey, mktKey, pflKey].Nodup := by simp [hdm, hNeD.symm, hNeM.symm]
    have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx :=
      bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
    have hSF := hRec.syncFits
    obtain ⟨t, _, hDisp, ⟨d1, m1, f1, hd1, hm1, hf1, od1, om1, _, sd1, sm1, sf1, rd1, rm1, _, _, _, _⟩,
        hFr1⟩ :=
      op13_clearDeadLeg_winddown_nonlosing c pid dexKey mktKey pflKey d m f hB hDist hd hm hLookup
        ⟨owner.1, owner.2, hOwn⟩ ⟨size.1, size.2, hSz⟩ ⟨hMag.1, hM.symm ▸ hMag.2, hRec.magic⟩
        ⟨hM.symm ▸ hDex, hRec.linked⟩ (hM.symm ▸ hWd) idx hRec.idxLt (hM.symm ▸ hRec.first)
        (hM.symm ▸ hRec.target) (hM.symm ▸ hRec.notLosing) (hM.symm ▸ hRec.rawFits)
        (hM.symm ▸ hRec.legsLeft)
        (hM.symm ▸ ⟨hSF.1, hSF.2.1, hSF.2.2.1, hSF.2.2.2.1, hSF.2.2.2.2.1, hSF.2.2.2.2.2.1,
          hSF.2.2.2.2.2.2.1⟩)
        hSF.2.2.2.2.2.2.2.1 hSF.2.2.2.2.2.2.2.2
    obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 = commitTx c (op17Metas dexKey mktKey pflKey) [] t := ⟨_, rfl⟩
    rw [← hc1Eq] at hd1 hm1 hf1 hFr1
    have hStep1 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) (op := IxOp.clearDeadLeg)
      hB hDisp hc1Eq (by decide) (by decide)
    have hc1 : ChainDataBounded c1 := cdb_update3 hc hd hm hLookup hd1 hm1 hf1 sd1 sm1 sf1 hFr1
    have hTail1 := hTail.congr_chain fun k hk =>
      hFr1 k (fun eq => hTail.ne_dex (eq ▸ hk)) (fun eq => hTail.ne_mkt (eq ▸ hk))
        (fun eq => hFresh (eq ▸ hk))
    have hMeta := clearNonLosingM_meta M (portfolioLayout.readSlotBytes f.data idx.toNat)
    obtain ⟨c2, d2, m2, hTr2, hc2, hSlot2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2, hFr2⟩ :=
      ih hTail1 hc1 hd1 hm1 ⟨od1, om1⟩ ⟨sd1.trans size.1, sm1.trans size.2⟩
        ⟨(congrArg Dex.magic rd1).trans hMag.1, hMeta.1.trans hMag.2⟩
        (hMeta.2.1.trans hDex) (hMeta.2.2.1.trans hWd) (by simpa only [hM, clearNonLosingM] using rm1)
    exact ⟨c2, d2, m2, .cons hStep1 hTr2, hc2, hSlot2.trans (hc1Eq ▸ rfl), hd2, hm2, od2, om2,
      sd2, sm2, rd2.trans rd1, rm2, fun k hkD hkM hkL =>
      (hFr2 k hkD hkM (fun hm' => hkL (by simp [hm']))).trans
        (hFr1 k hkD hkM (fun eq => hkL (by simp [eq])))⟩

theorem resolve_and_claim_exact_step
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (c : Chain) (pid dexKey mktKey winKey : Pubkey) (d m fW : ChainAcct)
    (hc : ChainDataBounded c) (hdm : dexKey ≠ mktKey) (hwd : winKey ≠ dexKey) (hwm : winKey ≠ mktKey)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hfW : c.accts winKey = some fW)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fW.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fW.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes fW.data).dex = dexKey)
    (hWd : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (hEmpty : (Market.readBytes m.data).oiLong = 0 ∧ (Market.readBytes m.data).oiShort = 0 ∧
      (Market.readBytes m.data).rawBasisLong = 0 ∧ (Market.readBytes m.data).rawBasisShort = 0 ∧
      (Market.readBytes m.data).activeLegs = 0)
    (hPnlNz : (Market.readBytes m.data).totalPosPnl ≠ 0) (idxW : UInt64) (idxLt : idxW.toNat < 8)
    (firstW : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW.data j).marketId ≠ (Market.readBytes m.data).marketId)
    (targetW : let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
      l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (hPayFits :
      let D := Dex.readBytes d.data
      let M := Market.readBytes m.data
      let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      let payN := l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat
      payN < 2 ^ 64 ∧ payN ≤ M.realizedPool.toNat ∧ payN ≤ D.totalResidual.toNat ∧
      (PortfolioHeader.readBytes fW.data).capital.toNat + payN < 2 ^ 64 ∧
      D.totalCapital.toNat + payN < 2 ^ 64 ∧ l.posPnl.toNat < M.totalPosPnl.toNat) :
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pay := balancedHaircutPay l.posPnl M
    let Mres := { M with status := STATUS_RESOLVED
                         resolvedNum := min M.realizedPool M.totalPosPnl
                         resolvedDen := M.totalPosPnl, insFronted := 0 }
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        [resolveStepSpec dexKey mktKey, claimStepSpec dexKey mktKey winKey] c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = { D with
        totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay } ∧
      Market.readBytes m'.data = { Mres with
        realizedPool := Mres.realizedPool - pay, totalPosPnl := Mres.totalPosPnl - l.posPnl } ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      PortfolioHeader.readBytes fW'.data = { PortfolioHeader.readBytes fW.data with
        capital := (PortfolioHeader.readBytes fW.data).capital + pay } ∧
      portfolioLayout.readSlotBytes fW'.data idxW.toNat =
        if l.lockedMm = 0 then zeroLeg else { l with posPnl := 0 } := by
  dsimp only
  have hB1 := bounds_of_cdb c (resolveMetas dexKey mktKey) resolveIx hc (by simp [resolveMetas]) (by decide)
  obtain ⟨t1, hDisp1, d1, m1, hd1, hm1, od1, om1, sd1, sm1, rd1, rm1⟩ :=
    op16_resolveMarket_constructive c pid dexKey mktKey d m hdm hd hm owner.1 owner.2.1 size.1 size.2.1
      magic.1 magic.2.1 linked.1 hWd hEmpty.1 hEmpty.2.1 hEmpty.2.2.1 hEmpty.2.2.2.1 hEmpty.2.2.2.2
      hPnlNz hB1
  obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 = commitTx c (resolveMetas dexKey mktKey) [] t1 := ⟨_, rfl⟩
  rw [← hc1Eq] at hd1 hm1
  have hStep1 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.resolveMarket) hB1 hDisp1 hc1Eq (by decide) (by decide)
  have hFr1 (k : Pubkey) (h1 : k ≠ dexKey) (h2 : k ≠ mktKey) : c1.accts k = c.accts k :=
    hc1Eq ▸ commitTx_not_writable_eq _ _ _ _ (by
      simp [resolveMetas, metaIsWritable, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm])
  have hc1 : ChainDataBounded c1 := cdb_update3 hc hd hm hm hd1 hm1 hm1 sd1 sm1 sm1 (fun k h1 h2 _ => hFr1 k h1 h2)
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey hwd hwm).trans hfW
  have hDist : [dexKey, mktKey, winKey].Nodup := by simp [hdm, hwd.symm, hwm.symm]
  have hB2 := bounds_of_cdb c1 (op17Metas dexKey mktKey winKey) op17Ix hc1 (by simp [op17Metas]) (by decide)
  obtain ⟨t2, hDisp2, ⟨d2, m2, fW2, hd2, hm2, hfW2, _, _, _, _, _, _, rd2, rm2, rh2, rl2, _⟩, _⟩ :=
    op17_claimResolved_constructive c1 pid dexKey mktKey winKey d1 m1 fW hB2 hDist hd1 hm1 hfW1
      ⟨od1, om1, owner.2.2⟩ ⟨sd1.trans size.1, sm1.trans size.2.1, size.2.2⟩
      ⟨rd1.symm ▸ magic.1, rm1.symm ▸ magic.2.1, magic.2.2⟩
      ⟨rm1.symm ▸ linked.1, linked.2⟩ (by rw [rm1]) idxW idxLt
      (by simpa [rm1] using firstW) (by simpa [rm1] using targetW) (by simpa [rm1] using hPnlNz)
      (by simpa [rm1] using hPayFits.1) (by simpa [rm1] using hPayFits.2.1)
      (by simpa [rd1, rm1] using hPayFits.2.2.1) (by simpa [rm1] using hPayFits.2.2.2.1)
      (by simpa [rd1, rm1] using hPayFits.2.2.2.2.1) (by simpa [rm1] using hPayFits.2.2.2.2.2)
  obtain ⟨c2, hc2Eq⟩ : ∃ c2, c2 = commitTx c1 (op17Metas dexKey mktKey winKey) [] t2 := ⟨_, rfl⟩
  rw [← hc2Eq] at hd2 hm2 hfW2
  have hStep2 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.claimResolved) hB2 hDisp2 hc2Eq (by decide) (by decide)
  refine ⟨c2, d2, m2, fW2, .cons hStep1 (.cons hStep2 (.nil c2)), hd2, hm2, hfW2, ?_, ?_, ?_, ?_, rl2⟩
  · rw [rd2, rd1, rm1]
    rfl
  · rw [rm2, rm1]
    rfl
  · rw [rm2, rm1]
  · rw [rh2, rm1]
    rfl

#print axioms clear_winddown_nonlosing_exact_trace
#print axioms resolve_and_claim_exact_step

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBalancedHaircutClear."

end Percolator.Verify.TypedBalancedHaircutClear
