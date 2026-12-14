import Percolator.Verify.TypedLiveWinnerHaircutStep
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Permissionless bankrupt-loser exact waterfall / haircut sequence on `AccountDb`
(`Op 12 Liquidate mode 0 → Op 16 ResolveMarket → Op 17 ClaimResolved` over compiled
`Core.dispatch`, `signers = []`).

When a bankrupt loser exhausts market buffer (`buffer = 0`), Op 12 flips the market from
`STATUS_ACTIVE` to `STATUS_WINDDOWN`, Op 16 freezes `resolvedNum = min(R_m, totalPosPnl)` and
`resolvedDen = totalPosPnl`, and Op 17 transfers the exact pro-rata haircutted amount
`floor(posPnl * min(R_m, totalPosPnl) / totalPosPnl)` into the winner's `capital`.
-/

namespace Percolator.Verify.TypedLiveWinnerHaircut

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiveWinnerHaircutStep
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3 agaveStep_of_dispatch_ok)

/-- Exact market record after bankrupt Op 12 (`mode = 0`) followed by Op 16 (`ResolveMarket`). -/
def postBankruptResolvedM (M : Market) (L : Leg) : Market :=
  let M1 := { closeWdM { M with status := STATUS_WINDDOWN } L.side L.rawBasis with
              activeLegs := M.activeLegs - 1 }
  { M1 with
    status := STATUS_RESOLVED
    resolvedNum := min M1.realizedPool M1.totalPosPnl
    resolvedDen := M1.totalPosPnl
    insFronted := 0 }

/-- Exact pro-rata haircutted payout credited to a winner leg `l` from a market whose
bankrupt loser closed into `R_m`. -/
def bankruptHaircutPay (l : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat)

private theorem resolve_and_claim_step
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (c1 : Chain) (pid dexKey mktKey winKey : Pubkey) (d1 m1 fW : ChainAcct)
    (hc1 : ChainDataBounded c1) (hdm : dexKey ≠ mktKey)
    (hWinNeD : winKey ≠ dexKey) (hWinNeM : winKey ≠ mktKey)
    (hd1 : c1.accts dexKey = some d1) (hm1 : c1.accts mktKey = some m1) (hfW1 : c1.accts winKey = some fW)
    (hOwn : d1.owner = pid ∧ m1.owner = pid ∧ fW.owner = pid)
    (hSz : d1.data.size = Dex.size.toNat ∧ m1.data.size = Market.size.toNat ∧
      fW.data.size = portfolioLayout.totalSize.toNat)
    (hMag : (Dex.readBytes d1.data).magic = MAGIC_DEX ∧ (Market.readBytes m1.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO)
    (hDex : (Market.readBytes m1.data).dex = dexKey ∧ (PortfolioHeader.readBytes fW.data).dex = dexKey)
    (hWd : (Market.readBytes m1.data).status = STATUS_WINDDOWN)
    (hEmpty : (Market.readBytes m1.data).oiLong = 0 ∧ (Market.readBytes m1.data).oiShort = 0 ∧
      (Market.readBytes m1.data).rawBasisLong = 0 ∧ (Market.readBytes m1.data).rawBasisShort = 0 ∧
      (Market.readBytes m1.data).activeLegs = 0)
    (hPnlNz : (Market.readBytes m1.data).totalPosPnl ≠ 0)
    (idxW : UInt64) (idxLt : idxW.toNat < 8)
    (firstW : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW.data j).marketId ≠ (Market.readBytes m1.data).marketId)
    (targetW : let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m1.data).marketId ∧ l.market = mktKey ∧
      l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (hPayFits : let M := Market.readBytes m1.data
      let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      let payN := l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat
      payN < 2 ^ 64 ∧ payN ≤ M.realizedPool.toNat ∧
      payN ≤ (Dex.readBytes d1.data).totalResidual.toNat ∧
      (PortfolioHeader.readBytes fW.data).capital.toNat + payN < 2 ^ 64 ∧
      (Dex.readBytes d1.data).totalCapital.toNat + payN < 2 ^ 64 ∧
      l.posPnl.toNat < M.totalPosPnl.toNat) :
    let M1 := Market.readBytes m1.data
    let Mres := { M1 with
      status := STATUS_RESOLVED
      resolvedNum := min M1.realizedPool M1.totalPosPnl
      resolvedDen := M1.totalPosPnl
      insFronted := 0 }
    let lW := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pay := bankruptHaircutPay lW M1
    ∃ cFinal d' m' fW',
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = { Dex.readBytes d1.data with
        totalResidual := (Dex.readBytes d1.data).totalResidual - pay
        totalCapital := (Dex.readBytes d1.data).totalCapital + pay } ∧
      Market.readBytes m'.data = { Mres with
        realizedPool := Mres.realizedPool - pay
        totalPosPnl := Mres.totalPosPnl - lW.posPnl } ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      PortfolioHeader.readBytes fW'.data =
        { PortfolioHeader.readBytes fW.data with capital := (PortfolioHeader.readBytes fW.data).capital + pay } ∧
      (portfolioLayout.readSlotBytes fW'.data idxW.toNat).posPnl = 0 := by
  dsimp only
  have hB2 := bounds_of_cdb c1 (resolveMetas dexKey mktKey) resolveIx hc1
    (by simp [resolveMetas]) (by decide)
  obtain ⟨t2, hDisp2, d2, m2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2⟩ :=
    op16_resolveMarket_constructive c1 pid dexKey mktKey d1 m1 hdm hd1 hm1 hOwn.1 hOwn.2.1
      hSz.1 hSz.2.1 hMag.1 hMag.2.1 hDex.1 hWd hEmpty.1 hEmpty.2.1 hEmpty.2.2.1 hEmpty.2.2.2.1
      hEmpty.2.2.2.2 hPnlNz hB2
  obtain ⟨c2, hc2Eq⟩ : ∃ c2, c2 = commitTx c1 (resolveMetas dexKey mktKey) [] t2 := ⟨_, rfl⟩
  rw [← hc2Eq] at hd2 hm2
  have hStep2 : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 :=
    .single (hc2Eq ▸ agaveStep_of_dispatch_ok hB2 hDisp2 (by simp))
  have hFr2 (k : Pubkey) (h1 : k ≠ dexKey) (h2 : k ≠ mktKey) : c2.accts k = c1.accts k :=
    hc2Eq ▸ commitTx_not_writable_eq _ _ _ _ (by
      simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hm1 hd2 hm2 hm2 sd2 sm2 sm2
    (fun k h1 h2 _ => hFr2 k h1 h2)
  have hfW2 : c2.accts winKey = some fW := (hFr2 winKey hWinNeD hWinNeM).trans hfW1
  have hB3 := bounds_of_cdb c2 (op17Metas dexKey mktKey winKey) op17Ix hc2
    (by simp [op17Metas]) (by decide)
  have hDist3 : [dexKey, mktKey, winKey].Nodup := by simp [hdm, hWinNeD.symm, hWinNeM.symm]
  obtain ⟨t3, hDisp3, ⟨d3, m3, fW3, hd3, hm3, hfW3, _, _, _, _, _, _, rd3, rm3, rh3, rl3, _⟩, _⟩ :=
    op17_claimResolved_constructive c2 pid dexKey mktKey winKey d2 m2 fW hB3 hDist3 hd2 hm2 hfW2
      ⟨od2, om2, hOwn.2.2⟩ ⟨sd2.trans hSz.1, sm2.trans hSz.2.1, hSz.2.2⟩
      ⟨(congrArg Dex.magic rd2).trans hMag.1, by simpa [rm2] using hMag.2.1, hMag.2.2⟩
      ⟨by simpa [rm2] using hDex.1, hDex.2⟩ (by rw [rm2]) idxW idxLt
      (by simpa [rm2] using firstW) (by simpa [rm2] using targetW) (by simpa [rm2] using hPnlNz)
      (by simpa [rm2] using hPayFits.1) (by simpa [rm2] using hPayFits.2.1)
      (by simpa [rm2, rd2] using hPayFits.2.2.1) (by simpa [rm2] using hPayFits.2.2.2.1)
      (by simpa [rm2, rd2] using hPayFits.2.2.2.2.1) (by simpa [rm2] using hPayFits.2.2.2.2.2)
  obtain ⟨c3, hc3Eq⟩ : ∃ c3, c3 = commitTx c2 (op17Metas dexKey mktKey winKey) [] t3 := ⟨_, rfl⟩
  rw [← hc3Eq] at hd3 hm3 hfW3
  have hStep3 : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c2 c3 :=
    .single (hc3Eq ▸ agaveStep_of_dispatch_ok hB3 hDisp3 (by simp))
  refine ⟨c3, d3, m3, fW3, hStep2.trans hStep3, hd3, hm3, hfW3, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rd2, rm2, bankruptHaircutPay] using rd3
  · simpa only [rm2, bankruptHaircutPay] using rm3
  · rw [rm3, rm2]
  · simpa only [rm2, bankruptHaircutPay] using rh3
  · rw [rl3]
    split
    · rfl
    · rfl

/-- Permissionless bankrupt-loser haircut sequence (`Op 12 mode 0 → Op 16 ResolveMarket →
Op 17 ClaimResolved`, all `signers = []` via compiled `Core.dispatch`):
transitions `STATUS_ACTIVE → STATUS_WINDDOWN → STATUS_RESOLVED` and credits exact
`pay = floor(posPnl * min(R_m, totalPosPnl) / totalPosPnl)` into the winner's `capital`. -/
theorem permissionless_bankrupt_loser_haircut_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (c : Chain) (pid dexKey mktKey loserKey winKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (hc : ChainDataBounded c)
    (hL : Mode0ChainConditions c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey)
    (hWinNeM : winKey ≠ mktKey) (hWinNeL : winKey ≠ loserKey) (hWinNeD : winKey ≠ dexKey)
    {fW : ChainAcct} (hfW : c.accts winKey = some fW)
    (hOwnW : fW.owner = pid) (hSzW : fW.data.size = portfolioLayout.totalSize.toNat)
    (hMagW : (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO)
    (hDexW : (PortfolioHeader.readBytes fW.data).dex = dexKey)
    (hEmptyAfter : let M1 := { closeWdM { Market.readBytes hL.m.data with status := STATUS_WINDDOWN }
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).side
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).rawBasis with
        activeLegs := (Market.readBytes hL.m.data).activeLegs - 1 }
      M1.oiLong = 0 ∧ M1.oiShort = 0 ∧ M1.rawBasisLong = 0 ∧ M1.rawBasisShort = 0 ∧
      M1.activeLegs = 0)
    (hPnlNz : (Market.readBytes hL.m.data).totalPosPnl ≠ 0)
    (idxW : UInt64) (idxLt : idxW.toNat < 8)
    (firstW : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW.data j).marketId ≠ (Market.readBytes hL.m.data).marketId)
    (targetW : let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes hL.m.data).marketId ∧ l.market = mktKey ∧
      l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (hPayFits : let M := Market.readBytes hL.m.data
      let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      let payN := l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat
      payN < 2 ^ 64 ∧ payN ≤ M.realizedPool.toNat ∧
      payN ≤ (Dex.readBytes hL.d.data).totalResidual.toNat ∧
      (PortfolioHeader.readBytes fW.data).capital.toNat + payN < 2 ^ 64 ∧
      (Dex.readBytes hL.d.data).totalCapital.toNat + payN < 2 ^ 64 ∧
      l.posPnl.toNat < M.totalPosPnl.toNat) :
    let M0 := Market.readBytes hL.m.data
    let L0 := portfolioLayout.readSlotBytes hL.f.data hL.i.toNat
    let H := PortfolioHeader.readBytes fW.data
    let lW := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pay := bankruptHaircutPay lW M0
    let Mres := postBankruptResolvedM M0 L0
    ∃ cFinal d' m' fW',
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = { Dex.readBytes hL.d.data with
        totalResidual := (Dex.readBytes hL.d.data).totalResidual - pay
        totalCapital := (Dex.readBytes hL.d.data).totalCapital + pay } ∧
      Market.readBytes m'.data = { Mres with
        realizedPool := Mres.realizedPool - pay
        totalPosPnl := Mres.totalPosPnl - lW.posPnl } ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      PortfolioHeader.readBytes fW'.data = { H with capital := H.capital + pay } ∧
      (portfolioLayout.readSlotBytes fW'.data idxW.toNat).posPnl = 0 := by
  dsimp only
  have hM1F : let M0 := Market.readBytes hL.m.data
      let L0 := portfolioLayout.readSlotBytes hL.f.data hL.i.toNat
      let M1 := { closeWdM { M0 with status := STATUS_WINDDOWN } L0.side L0.rawBasis with
                  activeLegs := M0.activeLegs - 1 }
      M1.magic = M0.magic ∧ M1.dex = M0.dex ∧ M1.marketId = M0.marketId ∧
      M1.status = STATUS_WINDDOWN ∧ M1.realizedPool = M0.realizedPool ∧
      M1.totalPosPnl = M0.totalPosPnl := by
    dsimp only
    by_cases hs : (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).side = SIDE_LONG
    all_goals simp [closeWdM, hs]
  have hdm : dexKey ≠ mktKey := by
    have hk := hL.keys
    simp only [List.nodup_cons, List.mem_cons, not_or] at hk
    exact hk.1.1
  obtain ⟨t1, hDisp1, ⟨m1, f1, hd1, hm1, hf1, om1, sm1, sf1, rm1⟩, hFr1⟩ :=
    liquidate_mode0_chain_meta c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey hL
  obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 =
      commitTx c (liqMetas dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey []) [] t1 :=
    ⟨_, rfl⟩
  rw [← hc1Eq] at hd1 hm1 hf1 hFr1
  have hStep1 : AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c1 :=
    .single (hc1Eq ▸ agaveStep_of_dispatch_ok hL.bounds hDisp1 (by simp))
  have hc1 : ChainDataBounded c1 := cdb_update3 hc hL.hm hL.hf hL.hf hm1 hf1 hf1 sm1 sf1 sf1
    (fun k h1 h2 _ => hFr1 k h1 h2)
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey hWinNeM hWinNeL).trans hfW
  have hPayEq : bankruptHaircutPay (portfolioLayout.readSlotBytes fW.data idxW.toNat)
      (Market.readBytes m1.data) =
      bankruptHaircutPay (portfolioLayout.readSlotBytes fW.data idxW.toNat)
        (Market.readBytes hL.m.data) := by
    simp only [bankruptHaircutPay, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2]
  obtain ⟨cFinal, d', m', fW', hRest, hd', hm', hfW', rd', rm', hRes, rh', rl'⟩ :=
    resolve_and_claim_step c1 pid dexKey mktKey winKey hL.d m1 fW hc1 hdm hWinNeD hWinNeM
      hd1 hm1 hfW1 ⟨hL.owner.1, om1, hOwnW⟩ ⟨hL.size.1, sm1.trans hL.size.2.1, hSzW⟩
      ⟨hL.magic.1, (congrArg Market.magic rm1).trans (hM1F.1.trans hL.magic.2.1), hMagW⟩
      ⟨(congrArg Market.dex rm1).trans (hM1F.2.1.trans hL.linked.1), hDexW⟩
      ((congrArg Market.status rm1).trans hM1F.2.2.2.1)
      (by simpa [rm1] using hEmptyAfter) (by simpa [rm1, hM1F.2.2.2.2.2] using hPnlNz)
      idxW idxLt (by simpa [rm1, hM1F.2.2.1] using firstW)
      (by simpa [rm1, hM1F.2.2.1] using targetW)
      (by simpa [rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2] using hPayFits)
  refine ⟨cFinal, d', m', fW', hStep1.trans hRest, hd', hm', hfW', ?_, ?_, hRes, ?_, rl'⟩
  · simpa only [hPayEq] using rd'
  · rw [rm', hPayEq]
    have hResEq : { Market.readBytes m1.data with
        status := STATUS_RESOLVED
        resolvedNum := min (Market.readBytes m1.data).realizedPool (Market.readBytes m1.data).totalPosPnl
        resolvedDen := (Market.readBytes m1.data).totalPosPnl
        insFronted := 0 } =
        postBankruptResolvedM (Market.readBytes hL.m.data)
          (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat) := by
      rw [rm1]
      rfl
    rw [hResEq]
  · simpa only [hPayEq] using rh'

#print axioms permissionless_bankrupt_loser_haircut_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerHaircut."

end Percolator.Verify.TypedLiveWinnerHaircut
