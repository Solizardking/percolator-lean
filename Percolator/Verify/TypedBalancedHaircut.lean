import Percolator.Verify.TypedBalancedHaircutClear
import LeanSVM.Verify.Hygiene

/-!
Permissionless balanced-market bankrupt-loser haircut sequence over compiled `Core.dispatch`:
  1. Op 12 `Liquidate (mode = 0)` on a bankrupt loser (`STATUS_ACTIVE → STATUS_WINDDOWN`,
     `signers = []`), starting from a **balanced active market** (`M0.oiLong = M0.oiShort > 0`)
  2. Op 13 `ClearDeadLeg` on a surviving opposite-side open winner (`signers = []`), flattening
     the leg with `winPnl = L.posPnl + winGain L M1 > 0` and unlocking `L.lockedMm` into `capital`
  3. Op 13 `ClearDeadLeg` over any remaining surviving open non-losing legs (`signers = []`),
     draining both sides to zero OI, zero rawBasis, and zero `activeLegs`
  4. Op 16 `ResolveMarket` (`STATUS_WINDDOWN → STATUS_RESOLVED`, `signers = []`)
  5. Op 17 `ClaimResolved` (`signers = []`) on the cleared winner, crediting exact pro-rata
     `pay = floor(winPnl * min(R_m, totalPosPnl) / totalPosPnl)` into `capital`.

Retains the full `CompiledTxSeq` (exact dispatches, opcodes, commits, and `signers = []` for every
step) and derives `ProgramAgaveTrace` (`AT`) as a direct corollary.
-/

namespace Percolator.Verify.TypedBalancedHaircut

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.AbstractLiveWinnerHaircutStep Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedBalancedHaircutClear
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb cdb_update3)

/-- Market record right after bankrupt-loser Op 12 (`mode = 0`). -/
def postBankruptLiqM (M : Market) (L : Leg) : Market :=
  { closeWdM { M with status := STATUS_WINDDOWN } L.side L.rawBasis with
    activeLegs := M.activeLegs - 1 }

private theorem flatLeg_fields (L : Leg) (ek pnl s : UInt64) (M : Market) (lk : UInt64) :
    let F := flatLeg { { L with entryK := ek } with posPnl := pnl } s M lk
    F.active = L.active ∧ F.marketId = L.marketId ∧ F.market = L.market ∧
    F.side = SIDE_FLAT ∧ F.rawBasis = 0 ∧ F.posPnl = pnl ∧ F.lockedMm = lk :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete balanced-market bankrupt-loser haircut sequence (`Op 12 mode 0 → Op 13 ClearDeadLeg
on surviving open winner → Op 13 ClearDeadLeg on remaining open legs → Op 16 ResolveMarket →
Op 17 ClaimResolved`, all `signers = []` via compiled `Core.dispatch`).

Starts from a **balanced active market** (`M0.oiLong = M0.oiShort ∧ 0 < M0.oiLong.toNat`),
retains the full `CompiledTxSeq` (every dispatch equation, opcode, commit, and `signers = []`),
and credits exact floor pro-rata `pay = floor(winPnl * min(R_m, totalPosPnl) / totalPosPnl)`
into the winner's `capital` alongside unlocked `L_win.lockedMm`. -/
theorem permissionless_balanced_bankrupt_loser_haircut_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (c : Chain) (pid dexKey mktKey loserKey winKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (hc : ChainDataBounded c)
    (hL : Mode0ChainConditions c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey)
    (_hBal : (Market.readBytes hL.m.data).oiLong = (Market.readBytes hL.m.data).oiShort ∧
      0 < (Market.readBytes hL.m.data).oiLong.toNat)
    (hWinNeD : winKey ≠ dexKey) (hWinNeM : winKey ≠ mktKey) (hWinNeL : winKey ≠ loserKey)
    {fW : ChainAcct} (hfW : c.accts winKey = some fW)
    (hOwnW : fW.owner = pid) (hSzW : fW.data.size = portfolioLayout.totalSize.toNat)
    (idxW : UInt64)
    (hRecW : ClearNonLosingRec dexKey mktKey
      (postBankruptLiqM (Market.readBytes hL.m.data)
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat)) fW idxW)
    (hWinPnlPos :
      let M1 := postBankruptLiqM (Market.readBytes hL.m.data)
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat)
      let LW := portfolioLayout.readSlotBytes fW.data idxW.toNat
      0 < (LW.posPnl + winGain LW M1).toNat)
    {restOpen : List (Pubkey × UInt64)} {M3 : Market}
    (hLoserNotR : loserKey ∉ restOpen.map Prod.fst) (hWinNotR : winKey ∉ restOpen.map Prod.fst)
    (hRest : ClearNonLosingReady pid dexKey mktKey c
      (clearNonLosingM (postBankruptLiqM (Market.readBytes hL.m.data)
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat))
        (portfolioLayout.readSlotBytes fW.data idxW.toNat)) restOpen M3)
    (hEmpty3 : M3.oiLong = 0 ∧ M3.oiShort = 0 ∧ M3.rawBasisLong = 0 ∧ M3.rawBasisShort = 0 ∧
      M3.activeLegs = 0)
    (hPnlNz3 : M3.totalPosPnl ≠ 0)
    (hPayFits :
      let M1 := postBankruptLiqM (Market.readBytes hL.m.data)
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat)
      let LW := portfolioLayout.readSlotBytes fW.data idxW.toNat
      let winPnl := LW.posPnl + winGain LW M1
      let payN := winPnl.toNat * (min M3.realizedPool M3.totalPosPnl).toNat / M3.totalPosPnl.toNat
      payN < 2 ^ 64 ∧ payN ≤ M3.realizedPool.toNat ∧
      payN ≤ (Dex.readBytes hL.d.data).totalResidual.toNat ∧
      (clearNonLosingH (PortfolioHeader.readBytes fW.data) LW).capital.toNat + payN < 2 ^ 64 ∧
      (Dex.readBytes hL.d.data).totalCapital.toNat + payN < 2 ^ 64 ∧
      winPnl.toNat < M3.totalPosPnl.toNat) :
    let M0 := Market.readBytes hL.m.data
    let L0 := portfolioLayout.readSlotBytes hL.f.data hL.i.toNat
    let M1 := postBankruptLiqM M0 L0
    let H := PortfolioHeader.readBytes fW.data
    let LW := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let winPnl := LW.posPnl + winGain LW M1
    let pay := balancedHaircutPay winPnl M3
    let Mres := { M3 with
      status := STATUS_RESOLVED
      resolvedNum := min M3.realizedPool M3.totalPosPnl
      resolvedDen := M3.totalPosPnl, insFronted := 0 }
    let steps :=
      liqMode0StepSpec dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey ::
      clearDeadStepSpec dexKey mktKey winKey ::
      ((restOpen.map fun p => clearDeadStepSpec dexKey mktKey p.1) ++
      [resolveStepSpec dexKey mktKey, claimStepSpec dexKey mktKey winKey])
    ∃ cFinal d' m' fW',
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        steps c cFinal ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = { Dex.readBytes hL.d.data with
        totalResidual := (Dex.readBytes hL.d.data).totalResidual - pay
        totalCapital := (Dex.readBytes hL.d.data).totalCapital + pay } ∧
      Market.readBytes m'.data = { Mres with
        realizedPool := Mres.realizedPool - pay, totalPosPnl := Mres.totalPosPnl - winPnl } ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      PortfolioHeader.readBytes fW'.data =
        { clearNonLosingH H LW with capital := (clearNonLosingH H LW).capital + pay } ∧
      portfolioLayout.readSlotBytes fW'.data idxW.toNat = zeroLeg := by
  dsimp only
  have hdm : dexKey ≠ mktKey := by
    have hk := hL.keys
    simp only [List.nodup_cons, List.mem_cons, not_or] at hk
    exact hk.1.1
  let M1 := postBankruptLiqM (Market.readBytes hL.m.data)
    (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat)
  let LW := portfolioLayout.readSlotBytes fW.data idxW.toNat
  have hM1Meta : M1.magic = (Market.readBytes hL.m.data).magic ∧
      M1.dex = (Market.readBytes hL.m.data).dex ∧ M1.status = STATUS_WINDDOWN ∧
      M1.marketId = (Market.readBytes hL.m.data).marketId := by
    dsimp only [M1, postBankruptLiqM]
    by_cases hs : (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).side = SIDE_LONG
    all_goals simp [closeWdM, hs]
  obtain ⟨t1, hDisp1, ⟨m1, f1, hd1, hm1, hf1, om1, sm1, sf1, rm1Raw⟩, hFr1⟩ :=
    liquidate_mode0_chain_meta c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey hL
  have rm1 : Market.readBytes m1.data = M1 := rm1Raw
  obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 =
      commitTx c (liqMetas dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey []) [] t1 := ⟨_, rfl⟩
  rw [← hc1Eq] at hd1 hm1 hf1 hFr1
  have hStep1 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.liquidate)
    hL.bounds hDisp1 hc1Eq (by decide) (by decide)
  have hc1 : ChainDataBounded c1 := cdb_update3 hc hL.hm hL.hf hL.hf hm1 hf1 hf1 sm1 sf1 sf1
    (fun k h1 h2 _ => hFr1 k h1 h2)
  have hfW1 : c1.accts winKey = some fW := (hFr1 winKey hWinNeM hWinNeL).trans hfW
  have hDistW : [dexKey, mktKey, winKey].Nodup := by simp [hdm, hWinNeD.symm, hWinNeM.symm]
  have hBW : AgaveTxBounds c1 (op17Metas dexKey mktKey winKey) [] clearDeadIx :=
    bounds_of_cdb c1 _ _ hc1 (by simp [op17Metas]) (by decide)
  have hSFW := hRecW.syncFits
  obtain ⟨t2, _, hDisp2, ⟨d2, m2, fW2, hd2, hm2, hfW2, od2, om2, ofW2, sd2, sm2, sfW2,
      rd2, rm2, rh2, _, rf2, sib2⟩, hFr2⟩ :=
    op13_clearDeadLeg_winddown_nonlosing c1 pid dexKey mktKey winKey hL.d m1 fW hBW hDistW
      hd1 hm1 hfW1 ⟨hL.owner.1, om1, hOwnW⟩ ⟨hL.size.1, sm1.trans hL.size.2.1, hSzW⟩
      ⟨hL.magic.1, (congrArg Market.magic rm1).trans (hM1Meta.1.trans hL.magic.2.1), hRecW.magic⟩
      ⟨(congrArg Market.dex rm1).trans (hM1Meta.2.1.trans hL.linked.1), hRecW.linked⟩
      ((congrArg Market.status rm1).trans hM1Meta.2.2.1) idxW hRecW.idxLt
      (rm1.symm ▸ hRecW.first) (rm1.symm ▸ hRecW.target) (rm1.symm ▸ hRecW.notLosing)
      (rm1.symm ▸ hRecW.rawFits) (rm1.symm ▸ hRecW.legsLeft)
      (rm1.symm ▸ ⟨hSFW.1, hSFW.2.1, hSFW.2.2.1, hSFW.2.2.2.1, hSFW.2.2.2.2.1, hSFW.2.2.2.2.2.1,
        hSFW.2.2.2.2.2.2.1⟩)
      hSFW.2.2.2.2.2.2.2.1 hSFW.2.2.2.2.2.2.2.2
  obtain ⟨c2, hc2Eq⟩ : ∃ c2, c2 = commitTx c1 (op17Metas dexKey mktKey winKey) [] t2 := ⟨_, rfl⟩
  rw [← hc2Eq] at hd2 hm2 hfW2 hFr2
  have hStep2 := CompiledTxStep.ofPermissionless (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) (op := IxOp.clearDeadLeg)
    hBW hDisp2 hc2Eq (by decide) (by decide)
  have hc2 : ChainDataBounded c2 := cdb_update3 hc1 hd1 hm1 hfW1 hd2 hm2 hfW2 sd2 sm2 sfW2 hFr2
  have hM2Meta := clearNonLosingM_meta M1 LW
  have hRest2 := hRest.congr_chain fun k hk =>
    (hFr2 k (fun eq => hRest.ne_dex (eq ▸ hk)) (fun eq => hRest.ne_mkt (eq ▸ hk))
      (fun eq => hWinNotR (eq ▸ hk))).trans
      (hFr1 k (fun eq => hRest.ne_mkt (eq ▸ hk)) (fun eq => hLoserNotR (eq ▸ hk)))
  have hM2Mag : (clearNonLosingM M1 LW).magic = MAGIC_MARKET :=
    hM2Meta.1.trans (hM1Meta.1.trans hL.magic.2.1)
  have hM2Dex : (clearNonLosingM M1 LW).dex = dexKey :=
    hM2Meta.2.1.trans (hM1Meta.2.1.trans hL.linked.1)
  have hM2Wd : (clearNonLosingM M1 LW).status = STATUS_WINDDOWN :=
    hM2Meta.2.2.1.trans hM1Meta.2.2.1
  have hM2Id : (clearNonLosingM M1 LW).marketId = (Market.readBytes hL.m.data).marketId :=
    hM2Meta.2.2.2.1.trans hM1Meta.2.2.2
  have rm2' : Market.readBytes m2.data = clearNonLosingM M1 LW :=
    rm2.trans (congrArg (fun x => clearNonLosingM x LW) rm1)
  obtain ⟨c3, d3, m3, hTr3, hc3, _, hd3, hm3, od3, om3, sd3, sm3, rd3, rm3, hFr3⟩ :=
    clear_winddown_nonlosing_exact_trace (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) pid dexKey mktKey hdm hRest2 hc2 hd2 hm2 ⟨od2, om2⟩
      ⟨sd2.trans hL.size.1, sm2.trans (sm1.trans hL.size.2.1)⟩
      ⟨(congrArg Dex.magic rd2).trans hL.magic.1, hM2Mag⟩ hM2Dex hM2Wd rm2'
  have hM3Meta := hRest.meta_eq
  have hM3Mag : M3.magic = MAGIC_MARKET := hM3Meta.1.trans hM2Mag
  have hM3Dex : M3.dex = dexKey := hM3Meta.2.1.trans hM2Dex
  have hM3Wd : M3.status = STATUS_WINDDOWN := hM3Meta.2.2.1.trans hM2Wd
  have hM3Id : M3.marketId = (Market.readBytes hL.m.data).marketId := hM3Meta.2.2.2.trans hM2Id
  have hfW3 : c3.accts winKey = some fW2 := (hFr3 winKey hWinNeD hWinNeM hWinNotR).trans hfW2
  have hWinNz : LW.posPnl + winGain LW (Market.readBytes m1.data) ≠ 0 := by
    intro h
    have h0 := congrArg UInt64.toNat h
    rw [rm1, UInt64.toNat_zero] at h0
    exact Nat.ne_of_gt hWinPnlPos h0
  have hSlotW2 := rf2 hWinNz
  have hF := flatLeg_fields LW (kSideOf LW (Market.readBytes m1.data))
    (LW.posPnl + winGain LW (Market.readBytes m1.data)) c1.slot (Market.readBytes m1.data) 0
  have hPnlW2 : (portfolioLayout.readSlotBytes fW2.data idxW.toNat).posPnl =
      LW.posPnl + winGain LW M1 :=
    ((congrArg Leg.posPnl hSlotW2).trans hF.2.2.2.2.2.1).trans (by rw [rm1])
  have hCapW2 : (PortfolioHeader.readBytes fW2.data).capital =
      (clearNonLosingH (PortfolioHeader.readBytes fW.data) LW).capital :=
    congrArg PortfolioHeader.capital rh2
  have hD3Eq : Dex.readBytes d3.data = Dex.readBytes hL.d.data := rd3.trans rd2
  have hTgtW2 :
      let l := portfolioLayout.readSlotBytes fW2.data idxW.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m3.data).marketId ∧ l.market = mktKey ∧
      l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat :=
    ⟨((congrArg Leg.active hSlotW2).trans hF.1).symm ▸ hRecW.target.1,
      ((congrArg Leg.marketId hSlotW2).trans hF.2.1).trans (hRecW.target.2.1.trans
        (hM1Meta.2.2.2.trans (hM3Id.symm.trans (congrArg Market.marketId rm3).symm))),
      ((congrArg Leg.market hSlotW2).trans hF.2.2.1).trans hRecW.target.2.2.1,
      (congrArg Leg.side hSlotW2).trans hF.2.2.2.1,
      (congrArg Leg.rawBasis hSlotW2).trans hF.2.2.2.2.1, hPnlW2.symm ▸ hWinPnlPos⟩
  obtain ⟨c5, d5, m5, fW5, hTr45, hd5, hm5, hfW5, rd5, rm5, hRes5, rh5, rl5⟩ :=
    resolve_and_claim_exact_step (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c3 pid dexKey mktKey winKey d3 m3 fW2 hc3 hdm hWinNeD
      hWinNeM hd3 hm3 hfW3 ⟨od3, om3, ofW2⟩ ⟨sd3, sm3, sfW2.trans hSzW⟩
      ⟨(congrArg Dex.magic hD3Eq).trans hL.magic.1, rm3.symm ▸ hM3Mag,
        (congrArg PortfolioHeader.magic rh2).trans hRecW.magic⟩
      ⟨rm3.symm ▸ hM3Dex, (congrArg PortfolioHeader.dex rh2).trans hRecW.linked⟩
      (rm3.symm ▸ hM3Wd) (rm3.symm ▸ hEmpty3) (rm3.symm ▸ hPnlNz3) idxW hRecW.idxLt
      (fun j hj => by
        rw [sib2 j (Nat.lt_trans hj hRecW.idxLt) (Nat.ne_of_lt hj), rm3, hM3Id, ← hM1Meta.2.2.2]
        exact hRecW.first j hj)
      hTgtW2
      (by
        dsimp only
        rw [hD3Eq, rm3, hPnlW2, hCapW2]
        exact hPayFits)
  have hSeq : CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (liqMode0StepSpec dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey ::
        clearDeadStepSpec dexKey mktKey winKey ::
        ((restOpen.map fun p => clearDeadStepSpec dexKey mktKey p.1) ++
        [resolveStepSpec dexKey mktKey, claimStepSpec dexKey mktKey winKey])) c c5 :=
    .cons hStep1 (.cons hStep2 (hTr3.append hTr45))
  have hD5Fin : Dex.readBytes d5.data = { Dex.readBytes hL.d.data with
      totalResidual := (Dex.readBytes hL.d.data).totalResidual -
        balancedHaircutPay (LW.posPnl + winGain LW M1) M3
      totalCapital := (Dex.readBytes hL.d.data).totalCapital +
        balancedHaircutPay (LW.posPnl + winGain LW M1) M3 } := by
    rw [rd5, hD3Eq, rm3, hPnlW2]
  have hM5Fin : Market.readBytes m5.data =
      { { M3 with status := STATUS_RESOLVED
                  resolvedNum := min M3.realizedPool M3.totalPosPnl
                  resolvedDen := M3.totalPosPnl, insFronted := 0 } with
        realizedPool := M3.realizedPool - balancedHaircutPay (LW.posPnl + winGain LW M1) M3
        totalPosPnl := M3.totalPosPnl - (LW.posPnl + winGain LW M1) } := by
    rw [rm5, rm3, hPnlW2]
  have hH5Fin : PortfolioHeader.readBytes fW5.data =
      { clearNonLosingH (PortfolioHeader.readBytes fW.data) LW with
        capital := (clearNonLosingH (PortfolioHeader.readBytes fW.data) LW).capital +
          balancedHaircutPay (LW.posPnl + winGain LW M1) M3 } := by
    rw [rh5, rh2, rm3, hPnlW2]
    rfl
  have hL5Fin : portfolioLayout.readSlotBytes fW5.data idxW.toNat = zeroLeg := by
    rw [rl5, (congrArg Leg.lockedMm hSlotW2).trans hF.2.2.2.2.2.2]
    rfl
  exact ⟨c5, d5, m5, fW5, hSeq, hSeq.toAT, hd5, hm5, hfW5, hD5Fin, hM5Fin, hRes5, hH5Fin, hL5Fin⟩

#print axioms permissionless_balanced_bankrupt_loser_haircut_seq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBalancedHaircut."

end Percolator.Verify.TypedBalancedHaircut
