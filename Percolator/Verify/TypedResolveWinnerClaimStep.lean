import Percolator.Verify.TypedResolveWinnerHaircut
import Percolator.Verify.TypedResolveWinnerMath

/-!
# Compiled Op 17 (`ClaimResolved`) Single-Step Payout Effect (Issue #166)

Proves `compiled_claimResolved_payout_effect`: exact committed post-state effect of compiled
Op 17 (`Core.TradeAndLiqOps.handleClaimResolved`), including exact `resolvedPayout`, exact
`capital` credit, `totalPosPnl` decrement, and preservation of `status = STATUS_RESOLVED`,
`resolvedNum`, `resolvedDen`, and `insFronted = 0`.
-/

namespace Percolator.Verify.TypedResolveWinnerClaimStep

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveWinnerHaircut Percolator.Verify.TypedResolveWinnerMath
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.TypedTradeAndLiqSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitFrame

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

private theorem claim_tail_effect {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {s1 t : SvmState} {pay pp : UInt64}
    (hSt : (Market.read s1 m).status = STATUS_RESOLVED)
    (hFr0 : (Market.read s1 m).insFronted = 0)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m : SolanaM Unit) s1 = .ok () t) :
    (PortfolioHeader.read t p).capital = (PortfolioHeader.read s1 p).capital + pay ∧
    (PortfolioHeader.read t p).capital.toNat = (PortfolioHeader.read s1 p).capital.toNat + pay.toNat ∧
    (Market.read t m).status = STATUS_RESOLVED ∧
    (Market.read t m).resolvedNum = (Market.read s1 m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s1 m).resolvedDen ∧
    (Market.read t m).totalPosPnl.toNat + pp.toNat = (Market.read s1 m).totalPosPnl.toNat ∧
    (Market.read t m).insFronted = 0 ∧
    (Market.read t m).marketId = (Market.read s1 m).marketId := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s1 s1 d m p (legPtrAt p idx) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    obtain ⟨_, sF, hFree, hSw⟩ := (bind_ok_iff ..).mp h
    have hFr := freeLegIfEmpty_pres pf hi hFree
    have hStF : (Market.read sF m).status = STATUS_RESOLVED := by
      rw [hFr.2.1, c.rm]
      exact hSt
    have hFrF : (Market.read sF m).insFronted = 0 := by
      rw [hFr.2.1, c.rm]
      exact hFr0
    have hSwF := compiled_sweep_resolved_fields pf hStF hFrF hSw
    have hHSw : PortfolioHeader.read t p = PortfolioHeader.read sF p :=
      PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) (sweepResolvedDust_frame pf hSw)
        (fun x hx hIn =>
          let hxp : inSpan p PflOff.size x :=
            ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
          hIn.elim
            (fun hD => not_inSpan_of_spansDisjoint pf.dp hxp (inFieldSpans_inSpan pf.vd (by decide) hD))
            (fun hM => not_inSpan_of_spansDisjoint pf.mp hxp (inFieldSpans_inSpan pf.vm (by decide) hM)))
    have hCapNat : (PortfolioHeader.read t p).capital.toNat =
        (PortfolioHeader.read s1 p).capital.toNat + pay.toNat := by
      rw [hHSw, hFr.2.2.1, c.rh]
      try dsimp only
      first
        | exact u64_add_toNat (by assumption)
        | (simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at *
           omega)
    have hCapEq : (PortfolioHeader.read t p).capital = (PortfolioHeader.read s1 p).capital + pay := by
      apply UInt64.toNat_inj.mp
      rw [hCapNat, UInt64.toNat_add, Nat.mod_eq_of_lt (hCapNat ▸ (PortfolioHeader.read t p).capital.toNat_lt)]
    have hTotNat : (Market.read t m).totalPosPnl.toNat + pp.toNat = (Market.read s1 m).totalPosPnl.toNat := by
      rw [hSwF.2.2.1, hFr.2.1, c.rm]
      try dsimp only
      try rw [u64_sub_toNat (by assumption)]
      simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at *
      omega
    exact ⟨hCapEq, hCapNat, hSwF.2.2.2.1, hSwF.1.trans (by rw [hFr.2.1, c.rm]),
      hSwF.2.1.trans (by rw [hFr.2.1, c.rm]), hTotNat, hSwF.2.2.2.2.1,
      hSwF.2.2.2.2.2.trans (by rw [hFr.2.1, c.rm])⟩

/-- Exact single-step effect of compiled Op 17 (`handleClaimResolved`) on committed `AccountDb`:
computes exact `resolvedPayout`, credits `capital` by `pay`, decrements `totalPosPnl` by `posPnl`,
and preserves `status = STATUS_RESOLVED`, `resolvedNum`, `resolvedDen`, and `insFronted = 0`. -/
theorem compiled_claimResolved_payout_effect {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t)
    (hFr0 : ∀ m, c.accts (metas.getD 1 ⟨Pubkey.zero, false⟩).key = some m → (mktOf m).insFronted = 0) :
    ∃ (u : DMPCtx c metas signers ix w.progId) (mPost pPost : ChainAcct)
      (idx : UInt64) (pay : UInt64),
      idx.toNat < 8 ∧
      AbstractResolveDebtBase.findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat ∧
      (commitTx c metas signers t).accts (u.b.key 1) = some mPost ∧
      (commitTx c metas signers t).accts (u.b.key 2) = some pPost ∧
      let posPnl := (legOf u.oP idx.toNat).posPnl
      (mktOf u.oM).status = STATUS_RESOLVED ∧
      pay.toNat = resolvedPayout (mktOf u.oM) (legOf u.oP idx.toNat) ∧
      (pflOf pPost).capital = (pflOf u.oP).capital + pay ∧
      (pflOf pPost).capital.toNat = (pflOf u.oP).capital.toNat + pay.toNat ∧
      (mktOf mPost).status = STATUS_RESOLVED ∧
      (mktOf mPost).resolvedNum = (mktOf u.oM).resolvedNum ∧
      (mktOf mPost).resolvedDen = (mktOf u.oM).resolvedDen ∧
      (mktOf mPost).totalPosPnl.toNat + posPnl.toNat = (mktOf u.oM).totalPosPnl.toNat ∧
      (mktOf mPost).insFronted = 0 ∧
      (mktOf mPost).marketId = (mktOf u.oM).marketId := by
  have runCpi : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId (defaultCpiHandler)) = .ok () t := run
  obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds runCpi
  have frame := cert.1.weaken (fun _ => dmp_foot_dirty u)
  obtain ⟨mPost, hmPost, -, -, -, hReadM⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  obtain ⟨pPost, hpPost, -, -, -, hReadP, -, -⟩ := portfolioLayout.readBytes_commitTx u.b rfl frame
    (u.hnd 2) u.hP (u.szP ▸ Nat.le_refl _) u.wP
  have hFrPre : (mktOf u.oM).insFronted = 0 := by
    have hK : (metas.getD 1 ⟨Pubkey.zero, false⟩).key = u.b.key 1 := by
      have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) u.b.hLen
      simp [List.getD, h1, TxSlotBundle.key, TxSlotBundle.accMeta]
    exact hFr0 u.oM (hK.symm ▸ u.hM)
  have hLegPre : ∀ j < 8, Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    intro j hj
    have oldP := dmp_acct_eq u.b u.hP
    have hSzLe : portfolioLayout.totalSize.toNat ≤ (u.b.acct 2).data.size := by
      rw [oldP, u.szP]
      exact Nat.le_refl _
    have hR := (portfolioLayout.readBytes_pre u.b (u.hnd 2) hSzLe).2.1 j hj
    rw [oldP] at hR
    exact hR.symm
  have hRun := run
  unfold Core.TradeAndLiqOps.handleClaimResolved at hRun
  obtain ⟨⟨_, _, _, _, _⟩, _, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, _, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix defaultCpiHandler bounds hParse hChk hR1 hR2
  generalize hs0 : serializeTx c metas signers ix w.progId = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, -⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  have hStPre : (Market.read u.b.sPre (u.b.dataPtr 1)).status = STATUS_RESOLVED := by assumption
  have hMktPre : mktOf u.oM = Market.read u.b.sPre (u.b.dataPtr 1) := u.rdM
  have hPflPre : pflOf u.oP = PortfolioHeader.read u.b.sPre (u.b.dataPtr 2) := u.rdP
  have hMktPost : mktOf mPost = Market.read t (u.b.dataPtr 1) := hReadM
  have hPflPost : pflOf pPost = PortfolioHeader.read t (u.b.dataPtr 2) := hReadP
  have hFrPreS : (Market.read u.b.sPre (u.b.dataPtr 1)).insFronted = 0 := by
    rw [← hMktPre]
    exact hFrPre
  have hLegIdx : Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx) = legOf u.oP idx.toNat := by
    simpa only [UInt64.ofNat_toNat] using hLegPre idx.toNat hi
  have hFindIdx : AbstractResolveDebtBase.findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat := by
    rw [hMktPre]
    exact AbstractResolveDebtKernels.findLegLoop_eq_findLegIdx hFind hi hLegPre
  rcases dmp_ifRun h with ⟨hZ, h⟩ | ⟨hNz, h⟩
  · obtain ⟨_, _, hPure, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
    obtain ⟨hCapEq, hCapNat, hStPost, hNumPost, hDenPost, hTotPost, hFrPost, hMidPost⟩ :=
      claim_tail_effect u.pf hi hStPre hFrPreS h
    have hPay0 : (0 : UInt64).toNat = resolvedPayout (mktOf u.oM) (legOf u.oP idx.toNat) := by
      rcases (Bool.or_eq_true ..).mp hZ with hD | hP
      · have hD0 : (mktOf u.oM).resolvedDen = 0 := by
          rw [hMktPre]
          exact beq_iff_eq.mp hD
        simp [resolvedPayout, hD0]
      · have hP0 : (legOf u.oP idx.toNat).posPnl = 0 := by
          rw [← hLegIdx]
          exact beq_iff_eq.mp hP
        simp [resolvedPayout, hP0]
    refine ⟨u, mPost, pPost, idx, 0, hi, hFindIdx, hmPost, hpPost,
      by rw [hMktPre, hStPre], hPay0,
      by rw [hPflPost, hCapEq, hPflPre],
      by rw [hPflPost, hCapNat, hPflPre],
      by rw [hMktPost, hStPost],
      by rw [hMktPost, hNumPost, hMktPre],
      by rw [hMktPost, hDenPost, hMktPre],
      by
        rw [hMktPost, hMktPre, ← hLegIdx]
        exact hTotPost,
      by rw [hMktPost, hFrPost],
      by rw [hMktPost, hMidPost, hMktPre]⟩
  · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff ..).mp h
    have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId
      defaultCpiHandler (k := 8) (by omega)
    have hM := mulDiv64_step hSp hPay
    have hMEq : Market.read st (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
      Market.read_eq_of_memStackOr u.pf.vm hM.2.2.2.1 (fun _ _ f => f)
    have hHEq : PortfolioHeader.read st (u.b.dataPtr 2) = PortfolioHeader.read u.b.sPre (u.b.dataPtr 2) :=
      PortfolioHeader.read_eq_of_memStackOr (u.pf.vp.mono (by decide)) hM.2.2.2.1 (fun _ _ f => f)
    obtain ⟨hCapEq, hCapNat, hStPost, hNumPost, hDenPost, hTotPost, hFrPost, hMidPost⟩ :=
      claim_tail_effect u.pf hi (hMEq.symm ▸ hStPre) (hMEq.symm ▸ hFrPreS) h
    have hPayEq : pay.toNat = resolvedPayout (mktOf u.oM) (legOf u.oP idx.toNat) := by
      rw [hMktPre, ← hLegIdx]
      exact hM.2.1
    refine ⟨u, mPost, pPost, idx, pay, hi, hFindIdx, hmPost, hpPost,
      by rw [hMktPre, hStPre], hPayEq,
      by rw [hPflPost, hCapEq, hHEq, hPflPre],
      by rw [hPflPost, hCapNat, hHEq, hPflPre],
      by rw [hMktPost, hStPost],
      by rw [hMktPost, hNumPost, hMEq, hMktPre],
      by rw [hMktPost, hDenPost, hMEq, hMktPre],
      by
        rw [hMktPost, hMktPre, ← hLegIdx, ← hMEq]
        exact hTotPost,
      by rw [hMktPost, hFrPost],
      by rw [hMktPost, hMidPost, hMEq, hMktPre]⟩

end Percolator.Verify.TypedResolveWinnerClaimStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerClaimStep."
