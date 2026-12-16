import Percolator.Verify.AbstractResolveWinnerHaircut
import Percolator.Verify.AbstractResolveWinnerMath

/-!
# Compiled Op 17 (`ClaimResolved`) Single-Step Payout Effect (Issue #166)

Proves `compiled_claimResolved_payout_effect`: exact committed post-state effect of compiled
Op 17 (`Core.TradeAndLiqOps.handleClaimResolved`), including exact `resolvedPayout`, exact
`capital` credit, `totalPosPnl` decrement, and preservation of `status = STATUS_RESOLVED`,
`resolvedNum`, `resolvedDen`, and `insFronted = 0`.
-/

namespace Percolator.Verify.AbstractResolveWinnerClaimStep

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractResolveFrontedDebt
open Percolator.Verify.AbstractResolveWinnerHaircut Percolator.Verify.AbstractResolveWinnerMath
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractTradeAndLiqSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitFrame
open Percolator.Verify.AbstractExactCoreSpecClaimResolved Percolator.Verify.AbstractExactCoreSpecRefreshLeg
open Percolator.Verify.AbstractResolveDebtBase

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

/-- The second account meta of a transaction is the key of slot 1 of any slot bundle over it. -/
theorem getD_key_one {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (h : 1 < n) :
    (metas.getD 1 ⟨Pubkey.zero, false⟩).key = b.key ⟨1, h⟩ := by
  have h1 : 1 < metas.length := Nat.lt_of_lt_of_le h b.hLen
  simp [List.getD, h1, TxSlotBundle.key, TxSlotBundle.accMeta]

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
  obtain ⟨u, idx, pay, sC, r⟩ := handleClaimResolved_run (hCpi := defaultCpiHandler) w bounds run
  have pf := u.pf
  have hi := r.hi
  obtain ⟨-, hMktC, hHdrC, -, hLegsC⟩ := pre_reads u r.stack
  obtain ⟨sA, sF, cA, free, sweep⟩ := r.body
  have frame := r.cert.1.weaken (fun _ => dmp_foot_dirty u)
  obtain ⟨mPost, hmPost, -, -, -, hReadM⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  obtain ⟨pPost, hpPost, -, -, -, hReadP, -, -⟩ := portfolioLayout.readBytes_commitTx u.b rfl frame
    (u.hnd 2) u.hP (u.szP ▸ Nat.le_refl _) u.wP
  have hMktPre : mktOf u.oM = Market.read sC (u.b.dataPtr 1) := u.rdM.trans hMktC.symm
  have hPflPre : pflOf u.oP = PortfolioHeader.read sC (u.b.dataPtr 2) := u.rdP.trans hHdrC.symm
  have hLegIdx : legOf u.oP idx.toNat = Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) := by
    simpa only [UInt64.ofNat_toNat] using (hLegsC idx.toNat hi).symm
  have hFrPre : (Market.read sC (u.b.dataPtr 1)).insFronted = 0 :=
    hMktPre ▸ hFr0 u.oM ((getD_key_one u.b (by decide)).symm ▸ u.hM)
  have hFree := freeLegIfEmpty_pres pf hi free
  have eM : Market.read sF (u.b.dataPtr 1) = _ := hFree.2.1.trans cA.rm
  obtain ⟨hNum, hDen, hTot, hSt, hFr, hMid⟩ := compiled_sweep_resolved_fields pf
    (eM ▸ r.status) (eM ▸ hFrPre) sweep
  have eH : PortfolioHeader.read t (u.b.dataPtr 2) = _ :=
    (sweepResolvedDust_id pf sweep).2.1.trans (hFree.2.2.1.trans cA.rh)
  rw [eM] at hNum hDen hTot hMid
  have hFind : findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat := by
    rw [show mktOf u.oM = _ from u.rdM, ← (pre_reads (hCpi := defaultCpiHandler) u (MemStackOr.refl _ _)).2.1]
    exact AbstractResolveDebtKernels.findLegLoop_eq_findLegIdx r.find hi
      (pre_reads u (MemStackOr.refl _ _)).2.2.2.2
  refine ⟨u, mPost, pPost, idx, pay, hi, hFind, hmPost, hpPost, ?_⟩
  change mktOf mPost = Market.read t (u.b.dataPtr 1) at hReadM
  change pflOf pPost = PortfolioHeader.read t (u.b.dataPtr 2) at hReadP
  dsimp only
  rw [hReadM, hReadP, hMktPre, hPflPre, hLegIdx, eH]
  refine ⟨r.status, ?_, rfl, u64_add_toNat r.guards.2.2.1, hSt, hNum, hDen, ?_, hFr, hMid⟩
  · rcases r.payEq with ⟨hz, rfl⟩ | ⟨-, -, -, hVal⟩
    · dsimp only [preQ] at hz
      rcases hz with h | h
      all_goals simp [resolvedPayout, h]
    · exact hVal
  · rw [hTot]
    exact (congrArg (· + _) (u64_sub_toNat r.guards.2.2.2.2)).trans (Nat.sub_add_cancel r.guards.2.2.2.2)

end Percolator.Verify.AbstractResolveWinnerClaimStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveWinnerClaimStep."
