import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.AbstractResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-!
# Op 10 (`refreshLeg`) preserves `DebtChainInv` (Issues #158, #171)

Derived from the one-time handler factorization `handleRefreshLeg_run` and the exact settle spec
(through `AbstractResolveDebtSlot`): no handler or kernel byte-stepping here.
-/
namespace Percolator.Verify.AbstractResolveDebtRefresh
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtKernels AbstractResolveDebtLegOps AbstractResolveDebtDmp
open AbstractTradeWire1 AbstractExactCoreSpecRefreshLeg AbstractResolveDebtSlot Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

/-- Op 10 (`refreshLeg`) preserves `DebtChainInv` with exact deterministic `recSatDebt`. -/
theorem refreshLeg_preserves_debtChainInv (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.refreshLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live .refreshLeg, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  obtain ⟨u, idx, slot, sC, r⟩ := handleRefreshLeg_run w bounds run
  have pf := u.pf
  have hi := r.hi
  have hs := u.b.sPreCpi_mem hCpi
  obtain ⟨-, hMktC, -, hLegC, hLegsC⟩ := pre_reads u r.stack
  have hCertMem : MemStackOr u.b.sPre sPost
      (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :=
    fun x hx => (r.cert.1 x hx).trans (congrFun hs x)
  have hIdent : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    (dmp_init_id u).trans r.cert.2.1
  have hSvmC : ∀ mk, svmPflLegs mk sC (u.b.dataPtr 2) = svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := fun mk => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLegC _ (Specs.ofNat_lt8 (List.mem_range.mp hj)))
  have hPfl : IsPflAcct w.progId u.oP := ⟨u.ownP, u.szP, u.magP⟩
  have hMkt : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
  have hMC : Market.read sC (u.b.dataPtr 1) = mktOf u.oM := hMktC.trans u.rdM.symm
  have hLidx : Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) = legOf u.oP idx.toNat := by
    simpa only [UInt64.ofNat_toNat] using hLegsC idx.toNat hi
  have hFindIdx : findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat :=
    findLegLoop_eq_findLegIdx (hMC ▸ r.find) hi hLegsC
  have hWfC : ∀ j < 8,
      let l := Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = u.b.key 1 ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
    intro j hj
    dsimp only
    rw [hLegsC j hj]
    have hw := inv.2.2.1 (u.b.key 2) u.oP u.hP hPfl j hj
    exact ⟨hw.1, hw.2.1, fun ha => Or.inr (hw.2.2 ha)⟩
  have toC {ext : List Leg} (ok : MktDebtOk (Market.read u.b.sPre (u.b.dataPtr 1))
      (svmPflLegs (u.b.key 1) u.b.sPre (u.b.dataPtr 2) ++ ext) (U (u.b.key 1))) :
      MktDebtOk (Market.read sC (u.b.dataPtr 1)) (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext)
        (U (u.b.key 1)) := by
    rw [hMktC, hSvmC]
    exact ok
  have okPre := toC (by
    have h1 := mktDebtOk_perm (progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
      (inv.2.1 (u.b.key 2) u.oP u.hP hPfl) u.hP hPfl) (inv.2.2.2 (u.b.key 1) u.oM u.hM hMkt)
    change MktDebtOk (Market.readBytes u.oM.data) _ _ at h1
    rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u)] at h1
    exact h1)
  have hRecUnc : ∀ mk, recUncoveredDebt stRec mk = 0 := fun _ => rfl
  have hM1 : metaKeyAt metas 1 = some (u.b.key 1) := metaKeyAt_bundle u.b 1
  have hM2 : metaKeyAt metas 2 = some (u.b.key 2) := metaKeyAt_bundle u.b 2
  rcases r.body with ⟨hOpt, sM, s5, hmem, h1, h2⟩ | ⟨hOpt, rr, sMid, settle, free⟩
  · have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
        (fun mk => if mk = u.b.key 1 then U mk + 0 else U mk) := by
      funext mk
      have hz : recSatDebt stRec mk = 0 := by
        unfold optFlagOf at hOpt
        simp [stRec, recSatDebt, hOpt]
      rw [hRecUnc mk, hz]
      split
      all_goals omega
    rw [hUeq]
    have hP0 := AbstractResolveDebtSlot.probe_debt (c := c) (w := w) (mk := u.b.key 1) (u := U (u.b.key 1))
      pf hi slot hmem h1 h2 okPre hWfC
    refine dmp_debtChainInv (dU := 0) u inv hCertMem hIdent hP0.2.1
      (fun mk' M' hNe => by
        rw [← hSvmC]
        exact hP0.2.2 mk' M' hNe)
      (fun ext ok => by
        rw [Nat.add_zero]
        exact (AbstractResolveDebtSlot.probe_debt (c := c) (w := w) (mk := u.b.key 1) (u := U (u.b.key 1))
          pf hi slot hmem h1 h2 (toC ok) hWfC).1)
  · have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
        (fun mk => if mk = u.b.key 1 then
          U mk + refreshSatExcess (Market.read sC (u.b.dataPtr 1))
            (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)) else U mk) := by
      funext mk
      have hz : recSatDebt stRec mk = if mk = u.b.key 1 then
          refreshSatExcess (Market.read sC (u.b.dataPtr 1)) (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx))
          else 0 := by
        unfold optFlagOf at hOpt
        dsimp only [recSatDebt, stRec]
        rw [hOpt, hM1, hM2]
        by_cases hEq : mk = u.b.key 1
        · rw [hEq]
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          dsimp only [acctPairDebt]
          rw [u.hM, u.hP]
          dsimp only [slotSatExcess]
          rw [hFindIdx]
          dsimp only
          rw [← hLidx, r.market]
          simp only [beq_self_eq_true, ↓reduceIte, hMC]
        · have hF : (some (u.b.key 1) == some mk) = false :=
            beq_false_of_ne (fun e => hEq (Option.some.inj e).symm)
          simp only [hEq, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [hRecUnc mk, hz]
      split
      all_goals omega
    rw [hUeq]
    have hValidSide := (hWfC idx.toNat hi).1
    simp only [UInt64.ofNat_toNat] at hValidSide
    obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := AbstractResolveDebtSlot.freeLegIfEmpty_debt pf hi free
    have step {ext : List Leg} (ok : MktDebtOk (Market.read sC (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext) (U (u.b.key 1))) :=
      AbstractResolveDebtSlot.settle_svmPflLegs_step pf hi r.room r.active r.market hValidSide settle ok
    obtain ⟨-, -, -, -, hLegPos, -, hOthS, hOtherS⟩ := step okPre
    refine dmp_debtChainInv
      (dU := refreshSatExcess (Market.read sC (u.b.dataPtr 1)) (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)))
      u inv hCertMem hIdent (fun j hj => ?_) (fun mk' M' hNe => ?_) (fun ext ok => ?_)
    · have hJ8 := Specs.ofNat_lt8 hj
      have hW := hWfC j hj
      dsimp only at hW ⊢
      by_cases hji : UInt64.ofNat j = idx
      · rw [hji] at hW ⊢
        rcases hLegF with hEq | ⟨hZ, -, -⟩
        · rw [hEq, hLegPos.1, hLegPos.2.1, hLegPos.2.2.2.1, hLegPos.2.2.2.2]
          exact hW
        · rw [hZ]
          exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => absurd rfl ha⟩
      · rw [hOthF _ hJ8 hji, hOthS _ hJ8 hji]
        exact hW
    · rw [← hSvmC, ← hOtherS mk' hNe]
      exact hSumsF mk' M'
    · obtain ⟨-, hOkMid, -⟩ := step (toC ok)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOkMid
      rw [hMF]
      apply AbstractResolveDebtSlot.mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkMid
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read sMid (u.b.dataPtr 1))).1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read sMid (u.b.dataPtr 1))).2.1
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read sMid (u.b.dataPtr 1))).2.2.1
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read sMid (u.b.dataPtr 1))).2.2.2

end Percolator.Verify.AbstractResolveDebtRefresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtRefresh."
