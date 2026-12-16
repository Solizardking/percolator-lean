import Percolator.Verify.TypedResolveDebtT10
import Percolator.Verify.TypedResolveDebtT1Clear
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtT1` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedResolveDebtT1A TypedResolveDebtT1Clear
open TypedTradeWire1 AbstractMarketSumsT1 AbstractOiLeRawBase AbstractOiLeRawIdK AbstractOiLeRawT1
open AgaveAuto TxCommitFrame Classical
open Percolator.Verify.TypedResolveDebtT10
export Percolator.Verify.TypedResolveDebtT10 (bundle_key_after_stackOnly bundle_ixByte_after_stackOnly
  unpack_dmp_slice probe_debt)
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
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
  obtain ⟨u0, cert⟩ := handleRefreshLeg_cert w bounds run
  change Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold Core.TradeAndLiqOps.handleRefreshLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have hSlice := unpack_dmp_slice bounds u hParse
  have pf := u.pf
  have hs := u.b.sPreCpi_mem hCpi
  have hCertMem : MemStackOr u.b.sPre sPost
      (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :=
    fun x hx => (cert.1 x hx).trans (congrFun hs x)
  have hIdent : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    (dmp_init_id u).trans cert.2.1
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  svm_peel_all h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have hMktC : Market.read sC (u.b.dataPtr 1) = Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm step.1 fun _ _ hF => hF.elim
  have hHdrC : PortfolioHeader.read sC (u.b.dataPtr 2) =
      PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) :=
    PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) step.1 fun _ _ hF => hF.elim
  have hLegsC : ∀ j < 8, Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (Leg.read_eq_of_memStackOr (pf.leg hJ8).vl step.1 fun _ _ hF => hF.elim).trans
      (dmp_read_slot_cpi u hj)
  have hSvmC : ∀ mk, svmPflLegs mk sC (u.b.dataPtr 2) = svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := by
    intro mk
    rw [← dmp_svm_cpi (hCpi := hCpi) u mk]
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8
      exact Leg.read_eq_of_memStackOr (pf.leg hJ8).vl step.1 fun _ _ hF => hF.elim)
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := o10_first hFirst hi
  obtain ⟨_, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqMk, hEqRm⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hRm
  subst sRm
  have hLegMk : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hEqMk.trans (bundle_key_after_stackOnly 1 (u.hnd 1) step.1)
  have hFindIdx : findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat := by
    have hMid : (Market.read sC (u.b.dataPtr 1)).marketId = (mktOf u.oM).marketId := by
      rw [hMktC, dmp_mkt_mem hs _, ← u.rdM]
      rfl
    exact findLegLoop_eq_findLegIdx (by
      rw [← hMid]
      exact find) hi hLegsC
  have hRecUnc : ∀ mk, recUncoveredDebt stRec mk = 0 := fun _ => rfl
  have hSzIx : slice.len.toNat = ix.size := by
    rw [hSlice]
    exact Nat.mod_eq_of_lt (by
      have := u.b.hB.2.2
      omega)
  have hOptRun : ∀ (k : UInt8 → SolanaM Unit),
      (if slice.len >= 2 then loadU8 slice.ptr 1 >>= k else pure 0 >>= k) sC = .ok () sPost →
      k (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) sC = .ok () sPost := by
    intro k hK
    rcases dmp_ifRun hK with ⟨hGe, hK⟩ | ⟨hLt, hK⟩
    · have h2 : 2 ≤ ix.size := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hSzIx] at hGe
        exact hGe
      obtain ⟨f, sO, hL, hK⟩ := (bind_ok_iff ..).mp hK
      obtain ⟨hF, hSO⟩ := (loadU8_ok_iff ..).mp hL
      subst sO
      subst f
      have hByte : sC.mem (slice.ptr + 1) = byteArrayRead ix 1 := by
        rw [hSlice]
        exact bundle_ixByte_after_stackOnly 1 (by omega) step.1
      change k (sC.mem (slice.ptr + 1)) sC = .ok () sPost at hK
      rw [hByte] at hK
      simp only [h2, ↓reduceIte]
      exact hK
    · have h2 : ¬ 2 ≤ ix.size := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hSzIx] at hLt
        exact hLt
      obtain ⟨f, sO, hP, hK⟩ := (bind_ok_iff ..).mp hK
      obtain ⟨hF, hSO⟩ := (pure_ok_iff ..).mp hP
      subst sO
      subst f
      simp only [h2, ↓reduceIte]
      exact hK
  have h := hOptRun _ h
  rcases dmp_ifRun h with ⟨hProbe, h⟩ | ⟨_, h⟩
  · have hOptNe0 : ((if 2 ≤ ix.size then byteArrayRead ix 1 else 0) == 0) = false := by
      have h2 : (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 2 := eq_of_beq hProbe
      rw [h2]
      decide
    have hRecZero : ∀ mk, recSatDebt stRec mk = 0 := by
      intro mk
      simp [stRec, recSatDebt, hOptNe0]
    have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
        (fun mk => if mk = u.b.key 1 then U mk + 0 else U mk) := by
      funext mk
      rw [hRecUnc mk, hRecZero mk]
      split
      all_goals omega
    rw [hUeq]
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals
      svm_peel_step h
      obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
      svm_peel_all h
      have hWfC : ∀ j < 8,
          let l := Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
          (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
          (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
          (l.active ≠ 0 → l.market = u.b.key 1 ∨
            ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
        intro j hj
        dsimp only
        rw [hLegsC j hj]
        have hw := inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ j hj
        exact ⟨hw.1, hw.2.1, fun ha => Or.inr (hw.2.2 ha)⟩
      have okC := inv.2.2.2 (u.b.key 1) u.oM u.hM ⟨u.ownM, u.szM, u.magM⟩
      have hP1 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
        (inv.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩) u.hP ⟨u.ownP, u.szP, u.magP⟩
      have okPre := mktDebtOk_perm hP1 okC
      change MktDebtOk (Market.readBytes u.oM.data) _ _ at okPre
      rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u), ← hSvmC, ← dmp_mkt_mem hs _, ← hMktC] at okPre
      have hP0 := probe_debt (c := c) (w := w) (mk := u.b.key 1) (u := U (u.b.key 1)) pf hi slot stepM.2.1
        ((storeU8_ok_iff ..).mpr rfl) h okPre hWfC
      refine dmp_debtChainInv (dU := 0) u inv hCertMem hIdent hP0.2.1
        (fun mk' M' hNe => by
          rw [← hSvmC]
          exact hP0.2.2 mk' M' hNe)
        (fun ext ok => by
          rw [Nat.add_zero]
          have okE : MktDebtOk (Market.read sC (u.b.dataPtr 1))
              (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) := by
            rw [hMktC, dmp_mkt_mem hs _, hSvmC]
            exact ok
          exact (probe_debt (c := c) (w := w) (mk := u.b.key 1) (u := U (u.b.key 1)) pf hi slot stepM.2.1
            ((storeU8_ok_iff ..).mpr rfl) h okE hWfC).1)
  · svm_peel_step h
    have hOpt0 : (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 0 := hg
    obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
    have hRecSat : ∀ mk, recSatDebt stRec mk =
        if mk = u.b.key 1 then refreshSatExcess (Market.read sC (u.b.dataPtr 1))
          (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)) else 0 := by
      intro mk
      dsimp only [recSatDebt, stRec]
      have hM1 : metaKeyAt metas 1 = some (u.b.key 1) := metaKeyAt_bundle u.b 1
      have hM2 : metaKeyAt metas 2 = some (u.b.key 2) := metaKeyAt_bundle u.b 2
      rw [hOpt0, hM1, hM2]
      by_cases hEq : mk = u.b.key 1
      · rw [hEq]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        dsimp only [acctPairDebt]
        rw [u.hM, u.hP]
        dsimp only [slotSatExcess]
        rw [hFindIdx]
        dsimp only
        have hM : Market.read sC (u.b.dataPtr 1) = mktOf u.oM := by
          rw [hMktC, dmp_mkt_mem hs _, ← u.rdM]
          rfl
        have hL : Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) = legOf u.oP idx.toNat := by
          have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
          simpa only [hOf] using hLegsC idx.toNat hi
        rw [← hL, hLegMk]
        simp only [beq_self_eq_true, ↓reduceIte, hM]
      · have hF : (some (u.b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e).symm)
        simp only [hEq, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
        (fun mk => if mk = u.b.key 1 then
          U mk + refreshSatExcess (Market.read sC (u.b.dataPtr 1))
            (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)) else U mk) := by
      funext mk
      rw [hRecUnc mk, hRecSat mk]
      split
      all_goals omega
    rw [hUeq]
    have hValidSide : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_LONG ∨
        (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_SHORT ∨
        (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_FLAT := by
      have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
      have hE := hLegsC idx.toNat hi
      rw [hOf] at hE
      rw [hE]
      exact (inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ idx.toNat hi).1
    obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := freeLegIfEmpty_debt pf hi free
    refine dmp_debtChainInv
      (dU := refreshSatExcess (Market.read sC (u.b.dataPtr 1)) (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)))
      u inv hCertMem hIdent ?_ ?_ (fun ext ok => ?_)
    · have okC := (inv.2.2.2 (u.b.key 1) u.oM u.hM ⟨u.ownM, u.szM, u.magM⟩)
      have hP1 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
        (inv.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩) u.hP ⟨u.ownP, u.szP, u.magP⟩
      have okPre := mktDebtOk_perm hP1 okC
      change MktDebtOk (Market.readBytes u.oM.data) _ _ at okPre
      rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u), ← hSvmC, ← dmp_mkt_mem hs _, ← hMktC] at okPre
      obtain ⟨_, _, _, _, hLegPos, _, hOthS, _⟩ :=
        settle_svmPflLegs_step pf hi sr hAct hLegMk hValidSide settle okPre
      intro j hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj
      by_cases hji : UInt64.ofNat j = idx
      · dsimp only
        rw [hji]
        rcases hLegF with hEq | ⟨hZ, _, _⟩
        · rw [hEq, hLegPos.1, hLegPos.2.1, hLegPos.2.2.2.1, hLegPos.2.2.2.2]
          have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
          have hW := inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ idx.toNat hi
          have hE := hLegsC idx.toNat hi
          rw [hOf] at hE
          rw [hE]
          exact ⟨hW.1, hW.2.1, fun ha => Or.inr (hW.2.2 ha)⟩
        · rw [hZ]
          exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => absurd rfl ha⟩
      · dsimp only
        rw [hOthF (UInt64.ofNat j) hJ8 hji, hOthS (UInt64.ofNat j) hJ8 hji, hLegsC j hj]
        have hW := inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ j hj
        exact ⟨hW.1, hW.2.1, fun ha => Or.inr (hW.2.2 ha)⟩
    · intro mk' M' hNe
      have okC := (inv.2.2.2 (u.b.key 1) u.oM u.hM ⟨u.ownM, u.szM, u.magM⟩)
      have hP1 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
        (inv.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩) u.hP ⟨u.ownP, u.szP, u.magP⟩
      have okPre := mktDebtOk_perm hP1 okC
      change MktDebtOk (Market.readBytes u.oM.data) _ _ at okPre
      rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u), ← hSvmC, ← dmp_mkt_mem hs _, ← hMktC] at okPre
      obtain ⟨_, _, _, _, _, _, _, hOtherS⟩ :=
        settle_svmPflLegs_step pf hi sr hAct hLegMk hValidSide settle okPre
      rw [← hSvmC, ← hOtherS mk' hNe]
      exact hSumsF mk' M'
    · have okC : MktDebtOk (Market.read sC (u.b.dataPtr 1))
          (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) := by
        rw [hMktC, dmp_mkt_mem hs _, hSvmC]
        exact ok
      obtain ⟨_, hOkMid, _, _, _, _, _, _⟩ :=
        settle_svmPflLegs_step pf hi sr hAct hLegMk hValidSide settle okC
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOkMid
      rw [hMF]
      apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkMid
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read mid (u.b.dataPtr 1))).1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read mid (u.b.dataPtr 1))).2.1
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read mid (u.b.dataPtr 1))).2.2.1
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) (hSumsF (u.b.key 1) (Market.read mid (u.b.dataPtr 1))).2.2.2

#print axioms refreshLeg_preserves_debtChainInv

end Percolator.Verify.TypedResolveDebtT1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT1."
