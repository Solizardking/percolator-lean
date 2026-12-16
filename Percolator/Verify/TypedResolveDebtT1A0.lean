import Percolator.Verify.TypedResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtT1A` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT1A0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedTradeWire1 AbstractMarketSumsT1
open AbstractOiLeRawBase AbstractOiLeRawIdK AgaveAuto TxCommitFrame Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

theorem stageResidual_fields (a c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageResidual a c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageResidual a c D M).2.status = M.status ∧
    (TypedDustRouting.stageResidual a c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageResidual
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem stageOrphanIns_fields (a c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanIns a c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageOrphanIns a c D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanIns a c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageOrphanIns
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem stageOrphanBuf_fields (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.stageOrphanBuf a b c D M).2.totalPosPnl = M.totalPosPnl ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.status = M.status ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2.resolvedDen = M.resolvedDen := by
  unfold TypedDustRouting.stageOrphanBuf
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem dustSweep_fields (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.totalPosPnl = m.totalPosPnl ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.status = m.status ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedDen = m.resolvedDen := by
  unfold TypedDustRouting.dustSweepSpec
  have h1 := stageResidual_fields a c dex m
  have h2 := stageOrphanIns_fields a c (TypedDustRouting.stageResidual a c dex m).1
    (TypedDustRouting.stageResidual a c dex m).2
  have h3 := stageOrphanBuf_fields a b c
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).1
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).2
  exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.1.trans (h2.2.1.trans h1.2.1),
    h3.2.2.trans (h2.2.2.trans h1.2.2)⟩

theorem dmp_leg_mem {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    Leg.read s1 p = Leg.read s2 p := by
  cases s1
  cases s2
  dsimp only at h
  subst h
  rfl

theorem sweep_noop_pos {d m : Ptr} {mid t : SvmState}
    (hPos : (Market.read mid m).totalPosPnl ≠ 0)
    (tail : sweepResolvedDust d m mid = .ok () t) : t = mid := by
  dsimp only [sweepResolvedDust] at tail
  rw [bind_ok_iff] at tail
  rcases tail with ⟨v, s1, hGet, tail⟩
  obtain ⟨rfl, rfl⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
  have hNe : ((Market.read s1 m).totalPosPnl == 0) = false := beq_false_of_ne hPos
  simp only [hNe, Bool.false_eq_true, ↓reduceIte] at tail
  exact ((pure_ok_iff ..).mp tail).2

theorem claim_step_all {d m p i : Ptr} {mk : Pubkey} {ext : List Leg} {u : Nat}
    (pf : PFrame d m p) (hi : i.toNat < 8) {s sA t : SvmState} {D1 : Dex} {M1 : Market}
    {H1 : PortfolioHeader} {L1 : Leg}
    (cA : Ctx s sA d m p (legPtrAt p i) D1 M1 H1 L1)
    (hSt : (Market.read s m).status = STATUS_RESOLVED)
    (hM1 : M1.kLong = (Market.read s m).kLong ∧ M1.kShort = (Market.read s m).kShort ∧
      M1.oiLong = (Market.read s m).oiLong ∧ M1.oiShort = (Market.read s m).oiShort ∧
      M1.rawBasisLong = (Market.read s m).rawBasisLong ∧ M1.rawBasisShort = (Market.read s m).rawBasisShort ∧
      M1.status = STATUS_RESOLVED ∧ M1.resolvedNum = (Market.read s m).resolvedNum ∧
      M1.resolvedDen = (Market.read s m).resolvedDen ∧ M1.insFronted = 0 ∧
      poolNet (Market.read s m) ≤ poolNet M1)
    (hL1 : LegPosFieldsEq (Leg.read s (legPtrAt p i)) L1 ∧ L1.entryK = (Leg.read s (legPtrAt p i)).entryK)
    (hTail : (freeLegIfEmpty p i >>= fun _ => sweepResolvedDust d m) sA = .ok () t)
    (hWfPre : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)))
    (ok : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  obtain ⟨hNumLe, _, hRL0, hRS0⟩ := ok.2.2.1 hSt
  obtain ⟨_, sF, hFree, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := freeLegIfEmpty_debt pf hi hFree
  have hFrSw := TypedTradeWire1.sweepResolvedDust_frame pf hTail
  have hLegsSw : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read sF (legPtrAt p j) := by
    intro j hj
    refine Leg.read_eq_of_memStackOr (pf.leg hj).vl hFrSw fun x hx hw => ?_
    have hp := legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx)
    rcases hw with hD | hM
    · exact not_inSpan_of_spansDisjoint pf.dp hp (inFieldSpans_inSpan pf.vd Dex.fieldSpans_fit hD)
    · exact not_inSpan_of_spansDisjoint pf.mp hp (inFieldSpans_inSpan pf.vm Market.fieldSpans_fit hM)
  have hSvmSw : ∀ mk', svmPflLegs mk' t p = svmPflLegs mk' sF p := by
    intro mk'
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8
      exact hLegsSw (UInt64.ofNat j) hJ8)
  have hSumsA : ∀ mk' M',
      sideRaw SIDE_LONG (svmPflLegs mk' sA p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' sA p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' sA p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' sA p) = unrealShort M' (svmPflLegs mk' s p) := by
    intro mk' M'
    have hP1 := svmPflLegs_perm_split (mk := mk') (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk') (s := sA) (p := p) hi
    have hO := svmOtherLegs_eq (mk := mk') hi fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) cA
    have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
    have hOptEq : ∀ sd, sideRaw sd (optSlotLeg mk' (Leg.read sA (legPtrAt p (UInt64.ofNat i.toNat)))) =
        sideRaw sd (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) := by
      intro sd
      rw [hOf, cA.rl]
      unfold optSlotLeg
      rw [hL1.1.1, hL1.1.2.1]
      split
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil,
          hL1.1.2.2.2.1]
        split
        all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hL1.1.2.2.2.2]
      · rfl
    have hUnEq : ∀ sd k, sideUnreal sd k (optSlotLeg mk' (Leg.read sA (legPtrAt p (UInt64.ofNat i.toNat)))) =
        sideUnreal sd k (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) := by
      intro sd k
      rw [hOf, cA.rl]
      unfold optSlotLeg
      rw [hL1.1.1, hL1.1.2.1]
      split
      · simp only [sideUnreal, List.filter_cons, List.filter_nil, hL1.1.2.2.2.1]
        split
        all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          legUnreal, hL1.1.2.2.2.2, hL1.2]
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, sideRaw_perm hP1, hO]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have e := hOptEq SIDE_LONG
      unfold sideRaw PureChainInvariants.sumBy at e
      rw [e]
    · rw [sideRaw_perm hP2, sideRaw_perm hP1, hO]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have e := hOptEq SIDE_SHORT
      unfold sideRaw PureChainInvariants.sumBy at e
      rw [e]
    · unfold unrealLong
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, hO, sideUnreal_append, sideUnreal_append,
        hUnEq SIDE_LONG M'.kLong.toNat]
    · unfold unrealShort
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, hO, sideUnreal_append, sideUnreal_append,
        hUnEq SIDE_SHORT M'.kShort.toNat]
  have hMktF : Market.read sF m = M1 := hMF.trans cA.rm
  have hOkF : MktDebtOk (Market.read sF m) (svmPflLegs mk sF p ++ ext) u := by
    have hOk1 : MktDebtOk (Market.read s m) (svmPflLegs mk sF p ++ ext) u := by
      apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ ok
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := (hSumsF mk (Market.read s m)).1.trans (hSumsA mk (Market.read s m)).1
        unfold sideRaw PureChainInvariants.sumBy at h1
        rw [h1]
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := (hSumsF mk (Market.read s m)).2.1.trans (hSumsA mk (Market.read s m)).2.1
        unfold sideRaw PureChainInvariants.sumBy at h1
        rw [h1]
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) ((hSumsF mk (Market.read s m)).2.2.1.trans (hSumsA mk (Market.read s m)).2.2.1)
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) ((hSumsF mk (Market.read s m)).2.2.2.trans (hSumsA mk (Market.read s m)).2.2.2)
    rw [hMktF]
    have hDebt1 : FrontedDebtInv M1 (svmPflLegs mk sF p ++ ext) u := by
      have hF0 := frontedDebtInv_iff.mp hOk1.1
      rw [frontedDebtInv_iff]
      unfold debtPotential unrealLong unrealShort at hF0 ⊢
      rw [hM1.1, hM1.2.1]
      have hSc := Int.mul_le_mul_of_nonneg_right hM1.2.2.2.2.2.2.2.2.2.2 (show (0 : Int) ≤ D by decide)
      omega
    refine ⟨hDebt1, Or.inr hM1.2.2.2.2.2.2.2.2.2.1, fun _ =>
      ⟨by
          rw [hM1.2.2.2.2.2.2.2.1, hM1.2.2.2.2.2.2.2.2.1]
          exact hNumLe,
        hM1.2.2.2.2.2.2.2.2.2.1, hM1.2.2.2.2.1.trans hRL0, hM1.2.2.2.2.2.1.trans hRS0⟩,
      fun hs => absurd (hM1.2.2.2.2.2.2.1.symm.trans hs) (by decide), ?_, ?_, ?_, ?_⟩
    · rw [hM1.2.2.1, hM1.2.2.2.2.1]
      exact hOk1.2.2.2.2.1
    · rw [hM1.2.2.2.1, hM1.2.2.2.2.2.1]
      exact hOk1.2.2.2.2.2.1
    · rw [hM1.2.2.2.2.1]
      exact hOk1.2.2.2.2.2.2.1
    · rw [hM1.2.2.2.2.2.1]
      exact hOk1.2.2.2.2.2.2.2
  have hSw := compiled_sweep_num_fronted pf (hMktF ▸ hM1.2.2.2.2.2.2.1) (hMktF ▸ hM1.2.2.2.2.2.2.2.2.2.1) hTail
  have hOiR := AbstractOiLeRawIdK.sweep_oiRaw pf hTail
  have hOkT : MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u := by
    rw [hSvmSw mk]
    by_cases hTot0 : (Market.read sF m).totalPosPnl = 0
    · have hT := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hTot0
          (hMktF ▸ hM1.2.2.2.2.2.2.1) hTail).1.2
      have hDf := dustSweep_fields (decide ((Market.read sF m).insuranceAuth ≠ Pubkey.zero))
        (decide ((Market.read sF m).bufferAuth ≠ Pubkey.zero))
        (decide ((Market.read sF m).rewardRecipient ≠ Pubkey.zero)) (Dex.read sF d) (Market.read sF m)
      have hTotPost : (Market.read t m).totalPosPnl = 0 := by rw [hT, hDf.1, hTot0]
      have hStPost : (Market.read t m).status = STATUS_RESOLVED := by
        rw [hT, hDf.2.1, hMktF]
        exact hM1.2.2.2.2.2.2.1
      have hDenPost : (Market.read t m).resolvedDen = (Market.read sF m).resolvedDen := by
        rw [hT, hDf.2.2]
      have hRLPost : (Market.read t m).rawBasisLong = 0 := hOiR.2.2.1.trans (hMktF ▸ hM1.2.2.2.2.1.trans hRL0)
      have hRSPost : (Market.read t m).rawBasisShort = 0 := hOiR.2.2.2.trans (hMktF ▸ hM1.2.2.2.2.2.1.trans hRS0)
      have hZeroU := zero_raw_unreal (hOiR.2.2.1 ▸ hOkF.2.2.2.2.2.2.1) (hOiR.2.2.2 ▸ hOkF.2.2.2.2.2.2.2)
        hRLPost hRSPost
      have hDebtT : FrontedDebtInv (Market.read t m) (svmPflLegs mk sF p ++ ext) u := by
        unfold FrontedDebtInv
        rw [hZeroU.1, hZeroU.2, hTotPost, hSw.2]
        simp only [UInt64.toNat_zero, Int.natCast_zero, Int.add_zero, Int.zero_mul]
        exact Int.mul_nonneg (by omega) (by decide)
      have hNumPost : (Market.read t m).resolvedNum.toNat ≤ (Market.read t m).resolvedDen.toNat := by
        rw [hSw.1, hDenPost, hMktF, hM1.2.2.2.2.2.2.2.1, hM1.2.2.2.2.2.2.2.2.1]
        exact hNumLe
      refine ⟨hDebtT, Or.inr hSw.2, fun _ => ⟨hNumPost, hSw.2, hRLPost, hRSPost⟩,
        fun hs => absurd (hStPost.symm.trans hs) (by decide),
        ?_, ?_, ?_, ?_⟩
      · rw [hOiR.1, hOiR.2.2.1]
        exact hOkF.2.2.2.2.1
      · rw [hOiR.2.1, hOiR.2.2.2]
        exact hOkF.2.2.2.2.2.1
      · rw [hOiR.2.2.1]
        exact hOkF.2.2.2.2.2.2.1
      · rw [hOiR.2.2.2]
        exact hOkF.2.2.2.2.2.2.2
    · rw [sweep_noop_pos hTot0 hTail]
      exact hOkF
  refine ⟨hOkT, ?_, ?_⟩
  · intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    rw [hLegsSw (UInt64.ofNat j) hJ8]
    by_cases hji : UInt64.ofNat j = i
    · rw [hji]
      rcases hLegF with hEq | ⟨hZ, _, _⟩
      · rw [hEq, cA.rl]
        have hPre := hWfPre j hj
        rw [hji] at hPre
        exact ⟨hL1.1.2.2.2.1 ▸ hPre.1,
          ⟨fun hf => hL1.1.2.2.2.2 ▸ hPre.2.1.mp (hL1.1.2.2.2.1 ▸ hf),
           fun hz => hL1.1.2.2.2.1 ▸ hPre.2.1.mpr (hL1.1.2.2.2.2 ▸ hz)⟩,
          fun hact => hL1.1.2.1 ▸ hPre.2.2 (hL1.1.1 ▸ hact)⟩
      · rw [hZ]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun hact => absurd rfl hact⟩
    · rw [hOthF (UInt64.ofNat j) hJ8 hji, Ctx.other_leg pf hi hJ8 (Ne.symm hji) cA]
      exact hWfPre j hj
  · intro mk' M' _
    rw [hSvmSw mk']
    exact ⟨(hSumsF mk' M').1.trans (hSumsA mk' M').1,
      (hSumsF mk' M').2.1.trans (hSumsA mk' M').2.1,
      (hSumsF mk' M').2.2.1.trans (hSumsA mk' M').2.2.1,
      (hSumsF mk' M').2.2.2.trans (hSumsA mk' M').2.2.2⟩

#print axioms claim_step_all
end Percolator.Verify.TypedResolveDebtT1A0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT1A0."
