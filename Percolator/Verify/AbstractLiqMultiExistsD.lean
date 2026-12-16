import Percolator.Verify.AbstractLiqMultiExistsC
namespace Percolator.Verify.AbstractLiqMultiExistsD
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownTrace AbstractWindDownAndLiveness TypedGeneralLiveness
  AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMultiExistsC
theorem creditDex_zero (D : Dex) (M : Market) : creditDex D M 0 = D := by
  simp [creditDex, AbstractLiqMultiExistsC.minU_zero_left]
theorem ra5 {P1 P2 P3 P4 P5 : Prop} (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5) : P1 ∧ P5 := ⟨h.1, h.2.2.2.2⟩
theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + capDeb.toNat < 2 ^ 64) (hDIns : D.totalInsurance.toNat + capDeb.toNat < 2 ^ 64)
    (hReal : M.realizedPool.toNat + capDeb.toNat < 2 ^ 64) (hDRes : D.totalResidual.toNat + capDeb.toNat < 2 ^ 64) :
    ∃ s', creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditDex D M capDeb) (creditMkt M capDeb) H L := by
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  have hmin : repay.toNat = min capDeb.toNat M.insFronted.toNat := minU_toNat capDeb M.insFronted
  have hrepay : repay.toNat ≤ capDeb.toNat ∧ repay.toNat ≤ M.insFronted.toNat := by omega
  have htoR : toR.toNat = capDeb.toNat - repay.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrepay.1)
  let D1 := { D with totalInsurance := D.totalInsurance + repay }
  let M1 := { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
                     cumRepaid := if repay > 0 then M.cumRepaid + repay else M.cumRepaid }
  obtain ⟨s4, hRepayRun, hsp4, c4⟩ : ∃ s4, (if repay > 0 then (do
        let _ ← Market.sub_insFronted m repay
        let _ ← Market.add_insurance m repay
        let _ ← Dex.add_totalInsurance d repay
        let __do_lift ← Market.get_cumRepaid m
        Market.set_cumRepaid m (__do_lift + repay)) else pure ()) s = .ok () s4 ∧
      s4.stackSp = s.stackSp ∧ Ctx s0 s4 d m p lp D1 M1 H L := by
    by_cases hrp : repay > 0
    · obtain ⟨_, s1, h1, hsp1, c1⟩ := ctx_mkt_sub f c Market.insFrontedOff (by decide) (by decide) repay
        (fld := Market.insFronted) (fun _ => rfl) hrepay.2
        fun _ _ hk => c.rm ▸ ra5 (Market.read_after_sub_insFronted _ _ _ _ _ _ f.vm hk)
      obtain ⟨_, s2, h2, hsp2, c2⟩ := ctx_mkt_add f c1 Market.insuranceOff (by decide) (by decide) repay
        (fld := Market.insurance) (fun _ => rfl) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hIns)
        fun _ _ hk => c1.rm ▸ ra5 (Market.read_after_add_insurance _ _ _ _ _ f.vm hk)
      obtain ⟨_, s3, h3, hsp3, c3⟩ := ctx_dex_add f c2 Dex.totalInsuranceOff (by decide) (by decide) repay
        (fld := Dex.totalInsurance) (fun _ => rfl) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrepay.1 _) hDIns)
        fun _ _ hk => c2.rd ▸ ra5 (Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk)
      obtain ⟨rd4, w4⟩ := Market.read_after_set_cumRepaid m (M.cumRepaid + repay) s3 _ f.vm rfl
      refine ⟨_, ?_, by rw [writeU64_stackSp, hsp3, hsp2, hsp1],
        (c3.wM f (by decide) (by decide) (c3.rm ▸ rd4) w4).cc rfl (by simp [M1, hrp]) rfl rfl⟩
      simp only [hrp, ↓reduceIte]
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step (fieldRun Market.cumRepaid c3.rm) rfl)))
    · have hrpZ : repay = 0 := u64_eq_zero_of_not_pos hrp
      exact ⟨s, by simp [hrp], rfl, c.cc (by simp [D1, hrpZ]) (by simp [M1, hrpZ]) rfl rfl⟩
  obtain ⟨s6, hToRRun, hsp6, c6⟩ : ∃ s6, (if toR > 0 then (do
        let _ ← Market.add_realizedPool m toR
        let _ ← Dex.add_totalResidual d toR
        pure ()) else pure ()) s4 = .ok () s6 ∧
      s6.stackSp = s4.stackSp ∧ Ctx s0 s6 d m p lp (creditDex D M capDeb) (creditMkt M capDeb) H L := by
    by_cases htr : toR > 0
    · obtain ⟨_, s5, h5, hsp5, c5⟩ := ctx_mkt_add f c4 Market.realizedPoolOff (by decide) (by decide) toR
        (fld := Market.realizedPool) (fun _ => rfl) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hReal)
        fun _ _ hk => c4.rm ▸ ra5 (Market.read_after_add_realizedPool _ _ _ _ _ f.vm hk)
      obtain ⟨_, s6, h6, hsp6, c6⟩ := ctx_dex_add f c5 Dex.totalResidualOff (by decide) (by decide) toR
        (fld := Dex.totalResidual) (fun _ => rfl) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) hDRes)
        fun _ _ hk => c5.rd ▸ ra5 (Dex.read_after_add_totalResidual _ _ _ _ _ f.vd hk)
      exact ⟨s6, by
        simp only [htr, ↓reduceIte]
        exact bind_step h5 (bind_step h6 rfl), hsp6.trans hsp5,
        c6.cc (by simp [creditDex, D1, repay, toR]) (by simp [creditMkt, M1, repay, toR]) rfl rfl⟩
    · have htrZ : toR = 0 := u64_eq_zero_of_not_pos htr
      exact ⟨s4, by simp [htr], rfl, c4.cc (by simp [creditDex, D1, repay, htrZ, show capDeb - repay = toR from rfl])
        (by simp [creditMkt, M1, repay, htrZ, show capDeb - repay = toR from rfl]) rfl rfl⟩
  exact ⟨s6, bind_step (fieldRun Market.insFronted c.rm)
    (by simpa only [bind_assoc] using ite_unit_k hRepayRun hToRRun), hsp6.trans hsp4, c6⟩
theorem sync_act_pub {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (hSp : StackRoom s 40) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ s', syncLegMargins m p i curSlot s = .ok () s' :=
  (TypedGeneralLiveness.sync_act pf hi curSlot c hSp hs hr hF).elim fun _ ⟨s', run, _⟩ => ⟨s', run⟩
private theorem floor_run_pub {s : SvmState} {a b d : UInt64} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 :=
  let ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  ⟨t, ((UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)) ▸ run, memStackOr_false_of_stack mem, stack⟩
theorem deriveAdl_run_pub (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · exact ⟨s, by simp [Core.Kernels.deriveAdlU64, wdAdl, stop], MemStackOr.refl _ _, StackStep.refl _ _⟩
  · have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr fun h => stop (Or.inr h)))
    obtain ⟨t, run, mem, st⟩ := floor_run_pub room (fun h => stop (Or.inl h)) (Nat.lt_of_le_of_lt
      (Nat.div_le_of_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ADL_ONE.toNat oi.toNat))
        (Nat.mul_le_mul_right ADL_ONE.toNat le))) ADL_ONE.toNat_lt)
    exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem, st⟩
private theorem oiRed_run_pub (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8) (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  · split
    · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
    · have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
      have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
      obtain ⟨t, run, mem, stack⟩ := floor_run_pub room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
      exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩
theorem close_wd_run_pub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64)
    (hSp : StackRoom s 16) (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s =
        .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run_pub oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi : _ = SvmStep.ok oi s := TypedMultiMarketOutageExit.load_sideSel s m side Market.oiLongOff
    Market.oiShortOff _ _ (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)
  have readRaw : _ = SvmStep.ok raw s := TypedMultiMarketOutageExit.load_sideSel s m side Market.rawBasisLongOff
    Market.rawBasisShortOff _ _ (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisLong f c1 (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp1, c1⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp2, c2⟩ := ctx_set_Market_rawBasisShort f c1 (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp2.trans sp1)
    obtain ⟨_, adl, fw, _⟩ := deriveAdl_run_pub (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c2.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw (bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_))
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post
/-- DEX record after Mode 0 loss settlement (`settleFirewallLoss`). -/
def lossDex (D : Dex) (M : Market) (c capDeb : UInt64) : Dex :=
  let D1 := { D with totalBuffer := D.totalBuffer - c }
  let M1 := { M with buffer := M.buffer - c }
  let D2 := creditDex D1 M1 c
  let M2 := creditMkt M1 c
  let D3 := { D2 with totalCapital := D2.totalCapital - capDeb }
  creditDex D3 M2 capDeb
/-- Market record after Mode 0 loss settlement (`settleFirewallLoss` + status flip on empty buffer). -/
def lossMkt (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) : Market :=
  let M0 := { M with totalPosPnl := M.totalPosPnl - pnlBurned, buffer := M.buffer - c,
                     cumBadDebtPaid := if c > 0 then M.cumBadDebtPaid + c else M.cumBadDebtPaid }
  let M1 := creditMkt M0 c
  let M2 := creditMkt M1 capDeb
  if toWd then { M2 with status := STATUS_WINDDOWN } else M2
theorem lossMkt_margin_fields (M : Market) (pnlBurned c capDeb : UInt64) (toWd : Bool) :
    let M' := lossMkt M pnlBurned c capDeb toWd
    M'.magic = M.magic ∧ M'.marketId = M.marketId ∧ M'.dex = M.dex ∧ M'.markPrice = M.markPrice ∧
    M'.lastOracleSlot = M.lastOracleSlot ∧ M'.maxStaleness = M.maxStaleness ∧ M'.imBps = M.imBps ∧
    M'.mmBps = M.mmBps ∧ M'.liqFeeBps = M.liqFeeBps ∧ M'.minMm = M.minMm ∧ M'.oiLong = M.oiLong ∧
    M'.oiShort = M.oiShort ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧ M'.activeLegs = M.activeLegs ∧
    M'.status = (if toWd then STATUS_WINDDOWN else M.status) := by
  dsimp only [lossMkt, creditMkt]
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem syncFits_transfer {L L' : Leg} {M M' : Market} {H H' : PortfolioHeader} (fits : SyncFits L M H)
    (hSide : L'.side = L.side) (hRaw : L'.rawBasis = L.rawBasis) (hMark : M'.markPrice = M.markPrice)
    (hMin : M'.minMm = M.minMm) (hMmB : M'.mmBps = M.mmBps) (hImB : M'.imBps = M.imBps) (hOiL : M'.oiLong = M.oiLong)
    (hOiS : M'.oiShort = M.oiShort) (hRawL : M'.rawBasisLong = M.rawBasisLong)
    (hRawS : M'.rawBasisShort = M.rawBasisShort)
    (hMmFit : (if H'.totalMm ≥ L'.cachedMm then H'.totalMm - L'.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hImFit : (if H'.totalIm ≥ L'.cachedIm then H'.totalIm - L'.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hLk : L'.lockedMm.toNat ≤ H'.totalLockedMm.toNat) (hCap : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    effNat L' M' = effNat L M ∧ (∀ b, newMarginNat L' M' b = newMarginNat L M b) ∧ SyncFits L' M' H' := by
  have heff : effNat L' M' = effNat L M := by simp [effNat, hSide, hRaw, hOiL, hOiS, hRawL, hRawS]
  have hnew (b : UInt64) : newMarginNat L' M' b = newMarginNat L M b := by
    simp [newMarginNat, heff, hSide, hRaw, hMark, hMin, hOiL, hOiS, hRawL, hRawS]
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, -⟩ := fits
  exact ⟨heff, hnew, by simpa only [heff, hMark] using f1, by simpa only [heff, hMark, hMmB] using f2,
    by simpa only [heff, hMark, hMmB, hSide, hOiL, hOiS, hRawL, hRawS] using f3,
    by simpa only [heff, hMark, hImB] using f4,
    by simpa only [heff, hMark, hImB, hSide, hOiL, hOiS, hRawL, hRawS] using f5,
    by simpa only [hnew, hMmB] using hMmFit, by simpa only [hnew, hImB] using hImFit, hLk, hCap⟩
theorem u64_add_le_of_le {a b c : UInt64} (hbc : b.toNat ≤ c.toNat)
    (hfit : a.toNat + c.toNat < 2 ^ 64) : (a + b).toNat ≤ a.toNat + c.toNat :=
  Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap (by omega))) (Nat.add_le_add_left hbc _)
end Percolator.Verify.AbstractLiqMultiExistsD
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsD."
