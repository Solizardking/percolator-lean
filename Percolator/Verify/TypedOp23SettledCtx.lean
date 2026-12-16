import Percolator.Verify.TypedOp23SettledDeltas

/-!
Small `Ctx` read/write step lemmas for `realizeWinnerPnl` and `settleAndRefreshLeg` fields.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledCtx

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg

theorem ctx_sub_mkt_rPool {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.realizedPool.toNat) :
    ∃ r s', Market.sub_realizedPool m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with realizedPool := M.realizedPool - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.realizedPoolOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

theorem ctx_sub_dex_res {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ D.totalResidual.toNat) :
    ∃ r s', Dex.sub_totalResidual d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalResidualOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

theorem ctx_sub_mkt_ins {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.insurance.toNat) :
    ∃ r s', Market.sub_insurance m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insurance := M.insurance - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insuranceOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_insurance _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

theorem ctx_sub_dex_ins {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ D.totalInsurance.toNat) :
    ∃ r s', Dex.sub_totalInsurance d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalInsurance := D.totalInsurance - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalInsuranceOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalInsurance _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

theorem ctx_add_mkt_front {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : M.insFronted.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_insFronted m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insFronted := M.insFronted + v } H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insFrontedOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_insFronted _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

theorem ctx_add_hdr_cap {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : H.capital.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', PortfolioHeader.add_capital p v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M { H with capital := H.capital + v } L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p)
    (off := PortfolioHeader.capitalOff) (delta := v) (s := s) (by rwa [← c.rh] at hv)
  obtain ⟨rd, -, -, -, w⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wH f (by decide) (by decide) (c.rh ▸ rd) w⟩

theorem ctx_add_dex_cap {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : D.totalCapital.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalCapital d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalCapital := D.totalCapital + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

theorem ctx_set_mkt_cumFront {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_cumFronted m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with cumFronted := v } H L := by
  obtain ⟨rd, w⟩ := Market.read_after_set_cumFronted m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

theorem ctx_sub_mkt_totPnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.totalPosPnl.toNat) :
    ∃ r s', Market.sub_totalPosPnl m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := M.totalPosPnl - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.totalPosPnlOff) (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

theorem ctx_set_leg_ek {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Leg.set_entryK lp v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M H { L with entryK := v } := by
  obtain ⟨rd, w⟩ := Leg.read_after_set_entryK lp v s _ f.vl rfl
  exact ⟨_, rfl, rfl, c.wL f (by decide) (by decide) (c.rl ▸ rd) w⟩

theorem ctx_set_leg_pnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Leg.set_posPnl lp v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M H { L with posPnl := v } := by
  obtain ⟨rd, w⟩ := Leg.read_after_set_posPnl lp v s _ f.vl rfl
  exact ⟨_, rfl, rfl, c.wL f (by decide) (by decide) (c.rl ▸ rd) w⟩

end Percolator.Verify.TypedOp23SettledCtx

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledCtx."
