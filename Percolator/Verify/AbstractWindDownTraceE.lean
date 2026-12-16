import Percolator.Verify.AbstractWindDownTraceD

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
section Op13
open Percolator.Core.Kernels.Specs
-- Checked counter updates with the same binder order and postcondition shape as the setters above.
set_option hygiene false in
local macro "ctx_arith " type:ident ptr:ident valid:ident value:ident lift:ident op:ident field:ident : command => do
  let sub := op.getId == `sub
  let pre := op.getId.toString ++ "_"
  let fn := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (pre ++ field.getId.toString))
  let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_" ++ pre ++ field.getId.toString))
  let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_" ++ pre ++ type.getId.toString ++ "_" ++ field.getId.toString))
  let off := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (field.getId.toString ++ "Off"))
  let rec ← if type.getId == `Market then `(M) else `(H)
  let (hyp, upd, ok, iff, rd) ← if sub then
      pure (← `(v.toNat ≤ ($rec.$field:ident).toNat), ← `($rec.$field:ident - v), ← `(op17_sub_ok),
        ← `(subU64At_ok_iff), ← `($reader _ _ _ _ _ _ f.$valid:ident hk))
    else
      pure (← `(($rec.$field:ident).toNat + v.toNat < 2 ^ 64), ← `($rec.$field:ident + v), ← `(op17_add_ok),
        ← `(addU64AtErr_ok_iff), ← `($reader _ _ _ _ _ f.$valid:ident hk))
  let (hm, hh) ← if type.getId == `Market then pure (← `({ M with $field:ident := $upd }), ← `(H))
    else pure (← `(M), ← `({ H with $field:ident := $upd }))
  `(command|
    theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
        {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
        (hv : $hyp) : ∃ r s', $fn $ptr v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
          Ctx s0 s' d m p lp D $hm $hh L := by
      obtain ⟨r, s', hk⟩ := $ok (err := Err.arithmeticOverflow) (ptr := $ptr) (off := $off) (delta := v) (s := s)
        (by rwa [← c.$value:ident] at hv)
      obtain ⟨rd, -, -, -, w⟩ := $rd
      exact ⟨r, s', hk, (($iff ..).mp hk).2.2.2 ▸ rfl, c.$lift:ident f (by decide) (by decide) (c.$value:ident ▸ rd) w⟩)
ctx_arith PortfolioHeader p vp rh wH sub totalLockedMm
ctx_arith PortfolioHeader p vp rh wH add capital
ctx_arith PortfolioHeader p vp rh wH add totalLockedMm
ctx_arith Market m vm rm wM sub activeLegs
theorem effQ_zero_oi (rawB raw : UInt64) (s : SvmState) : Core.Kernels.effQtyCeil rawB 0 raw s = .ok 0 s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.effQtyCeil, LeanSVM.Math.mulDiv64Ceil, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
set_option hygiene false in
macro "gL " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "gM " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
set_option hygiene false in
macro "gH " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rh], rfl⟩) ?_)
set_option hygiene false in
/-- One `Ctx` setter step of a `bind_totP` chain, threading the stack-pointer equation `hsp`. -/
local macro "cstep " R:ident V:term:max : tactic => `(tactic| (
  obtain ⟨_, h, sp, c⟩ := $R f c $V
  try dsimp only at c
  replace hsp := sp.trans hsp
  refine bind_totP () h ?_))
open Lean in
local elab "kspec% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Verify.TypedKernelSpecs
  (`Percolator.Core.Kernels.Specs ++ id.getId)))
theorem sync_total {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp := by
  have f := pf.leg hi
  refine (fun ⟨(), u, h, sp⟩ => ⟨u, h, sp⟩ : (∃ (b : Unit) (u : SvmState),
    Core.Kernels.syncLegMargins m p i curSlot s = .ok b u ∧ u.stackSp = s.stackSp) → _) ?_
  gL Leg.get_cachedMm_ok_iff L.cachedMm
  gL Leg.get_cachedIm_ok_iff L.cachedIm
  gL Leg.get_side_ok_iff L.side
  gL Leg.get_rawBasis_ok_iff L.rawBasis
  obtain ⟨e1, e2⟩ := (kspec% read_mkt_oi) c.rm L.side
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e1.symm, rfl⟩) (bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e2.symm, rfl⟩)
    (bind_totP (t := s) 0 ?_ ?_))
  · unfold Core.Kernels.activeEffQty
    split
    all_goals rcases h0 with h | h | h
    all_goals simp_all [effQ_zero_oi]
  gM Market.get_markPrice_ok_iff M.markPrice
  gM Market.get_minMm_ok_iff M.minMm
  gM Market.get_mmBps_ok_iff M.mmBps
  refine bind_totP 0 rfl ?_
  gM Market.get_imBps_ok_iff M.imBps
  refine bind_totP 0 rfl ?_
  gH PortfolioHeader.get_totalMm_ok_iff H.totalMm
  gH PortfolioHeader.get_totalIm_ok_iff H.totalIm
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (0 < M.minMm)) = true
    then M.minMm else 0) = nM
  have hnM : nM.toNat ≤ M.minMm.toNat := by
    subst hNM
    split
    all_goals simp
  refine bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) (bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) ?_)
  have hsp : s.stackSp = s.stackSp := rfl
  cstep ctx_set_PortfolioHeader_totalMm _
  cstep ctx_set_PortfolioHeader_totalIm _
  cstep ctx_set_Leg_cachedMm nM
  cstep ctx_set_Leg_cachedIm nM
  cstep ctx_set_Leg_lastRefreshSlot curSlot
  cstep ctx_set_Leg_bankruptMark 0
  gM Market.get_lastOracleSlot_ok_iff M.lastOracleSlot
  cstep ctx_set_Leg_postOracle (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  gL Leg.get_lockedMm_ok_iff L.lockedMm
  by_cases hA : L.lockedMm > nM
  all_goals simp only [hA, ↓reduceIte]
  · have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hA))
    cstep ctx_set_Leg_lockedMm nM
    obtain ⟨r1, _, h9, sp9, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, _, h10, sp10, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), _, rfl, sp10.trans (sp9.trans hsp)⟩)
  by_cases hB : nM > L.lockedMm
  all_goals simp only [hB, ↓reduceIte]
  · gH PortfolioHeader.get_capital_ok_iff H.capital
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := by
      subst hTU
      split
      all_goals simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]
    by_cases hT : tu > 0
    all_goals simp only [hT, ↓reduceIte]
    · cstep ctx_set_PortfolioHeader_capital (H.capital - tu)
      obtain ⟨r1, _, h9, sp9, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64 by omega)
      obtain ⟨_, h10, sp10, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), _, h10, sp10.trans (sp9.trans hsp)⟩
    exact ⟨(), _, rfl, hsp⟩
  exact ⟨(), _, rfl, hsp⟩
theorem _root_.Percolator.Core.Kernels.Specs.Ctx.cc {s0 s : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market}
    {H H' : PortfolioHeader} {L L' : Leg}
    (c : Ctx s0 s d m p lp D M H L) (eD : D = D') (eM : M = M') (eH : H = H') (eL : L = L') :
    Ctx s0 s d m p lp D' M' H' L' := eD ▸ eM ▸ eH ▸ eL ▸ c
theorem effNat_zero {L : Leg} {M : Market} (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) : effNat L M = 0 := by
  unfold effNat
  split
  · rfl
  · simp only [(h0.resolve_left (‹¬ _› <| Or.inl ·)).resolve_left (‹¬ _› <| Or.inr ·)]
    generalize (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = raw
    by_cases hr : raw = 0
    all_goals simp [hr, UInt64.le_zero_iff]
    omega
private theorem newMargin_le {L : Leg} {M : Market} (bps : UInt64) (he : effNat L M = 0) :
    newMarginNat L M bps ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → newMarginNat L M bps = 0) := by
  simp only [newMarginNat, he, marginAdlFloorNat, ↓reduceIte]
  by_cases hc : (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ 0 < M.minMm.toNat
  all_goals simp_all
theorem sync_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨ (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → nM = 0 ∧ nI = 0) ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', run, spr⟩ := sync_total pf hi curSlot c h0 hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  have h1 := newMargin_le M.mmBps (effNat_zero h0)
  have h2 := newMargin_le M.imBps (effNat_zero h0)
  exact ⟨s', nM, nI, run, spr, by omega, by omega, fun hf => ⟨UInt64.toNat_inj.mp (hnM.trans (h1.2 hf)),
    UInt64.toNat_inj.mp (hnI.trans (h2.2 hf))⟩, c.trans cs, hLF⟩
private theorem legCloseCap_zeroOi (rawB raw : UInt64) (s : SvmState) :
    Core.Kernels.legCloseCap rawB 0 raw s = .ok 0 s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.legCloseCap, LeanSVM.Math.mulDiv64, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
private theorem deriveAdl_zeroOi (raw : UInt64) (s : SvmState) :
    Core.Kernels.deriveAdlU64 0 raw s = .ok (if raw = 0 then ADL_ONE else 0) s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.deriveAdlU64, LeanSVM.Math.mulDiv64, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
def closeM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := if M.rawBasisLong - rawB = 0 then ADL_ONE else 0 }
  else
    { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := if M.rawBasisShort - rawB = 0 then ADL_ONE else 0 }
theorem closeM_fix (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeM M side rawB).activeLegs = M.activeLegs ∧ (closeM M side rawB).minMm = M.minMm := by
  unfold closeM
  split
  all_goals exact ⟨rfl, rfl⟩
set_option hygiene false in
/-- `closeSingleLegSide` on a side with zero open interest, for either wind-down flag. -/
local macro "close_side " oi:ident raw:ident wOi:ident wRaw:ident wAdl:ident : tactic => `(tactic| (
  unfold Core.Kernels.closeSingleLegSide
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$oi:ident) c.rm.symm, rfl⟩) ?_
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$raw:ident) c.rm.symm, rfl⟩) ?_
  cases isWD
  · simp only [Bool.not_false, ↓reduceIte]
    refine bind_totP 0 (by simpa only [hoi] using legCloseCap_zeroOi rawB (M.$raw:ident) s) ?_
    refine bind_totP () (guard (by simp [hoi])) (bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wRaw f c (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP _ (by simpa only [hoi] using deriveAdl_zeroOi (M.$raw:ident - rawB) s1) ?_)
    obtain ⟨s2, h2, sp2, c2⟩ := $wAdl f c1 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s2, h2, sp2.trans sp1, c2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
    rw [ite_eq_left (by simp [hoi])]
    refine bind_totP (0 : UInt64) rfl (bind_totP _ (checkedSub64_succeeds _ _ _ s (hoi ▸ Nat.le_refl _)) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wOi f c (M.$oi:ident - 0)
    obtain ⟨s2, h2, sp2, c2⟩ := $wRaw f c1 (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP () h2 (bind_totP _
      (by simpa only [hoi, UInt64.sub_zero] using deriveAdl_zeroOi (M.$raw:ident - rawB) s2) ?_))
    obtain ⟨s3, h3, sp3, c3⟩ := $wAdl f c2 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s3, h3, sp3.trans (sp2.trans sp1), c3.cc rfl (by simp only [UInt64.sub_zero]) rfl rfl⟩))
theorem close_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (isWD : Bool)
    (hoi : (if side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ b s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB isWD else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB isWD) s
        = .ok b s' ∧ s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (closeM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  · simp only [hl, closeM, beq_self_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiLong rawBasisLong ctx_set_Market_oiLong ctx_set_Market_rawBasisLong ctx_set_Market_adlLong
  · simp only [hl, closeM, beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiShort rawBasisShort ctx_set_Market_oiShort ctx_set_Market_rawBasisShort ctx_set_Market_adlShort
theorem lockRebal_zero_fst (old cap tlm : UInt64) : (lockRebal old 0 cap tlm).1 = 0 := by
  by_cases h : old = 0
  all_goals simp [lockRebal, h, UInt64.pos_iff_ne_zero]
theorem settle_pre {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p
    (Core.Kernels.legPtrAt p i) D M H L) (hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0) :
    ∃ s', Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M H L ∧ s'.stackSp = s.stackSp ∧
      ∀ u, Core.Kernels.syncLegMargins m p i curSlot s' = .ok () u →
        Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 u := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c L.entryK
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine ⟨s2, c2.cc rfl rfl rfl (hp ▸ rfl), sp2.trans sp1, fun u hu => ?_⟩
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr
    ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_))
  rw [ite_eq_left hc]
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s =
      .ok L.entryK s := by
    rw [hk, ← c.rm]
    by_cases hL : L.side = SIDE_LONG
    all_goals simp [hL]
    all_goals rfl
  refine bind_step hld (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_)
  simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, hp]
  refine bind_step h1 (bind_step (rfl : Core.Kernels.realizeWinnerPnl d m p 0 s1 = .ok 0 s1) ?_)
  exact bind_step h2 (bind_step hu rfl)
theorem tot_back (base n : UInt64) (h : base.toNat + n.toNat < 2 ^ 64) :
    (if base + n ≥ n then base + n - n else 0) = base := by
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (u64_add_toNat_noWrap h ▸ Nat.le_add_left _ _)), UInt64.add_sub_cancel]
def clearDeadIx : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩
end Op13
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
