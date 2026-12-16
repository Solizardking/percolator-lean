import Percolator.Verify.AbstractLiqForwardHelpersD
namespace Percolator.Verify.AbstractLiqMode1HelpersA
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)
local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n
section
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
theorem ceilAlloc {a b d r : UInt64}
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64Ceil at run
  obtain ⟨_, _, guard, afterGuard⟩ := (bind_ok_iff ..).mp run
  obtain rfl := ((require_ok_iff ..).mp guard).2
  split at afterGuard
  · exact congrArg SvmState.txDataAllocated ((pure_ok_iff ..).mp afterGuard).2
  obtain ⟨q, u, floor, tail⟩ := (bind_ok_iff ..).mp afterGuard
  obtain rfl := SvmPeel.PureOp.pureM _ _ _ tail
  rcases mulDiv64_state_eq _ _ _ _ _ _ floor with rfl | rfl
  all_goals rfl
open Core.Kernels in
/-- `computeMarginWithAdlFloor` succeeds when its intermediate rounded notional and final
requirement-plus-ADL-dust sum both fit in `u64`. -/
theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧ t.txDataAllocated = s.txDataAllocated := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], rfl⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, (computeMarginReq_spec hSp hReq).1])) rfl), (ceilAlloc r2).trans (ceilAlloc r1)⟩
/-- `effQtyCeil` always succeeds (its ceiling quotient is at most `rawB`). -/
theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, rfl⟩
  split
  · exact ⟨_, _, rfl, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h, ceilAlloc h⟩
open Core.Kernels in
/-- Run the same three arithmetic calls used by an active margin sync and its later freshness check. -/
theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧ t.txDataAllocated = s.txDataAllocated ∧
      (adjusted L M nM).toNat = newMarginNat L M M.mmBps ∧ (adjusted L M nI).toNat = newMarginNat L M M.imBps := by
  obtain ⟨eff, a, run, alloc⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) := by
    exact cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM, allocM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI, allocI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI, allocI.trans (allocM.trans alloc),
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩
end
/-- The leg after `creditLegRaw` initialises a flat leg's side and entry `K` and adds `rawAdd`. -/
def creditedLeg (L : Leg) (M : Market) (side : UInt8) (rawAdd : UInt64) : Leg :=
  { L with side := side, rawBasis := L.rawBasis + rawAdd, entryK := if side = SIDE_LONG then M.kLong else M.kShort }
/-- Crediting a flat leg: the side and entry `K` are initialised, the market gains one active leg, `rawAdd` is
added, and the margin sync (whose arithmetic must fit) yields the exact `syncLegMargins` post-state. -/
theorem creditLegRaw_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8) (curSlot : UInt64)
    (side : UInt8) (rawAdd : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (room : StackRoom s 40) (flat : L.side = SIDE_FLAT)
    (open' : side ≠ SIDE_FLAT) (cnt : M.activeLegs.toNat + 1 < 2 ^ 64) (ovf : L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64)
    (pos : 0 < L.rawBasis.toNat + rawAdd.toNat) (fits : SyncFits (creditedLeg L M side rawAdd)
    { M with activeLegs := M.activeLegs + 1 } H) :
    ∃ t nM nI, creditLegRaw m p k side rawAdd curSlot s = .ok () t ∧
      nM.toNat = newMarginNat (creditedLeg L M side rawAdd) { M with activeLegs := M.activeLegs + 1 } M.mmBps ∧
      nI.toNat = newMarginNat (creditedLeg L M side rawAdd) { M with activeLegs := M.activeLegs + 1 } M.imBps ∧
      Ctx s0 t d m p (legPtrAt p k) D { M with activeLegs := M.activeLegs + 1 }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { creditedLeg L M side rawAdd with
          cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } := by
  have f := pf.leg hk
  obtain ⟨s1, r1, p1, c1⟩ := ctx_set_Leg_side f c side
  have ek := load_sideSel s1 m side Market.kLongOff Market.kShortOff M.kLong M.kShort (congrArg Market.kLong c1.rm)
    (congrArg Market.kShort c1.rm)
  obtain ⟨s2, r2, p2, c2⟩ := ctx_set_Leg_entryK f c1 (if side = SIDE_LONG then M.kLong else M.kShort)
  obtain ⟨a, s3, r3⟩ : ∃ a s3, Market.add_activeLegs m 1 Err.arithmeticOverflow s2 = .ok a s3 :=
    op17_add_ok (by rwa [← c2.rm] at cnt)
  obtain ⟨rd3, -, -, -, w3⟩ := Market.read_after_add_activeLegs _ _ _ _ _ f.vm r3
  have c3 := c2.wM f (by decide) (by decide)
    (rd3.trans (congrArg (fun x : Market => { x with activeLegs := x.activeLegs + 1 }) c2.rm)) w3
  obtain ⟨b, s4, r4⟩ : ∃ b s4, Leg.add_rawBasis (legPtrAt p k) rawAdd Err.arithmeticOverflow s3 = .ok b s4 :=
    op17_add_ok (by
      rwa [show s3.readU64 (legPtrAt p k + Leg.rawBasisOff) = L.rawBasis from congrArg Leg.rawBasis c3.rl])
  obtain ⟨rd4, -, -, -, w4⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl r4
  have c4 : Ctx s0 s4 d m p (legPtrAt p k) D { M with activeLegs := M.activeLegs + 1 } H
      (creditedLeg L M side rawAdd) := c3.wL f (by decide) (by decide)
    (rd4.trans (congrArg (fun l : Leg => { l with rawBasis := l.rawBasis + rawAdd }) c3.rl)) w4
  have room4 : StackRoom s4 40 := room.of_sp_eq (by
    rw [((addU64AtErr_ok_iff ..).mp r4).2.2.2, ((addU64AtErr_ok_iff ..).mp r3).2.2.2]
    exact p2.trans p1)
  obtain ⟨_, u, sync, -⟩ := sync_act pf hk curSlot c4 room4 open'
    (show 0 < (L.rawBasis + rawAdd).toNat by rwa [UInt64.toNat_add, Nat.mod_eq_of_lt ovf]) fits
  obtain ⟨nM, nI, hM, hI, cs, -⟩ := syncLegMargins_spec pf hk curSlot s4 u c4.rd c4.rm c4.rh c4.rl room4 sync
  refine ⟨u, nM, nI, ?_, hM, hI, c4.trans cs⟩
  unfold creditLegRaw
  refine bind_step (fieldRun Leg.side c.rl) ?_
  rw [ite_eq_left (by simp [flat])]
  exact bind_step r1 (bind_step ek (bind_step r2 (bind_step r3 (bind_step r4 sync))))
theorem verifyLegFreshAgainstMkt_locked_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (h : LiveMarketFacts p lp mkt pid slot s) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).imBps) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, effStep, mmStep, imStep, -, mm, im⟩ :=
    openMargins h.openSide h.positive room h.fits.1 h.fits.2.2.1 h.fits.2.2.2.2.1
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr h.legSpan (effStep.2.1.trans_same mmStep.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr h.legSpan ((effStep.trans mmStep).trans imStep).2.1 (by simp)
  have mmEq := UInt64.toNat_inj.mp (h.mm.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr h.openSide, Bool.true_and] at mmEq imE
  have sel := load_sideSel s (AccountView.dataPtr mkt) L.side
  have k := sel Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := sel Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := sel Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  refine ⟨e, ?_, (effStep.trans mmStep).trans imStep⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.owner, rfl⟩) ?_
  have bk : (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true := beq_iff_eq.mpr h.bankrupt
  have entry := beq_iff_eq.mpr h.entry
  have cm := beq_iff_eq.mpr mmEq
  have ci := beq_iff_eq.mpr imE
  have magic := beq_iff_eq.mpr h.magic
  have size := beq_iff_eq.mpr h.size
  have post := h.postOracle
  repeat' first
    | exact guard ci
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)
    | simp only [bk, Bool.or_true, ↓reduceIte]
theorem verifyLegMktFresh_locked_exists {p lp ctx slot : Ptr} {s : SvmState}
    (h : SuppliedLiveLeg p lp ctx slot s) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr h.market)) (Market.read s (AccountView.dataPtr h.market)).imBps) :
    ∃ t, verifyLegMktFresh p lp ctx slot true s = .ok () t ∧ StepOK s t 40 := by
  obtain ⟨t, run, step⟩ := verifyLegFreshAgainstMkt_locked_exists h.facts room imEq
  refine ⟨t, ?_, step⟩
  unfold verifyLegMktFresh
  repeat' refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  simp only [FreshCtx.progIdOff, FreshCtx.mktArrOff, FreshCtx.nArrOff,
    FreshCtx.trailStartOff, FreshCtx.trailCntOff, u64_add_0]
  rw [← TypedLiqPhases.ite_bind_solana]
  refine bind_step h.array ?_
  rcases h.supplied with ⟨hit, eq⟩ | ⟨hit, count, lookup⟩
  · rw [ite_eq_left (bne_iff_ne.mpr hit), ← eq]
    exact bind_step rfl (bind_step (guard (bne_iff_ne.mpr h.nonzero)) run)
  · rw [hit, ite_eq_right (by decide), ite_eq_left count]
    exact bind_step lookup (bind_step (guard (bne_iff_ne.mpr h.nonzero)) run)
/-- With every leg at or after `idx` inactive or flat, the locked freshness scan is a no-op. -/
theorem checkAllLegsLockedLoop_skip (p ctx cur idx : UInt64) (s : SvmState)
    (skip : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFreshLoop p ctx cur idx true s = .ok () s := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte]
  · rfl
  · have h8 := lt8_of_not_ge hi
    have _hn := succ_toNat h8
    have next := checkAllLegsLockedLoop_skip p ctx cur (idx + 1) s (fun j hj hj8 => skip j (by omega) hj8)
    by_cases hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
        fun h => bne_iff_ne.mp h ((skip idx (Nat.le_refl _) h8).resolve_left (bne_iff_ne.mp hab))
      svm_fwd using [fwd_of_eq next]
    · svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by omega
/-- Locked freshness scan of a portfolio whose only live leg is `k`, with that leg's market check given as a run. -/
theorem checkAllLegsLockedLoop_single (p ctx cur k idx : UInt64) (hk : k.toNat < 8) (s u : SvmState)
    (le : idx.toNat ≤ k.toNat) (nz : ctx ≠ 0) (others : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → j ≠ k →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (same : ∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (act : (Leg.read s (legPtrAt p k)).active ≠ 0) (live : (Leg.read s (legPtrAt p k)).side ≠ SIDE_FLAT)
    (stamp : (Leg.read s (legPtrAt p k)).lastRefreshSlot = cur) (bk : (Leg.read s (legPtrAt p k)).bankruptMark = 0)
    (lock : (Leg.read s (legPtrAt p k)).cachedMm.toNat ≤ (Leg.read s (legPtrAt p k)).lockedMm.toNat)
    (verify : verifyLegMktFresh p (legPtrAt p k) ctx cur true s = .ok () u) :
    checkAllLegsFreshLoop p ctx cur idx true s = .ok () u := by
  rw [checkAllLegsFreshLoop]
  have h8 : idx.toNat < 8 := by omega
  have hi : ¬ idx ≥ MAX_LEGS := fun h => absurd (ge8_of_ge h) (by omega)
  simp only [hi, ↓reduceDIte]
  have _hn := succ_toNat h8
  by_cases eq : idx = k
  · subst eq
    have next := checkAllLegsLockedLoop_skip p ctx cur (idx + 1) u (fun j hj hj8 =>
      same j hj8 ▸ others j (by omega) hj8 (mt (congrArg UInt64.toNat) (by omega)))
    have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr act
    have hsb : (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := bne_iff_ne.mpr live
    have hcur : (s.readU64 (legPtrAt p idx + Leg.lastRefreshSlotOff) == cur) = true := beq_iff_eq.mpr stamp
    have hlock : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 &&
        decide (s.readU64 (legPtrAt p idx + Leg.lockedMmOff) ≥ s.readU64 (legPtrAt p idx + Leg.cachedMmOff))) = true :=
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr bk, decide_eq_true (UInt64.le_iff_toNat_le.mpr lock)⟩
    have hn : (ctx != 0) = true := bne_iff_ne.mpr nz
    svm_fwd using [verify, fwd_of_eq next]
  · have lt : idx.toNat < k.toNat := Nat.lt_of_le_of_ne le (fun h => eq (UInt64.toNat_inj.mp h))
    have next : checkAllLegsFreshLoop p ctx cur (idx + 1) true s = SvmStep.ok () u :=
      checkAllLegsLockedLoop_single p ctx cur k (idx + 1) hk s u (by omega) nz
        (fun j hj hj8 ne => others j (by omega) hj8 ne) same act live stamp bk lock verify
    by_cases hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
        fun h => bne_iff_ne.mp h ((others idx (Nat.le_refl _) h8 eq).resolve_left (bne_iff_ne.mp hab))
      svm_fwd using [next]
    · svm_fwd using [next]
termination_by k.toNat - idx.toNat
decreasing_by omega
/-- The IM gate on a keeper portfolio with one live leg: the supplied market verifies the exact margins, every
other leg is inactive or flat, and `capital + totalLockedMm` covers `totalIm`. -/
theorem requirePortfolioIm_single_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8) (ctx : Ptr)
    (cur : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (nz : ctx ≠ 0) (room : StackRoom s 40)
    (other : ∀ j : UInt64, j.toNat < 8 → j ≠ k → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) (act : L.active ≠ 0) (live : L.side ≠ SIDE_FLAT)
    (stamp : L.lastRefreshSlot = cur) (bk : L.bankruptMark = 0) (lock : L.cachedMm.toNat ≤ L.lockedMm.toNat)
    (supplied : SuppliedLiveLeg p (legPtrAt p k) ctx cur s)
    (imEq : L.cachedIm.toNat = newMarginNat L (Market.read s (AccountView.dataPtr supplied.market))
    (Market.read s (AccountView.dataPtr supplied.market)).imBps)
    (fit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (cover : H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧ Ctx s0 t d m p (legPtrAt p k) D M H L := by
  obtain ⟨u, verify, step⟩ := verifyLegMktFresh_locked_exists supplied room (c.rl ▸ imEq)
  have cu := c.stackOnly (pf.leg hk) step.2.1
  have same (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    by_cases e : j = k
    · exact e ▸ cu.rl.trans c.rl.symm
    · exact (Ctx.other_leg pf hk hj (Ne.symm e) cu).trans (Ctx.other_leg pf hk hj (Ne.symm e) c).symm
  have loop := checkAllLegsLockedLoop_single p ctx cur k 0 hk s u (Nat.zero_le _) nz (fun j _ hj ne => other j hj ne)
    same (c.rl ▸ act) (c.rl ▸ live) (c.rl ▸ stamp) (c.rl ▸ bk) (c.rl ▸ lock) verify
  refine ⟨u, ?_, cu⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital cu.rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm cu.rh) (bind_step (checkedAdd64_succeeds _ _ u fit)
    (bind_step (fieldRun PortfolioHeader.totalIm cu.rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover
end Percolator.Verify.AbstractLiqMode1HelpersA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1HelpersA."
