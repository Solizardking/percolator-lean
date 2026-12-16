import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedLiqAdlExports
import LeanSVM.Verify.TxForward
namespace Percolator.Verify.AbstractLiqForwardHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
private theorem cafl_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → freshCtx ≠ 0 →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot false t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx false s = .ok () t ∧ P (max idx.toNat 8) t := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    exact ⟨s, rfl, (Nat.max_eq_left (ge8_of_ge hi)).symm ▸ initial⟩
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have hn := succ_toNat h8
    have next (t) (ht : P (idx.toNat + 1) t) :=
      cafl_compose p freshCtx curSlot (idx + 1) t P (hn.symm ▸ ht)
        (fun j u hj hj8 hu => skip j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => fresh j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => live j u (by omega) hj8 hu)
    have endIdx : max (idx + 1).toNat 8 = max idx.toNat 8 := by omega
    obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · refine ⟨t, ?_, endIdx ▸ post⟩
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        simpa [Leg.read, Leg.activeOff] using ha
      svm_fwd using [run]
    · have hab := bne_iff_ne.mpr (show s.readU8 _ ≠ 0 from ha)
      by_cases hs : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT
      · refine ⟨t, ?_, endIdx ▸ post⟩
        have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
          simp [show s.readU8 _ = SIDE_FLAT from hs]
        svm_fwd using [run]
      · have stamp := fresh idx s (Nat.le_refl _) h8 initial ha hs
        have hsb := bne_iff_ne.mpr (show s.readU8 _ ≠ SIDE_FLAT from hs)
        have htb := beq_iff_eq.mpr (show s.readU64 _ = curSlot from stamp)
        by_cases hfc : freshCtx = 0
        · refine ⟨t, ?_, endIdx ▸ post⟩
          have hcb : ¬ (freshCtx != 0) = true := by simp [hfc]
          svm_fwd using [run]
        · obtain ⟨u, check, hu⟩ := live idx s (Nat.le_refl _) h8 initial ha hs hfc
          obtain ⟨t, run, post⟩ := next u hu
          refine ⟨t, ?_, endIdx ▸ post⟩
          have hcb := bne_iff_ne.mpr hfc
          svm_fwd using [check, run]
termination_by 8 - idx.toNat
decreasing_by
  have h8 := lt8_of_not_ge hi
  have _hn := succ_toNat h8
  omega
/-- Timestamp-only freshness, including open legs. Live market checks require a nonzero context. -/
theorem checkAllLegsFreshLoop_exists (p curSlot idx : UInt64) (s : SvmState)
    (fresh : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let l := Leg.read s (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot) :
    ∃ t, checkAllLegsFreshLoop p 0 curSlot idx false s = .ok () t ∧ t = s :=
  cafl_compose p 0 curSlot idx s (fun _ t => t = s) rfl (fun _ _ _ _ h => h)
    (fun j _ hj hj8 h => h ▸ fresh j hj hj8) (fun _ _ _ _ _ _ _ nz => absurd rfl nz)
/-- Compose live market checks for every open leg. The indexed invariant transports supplied
market facts and stack room across arithmetic writes. Inactive and flat siblings need no market. -/
theorem checkAllLegsFreshLoop_live_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : freshCtx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot false t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx false s = .ok () t ∧ P (max idx.toNat 8) t := by
  have _ := nonzero
  exact cafl_compose p freshCtx curSlot idx s P initial skip fresh fun j t lo hi ht ha hs _ =>
    live j t lo hi ht ha hs
/-- The saturating loss calculation is total, even when the mathematical loss exceeds `u64`. -/
theorem mulDiv64CeilSat_exists (a b d : UInt64) (s : SvmState) (hd : 0 < d.toNat)
    (room : StackRoom s 8) :
    ∃ q t, mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s t 8 := by
  obtain ⟨q, t, run, _, _⟩ := ceil_sat_run (fun h => Nat.ne_of_gt hd (congrArg UInt64.toNat h)) room
  exact ⟨q, t, run, mulDiv64CeilSat_spec hd room run⟩
/-- Data sufficient for the ordinary live-market freshness branch. All margin conditions are
mathematical equalities and bounds, rather than assumed successful verifier executions. -/
structure LiveMarketFacts (p lp mkt pid slot : Ptr) (s : SvmState) : Prop where
  legSpan : SpanValid lp Leg.size
  owner : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pid
  size : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size
  magic : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET
  openSide : (Leg.read s lp).side ≠ SIDE_FLAT
  positive : 0 < (Leg.read s lp).rawBasis.toNat
  bankrupt : (Leg.read s lp).bankruptMark = 0
  entry : (Leg.read s lp).entryK = kSideOf (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))
  oracleFresh : let M := Market.read s (AccountView.dataPtr mkt)
    (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  postOracle : ((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != slot ||
    (Leg.read s lp).postOracle == 1) = true
  mm : (Leg.read s lp).cachedMm.toNat =
    newMarginNat (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))
      (Market.read s (AccountView.dataPtr mkt)).mmBps
  fits : SyncFits (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt)) (PortfolioHeader.read s p)
/-- Supplied account resolution. Lookup certificates concern only read-only account discovery,
not freshness verification, settlement, liquidation, or dispatch. Array and trailing accounts work. -/
structure SuppliedLiveLeg (p lp ctx slot : Ptr) (s : SvmState) where
  market : AccountView
  hit : Ptr
  array : (if s.readU64 (ctx + 16) > 0 then
    findMktInArrLoop (s.readU64 (ctx + 8)) (lp + Leg.marketOff) 0 (s.readU64 (ctx + 16))
    else pure 0) s = .ok hit s
  supplied : (hit ≠ 0 ∧ market = hit) ∨ (hit = 0 ∧ s.readU64 (ctx + 32) > 0 ∧
    findMktInTrailLoop (s.readU64 (ctx + 24)) (lp + Leg.marketOff) (s.readU64 (ctx + 32)) s =
      .ok market s)
  nonzero : market ≠ 0
  facts : LiveMarketFacts p lp market (s.readU64 ctx) slot s
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)
local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
/-- `computeMarginWithAdlFloor` succeeds when its rounded requirement and ADL dust fit in `u64`. -/
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he]⟩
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
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by rwa [adlDustMargin_toNat, hq2])) rfl)⟩
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h⟩
private theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧
      (adjusted L M nM).toNat = newMarginNat L M M.mmBps ∧ (adjusted L M nI).toNat = newMarginNat L M M.imBps := by
  obtain ⟨eff, a, run⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) :=
    cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI,
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩
/-- Construct live freshness, including exact live ADL/margin coherence and same-slot oracle checks. -/
theorem verifyLegFreshAgainstMkt_live_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (h : LiveMarketFacts p lp mkt pid slot s) (room : StackRoom s 40) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot false s = .ok () t ∧ StepOK s t 24 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, _, _, effRun, mmRun, _, effStep, mmStep, _, mm, _⟩ :=
    openMargins h.openSide h.positive room h.fits.1 h.fits.2.2.1 h.fits.2.2.2.2.1
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr h.legSpan
    (effStep.2.1.trans_same mmStep.2.1) (by simp)
  have mmEq := UInt64.toNat_inj.mp (h.mm.trans mm.symm)
  simp only [bne_iff_ne.mpr h.openSide, Bool.true_and] at mmEq
  have k := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  refine ⟨b, ?_, effStep.trans mmStep⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr h.bankrupt
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr h.entry
  have cm := beq_iff_eq.mpr mmEq
  have magic := beq_iff_eq.mpr h.magic
  have size := beq_iff_eq.mpr h.size
  have post := h.postOracle
  repeat' first
    | exact guard cm
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () b = .ok () b)
    | simp only [bk, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  rfl
theorem verifyLegMktFresh_supplied_exists {p lp ctx slot : Ptr} {s : SvmState}
    (h : SuppliedLiveLeg p lp ctx slot s) (room : StackRoom s 40) :
    ∃ t, verifyLegMktFresh p lp ctx slot false s = .ok () t ∧ StepOK s t 24 := by
  obtain ⟨t, run, step⟩ := verifyLegFreshAgainstMkt_live_exists h.facts room
  refine ⟨t, ?_, step⟩
  unfold verifyLegMktFresh
  repeat' refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  simp only [FreshCtx.progIdOff, FreshCtx.mktArrOff, FreshCtx.nArrOff,
    FreshCtx.trailStartOff, FreshCtx.trailCntOff, u64_add_0]
  rw [← TypedLiqPhases.ite_bind_solana]
  refine bind_step h.array ?_
  have hn := bne_iff_ne.mpr h.nonzero
  rcases h.supplied with ⟨_, eq⟩ | ⟨hit, count, lookup⟩
  · rw [← eq, ite_eq_left hn]
    exact bind_step rfl (bind_step (guard hn) run)
  · rw [hit, ite_eq_right (by decide), ite_eq_left count]
    exact bind_step lookup (bind_step (guard hn) run)
/-- The fee's effective quantity is total and agrees with the margin calculation. -/
theorem sideEffQty_exists {m : Ptr} {s : SvmState} {M : Market} (read : Market.read s m = M)
    (L : Leg) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 8) :
    ∃ q t, sideEffQty m L.side L.rawBasis s = .ok q t ∧ q.toNat = effNat L M ∧ StepOK s t 8 := by
  obtain ⟨q, t, run⟩ := effQtyCeil_ok L.rawBasis
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) room
  obtain ⟨val, step⟩ := effQtyCeil_spec room run
  refine ⟨q, t, ?_, ?_, step⟩
  · unfold sideEffQty
    exact bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.oiLongOff Market.oiShortOff
      M.oiLong M.oiShort (congrArg Market.oiLong read) (congrArg Market.oiShort read))
      (bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.rawBasisLongOff
        Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong read)
        (congrArg Market.rawBasisShort read)) run)
  · simpa only [effNat, hs, UInt64.pos_iff_ne_zero.mp hr, or_self, ↓reduceIte] using val
end Percolator.Verify.AbstractLiqForwardHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqForwardHelpers."
