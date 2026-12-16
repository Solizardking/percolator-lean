import Percolator.Verify.AbstractLiqForwardHelpersA
namespace Percolator.Verify.AbstractLiqForwardHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
private theorem floor_run {a b d : UInt64} (room : MathSpecs.StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  exact ⟨t, ((UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)) ▸ run,
    memStackOr_false_of_stack mem, stack⟩
private theorem deriveAdl_run (oi r : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) :=
    by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
  have product := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
  obtain ⟨t, run, mem, _⟩ := floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩
private theorem oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩
private theorem close_wd_run (f : Frame d m p lp)
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : MathSpecs.StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _ (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)
  have readRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisLong f c₁ (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisShort f c₁ (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp₂.trans sp₁)
    obtain ⟨_, adl, fw⟩ := deriveAdl_run (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c₂.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post
/-- Construct the Mode 0 wind-down tail: proportional OI removal, derived ADL, and a freed victim leg. -/
theorem liquidate_mode0_windDown_tail_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (status : M.status = STATUS_WINDDOWN) (active : L.active ≠ 0)
    (risk : 0 < L.rawBasis.toNat) (pnl : L.posPnl = 0) (lock : L.lockedMm = 0)
    (rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.mode0Phase m p i L.side L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m =
        { closeWdM M L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (Leg.read t (legPtrAt p i)).rawBasis.toNat < L.rawBasis.toNat ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨a, close, step, ca⟩ := close_wd_run f c L.side L.rawBasis (room.mono (by omega)) rawFits
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f ca 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  have fields : (closeWdM M L.side L.rawBasis).activeLegs = M.activeLegs ∧
      (closeWdM M L.side L.rawBasis).minMm = M.minMm := by
    unfold closeWdM
    split
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 (fields.1 ▸ count)
  have roomV : StackRoom v 40 := (step.room_after room).of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl)
    (fields.2 ▸ mm) (fields.2 ▸ im)
    (by simpa only [lock, UInt64.toNat_zero] using Nat.zero_le H.totalLockedMm.toNat) cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, _, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have z : Leg.read t (legPtrAt p i) = zeroLeg := zero (cu.rl ▸ by simp [active, pnl, lock, lockRebal])
  have run : TypedLiqPhases.mode0Phase m p i L.side L.rawBasis curSlot s = .ok () t := by
    unfold TypedLiqPhases.mode0Phase
    refine bind_step (fieldRun Market.status c.rm) ?_
    rw [ite_eq_left (beq_iff_eq.mpr status)]
    rw [← TypedLiqPhases.ite_bind_solana]
    refine bind_step close ?_
    have db : debitLegRaw m p i L.rawBasis curSlot a = .ok () u := by
      unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis ca.rl) ?_
      simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
      exact bind_step raw (bind_step side (bind_step debit sync))
    exact bind_step db free
  refine ⟨t, run, dex.trans cu.rd, ?_, ?_, z, z ▸ risk, ?_⟩
  · rw [mkt, cu.rm]
    simp only [fields.1]
  · rw [hdr, cu.rh]
    simp [lock, lockRebal]
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)
private theorem setWindDown {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) :
    ∃ t, Market.set_status m STATUS_WINDDOWN s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D { M with status := STATUS_WINDDOWN } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_status m STATUS_WINDDOWN s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩
/-- Live loss settlement with exhausted victim funds and buffer. The gross loss is returned as
shortfall, insurance is untouched, and the market enters wind-down before refreshing margins. -/
theorem settleAndRefreshLeg_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 48) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : kSideOf L M < L.entryK) (hp : L.posPnl = 0) (hc : H.capital = 0) (hl : L.lockedMm = 0)
    (hb : M.buffer = 0) (ha : M.status = STATUS_ACTIVE) (fits : SyncFits L M H)
    (lossPos : 0 < min (2 ^ 64 - 1)
      ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
        (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)) :
    ∃ sf t nM nI, settleAndRefreshLeg d m p i curSlot true s = .ok sf t ∧ 0 < sf.toNat ∧
      sf.toNat = min (2 ^ 64 - 1) ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
        (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat) ∧
      Ctx s0 t d m p (legPtrAt p i) D { M with status := STATUS_WINDDOWN }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := 0, totalLockedMm := H.totalLockedMm }
        { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧
      StackStep s t 48 ∧ nM.toNat = newMarginNat L M M.mmBps ∧
      nI.toNat = newMarginNat L M M.imBps := by
  have f := pf.leg hi
  obtain ⟨q, a, loss, value, step⟩ := mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M)
    (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have qp : q > 0 := UInt64.lt_iff_toNat_lt.mpr (value ▸ lossPos)
  have ca := c.stackOnly f step.2.1
  have capRead : PortfolioHeader.get_capital p a = .ok 0 a := hc ▸ fieldRun PortfolioHeader.capital ca.rh
  have lockRead : Leg.get_lockedMm (legPtrAt p i) a = .ok 0 a := hl ▸ fieldRun Leg.lockedMm ca.rl
  have bufRead : Market.get_buffer m a = .ok 0 a := hb ▸ fieldRun Market.buffer ca.rm
  have fire : settleFirewallLoss d m p (legPtrAt p i) 0 q true a = .ok (0, q) a := by
    have qn : ¬ q < 0 := fun h => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp h)
    have zn : ¬ (0 : UInt64) > 0 := by decide
    have qne : (q == 0) = false := beq_eq_false_iff_ne.mpr (UInt64.pos_iff_ne_zero.mp qp)
    have off : writeOffShortfall d m q true a = .ok q a := by
      unfold writeOffShortfall
      simp only [qne, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step bufRead ?_
      simp only [qn, zn, ↓reduceIte]
      rfl
    unfold settleFirewallLoss
    repeat' first
      | refine bind_step (by first | exact capRead | exact lockRead | exact off) ?_
      | simp only [qn, zn, ↓reduceIte, UInt64.sub_zero]
      | rfl
  obtain ⟨b, wind, spb, cb⟩ := setWindDown f ca
  obtain ⟨e, entry, spe, ce⟩ := ctx_set_Leg_entryK f cb (kSideOf L M)
  obtain ⟨v, pnl, spv, cv⟩ := ctx_set_Leg_posPnl f ce 0
  have roomV : StackRoom v 40 :=
    ((step.1.room_after room).of_sp_eq spb).of_sp_eq (spv.trans spe)
  obtain ⟨_, t, sync, _⟩ := sync_act pf hi curSlot cv roomV hs hr fits
  obtain ⟨nM, nI, valM, valI, ct, _, _⟩ :=
    syncLegMargins_spec pf hi curSlot v t cv.rd cv.rm cv.rh cv.rl roomV sync
  have run : settleAndRefreshLeg d m p i curSlot true s = .ok q t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
    refine bind_step (a := kSideOf L M) (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
      (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hk)), ite_eq_left hk]
    refine bind_step loss ?_
    rw [hp]
    refine bind_step fire ?_
    dsimp only
    rw [ite_eq_left qp]
    refine bind_step (fieldRun Market.status ca.rm) (bind_step (fieldRun Market.buffer ca.rm) ?_)
    rw [ite_eq_left (by simp [ha, hb])]
    exact bind_step wind (bind_step entry (bind_step (rfl : realizeWinnerPnl d m p 0 e = .ok 0 e)
      (bind_step pnl (bind_step sync rfl))))
  exact ⟨q, t, nM, nI, run, value ▸ lossPos, value,
    (cv.trans ct).cc rfl rfl (by simp [hc, hl, lockRebal, minU]) (by simp [hc, hl, lockRebal, minU]),
    (StackStep.of_sp step.1 (spv.trans (spe.trans spb))).trans
      (Percolator.Verify.AbstractKernelInvPfl.syncLegMargins_stack pf hi curSlot v t roomV sync), valM, valI⟩
/-- The zero-fee branch performs no CPI and preserves the entire runtime state. -/
theorem liqFeeBlock_zero (d p lp freeCap legLock tokProg vault mint dest dexKey : Ptr) (s : SvmState) :
    TypedLiqPhases.liqFeeBlock d p lp freeCap legLock 0 tokProg vault mint dest dexKey s = .ok () s := rfl
/-- The exact two stack allocations and six stores in the Mode 0 freshness prefix. -/
def freshSetup (mkt pid trail count : Ptr) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 trail
  storeU64 ctx 32 count
  pure ctx
/-- Concrete state of the freshness prefix, useful for stating data-only supplied-market hypotheses. -/
def freshSetupState (mkt pid trail count : Ptr) (s : SvmState) : SvmState :=
  let arr := s.stackSp - 8
  let ctx := arr - 40
  let a := ({ s with stackSp := arr }).writeU64 arr mkt
  let b := ({ a with stackSp := ctx }).writeU64 ctx pid
  (((b.writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) trail).writeU64 (ctx + 32) count
end Percolator.Verify.AbstractLiqForwardHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqForwardHelpers."
