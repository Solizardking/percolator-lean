import Percolator.Verify.AbstractTradeWire3Base
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
theorem winner_credit {d m p lp : Ptr} (f : Frame d m p lp) {pos ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)
  unfold realizeWinnerPnl at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
  ctx_peel h
  split at h
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
  split at h
  · ctx_peel h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    unfold PortfolioCreditDelta
    rw [c.rd, c.rh]
    dsimp only
    u64_arith
  ctx_peel h
  split at h
  · ctx_peel h
    by_cases hb : ((Market.read s m).maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hk
      exact .of_ctx c (fronted_credit f h)
    · exact .of_ctx (c.stackOnly f (mulDiv64_step room hk).2.2.2.1) (fronted_credit f h)
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
private theorem rwp_rule {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (vp : SpanValid p PflOff.size) {posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hSp : StackRoom s 8) : SymExec.SymFrame
    (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
theorem findOrAllocLegSlot_pres {d m p : Ptr} (pf : PFrame d m p) (mktKey : Ptr) (mid : UInt64) {slotIdx : UInt64}
    {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') : slotIdx.toNat < 8 ∧
    (Leg.read s' (legPtrAt p slotIdx)).active ≠ 0 ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧ PflPres s s' p
    ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have alloc := AbstractKernelInvPfl.allocation_effect pf h
  refine ⟨alloc.bound, alloc.active, alloc.header, alloc.others, ⟨by rw [alloc.header], by rw [alloc.header], ?_⟩,
    fun x hx => alloc.memory x fun hw => hx (.inr hw), alloc.stack, alloc.slot⟩
  have update := activeLockedSum_upd alloc.bound alloc.others
  simp only [alloc.active, ↓reduceIte, alloc.locked] at update
  intro eqPre
  simp only [PflExact, alloc.header] at eqPre ⊢
  split at update
  all_goals simp_all only [UInt64.toNat_zero, Nat.add_zero, Nat.add_right_cancel_iff]
theorem freeLegIfEmpty_pres {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} (h : freeLegIfEmpty p slotIdx s = .ok () s') : Dex.read s' d = Dex.read s d ∧ Market.read s' m =
    Market.read s m ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧ PflPres s s' p
    ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have release := release_effect (pf.leg hi).vl h
  obtain ⟨other, header, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites release.memory)
  refine ⟨dex, mkt, header, other, ⟨by rw [header], by rw [header], fun pre => ?_⟩,
    fun x hx => release.memory x fun hw => hx (.inr (legPtrAt_inSpan_pfl pf hi hw)), release.stack, release.slot⟩
  by_cases empty : releasable (Leg.read s (legPtrAt p slotIdx))
  · have sum := activeLockedSum_upd hi other
    simp only [release.clear empty, empty.1, empty.2.2.2.2, zeroLeg, ↓reduceIte, UInt64.toNat_zero, Nat.add_zero] at sum
    simpa only [PflExact, header, sum] using pre
  · rwa [release.keep empty]
private theorem wos_rule {d m sf r : UInt64} {s s' : SvmState} (h : writeOffShortfall d m sf false s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 := by
  unfold writeOffShortfall at h
  split at h
  · exact ruleOf (.of_eq ((pure_ok_iff ..).mp h).2 _ _)
  · exact nomatch h
private theorem cap_rule {d m capDeb : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    {s s' : SvmState} (h : capStep d m capDeb s = .ok () s') :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [capStep, creditMarketFromLoser]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
private theorem writeOff_false_state {d m sf ret : UInt64} {s t : SvmState}
    (h : writeOffShortfall d m sf false s = .ok ret t) : t = s := by
  unfold writeOffShortfall at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · exact nomatch h
private theorem firewall_credit {d m p lp pp loss : Ptr} {s t : SvmState} {r : UInt64 × UInt64} (f : Frame d m p lp)
    (h : settleFirewallLoss d m p lp pp loss false s = .ok r t) : PortfolioCreditDelta d p s t := by
  let D := Dex.read s d
  let H := PortfolioHeader.read s p
  let L := Leg.read s lp
  let pb := minU loss pp
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D (Market.read s m) H L := .init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨_, c, _, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨_, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨_, _, c, hH3, _, locked⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain rfl := writeOff_false_state hk
  bd
  obtain ⟨_, _, c, enough, hD3, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold PortfolioCreditDelta
  rw [c.rd, c.rh, hD3, hH3, hH2]
  dsimp only
  have fdBound : fd.toNat = min (loss - pb).toNat H.capital.toNat := minU_toNat (loss - pb) H.capital
  have ldBound : ld.toNat = min (loss - pb - fd).toNat L.lockedMm.toNat := minU_toNat (loss - pb - fd) L.lockedMm
  have lockBound : ld.toNat ≤ H.totalLockedMm.toNat := by
    by_cases pos : ld > 0
    · simpa only [hH2] using locked pos
    · simp [u64_eq_zero_of_not_pos pos]
  have fdLe : fd.toNat ≤ (loss - pb).toNat := by omega
  rw [toNat_sub_eq fdLe] at ldBound
  have noWrap : fd.toNat + ld.toNat < 2 ^ 64 := by
    have := (loss - pb).toNat_lt
    omega
  rw [toNat_add_eq noWrap] at enough
  rw [toNat_sub_eq (by omega : fd.toNat ≤ H.capital.toNat), toNat_sub_eq lockBound,
    toNat_sub_eq ((toNat_add_eq noWrap).symm ▸ enough), toNat_add_eq noWrap]
  dsimp only [D, H] at *
  omega
private theorem firewall_frame {d m p : Ptr} (pf : PFrame d m p) {i pp loss : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} {r : UInt64 × UInt64} (h : settleFirewallLoss d m p (legPtrAt p i) pp loss false s = .ok r t) :
    SymExec.SymFrame (TriWall d m p) s t ∧ StackStep s t 0 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  rw [sfl_eq_model] at h
  svm_symexec +split h using [sflModel, burnStep, freeStep, lockStep, wos_rule, cap_rule]
  all_goals
    unfold TriWall
    exact ⟨hframe.weaken (by svm_wall_sub), hstack⟩
theorem tail_credit {d m p i cur pp r0 ret : Ptr} {s t : SvmState} (pf : PFrame d m p) (hi : i.toNat < 8)
    (room : StackRoom s 48) (h : tailK d m p i cur pp r0 s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p i)
  unfold tailK at h
  bdn v mid hk
  have credit := winner_credit f (room.mono (by decide)) hk
  obtain ⟨D2, M2, H2, c2, _, _, _, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s mid rfl rfl rfl rfl (room.mono (by decide)) hk)
  have c := c.trans c2
  have step := (rwp_rule pf.vd pf.vm pf.vp hk (room.mono (by decide))).2
  setL Leg.read_after_set_posPnl
  have available := MathSpecs.StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))
  bdn v4 last hk4
  obtain ⟨_, _, _, _, ctx, lock, _⟩ := syncLegMargins_spec pf hi cur _ last
    c.rd c.rm c.rh c.rl available hk4
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold PortfolioCreditDelta at credit ⊢
  rw [ctx.rd, ctx.rh]
  rw [c2.rd, c2.rh] at credit
  exact (congrArg (fun n => n + (Dex.read s d).totalCapital.toNat) lock.1).trans credit
theorem fin_credit {d m p i cur k pp r0 ret : Ptr} {s t : SvmState} (pf : PFrame d m p) (hi : i.toNat < 8)
    (room : StackRoom s 48) (h : finK d m p i cur k pp r0 s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p i)
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact .of_ctx c (tail_credit pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) h)
theorem portfolio_of_lockMove {d m p i : Ptr} {s t : SvmState} {D M H L} (pf : PFrame d m p) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt p i)).active ≠ 0) (ctx : Ctx s t d m p (legPtrAt p i) D M H L)
    (move : LockMove (PortfolioHeader.read s p) H (Leg.read s (legPtrAt p i)) L) : PflPres s t p ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧ ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have ids := move.identity
  simp only [Prod.mk.injEq] at ids
  have other (j : Ptr) (hj : j.toNat < 8) (ne : j ≠ i) := Ctx.other_leg pf hi hj ne.symm ctx
  refine ⟨⟨ctx.rh ▸ ids.1, ctx.rh ▸ ids.2.1, fun (eq : (PortfolioHeader.read s p).totalLockedMm.toNat = _) => ?_⟩,
    (congrArg Leg.active ctx.rl).trans ids.2.2, other⟩
  have sum := activeLockedSum_upd hi other
  simp only [ctx.rl, ids.2.2, active, ↓reduceIte] at sum
  have := move.balance (eq ▸ activeLockedSum_ge s p hi active)
  simp only [PflExact, ctx.rh]
  omega
theorem settleAndRefreshLeg_frame {d m p slotIdx curSlot : Ptr} {s s' : SvmState} {rr : UInt64} (pf : PFrame d m p)
    (hi : slotIdx.toNat < 8) (hSp : StackRoom s 56) (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s')
    : AccountFrameAuto.StepFrame (TriWall d m p) 56 s s' := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  unfold settleAndRefreshLeg at h
  svm_symexec +split h using [mulDiv64Sat, ceilSat_frame, creditSatGain, firewall_frame,
    rwp_rule, syncLegMargins_frame]
  all_goals
    unfold TriWall
    svm_step_compose
    all_goals exact fun _ => id
theorem settleAndRefreshLeg_pres {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} {rr : UInt64} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (hSp : StackRoom s 56) (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') : DexPres (Dex.read s d)
    (Dex.read s' d) ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧ MemBelowSpOr s
    s' (TriWall d m p) ∧ StackStep s s' 56 ∧ s'.slot = s.slot := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, buckets, vault, _, _, move, market⟩, noLoss⟩ :=
    settleAndRefreshLeg_core pf hi curSlot false s s' rr rfl rfl rfl rfl hSp loss winner h
  obtain ⟨magic, mint, pda, mmagic, dex, front, num, den, frozen⟩ :=
    (by simpa only [settlementKeys, Prod.mk.injEq] using market.keys)
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct ctx move
  have stable := market.status (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
  have fr := settleAndRefreshLeg_frame pf hi hSp h
  refine ⟨ctx.rd ▸ ⟨magic, mint, pda, vault, fun eq => buckets.trans (eq.trans (congrArg UInt64.toNat vault).symm)⟩,
    ctx.rm ▸ ⟨mmagic, dex, stable, front, num, den, frozen, market.inv⟩, pfl, active, other,
    fr.mem, fr.stack, fr.slotEq⟩
/-- Non-bankrupt bilateral settlement conserves portfolio credit exactly. -/
theorem settleAndRefreshLeg_credit {d m p : Ptr} (pf : PFrame d m p)
    {i cur ret : UInt64} {s t : SvmState} (hi : i.toNat < 8) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur false s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  let L := Leg.read s (legPtrAt p i)
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) L := .init
  obtain ⟨hSF, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    ctx_peel h
    have denom : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else
      Market.kShortOff) = kS at h
    by_cases hg : kS > L.entryK
    · simp only [hg, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, step⟩ := mulDiv64Sat_spec denom (room.mono (by decide)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨_, stack, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      exact .of_ctx (c.trans cB) (fin_credit pf hi
        (MathSpecs.StackStep.room_after room (StackStep.of_sp step.1 stack)) h)
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨_, step⟩ := mulDiv64CeilSat_spec denom (room.mono (by decide)) hk1
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        have lossCredit := PortfolioCreditDelta.of_ctx c (firewall_credit f hk2)
        obtain ⟨_, _, noLoss, _, _, _, _, _, cB, _⟩ :=
          settleFirewallLoss_spec f L.posPnl loss false _ sB x c.rd c.rm c.rh c.rl hk2
        have zero : x.snd = 0 := Classical.byContradiction fun ne => Bool.false_ne_true (noLoss ne)
        simp only [zero, UInt64.lt_irrefl, ↓reduceIte] at h
        exact lossCredit.trans (fin_credit pf hi
          (MathSpecs.StackStep.room_after room (StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2))) h)
      · simp only [hl, ↓reduceIte] at h
        exact fin_credit pf hi (room.mono (by decide)) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact tail_credit pf hi (room.mono (by decide)) h
theorem rawLeg_credit {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8} (pf : PFrame d m p)
    (hi : i.toNat < 8) (room : StackRoom s 40) (run : AbstractKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := .init
  cases side
  all_goals
    simp only [AbstractKernelInvPfl.rawLegOp, debitLegRaw, creditLegRaw] at run
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → AbstractKernelInvPfl.addU64AtErr_sp,
            → AbstractKernelInvPfl.subU64At_sp])) h
      unfold PortfolioCreditDelta
      rw [finish.rd, finish.rh]
      exact congrArg (fun n => n + (Dex.read s d).totalCapital.toNat) lock.1
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
