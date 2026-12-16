/-
  Percolator.Verify.AbstractOpenOwnerBandFrame — Band/owner frame closure (`BandOwnerKeep`,
  `BandFields`, `openSettlementSyncOwner`, `openSettlementSettleOwner`).
-/
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractCoreLiveOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerBandFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl

def BandOwnerRegion (m p x : Ptr) : Prop :=
  inSpan (m + Market.markPriceOff) 8 x ∨ inSpan (m + Market.imBpsOff) 8 x ∨
  inSpan (m + Market.mmBpsOff) 8 x ∨ inSpan (p + PortfolioHeader.ownerOff) 32 x

def BandOwnerKeep (m p : Ptr) (s t : SvmState) : Prop :=
  ∀ x, BandOwnerRegion m p x → t.mem x = s.mem x

private theorem bandOwnerClosure {d m p lp : Ptr} (f : Frame d m p lp) :
    Cl (BandOwnerRegion m p) (BandOwnerKeep m p) where
  ofMem h := h
  trans a b x hx := (b x hx).trans (a x hx)
  nstack x hx := by
    have sub {b sz o w : Ptr} (vb : SpanValid b sz) (hf : o.toNat + w.toNat ≤ sz.toNat) (h : inSpan (b + o) w x) :
        STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans vb.1 (vb.inSpan_sub hf h).1
    rcases hx with hx | hx | hx | hx
    · exact sub f.vm (by decide) hx
    · exact sub f.vm (by decide) hx
    · exact sub f.vm (by decide) hx
    · exact sub f.vp (by decide) hx

private def BandOwnerSafe (d m p lp b o w : Ptr) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ o.toNat + w.toNat ≤ Market.size.toNat ∧
    (o.toNat + w.toNat ≤ Market.markPriceOff.toNat ∨ Market.markPriceOff.toNat + 8 ≤ o.toNat) ∧
    (o.toNat + w.toNat ≤ Market.imBpsOff.toNat ∨ Market.imBpsOff.toNat + 8 ≤ o.toNat) ∧
    (o.toNat + w.toNat ≤ Market.mmBpsOff.toNat ∨ Market.mmBpsOff.toNat + 8 ≤ o.toNat)) ∨
  (b = p ∧ o.toNat + w.toNat ≤ PortfolioHeader.size.toNat ∧
    (o.toNat + w.toNat ≤ PortfolioHeader.ownerOff.toNat ∨ PortfolioHeader.ownerOff.toNat + 32 ≤ o.toNat)) ∨
  (b = lp ∧ o.toNat + w.toNat ≤ Leg.size.toNat)

private theorem bandOwnerSafe {d m p lp b o w : Ptr} (f : Frame d m p lp)
    (h : BandOwnerSafe d m p lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ BandOwnerRegion m p x := by
  have reg {x} (hx : BandOwnerRegion m p x) : inSpan m Market.size x ∨ inSpan p PortfolioHeader.size x := by
    rcases hx with hx | hx | hx | hx
    · exact .inl (f.vm.inSpan_sub (by decide) hx)
    · exact .inl (f.vm.inSpan_sub (by decide) hx)
    · exact .inl (f.vm.inSpan_sub (by decide) hx)
    · exact .inr (f.vp.inSpan_sub (by decide) hx)
  rcases h with ⟨rfl, fit⟩ | ⟨rfl, fit, mark, im, mm⟩ | ⟨rfl, fit, own⟩ | ⟨rfl, fit⟩
  · exact ⟨(f.vd.field_noWrap fit).2.1, fun x hx hit =>
      (reg hit).elim (fun hm => not_inSpan_of_spansDisjoint f.dm hm (f.vd.inSpan_sub fit hx))
        (fun hp => not_inSpan_of_spansDisjoint f.dp hp (f.vd.inSpan_sub fit hx))⟩
  · refine ⟨(f.vm.field_noWrap fit).2.1, fun x hx hit => ?_⟩
    rcases hit with hit | hit | hit | hit
    case inr.inr.inr =>
      exact not_inSpan_of_spansDisjoint f.mp (f.vp.inSpan_sub (by decide) hit) (f.vm.inSpan_sub fit hx)
    all_goals
      have := f.vm.field_noWrap (off := Market.markPriceOff) (w := 8) (by decide)
      have := f.vm.field_noWrap (off := Market.imBpsOff) (w := 8) (by decide)
      have := f.vm.field_noWrap (off := Market.mmBpsOff) (w := 8) (by decide)
      have := f.vm.field_noWrap fit
      unfold inSpan at hx hit
      simp only [UInt64.reduceToNat] at hx hit
      omega
  · refine ⟨(f.vp.field_noWrap fit).2.1, fun x hx hit => ?_⟩
    rcases hit with hit | hit | hit | hit
    case inr.inr.inr =>
      have := f.vp.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)
      have := f.vp.field_noWrap fit
      unfold inSpan at hx hit
      simp only [UInt64.reduceToNat] at hx hit
      omega
    all_goals exact not_inSpan_of_spansDisjoint f.mp (f.vp.inSpan_sub fit hx) (f.vm.inSpan_sub (by decide) hit)
  · exact ⟨(f.vl.field_noWrap fit).2.1, fun x hx hit =>
      (reg hit).elim (fun hm => not_inSpan_of_spansDisjoint f.ml (f.vl.inSpan_sub fit hx) hm)
        (fun hp => not_inSpan_of_spansDisjoint f.pl (f.vl.inSpan_sub fit hx) hp)⟩

private theorem bandOwnerStore {d m p lp b o v : Ptr} (f : Frame d m p lp)
    (fit : BandOwnerSafe d m p lp b o 8) : IdK (BandOwnerKeep m p) 0 (storeU64 b o v) :=
  IdK.store64 (bandOwnerClosure f) (bandOwnerSafe f fit).1 (bandOwnerSafe f fit).2

private theorem bandOwnerAdd {d m p lp b o v e : Ptr} (f : Frame d m p lp)
    (fit : BandOwnerSafe d m p lp b o 8) : IdK (BandOwnerKeep m p) 0 (addU64AtErr b o v e) :=
  IdK.add64 (bandOwnerClosure f) (bandOwnerSafe f fit).1 (bandOwnerSafe f fit).2

private theorem bandOwnerSub {d m p lp b o v e : Ptr} (f : Frame d m p lp)
    (fit : BandOwnerSafe d m p lp b o 8) : IdK (BandOwnerKeep m p) 0 (subU64At b o v e) :=
  IdK.sub64 (bandOwnerClosure f) (bandOwnerSafe f fit).1 (bandOwnerSafe f fit).2

private theorem bandOwnerStore8 {d m p lp b o : Ptr} {v : UInt8} (f : Frame d m p lp)
    (fit : BandOwnerSafe d m p lp b o 1) : IdK (BandOwnerKeep m p) 0 (storeU8 b o v) :=
  IdK.store8 (bandOwnerClosure f) (bandOwnerSafe f fit).2

local macro "bandOwner_fit" : tactic => `(tactic| (
  unfold BandOwnerSafe
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
local macro "bandOwner_steps" : tactic => `(tactic| first
  | with_reducible exact bandOwnerStore f (by bandOwner_fit)
  | with_reducible exact bandOwnerAdd f (by bandOwner_fit)
  | with_reducible exact bandOwnerSub f (by bandOwner_fit)
  | with_reducible exact bandOwnerStore8 f (by bandOwner_fit)
  | ik_step c)

set_option hygiene false in
local macro "bandOwner_idk" : tactic => `(tactic| (
  have c := bandOwnerClosure f
  apply IdK.mono
  · ikunf
    repeat bandOwner_steps
  · omega))

private theorem bandOwnerSync {d m p i cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (BandOwnerKeep m p) 40 (syncLegMargins m p i cur) := by
  have f := pf.leg hi
  unfold syncLegMargins activeEffQty effQtyCeil computeMarginWithAdlFloor computeMarginReq
  bandOwner_idk

private theorem bandOwnerLoser {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) :
    IdK (BandOwnerKeep m p) 0 (creditMarketFromLoser d m v) := by
  unfold creditMarketFromLoser
  bandOwner_idk

private theorem bandOwnerWriteOff {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) (ab : Bool) :
    IdK (BandOwnerKeep m p) 0 (writeOffShortfall d m v ab) := by
  have c := bandOwnerClosure f
  apply IdK.mono
  · unfold writeOffShortfall
    ikunf
    repeat first | with_reducible exact bandOwnerLoser f _ | bandOwner_steps
  · omega

private theorem bandOwnerFirewall {d m p lp : Ptr} (f : Frame d m p lp) (v loss : Ptr) (ab : Bool) :
    IdK (BandOwnerKeep m p) 0 (settleFirewallLoss d m p lp v loss ab) := by
  have c := bandOwnerClosure f
  apply IdK.mono
  · unfold settleFirewallLoss
    ikunf
    repeat first
      | with_reducible exact bandOwnerWriteOff f _ _
      | with_reducible exact bandOwnerLoser f _
      | bandOwner_steps
  · omega

private theorem bandOwnerFronted {d m p lp : Ptr} (f : Frame d m p lp) (v pool tot ins : Ptr) :
    IdK (BandOwnerKeep m p) 0 (realizeFrontedPnl d m p v pool tot ins) := by
  unfold realizeFrontedPnl
  bandOwner_idk

private theorem bandOwnerWinner {d m p lp : Ptr} (f : Frame d m p lp) (v : Ptr) :
    IdK (BandOwnerKeep m p) 8 (realizeWinnerPnl d m p v) := by
  have c := bandOwnerClosure f
  apply IdK.mono
  · unfold realizeWinnerPnl
    ikunf
    repeat first | with_reducible exact bandOwnerFronted f _ _ _ _ | bandOwner_steps
  · omega

theorem bandOwnerSettle {d m p i cur : Ptr} {ab : Bool} (pf : PFrame d m p)
    (hi : i.toNat < 8) : IdK (BandOwnerKeep m p) 56 (settleAndRefreshLeg d m p i cur ab) := by
  have f := pf.leg hi
  have c := bandOwnerClosure f
  apply IdK.mono
  · unfold settleAndRefreshLeg mulDiv64Sat mulDiv64CeilSat creditSatGain
    ikunf
    repeat first
      | with_reducible exact bandOwnerSync pf hi
      | with_reducible exact bandOwnerFirewall f _ _ _
      | with_reducible exact bandOwnerWinner f _
      | bandOwner_steps
  · omega

theorem bandOwner_owner {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (keep : BandOwnerKeep m p s t) : (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner :=
  readPubkey_eq_of_memEqRange
    ((pf.vp.mono (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat)).field_noWrap
      (off := PortfolioHeader.ownerOff) (w := 32) (by decide)).2.1
    fun x hx => keep x (.inr (.inr (.inr hx)))

theorem openSettlementSyncOwner {d m p i cur : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (run : syncLegMargins m p i cur s = .ok () t) (room : StackRoom s 40) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 :=
  let h := (bandOwnerSync pf hi).run (fun _ => room) run
  ⟨bandOwner_owner pf h.2, h.1⟩

theorem openSettlementSettleOwner {d m p i cur r : Ptr} {ab : Bool} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (run : settleAndRefreshLeg d m p i cur ab s = .ok r t) (room : StackRoom s 56) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 56 :=
  let h := (bandOwnerSettle pf hi).run (fun _ => room) run
  ⟨bandOwner_owner pf h.2, h.1⟩

def BandFields (s : SvmState) (m : Ptr) :=
  ((Market.read s m).markPrice, (Market.read s m).imBps, (Market.read s m).mmBps)

theorem bandFields_of_ownerKeep {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (keep : BandOwnerKeep m p s t) : BandFields t m = BandFields s m :=
  Prod.ext
    (readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.markPriceOff) (w := 8) (by decide)).2.1
      fun x hx => keep x (.inl hx))
    (Prod.ext
      (readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.imBpsOff) (w := 8) (by decide)).2.1
        fun x hx => keep x (.inr (.inl hx)))
      (readU64_eq_of_mem_agree (pf.vm.field_noWrap (off := Market.mmBpsOff) (w := 8) (by decide)).2.1
        fun x hx => keep x (.inr (.inr (.inl hx)))))

theorem bandFields_frame {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} {W : Ptr → Prop}
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s t)
    (avoid : ∀ x, (inSpan (m + Market.markPriceOff) 8 x ∨ inSpan (m + Market.imBpsOff) 8 x ∨
      inSpan (m + Market.mmBpsOff) 8 x) → ¬ W x) : BandFields t m = BandFields s m := by
  have keep {off : Ptr} (hFit : off.toNat + (8 : UInt64).toNat ≤ Market.size.toNat)
      (hAv : ∀ x, inSpan (m + off) 8 x → ¬ W x) :
      t.readU64 (m + off) = s.readU64 (m + off) :=
    readU64_eq_of_mem_agree (pf.vm.field_noWrap (w := 8) hFit).2.1 fun x hx =>
      have whole := pf.vm.inSpan_sub (w := 8) hFit hx
      have lo := pf.vm.1
      frame.mem x (not_or_intro (by
        unfold inSpan at whole
        omega) (hAv x hx))
  exact Prod.ext (keep (by decide) fun x hx => avoid x (.inl hx))
    (Prod.ext (keep (by decide) fun x hx => avoid x (.inr (.inl hx)))
      (keep (by decide) fun x hx => avoid x (.inr (.inr hx))))

theorem openRawLegOwner
    {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
  refine ⟨?_, (rawLeg_frame pf hi room run).stack⟩
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side
  all_goals simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      simpa only using congrArg PortfolioHeader.owner finish.rh

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerBandFrame."
end Percolator.Verify.AbstractOpenOwnerBandFrame
