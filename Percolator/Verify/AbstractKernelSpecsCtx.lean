/-
  Percolator.Verify.AbstractKernelSpecsCtx
  Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`), step macros, leg-slot frames.
-/
import LeanSVM
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.HandlerStepAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedChainComposition
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
local instance (p : Ptr) : PureOp (Percolator.Core.Kernels.pubkeyIsZero p) :=
  ⟨fun s b s' h => PeelFrameAuto.pureM_pubkeyIsZero p s b s' h⟩
/-! ### 1. Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`) -/
structure Frame (d m p lp : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PortfolioHeader.size
  vl : SpanValid lp Leg.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PortfolioHeader.size
  dl : spansDisjoint d Dex.size lp Leg.size
  mp : spansDisjoint m Market.size p PortfolioHeader.size
  ml : spansDisjoint m Market.size lp Leg.size
  pl : spansDisjoint p PortfolioHeader.size lp Leg.size
def Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨
  inFieldSpans p PortfolioHeader.fieldSpans x ∨ inFieldSpans lp Leg.fieldSpans x
structure Ctx (s0 s : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  rh : PortfolioHeader.read s p = H
  rl : Leg.read s lp = L
  w : MemStackOr s0 s (Wall d m p lp)
theorem Ctx.init {s : SvmState} {d m p lp : Ptr} :
    Ctx s s d m p lp (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s lp) :=
  ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
theorem Ctx.trans {s0 s s' : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader}
    {L L' : Leg} (c : Ctx s0 s d m p lp D M H L) (c' : Ctx s s' d m p lp D' M' H' L') :
    Ctx s0 s' d m p lp D' M' H' L' := ⟨c'.rd, c'.rm, c'.rh, c'.rl, MemStackOr.trans_same c.w c'.w⟩
theorem fit1 {sp : FieldSpan} {n : Nat} (h : sp.off.toNat + sp.size.toNat ≤ n) :
    ∀ g ∈ [sp], g.off.toNat + g.size.toNat ≤ n := fun _ hg => List.mem_singleton.mp hg ▸ h
private theorem wall_upd {s0 s s' : SvmState} {d m p lp base : Ptr} {sp : FieldSpan} {fs : List FieldSpan}
    (hmem : sp ∈ fs) (inj : ∀ {x}, inFieldSpans base fs x → Wall d m p lp x)
    (hw0 : MemStackOr s0 s (Wall d m p lp)) (hw : StructMemWrites base [sp] s s') :
    MemStackOr s0 s' (Wall d m p lp) :=
  hw0.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => inj ⟨_, List.mem_singleton.mp hg ▸ hmem, hx⟩) hw)
theorem Ctx.wD {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {D' : Dex} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Dex.size.toNat) (hmem : sp ∈ Dex.fieldSpans)
    (hr : Dex.read s' d = D') (hw : StructMemWrites d [sp] s s') : Ctx s0 s' d m p lp D' M H L :=
  ⟨hr, (Market.read_eq_of_structMemWrites f.vm f.vd (fit1 hfit) (spansDisjoint_symm f.dm) hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vd (fit1 hfit) (spansDisjoint_symm f.dp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vd (fit1 hfit) (spansDisjoint_symm f.dl) hw).trans c.rl,
   wall_upd hmem Or.inl c.w hw⟩
theorem Ctx.wM {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {M' : Market} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat) (hmem : sp ∈ Market.fieldSpans)
    (hr : Market.read s' m = M') (hw : StructMemWrites m [sp] s s') : Ctx s0 s' d m p lp D M' H L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vm (fit1 hfit) f.dm hw).trans c.rd, hr,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vm (fit1 hfit) (spansDisjoint_symm f.mp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vm (fit1 hfit) (spansDisjoint_symm f.ml) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wH {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {H' : PortfolioHeader} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ PortfolioHeader.size.toNat) (hmem : sp ∈ PortfolioHeader.fieldSpans)
    (hr : PortfolioHeader.read s' p = H') (hw : StructMemWrites p [sp] s s') : Ctx s0 s' d m p lp D M H' L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vp (fit1 hfit) f.dp hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vp (fit1 hfit) f.mp hw).trans c.rm, hr,
   (Leg.read_eq_of_structMemWrites f.vl f.vp (fit1 hfit) (spansDisjoint_symm f.pl) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wL {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {L' : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat) (hmem : sp ∈ Leg.fieldSpans)
    (hr : Leg.read s' lp = L') (hw : StructMemWrites lp [sp] s s') : Ctx s0 s' d m p lp D M H L' :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vl (fit1 hfit) f.dl hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vl (fit1 hfit) f.ml hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vl (fit1 hfit) f.pl hw).trans c.rh, hr,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inr) c.w hw⟩
/-! ### 2. Step macros & O(1) peel tactics -/
set_option hygiene false
macro "bdn " x:rcasesPat s:rcasesPat k:rcasesPat : tactic => `(tactic| (
  obtain ⟨$x, $s, $k, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try clear h
  have h := hb
  clear hb))
macro "bd" : tactic => `(tactic| bdn v _ hk)
macro "fin" : tactic => `(tactic| obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h)
macro "getX " L:ident r:ident : tactic => `(tactic| (
  replace h := HandlerStepAuto.step_get ($L _) h
  rw [c.$r] at h))
macro "setX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, w⟩ := $L _ _ _ _ f.$v hk
  rw [c.$r] at r
  have c := c.$w f (by decide) (by decide) r w))
macro "adX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "sbX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "getD " L:ident : tactic => `(tactic| getX $L rd)
macro "adD " L:ident : tactic => `(tactic| adX $L vd wD rd)
macro "sbD " L:ident : tactic => `(tactic| sbX $L vd wD rd)
macro "getM " L:ident : tactic => `(tactic| getX $L rm)
macro "setM " L:ident : tactic => `(tactic| setX $L vm wM rm)
macro "sbM " L:ident : tactic => `(tactic| sbX $L vm wM rm)
macro "setH " L:ident : tactic => `(tactic| setX $L vp wH rh)
macro "adH " L:ident : tactic => `(tactic| adX $L vp wH rh)
macro "sbH " L:ident : tactic => `(tactic| sbX $L vp wH rh)
macro "getL " L:ident : tactic => `(tactic| getX $L rl)
macro "setL " L:ident : tactic => `(tactic| setX $L vl wL rl)
macro "gtL " L:ident : tactic => `(tactic| getL $L)
macro "gtM " L:ident : tactic => `(tactic| getM $L)
theorem kAddU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl
theorem kSubU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((subU64At_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl
private def peelBindStep (h : Lean.Ident) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let evs (ts : Array (Lean.TSyntax `tactic)) := ts.forM Lean.Elab.Tactic.evalTactic
    let id := Lean.mkIdentFrom h.raw
    let ty0 ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs0, _) := ty0.eq? | throwError "peel: not eq"
    let hd0 := lhs0.appFn!.getAppFn
    if !(hd0.isConstOf ``Bind.bind || hd0.isConstOf ``SolanaM.bind) then
      evs #[← `(tactic| try dsimp only at $h:ident)]
    Lean.Elab.Tactic.withMainContext do
    let ty ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs, _) := ty.eq? | throwError "peel: not eq"
    let (hd, args) := (lhs.appFn!.getAppFn, lhs.appFn!.getAppArgs)
    let act? := if hd.isConstOf ``Bind.bind && args.size ≥ 5 then some args[4]!
      else if hd.isConstOf ``SolanaM.bind && args.size ≥ 3 then some args[2]! else none
    let some nm := (act?.bind (·.getAppFn.constName?)) | throwError "peel: not bind"
    let .str pre s := nm | throwError "peel: non-str"
    let (hg, hn) := (id `hg, id `hn)
    let st? := if pre == ``Dex then some (`vd, `wD, `rd) else if pre == ``Market then some (`vm, `wM, `rm)
      else if pre == ``PortfolioHeader then some (`vp, `wH, `rh) else if pre == ``Leg then some (`vl, `wL, `rl)
      else none
    if let some (v, w, r) := st? then
      if s.startsWith "get_" then
        let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
        let proj := id (``Ctx ++ r)
        let c := id `c
        evs #[← `(tactic| replace $h := HandlerStepAuto.step_get ($lem _) $h),
          ← `(tactic| rw [$proj $c] at $h:ident)]
      else
        let (vId, wId, rId) := (id v, id w, id r)
        let lem := id (Lean.Name.str pre ("read_after_" ++ s))
        if s.startsWith "set_" then evs #[← `(tactic| setX $lem $vId $wId $rId)]
        else if s.startsWith "add_" then evs #[← `(tactic| adX $lem $vId $wId $rId)]
        else if s.startsWith "sub_" then evs #[← `(tactic| sbX $lem $vId $wId $rId)]
        else if s.startsWith "require_" then
          let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
          evs #[← `(tactic| obtain ⟨$hg, $h⟩ := HandlerStepAuto.step_guard ($lem _ _ _) $h)]
        else throwError "peel: op {nm}"
    else if nm == ``LeanSVM.checkedAdd64 || nm == ``LeanSVM.checkedSub64 then
      let lem := id (if nm == ``LeanSVM.checkedAdd64 then ``SvmPeel.bind_checkedAdd64_ok
        else ``SvmPeel.bind_checkedSub64_ok)
      evs #[← `(tactic| obtain ⟨$hn, $h⟩ := $lem $h)]
    else if nm == ``LeanSVM.SolanaM.require || nm == ``LeanSVM.requireKeyEq then
      let lem := id (if nm == ``LeanSVM.SolanaM.require then ``SvmPeel.bind_require_ok
        else ``PeelFrameAuto.bind_requireKeyEq_ok)
      evs #[← `(tactic| obtain ⟨$hg, $h⟩ := $lem $h)]
    else if nm == ``Percolator.Core.Kernels.pubkeyIsZero then
      evs #[← `(tactic| replace $h := PeelFrameAuto.bind_pubkeyIsZero_ok $h)]
    else if [``LeanSVM.loadU8, ``LeanSVM.loadU64, ``LeanSVM.rawLoadU64, ``LeanSVM.AccountView.dataLen].contains nm then
      let lem := id (`LeanSVM.Verify.SvmPeel ++ Lean.Name.mkSimple ("bind_" ++ s ++ "_ok"))
      evs #[← `(tactic| replace $h := $lem $h)]
    else throwError "peel: unsupported op {nm}"
elab "ctx_peel_step " h:ident : tactic => peelBindStep h
macro "ctx_peel " h:ident : tactic => `(tactic| repeat ctx_peel_step $h)
set_option hygiene true
/-! ### 3. `UInt64` bridges & portfolio-level framing -/
theorem u64_add_toNat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := toNat_add_eq h
theorem u64_sub_toNat {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := toNat_sub_eq h
theorem u64_pos_iff {x : UInt64} : x > 0 ↔ 0 < x.toNat := gt_iff_lt.trans UInt64.lt_iff_toNat_lt
theorem u64_eq_zero_of_not_pos {x : UInt64} (h : ¬ x > 0) : x = 0 := by u64_arith
def minU (a b : UInt64) : UInt64 := if a < b then a else b
theorem minU_toNat (a b : UInt64) : (minU a b).toNat = min a.toNat b.toNat := by
  grind [minU]
def bucketSum (D : Dex) : Nat :=
  D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat + D.totalBuffer.toNat
def Cons5 (D : Dex) : Prop := bucketSum D = D.vaultBalance.toNat
theorem memStackOr_false_of_stack {s s' : SvmState}
    (h : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : MemStackOr s s' (fun _ => False) :=
  MemStackOr.of_stack_writes _ h
theorem Ctx.stackOnly {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) (hs : MemStackOr s s' (fun _ => False)) :
    Ctx s0 s' d m p lp D M H L :=
  ⟨(Dex.read_eq_of_memStackOr f.vd hs (fun _ _ h => h)).trans c.rd,
   (Market.read_eq_of_memStackOr f.vm hs (fun _ _ h => h)).trans c.rm,
   (PortfolioHeader.read_eq_of_memStackOr f.vp hs (fun _ _ h => h)).trans c.rh,
   (Leg.read_eq_of_memStackOr f.vl hs (fun _ _ h => h)).trans c.rl,
   MemStackOr.trans_same c.w (MemStackOr.weaken (fun _ => False.elim) hs)⟩
theorem inFieldSpans_inSpan {base sz : UInt64} {fs : List FieldSpan} (hv : SpanValid base sz)
    (hfit : ∀ g ∈ fs, g.off.toNat + g.size.toNat ≤ sz.toNat) {x : UInt64} (h : inFieldSpans base fs x) :
    inSpan base sz x :=
  h.elim fun g ⟨hg, hx⟩ => hv.inSpan_sub (hfit g hg) hx
theorem c_max : MAX_LEGS.toNat = 8 := rfl
theorem c_leg : Leg.size.toNat = 104 := rfl
theorem c_hdr : PortfolioHeader.size.toNat = 144 := rfl
theorem c_dex : Dex.size.toNat = 136 := rfl
theorem c_mkt : Market.size.toNat = 464 := rfl
theorem c_pfl : PflOff.size.toNat = 976 := rfl
structure PFrame (d m p : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PflOff.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PflOff.size
  mp : spansDisjoint m Market.size p PflOff.size
/-- The runtime portfolio array, with its certified header size, stride and capacity. -/
def legLayout := TypedArrayAuto.ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
theorem legLayout_ptr (p i : Ptr) : legLayout.elemPtr p i.toNat = legPtrAt p i :=
  legLayout.elemPtr_u64 p i
theorem PFrame.arr {d m p : Ptr} (pf : PFrame d m p) : ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS :=
  TypedArrayAuto.ArrayLayout.Valid.to_arraySlotFrame legLayout (by decide) pf.vp
theorem legPtrAt_eq (p i : UInt64) : legPtrAt p i = arraySlotPtr p PortfolioHeader.size Leg.size i := rfl
theorem legPtrAt_toNat {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    (legPtrAt p i).toNat = p.toNat + 144 + i.toNat * 104 := by
  rw [legPtrAt_eq, pf.arr.slotPtr_toNat (c_max ▸ hi), c_hdr, c_leg]
theorem PFrame.leg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    Frame d m p (legPtrAt p i) := by
  rw [← legLayout_ptr]
  have elem := legLayout.elemSpan_within_totalSpan pf.vp hi
  have hdr := legLayout.hdrSpan_within_totalSpan (base := p)
  have hd : (legLayout.totalSpan p).Disjoint (d, Dex.size) := spansDisjoint_symm pf.dp
  have hm : (legLayout.totalSpan p).Disjoint (m, Market.size) := spansDisjoint_symm pf.mp
  exact ⟨pf.vd, pf.vm, legLayout.hdrSpan_valid pf.vp, legLayout.elemSpan_valid pf.vp hi, pf.dm,
    (hdr.disjoint hd).symm, (elem.disjoint hd).symm,
    (hdr.disjoint hm).symm, (elem.disjoint hm).symm, legLayout.hdrSpan_disjoint_elemSpan pf.vp hi⟩
theorem legs_disj {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : i ≠ j) : spansDisjoint (legPtrAt p i) Leg.size (legPtrAt p j) Leg.size :=
  pf.arr.arraySlot_disj_other (c_max ▸ hi) (c_max ▸ hj) hne
theorem Ctx.other_leg {s0 s : SvmState} {d m p : Ptr} {i j : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) : Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have fj := pf.leg hj
  refine Leg.read_eq_of_memStackOr fj.vl c.w fun x hx hW => ?_
  rcases hW with h | h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.dl) (inFieldSpans_inSpan fj.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.ml) (inFieldSpans_inSpan fj.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.pl) (inFieldSpans_inSpan fj.vp (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (legs_disj pf hj hi hne.symm)
      (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h) hx
/-! ### 4. Waterfall accounting -/
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
