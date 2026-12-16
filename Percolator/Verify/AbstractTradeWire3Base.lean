import LeanSVM.Verify
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.AbstractKernelInvPfl
import Percolator.Verify.AbstractKernelInvMkt
import Percolator.Verify.AbstractTradeAndLiqSpecs
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W
theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl
theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop} (hb : b1 ≤ b2)
    (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) : MemBelowBoundOr b2 s s' W2 :=
  fun x hx => h x fun h12 => hx (h12.imp (fun h1 => Nat.lt_of_lt_of_le h1 hb) (hw x))
theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)
theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := SymExec.MemBelowBoundOr.to_memStackOr h hHi
theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop} (_hv : SpanValid base sz)
    (hLo : STACK_MEM_HI.toNat ≤ base.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) : AccMemUnchanged s s' base sz := by
  exact HandlerAuto.MemBelowBoundOr.read_eq_of_disj h (Nat.le_trans hHi hLo) hDisj
/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOKB.weaken {s s' : SvmState} {k : Nat} {W : Ptr → Prop} (h : StepOKB s s' k) :
    MemBelowSpOr s s' W := h.2.1.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)
/-! ### Record-level preservation predicates matching `TypedChainGlobalInvAt` & `AuthFrozen` -/
def DexPres (D D' : Dex) : Prop :=
  D'.magic = D.magic ∧
  D'.quoteMint = D.quoteMint ∧
  D'.vaultPda = D.vaultPda ∧
  D'.vaultBalance = D.vaultBalance ∧
  (DexBucketsConserved D → DexBucketsConserved D')
theorem DexPres.refl (D : Dex) : DexPres D D := ⟨rfl, rfl, rfl, rfl, id⟩
theorem DexPres.trans {D1 D2 D3 : Dex} (h12 : DexPres D1 D2) (h23 : DexPres D2 D3) : DexPres D1 D3 :=
  let ⟨a1, a2, a3, a4, a5⟩ := h12
  let ⟨b1, b2, b3, b4, b5⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5 ∘ a5⟩
def MktPres (M M' : Market) : Prop :=
  M'.magic = M.magic ∧
  M'.dex = M.dex ∧
  M'.status = M.status ∧
  M'.maxFrontBps = M.maxFrontBps ∧
  M'.resolvedNum = M.resolvedNum ∧
  M'.resolvedDen = M.resolvedDen ∧
  mktFrozenFields M' = mktFrozenFields M ∧
  (MktGlobalInv M → MktGlobalInv M')
theorem MktPres.refl (M : Market) : MktPres M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem MktPres.trans {M1 M2 M3 : Market} (h12 : MktPres M1 M2) (h23 : MktPres M2 M3) : MktPres M1 M3 :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h12
  let ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8 ∘ a8⟩
/-- Sum of `lockedMm` over active leg slots (`active ≠ 0`), matching `TypedChainComposition.legSum`. -/
def activeLockedSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat).sum
def PflExact (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = activeLockedSum s p
def PflPres (s s' : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex ∧
  (PflExact s p → PflExact s' p)
theorem PflPres.refl (s : SvmState) (p : Ptr) : PflPres s s p := ⟨rfl, rfl, id⟩
theorem PflPres.trans {s1 s2 s3 : SvmState} {p : Ptr} (h12 : PflPres s1 s2 p) (h23 : PflPres s2 s3 p) :
    PflPres s1 s3 p :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun h => h23.2.2 (h12.2.2 h)⟩
/-- Intermediate per-portfolio initial margin & freshness check (H2b). -/
def PortImOk (s : SvmState) (p slot : Ptr) : Prop :=
  let H := PortfolioHeader.read s p
  H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (legPtrAt p j)
    L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm
private def lockedAt (s : SvmState) (p i : Ptr) : Nat :=
  let leg := Leg.read s (legPtrAt p i)
  if leg.active = 0 then 0 else leg.lockedMm.toNat
theorem activeLockedSum_ge (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ activeLockedSum s p := by
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt, hAct, ↓reduceIte]
    using TypedArrayAuto.elem_le_natSum (fun j => lockedAt s p (UInt64.ofNat j)) hi
theorem activeLockedSum_upd {s s' : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p +
    (if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm.toNat) = activeLockedSum
    s p + (if (Leg.read s' (legPtrAt p i)).active = 0 then 0 else (Leg.read s' (legPtrAt p i)).lockedMm.toNat) := by
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt] using
    TypedArrayAuto.natSum_update (fun j => lockedAt s p (UInt64.ofNat j)) (fun j => lockedAt s' p (UInt64.ofNat j)) hi
      fun j hj hne => by simp only [lockedAt, hOth (UInt64.ofNat j) (Verify.ofNat_lt8 hj) (ofNat_ne hj hne)]
theorem activeLockedSum_eq_of_unchanged {s s' : SvmState} {p : Ptr}
    (hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p = activeLockedSum s p :=
  congrArg List.sum (List.map_congr_left fun j hj => by
    rw [hAll (UInt64.ofNat j) (Verify.ofNat_lt8 (List.mem_range.mp hj))])
open TypedArrayAuto
theorem legLens : StructArrayLens legLayout Leg.read :=
  .ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
theorem legPtrAt_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {j x : UInt64} (hj : j.toNat < 8)
    (hx : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x := by
  exact legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx)
/-- Pairwise-disjoint `Dex`, `Market`, and two `Portfolio` accounts. -/
structure QuadFrame (d m pL pS : Ptr) : Prop where
  pfL : PFrame d m pL
  pfS : PFrame d m pS
  disjLS : spansDisjoint pL PflOff.size pS PflOff.size
theorem QuadFrame.swap {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
def DexMktWall (d m : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x
def MktPflWall (m p : Ptr) (x : Ptr) : Prop :=
  inSpan m Market.size x ∨ inSpan p PflOff.size x
def TriWall (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x
/-- Whole 4-account memory footprint for `tradeCore` / `tradeNettedCore`. -/
def QuadWall (d m pL pS : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x
theorem QuadWall_symm {d m pL pS : Ptr} : ∀ {x}, QuadWall d m pL pS x → QuadWall d m pS pL x := by
  rintro x (h | h | h | h)
  all_goals simp only [QuadWall, h, true_or, or_true]
theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x} (h : TriWall d m pL x) : QuadWall d m pL pS x := by
  rcases h with h | h | h
  all_goals simp only [QuadWall, h, true_or, or_true]
theorem PortImOk.of_reads {p slot : Ptr} {s t : SvmState}
    (header : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (legs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (h : PortImOk s p slot) : PortImOk t p slot :=
  ⟨header ▸ h.1, fun j hj => legs j hj ▸ h.2 j hj⟩
theorem PflPres.of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) : PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩
theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMem : MemBelowSpOr s s' (TriWall d m pL)) : PortfolioHeader.read s'
    pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧ PflPres s s' pS ∧
    (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size := by
    refine hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => ?_)
    rcases hW with h | h | h
    all_goals exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (by first
      | exact pf.dp | exact pf.mp | exact qf.disjLS)) h hx
  obtain ⟨hHdr, hLegs⟩ := portfolioReads pf.vp hUnch
  exact ⟨hHdr, hLegs, PflPres.of_reads hHdr hLegs, fun _ => PortImOk.of_reads hHdr hLegs⟩
/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/
/-- The `svm_symexec` rule shape (`SymFrame` + `StackStep` conjuncts) of a `StepFrame`. -/
theorem ruleOf {W : Ptr → Prop} {k : Nat} {s s' : SvmState} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f
theorem kernelClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ LeanSVM.getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]
theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') : r = s.slot ∧ StepOKB s s' 40 := by
  obtain ⟨u, _, frame, stack, rest⟩ := AgaveAuto.step_getClockSlot (f := pure) hSp.1
    ((bind_ok_iff ..).mpr ⟨r, s', (kernelClock_iff ..).mp h, rfl⟩)
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp rest
  exact ⟨rfl, stack, frame.mem, frame.slotEq⟩
@[local svm_symexec_rule]
theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
theorem findLeg_qrule {s s' : SvmState} {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩
theorem legCloseCapU64_qrule {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_qrule]
  all_goals first | exact ruleOf (.of_eq hpost _ _) | exact ruleOf (by svm_step_compose)
theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := AbstractTradeAndLiqSpecs.findMktInArrLoop_pure _ _ _ _
theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p) (fc cur idx : UInt64) (rl : Bool)
    {s s' : SvmState} (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') : StepOKB s s' ((8 - idx.toNat) * if rl then 40 else 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) :=
  let ⟨frame, visits⟩ := AbstractTradeAndLiqSpecs.freshLoop_frame
    (AbstractKernelInvPfl.portfolio_frame pf.vp) fc cur idx rl hSp h
  ⟨⟨frame.stack, frame.mem, frame.slotEq⟩, visits⟩
/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/
/-- Exact portfolio credit relative to the dex capital bucket. -/
def PortfolioCreditDelta (d p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat
theorem PortfolioCreditDelta.trans {d p : Ptr} {s t u : SvmState} (a : PortfolioCreditDelta d p s t)
    (b : PortfolioCreditDelta d p t u) : PortfolioCreditDelta d p s u := by
  unfold PortfolioCreditDelta at *
  omega
theorem portfolio_dex_projection (s : SvmState) (p : Ptr) :
    (PortfolioHeader.read s p).dex = readPubkey s (p + PortfolioHeader.dexOff) := rfl
theorem capital_load (s : SvmState) (p : Ptr) :
    s.readU64 (p + PortfolioHeader.capitalOff) = (PortfolioHeader.read s p).capital := rfl
/-- Signed credit flow, allowing a capital debit and its fee routing to compose. -/
def TradeCreditFlow (d l r : Ptr) (s t : SvmState) (delta : Int) : Prop :=
  ((PortfolioHeader.read t l).capital.toNat : Int) +
      (PortfolioHeader.read t l).totalLockedMm.toNat +
      (PortfolioHeader.read t r).capital.toNat + (PortfolioHeader.read t r).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    ((PortfolioHeader.read s l).capital.toNat : Int) +
      (PortfolioHeader.read s l).totalLockedMm.toNat +
      (PortfolioHeader.read s r).capital.toNat + (PortfolioHeader.read s r).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat + delta
theorem TradeCreditFlow.trans {d l r : Ptr} {s t u : SvmState} {a b : Int} (st : TradeCreditFlow d l r s t a)
    (tu : TradeCreditFlow d l r t u b) : TradeCreditFlow d l r s u (a + b) := by
  unfold TradeCreditFlow at *
  omega
theorem PortfolioCreditDelta.of_ctx {d m p lp : Ptr} {s u t : SvmState} {M L}
    (c : Ctx s u d m p lp (Dex.read s d) M (PortfolioHeader.read s p) L)
    (h : PortfolioCreditDelta d p u t) : PortfolioCreditDelta d p s t := by
  unfold PortfolioCreditDelta at h ⊢
  rwa [c.rd, c.rh] at h
theorem fronted_credit {d m p lp : Ptr} (f : Frame d m p lp) {pos pool total avail ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pos pool total avail s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)
  unfold realizeFrontedPnl at h
  ctx_peel h
  split at h
  · generalize (if pos < pool then pos else pool) = fromR at h
    dsimp only at h
    generalize pos - fromR = fromIns at h
    by_cases h1 : fromR > 0
    all_goals by_cases h2 : fromIns > 0
    all_goals
      simp only [h1, h2, ↓reduceIte] at h
      ctx_peel h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      unfold PortfolioCreditDelta
      rw [c.rd, c.rh]
      dsimp only
      u64_arith
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
