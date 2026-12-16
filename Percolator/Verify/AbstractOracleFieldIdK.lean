/- Kernel oracle-field framing (`MarketOracleFieldsEq`, `ROracle`, `QOracle`, `Frozen`, `Keeps`, `UpdateOK`). -/
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
  Core.Kernels Core.Kernels.Specs Verify.AbstractTradeWire1
namespace Percolator.Verify.AbstractOracleFieldIdK

structure MarketOracleFieldsEq (M1 M2 : Market) : Prop where
  (price : M2.markPrice = M1.markPrice) (long : M2.kLong = M1.kLong)
  (short : M2.kShort = M1.kShort) (last : M2.lastOracleSlot = M1.lastOracleSlot)
theorem MarketOracleFieldsEq.refl (M : Market) : MarketOracleFieldsEq M M := ⟨rfl, rfl, rfl, rfl⟩
theorem MarketOracleFieldsEq.trans {M1 M2 M3} (h1 : MarketOracleFieldsEq M1 M2) (h2 : MarketOracleFieldsEq M2 M3) :
    MarketOracleFieldsEq M1 M3 :=
  ⟨h2.price.trans h1.price, h2.long.trans h1.long, h2.short.trans h1.short, h2.last.trans h1.last⟩
def ROracle (m x : Ptr) : Prop := inSpan (m + 80) 16 x ∨ inSpan (m + 256) 16 x
def QOracle (m : Ptr) (s t : SvmState) : Prop := ∀ x, ROracle m x → t.mem x = s.mem x
theorem rOracle_in_market {m x : Ptr} (vm : SpanValid m Market.size) (hx : ROracle m x) : inSpan m Market.size x :=
  hx.elim (vm.inSpan_sub (off := 80) (w := 16) (by decide)) (vm.inSpan_sub (off := 256) (w := 16) (by decide))
theorem rOracle_disj_span {m b sz x : Ptr} (vm : SpanValid m Market.size) (hdisj : spansDisjoint m Market.size b sz)
    (hx : ROracle m x) : ¬ inSpan b sz x := not_inSpan_of_spansDisjoint hdisj.symm (rOracle_in_market vm hx)
theorem clOracle {m : Ptr} (vm : SpanValid m Market.size) : Cl (ROracle m) (QOracle m) :=
  ⟨fun h => h, fun h1 h2 x hx => (h2 x hx).trans (h1 x hx), fun _ hx => Nat.le_trans vm.1 (rOracle_in_market vm hx).1⟩
theorem QOracle.toEq {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState} (q : QOracle m s t) :
    MarketOracleFieldsEq (Market.read s m) (Market.read t m) :=
  let nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
  let nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
  let rd (o : UInt64) (hf : o.toNat + 8 ≤ Market.size.toNat)
      (hs : (80 ≤ o.toNat ∧ o.toNat + 8 ≤ 96) ∨ (256 ≤ o.toNat ∧ o.toNat + 8 ≤ 272)) :=
    readU64_eq_of_mem_agree (vm.field_noWrap hf).2.1 fun x hx => q x <| by
      have nw := (vm.field_noWrap hf).1
      unfold inSpanNat at hx
      unfold ROracle inSpan
      exact hs.elim
        (fun _ => Or.inl (by
          simp only [nw80, UInt64.reduceToNat]
          omega))
        (fun _ => Or.inr (by
          simp only [nw256, UInt64.reduceToNat]
          omega))
  ⟨rd Market.markPriceOff (by decide) (by decide), rd Market.kLongOff (by decide) (by decide),
   rd Market.kShortOff (by decide) (by decide), rd Market.lastOracleSlotOff (by decide) (by decide)⟩
theorem QOracle.of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop} {s t : SvmState}
    (f : MemStackOr s t W) (avoid : ∀ x, ROracle m x → ¬ W x) : QOracle m s t :=
  fun x hx => f x (not_or.mpr ⟨Nat.not_lt_of_ge ((clOracle vm).nstack x hx), avoid x hx⟩)
theorem QOracle.of_memBelowSpOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop} {s t : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (f : AbstractTradeWire3.MemBelowSpOr s t W)
    (avoid : ∀ x, ROracle m x → ¬ W x) : QOracle m s t :=
  fun x hx => f x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans hHi ((clOracle vm).nstack x hx)), avoid x hx⟩)
theorem QOracle.of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) : QOracle m s t := QOracle.of_memStackOr vm f fun _ _ h => h
def NonOracleOff (o w : UInt64) : Prop := o.toNat + w.toNat ≤ Market.size.toNat ∧
  (o.toNat + w.toNat ≤ 80 ∨ 96 ≤ o.toNat) ∧ (o.toNat + w.toNat ≤ 256 ∨ 272 ≤ o.toNat)
theorem safe_mkt_nonOracle {m o w : UInt64} (vm : SpanValid m Market.size) (h : NonOracleOff o w) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ ROracle m x :=
  ⟨(vm.field_noWrap h.1).2.1, fun x hx hr => by
    have nw := (vm.field_noWrap h.1).1
    have nw80 := (vm.field_noWrap (off := 80) (w := 16) (by decide)).1
    have nw256 := (vm.field_noWrap (off := 256) (w := 16) (by decide)).1
    have ⟨_, _, _⟩ := h
    simp only [ROracle, inSpan, nw80, nw256, UInt64.reduceToNat] at hx hr
    omega⟩
structure OFrame (d m p1 p2 s1 s2 : UInt64) : Prop where
  (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size) (v1 : SpanValid p1 s1) (v2 : SpanValid p2 s2)
  (dm : spansDisjoint d Dex.size m Market.size) (mp1 : spansDisjoint p1 s1 m Market.size)
  (mp2 : spansDisjoint p2 s2 m Market.size)
theorem OFrame.ofFrame {d m p lp : Ptr} (f : Frame d m p lp) : OFrame d m p lp PortfolioHeader.size Leg.size :=
  ⟨f.vd, f.vm, f.vp, f.vl, f.dm, f.mp.symm, f.ml.symm⟩
theorem OFrame.ofPair {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS) :
    OFrame d m fL fS PflOff.size PflOff.size := ⟨pfL.vd, pfL.vm, pfL.vp, pfS.vp, pfL.dm, pfL.mp.symm, pfS.mp.symm⟩
def SfO (d m p1 p2 s1 s2 b o w : UInt64) : Prop := (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ NonOracleOff o w) ∨ (b = p1 ∧ o.toNat + w.toNat ≤ s1.toNat) ∨ (b = p2 ∧ o.toNat + w.toNat ≤ s2.toNat)
theorem safeO {d m p1 p2 s1 s2 b o w : UInt64} (f : OFrame d m p1 p2 s1 s2) (h : SfO d m p1 p2 s1 s2 b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROracle m x :=
  have other {p sz : UInt64} (vp : SpanValid p sz) (dp : spansDisjoint p sz m Market.size)
      (hf : o.toNat + w.toNat ≤ sz.toNat) :
      (p + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (p + o) w x → ¬ ROracle m x :=
    ⟨(vp.field_noWrap hf).2.1, fun _ hx hr => rOracle_disj_span f.vm dp.symm hr (vp.inSpan_sub hf hx)⟩
  match h with
  | .inl ⟨rfl, hf⟩ => other f.vd f.dm hf
  | .inr (.inl ⟨rfl, hf⟩) => safe_mkt_nonOracle f.vm hf
  | .inr (.inr (.inl ⟨rfl, hf⟩)) => other f.v1 f.mp1 hf
  | .inr (.inr (.inr ⟨rfl, hf⟩)) => other f.v2 f.mp2 hf
section SubIdK
variable {d m p1 p2 s1 s2 b o : UInt64} (f : OFrame d m p1 p2 s1 s2) (c : Cl (ROracle m) (QOracle m))
include f c
theorem IdK.store64_O {v} (h : SfO d m p1 p2 s1 s2 b o 8) : IdK (QOracle m) 0 (storeU64 b o v) :=
  IdK.store64 c (safeO f h).1 (safeO f h).2
theorem IdK.add64_O {dd e} (h : SfO d m p1 p2 s1 s2 b o 8) : IdK (QOracle m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safeO f h).1 (safeO f h).2
theorem IdK.sub64_O {dd e} (h : SfO d m p1 p2 s1 s2 b o 8) : IdK (QOracle m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safeO f h).1 (safeO f h).2
theorem IdK.store8_O {v} (h : SfO d m p1 p2 s1 s2 b o 1) : IdK (QOracle m) 0 (storeU8 b o v) :=
  IdK.store8 c (safeO f h).2
end SubIdK
theorem IdK.mk {α : Type} {Q : SvmState → SvmState → Prop} {k : Nat} {m : SolanaM α}
    (h : ∀ s a s', (0 < k → StackRoom s k) → m s = .ok a s' → StackStep s s' k ∧ Q s s') : IdK Q k m := by
  unfold IdK
  exact h
macro "we" t:term : tactic => `(tactic| with_reducible exact $t)
macro "sfO" : tactic => `(tactic| (
  unfold SfO NonOracleOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
set_option hygiene false in
macro "ikOs" : tactic => `(tactic| first
  | we IdK.store64_O f c (by sfO)
  | we IdK.add64_O f c (by sfO)
  | we IdK.sub64_O f c (by sfO)
  | we IdK.store8_O f c (by sfO)
  | ik_step c)
set_option hygiene false in
macro "idkF" fex:term " | " ids:ident+ " => " t:tactic : tactic => `(tactic| (
  have f := $fex
  have c := clOracle f.vm
  apply IdK.mono
  · unfold $ids*
    ikunf
    $t
  · omega))
theorem sweep_oracle_idk {d m p : Ptr} (pf : PFrame d m p) : IdK (QOracle m) 0 (sweepResolvedDust d m) := by
  idkF OFrame.ofFrame (pf.leg (i := 0) (by decide)) | sweepResolvedDust => repeat ikOs
theorem sync_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) :
    IdK (QOracle m) 40 (syncLegMargins m p i curSlot) := IdK.mk fun _ _ _ hr hok =>
  let hfr := syncLegMargins_frame pf hi hok (hr (by omega))
  ⟨hfr.2, QOracle.of_memStackOr pf.vm (hfr.1.to_memStackOr (hr (by omega)).2) fun _ hx hw =>
    let hxm := rOracle_in_market pf.vm hx
    match hw with
    | .inl hp => not_inSpan_of_spansDisjoint pf.mp (by simpa using hp) hxm
    | .inr (.inl hl) => not_inSpan_of_spansDisjoint (pf.leg hi).ml (by simpa using hl) hxm
    | .inr (.inr hF) => hF⟩
theorem debit_oracle_idk {d m p i raw cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOracle m) 40 (debitLegRaw m p i raw cur) := by
  idkF OFrame.ofFrame (pf.leg hi) | debitLegRaw => repeat (first | we sync_oracle_idk pf hi _ | ikOs)
theorem credit_oracle_idk {d m p i : Ptr} {side : UInt8} {raw cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QOracle m) 40 (creditLegRaw m p i side raw cur) := by
  idkF OFrame.ofFrame (pf.leg hi) | creditLegRaw => repeat (first | we sync_oracle_idk pf hi _ | ikOs)
private theorem mds_idk {d m p lp : Ptr} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (a b dd : UInt64) :
    IdK (QOracle m) 8 (mulDiv64Sat a b dd) := by idkF f | mulDiv64Sat => repeat ikOs
theorem realize_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (posPnl : UInt64) :
    IdK (QOracle m) 8 (realizeWinnerPnl d m p posPnl) := by
  idkF OFrame.ofFrame (pf.leg (i := 0) (by decide)) | realizeWinnerPnl realizeFrontedPnl =>
    repeat (first | we mds_idk f _ _ _ | ikOs)
private theorem cml_idk {d m p lp : Ptr} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (x : UInt64) :
    IdK (QOracle m) 0 (creditMarketFromLoser d m x) := by idkF f | creditMarketFromLoser => repeat ikOs
private theorem wos_idk {d m p lp} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (sf : UInt64) (ab : Bool) :
    IdK (QOracle m) 0 (writeOffShortfall d m sf ab) := by
  idkF f | writeOffShortfall => repeat (first | we cml_idk f _ | ikOs)
private theorem sfl_idk {d m p lp : Ptr} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (posPnl loss : UInt64)
    (ab : Bool) : IdK (QOracle m) 0 (settleFirewallLoss d m p lp posPnl loss ab) := by
  idkF f | settleFirewallLoss => repeat (first | we cml_idk f _ | we wos_idk f _ _ | ikOs)
private theorem mdcs_idk {d m p lp : Ptr} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (a b dd : UInt64) :
    IdK (QOracle m) 8 (mulDiv64CeilSat a b dd) := by idkF f | mulDiv64CeilSat => repeat ikOs
private theorem csg_idk {d m p lp : Ptr} (f : OFrame d m p lp PortfolioHeader.size Leg.size) (pp rg : UInt64) :
    IdK (QOracle m) 0 (creditSatGain m pp rg) := by idkF f | creditSatGain => repeat ikOs
theorem settle_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (ab : Bool) : IdK (QOracle m) 56 (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := OFrame.ofFrame (pf.leg hi)
  have c := clOracle f.vm
  have tail : ∀ pp r0 : UInt64, IdK (QOracle m) 48 (realizeWinnerPnl d m p pp >>= fun x =>
      storeU64 (legPtrAt p i) Leg.posPnlOff x >>= fun _ => syncLegMargins m p i curSlot >>= fun _ => pure r0) :=
    fun _ _ => IdK.mono (IdK.bind' c (realize_oracle_idk pf _) fun _ => IdK.bind' c (IdK.store64_O f c (by sfO))
      fun _ => IdK.bind' c (sync_oracle_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _)) (by omega)
  idkF f | settleAndRefreshLeg => repeat (first
    | we tail _ _ | we realize_oracle_idk pf _ | we sync_oracle_idk pf hi _ | we sfl_idk f _ _ _
    | we mdcs_idk f _ _ _ | we mds_idk f _ _ _ | we csg_idk f _ _ | ikOs)
theorem close_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (rawB : UInt64) (w : Bool) :
    IdK (QOracle m) 16 (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
      rawB w else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  cases long
  all_goals idkF OFrame.ofFrame (pf.leg (i := 0) (by decide)) | closeSingleLegSide legCloseCap deriveAdlU64 =>
    repeat ikOs
open Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
theorem mktEq_of_data_eq {a b : ChainAcct} (h : b.data = a.data) : MarketOracleFieldsEq (mktOf a) (mktOf b) := by
  unfold mktOf
  exact h ▸ MarketOracleFieldsEq.refl _
def Frozen (w : TypedWorld) (c c' : Chain) : Prop := ∀ k a b, c.accts k = some a → IsMktAcct w.progId a →
  (mktOf a).dex = w.dexKey → c'.accts k = some b → IsMktAcct w.progId b → MarketOracleFieldsEq (mktOf a) (mktOf b)
def Keeps (w : TypedWorld) (o : LiveOp) : Prop := ∀ c c', TypedChainStep w (.live o) c c' → Frozen w c c'
structure UpdateOK (c : Chain) (sg : List Pubkey) (key : Pubkey) (a : ChainAcct) : Prop where
  (old : c.accts key = some a) (auth : (mktOf a).oracleAuth ∈ sg) (later : (mktOf a).lastOracleSlot < c.slot)
end Percolator.Verify.AbstractOracleFieldIdK
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldIdK."
