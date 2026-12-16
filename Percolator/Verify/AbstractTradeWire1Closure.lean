import LeanSVM
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.AbstractKernelInvMkt
import Percolator.Verify.AbstractKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractTradeWire3
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open LeanSVM.Verify.AgaveAuto
/-- `magic` / `dex`-key identity of the three typed records between two states. -/
def DMId (s s' : SvmState) (d m p : Ptr) : Prop := (Dex.read s' d).magic = (Dex.read s d).magic ∧
  (Market.read s' m).magic = (Market.read s m).magic ∧ (Market.read s' m).dex = (Market.read s m).dex ∧
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex
/-- Guarded (active-leg) locked-MM exactness of the `SvmState` portfolio at `p` (= the Inv's `PflMmExact` payload). -/
def GSum (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = TypedCommitAndSplBridge.svmActiveLegSum s p
/-! ### Generic byte-region closure predicate with stack budget -/
/-- A "closure": `Q` is implied by byte-equality on the region `R`, is transitive, and `R` lies above the stack. -/
structure Cl (R : Ptr → Prop) (Q : SvmState → SvmState → Prop) : Prop where
  ofMem : ∀ {s s' : SvmState}, (∀ x, R x → s'.mem x = s.mem x) → Q s s'
  trans : ∀ {s1 s2 s3 : SvmState}, Q s1 s2 → Q s2 s3 → Q s1 s3
  nstack : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat
/-- On success from `k` bytes of stack room: the stack pointer drops by at most `k` and `Q` holds. -/
@[irreducible] def IdK {α : Type} (Q : SvmState → SvmState → Prop) (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', (0 < k → StackRoom s k) → m s = .ok a s' → StackStep s s' k ∧ Q s s'
theorem IdK.mono {α : Type} {Q : SvmState → SvmState → Prop} {k k' : Nat} {m : SolanaM α} (h : IdK Q k m) (hle : k ≤
    k') : IdK Q k' m := by
  unfold IdK at *
  exact fun s a s' hr hok =>
    let ⟨⟨h1, h2⟩, hq⟩ := h s a s' (fun hk => (hr (by omega)).mono hle) hok
    ⟨⟨by omega, h2⟩, hq⟩
theorem IdK.bind' {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α β : Type} {k1 k2 : Nat} {m :
    SolanaM α} {f : α → SolanaM β} (hm : IdK Q k1 m) (hf : ∀ a, IdK Q k2 (f a)) : IdK Q (k1 + k2) (m >>= f) := by
  unfold IdK at *
  intro s b s' hr hok
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨st1, q1⟩ := hm s a s1 (fun hk => (hr (by omega)).mono (by omega)) h1
  obtain ⟨st2, q2⟩ := hf a s1 b s' (fun hk => StackStep.room_after
    (need := k2) (k := k1) ((hr (by omega)).mono (by omega)) st1) h2
  exact ⟨⟨(st1.trans st2).1, (st1.trans st2).2⟩, c.trans q1 q2⟩
theorem IdK.ite' {α : Type} {Q : SvmState → SvmState → Prop} {k1 k2 : Nat} {p : Prop} [Decidable p] {m n : SolanaM α}
    (hm : IdK Q k1 m) (hn : IdK Q k2 n) : IdK Q (max k1 k2) (if p then m else n) := by
  split
  · exact hm.mono (by omega)
  · exact hn.mono (by omega)
theorem IdK.of_pure {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type} {m : SolanaM α} (hp :
    PureM m) : IdK Q 0 m := by
  unfold IdK
  exact fun s a s' _ hok => hp s a s' hok ▸ ⟨StackStep.refl _ _, c.ofMem fun _ _ => rfl⟩
/-- A step whose only effect is one `u64` write outside `R`. -/
private theorem IdK.write64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {α : Type}
    {m : SolanaM α} {a : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan a 8 x → ¬ R x)
    (h : ∀ s r s', m s = .ok r s' → ∃ v, s' = s.writeU64 a v) : IdK Q 0 m := by
  unfold IdK
  exact fun s r s' _ hok =>
    let ⟨_, hv⟩ := h s r s' hok
    hv ▸ ⟨StackStep.refl _ _, c.ofMem fun x hx => mem_writeU64_outside_span _ _ _ _ hnw (hd x · hx)⟩
theorem IdK.store64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o v : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (storeU64 b o v) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, (storeU64_ok_iff _ _ _ _ _ _).mp h⟩
theorem IdK.store8 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o : UInt64} {v : UInt8} (hd : ∀
    x, inSpan (b + o) 1 x → ¬ R x) : IdK Q 0 (storeU8 b o v) := by
  unfold IdK
  exact fun s a s' _ hok => (storeU8_ok_iff _ _ _ _ _ _).mp hok ▸
    ⟨StackStep.refl _ _, c.ofMem fun x hx => mem_writeU8_outside _ _ _ _ (hd x · hx)⟩
theorem IdK.add64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (addU64AtErr b o d e) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h).2.2.2⟩
theorem IdK.sub64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {b o d e : UInt64} (hnw : (b +
    o).toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, inSpan (b + o) 8 x → ¬ R x) : IdK Q 0 (subU64At b o d e) :=
  IdK.write64 c hnw hd fun _ _ _ h => ⟨_, ((subU64At_ok_iff _ _ _ _ _ _ _).mp h).2.2.2⟩
theorem idk_md {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) {m : SolanaM UInt64}
    (h : ∀ s q s', StackRoom s 8 → m s = .ok q s' →
      StackStep s s' 8 ∧ ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x) : IdK Q 8 m := by
  unfold IdK
  exact fun s q s' hr hok =>
    let ⟨hst, hmem⟩ := h s q s' (hr (by omega)) hok
    ⟨hst, c.ofMem fun x hx => hmem x (Nat.not_lt.mpr (c.nstack x hx))⟩
theorem IdK.mulDiv64 {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) : IdK Q 8
    (Math.mulDiv64 a b d) := idk_md c fun _ q _ hr hok => by
  obtain ⟨-, -, -, -, hst, hmem, -, -⟩ := mulDiv64_full_spec a b d q _ _ hr hok
  exact ⟨hst, hmem⟩
theorem IdK.mulDiv64Ceil {R : Ptr → Prop} {Q : SvmState → SvmState → Prop} (c : Cl R Q) (a b d : UInt64) : IdK Q 8
    (Math.mulDiv64Ceil a b d) := idk_md c fun _ q _ hr hok => by
  obtain ⟨-, -, -, -, -, hst, hmem, -, -⟩ := mulDiv64Ceil_full_spec a b d q _ _ hr hok
  exact ⟨hst, hmem⟩
theorem pure_pubkeyIsZero (p : Ptr) : PureM (pubkeyIsZero p) :=
  fun _ _ _ h => Percolator.Core.Kernels.Specs.InvMkt.sw_pubkeyIsZero_state h
/-! ### Identity byte spans -/
/-- Byte-level identity read lemmas. -/
theorem rd32_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 4 ≤ 2 ^ 64) (h : ∀ x, inSpan q 4 x → s'.mem x = s.mem x)
    : s'.readU32 q = s.readU32 q :=
  readU32_eq_of_mem_agree hnw h
theorem rdPk_eq {s s' : SvmState} {q : Ptr} (hnw : q.toNat + 32 ≤ 2 ^ 64) (h : ∀ x, inSpan q 32 x → s'.mem x = s.mem
    x) : readPubkey s' q = readPubkey s q :=
  readPubkey_eq_of_mem_agree hnw h
/-- `DMId` from byte equality on the five identity spans. -/
theorem DMId.of_bytes {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size) (vp : SpanValid p
    PortfolioHeader.size) {s s' : SvmState} (h1 : ∀ x, inSpan (d + Dex.magicOff) 4 x → s'.mem x = s.mem x) (h2 : ∀ x,
    inSpan (m + Market.magicOff) 4 x → s'.mem x = s.mem x) (h3 : ∀ x, inSpan (m + Market.dexOff) 32 x → s'.mem x =
    s.mem x) (h4 : ∀ x, inSpan (p + PortfolioHeader.magicOff) 4 x → s'.mem x = s.mem x) (h5 : ∀ x, inSpan (p +
    PortfolioHeader.dexOff) 32 x → s'.mem x = s.mem x) : DMId s s' d m p :=
  ⟨rd32_eq (vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).2.1 h1,
   rd32_eq (vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).2.1 h2,
   rdPk_eq (vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).2.1 h3,
   rd32_eq (vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)).2.1 h4,
   rdPk_eq (vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)).2.1 h5⟩
theorem DMId.trans {s1 s2 s3 : SvmState} {d m p : Ptr} (h : DMId s1 s2 d m p) (h' : DMId s2 s3 d m p) : DMId s1 s3 d m
    p :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩
theorem inSpan_nat {b sz off w x : UInt64} (hv : SpanValid b sz) (hfit : off.toNat + w.toNat ≤ sz.toNat) : inSpan (b +
    off) w x ↔ (b.toNat + off.toNat ≤ x.toNat ∧ x.toNat < b.toNat + off.toNat + w.toNat) := by
  rw [inSpan, (hv.field_noWrap hfit).1]
/-- A fitting field whose `Nat` span avoids `R` is a safe write target. -/
theorem safe_of {R : Ptr → Prop} {b sz o w : UInt64} (hv : SpanValid b sz) (hfit : o.toNat + w.toNat ≤
    sz.toNat) (hR : ∀ x, b.toNat + o.toNat ≤ x.toNat → x.toNat < b.toNat + o.toNat + w.toNat → ¬ R x) : (b + o).toNat
    + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R x :=
  ⟨(hv.field_noWrap hfit).2.1, fun x hx => And.elim (hR x) ((inSpan_nat hv hfit).mp hx)⟩
theorem c4 : (4 : UInt64).toNat = 4 := rfl
theorem c32 : (32 : UInt64).toNat = 32 := rfl
theorem c1 : (1 : UInt64).toNat = 1 := rfl
theorem c8 : (8 : UInt64).toNat = 8 := rfl
theorem n_dmagic : Dex.magicOff.toNat = 0 := rfl
theorem n_mmagic : Market.magicOff.toNat = 0 := rfl
theorem n_mdex : Market.dexOff.toNat = 16 := rfl
theorem n_pmagic : PortfolioHeader.magicOff.toNat = 0 := rfl
theorem n_pdex : PortfolioHeader.dexOff.toNat = 24 := rfl
theorem n_lact : Leg.activeOff.toNat = 0 := rfl
/-! ### Instance 2: the `Dex` + `Market` kernels (region = identity spans + the whole portfolio account) -/
def R2 (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan p PflOff.size x ∨ inSpan (d + Dex.magicOff) 4 x ∨ inSpan (m + Market.magicOff) 4 x ∨
  inSpan (m + Market.dexOff) 32 x
def Q2 (d m p : Ptr) (s s' : SvmState) : Prop := ∀ x, R2 d m p x → s'.mem x = s.mem x
theorem R2.nat {d m p : Ptr} (pf : PFrame d m p) {x : Ptr} (h : R2 d m p x) :
    (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 976) ∨ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 4) ∨
    (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨ (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat + 16 + 32) := by
  simpa only [R2, inSpan, c_pfl, c4, c32, (pf.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).1,
    (pf.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).1,
    (pf.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).1,
    n_dmagic, n_mmagic, n_mdex, Nat.add_zero] using h
theorem cl2 {d m p : Ptr} (pf : PFrame d m p) : Cl (R2 d m p) (Q2 d m p) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have := And.intro (R2.nat pf hx) (And.intro pf.vd.1 (And.intro pf.vm.1 pf.vp.1))
    omega
theorem safe2D {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64) (h : 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) : (d +
    o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (d + o) w x → ¬ R2 d m p x := by
  have := And.intro pf.dm (And.intro pf.dp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vd h.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)
theorem safe2M {d m p : Ptr} (pf : PFrame d m p) (o w : UInt64) (h : 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤
    o.toNat) ∧ o.toNat + w.toNat ≤ 464) : (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ R2 d m p x :=
    by
  have := And.intro pf.dm (And.intro pf.mp (And.intro c_dex (And.intro c_mkt c_pfl)))
  unfold spansDisjoint at this
  exact safe_of pf.vm h.2.2 fun x _ _ hR => absurd (R2.nat pf hR) (by omega)
/-- Single side-condition predicate for the `Dex`/`Market` kernels. -/
def Sf2 (d m b o w : UInt64) : Prop := (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464)
theorem safe2 {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf2 d m b o w) : (b + o).toNat + w.toNat ≤ 2 ^
    64 ∧ ∀ x, inSpan (b + o) w x → ¬ R2 d m p x :=
  h.elim (fun ⟨e, h⟩ => e ▸ safe2D pf o w h) fun ⟨e, h⟩ => e ▸ safe2M pf o w h
/-! ### Leaf lemmas and solver macros (instance 2) -/
open Lean Meta Elab Tactic in
/-- Unfold the typed field operations occurring in the current goal. -/
elab "ikunf" : tactic => withMainContext do
  let structs := #[``Dex, ``Market, ``PortfolioHeader, ``Leg]
  let accessors := (← getMainTarget).getUsedConstants.filter fun
    | .str ns field => structs.contains ns &&
        (field.startsWith "get_" || field.startsWith "set_" ||
          field.startsWith "add_" || field.startsWith "sub_")
    | _ => false
  unless accessors.isEmpty do
    let rules ← accessors.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$rules,*]))
theorem IdK.store64_2 {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (storeU64 b o v) := IdK.store64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.add64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (addU64AtErr b o dd e) := IdK.add64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.sub64_2 {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m b o 8) :
    IdK (Q2 d m p) 0 (subU64At b o dd e) := IdK.sub64 c (safe2 pf h).1 (safe2 pf h).2
theorem IdK.store8_2 {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R2 d m p) (Q2 d m p)) (h : Sf2 d m
    b o 1) : IdK (Q2 d m p) 0 (storeU8 b o v) := IdK.store8 c (safe2 pf h).2
macro "sf2" : tactic => `(tactic| (
    unfold Sf2
    first | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr ⟨rfl, by decide⟩))
/-- Compose stack budgets and preserve the closure across common kernel operations. -/
macro "ik_step " c:term : tactic => `(tactic| first
  | with_reducible apply IdK.bind' $c
  | with_reducible apply IdK.ite'
  | intro _
  | with_reducible exact IdK.of_pure $c (pure_pubkeyIsZero _)
  | with_reducible exact IdK.of_pure $c (SvmPeel.PureOp.pureM (m := _))
  | with_reducible exact IdK.mulDiv64 $c _ _ _
  | with_reducible exact IdK.mulDiv64Ceil $c _ _ _)
set_option hygiene false in
macro "ik2s" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_2 pf c (by sf2)
  | with_reducible exact IdK.add64_2 pf c (by sf2)
  | with_reducible exact IdK.sub64_2 pf c (by sf2)
  | with_reducible exact IdK.store8_2 pf c (by sf2)
  | ik_step c)
macro "ik2" : tactic => `(tactic| repeat ik2s)
set_option hygiene false in
/-- `IdK` for a kernel: bind the closure `c := cl`, unfold `ids`, solve with `t`, then close the budget. -/
macro "idk " cl:term:max ids:ident+ " => " t:tactic : tactic => `(tactic| (
    have c := $cl
    apply IdK.mono
    · unfold $ids*
      ikunf
      $t
    · omega))
theorem sweep_idk {d m p : Ptr} (pf : PFrame d m p) : IdK (Q2 d m p) 0 (sweepResolvedDust d m) := by
  idk (cl2 pf) sweepResolvedDust => ik2
theorem IdK.run {α : Type} {Q : SvmState → SvmState → Prop} {k : Nat} {m : SolanaM α} (h : IdK Q k m) {s : SvmState}
    {a : α} {s' : SvmState} (hr : 0 < k → StackRoom s k) (hok : m s = .ok a s') : StackStep s s' k ∧ Q s s' := by
  unfold IdK at h
  exact h s a s' hr hok
/-- A byte region inside the portfolio account yields equality of every leg read. -/
theorem legs_eq_of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : ∀ x, inSpan p PflOff.size x →
    s'.mem x = s.mem x) : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  intro j hj
  have := And.intro (legPtrAt_toNat pf hj) (And.intro c_pfl c_leg)
  refine Leg.read_eq_of_mem_agree (pf.leg hj).vl fun x hx => (h x ?_).symm
  unfold inSpan at hx ⊢
  omega
theorem DMId.of_pflBytes {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : Q2 d m p s s') : DMId s s' d m p :=
  DMId.of_bytes pf.vd pf.vm (pf.vp.mono (by decide)) (fun x hx => h x (Or.inr (Or.inl hx)))
    (fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))) (fun x hx => h x (Or.inr (Or.inr (Or.inr hx))))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.magicOff) (w := 4) (by decide) hx)))
    (fun x hx => h x (Or.inl (pf.vp.inSpan_sub (off := PortfolioHeader.dexOff) (w := 32) (by decide) hx)))
private theorem readPfl_of_q2 {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (q : Q2 d m p s t) :
    DMId s t d m p ∧ PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  ⟨DMId.of_pflBytes pf q,
   PortfolioHeader.read_eq_of_mem_agree (pf.vp.mono (by decide)) fun x hx =>
     (q x (Or.inl (inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx))).symm,
   legs_eq_of_pflBytes pf (fun x hx => q x (Or.inl hx))⟩
/-- The dust sweep keeps the three account identities and the full portfolio record. -/
theorem sweepResolvedDust_id {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (h : sweepResolvedDust d m s = .ok () s') : DMId s s' d m p ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  readPfl_of_q2 pf ((sweep_idk pf).run (fun hk => absurd hk (by omega)) h).2
/-- **5.** `freeLegIfEmpty` leaves the `Dex`, `Market` and portfolio header records untouched. -/
theorem freeLegIfEmpty_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : DMId s s' d m p :=
  let ⟨_, _, hD, hM, hH, _⟩ := AbstractKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩
/-- **4.** `syncLegMargins` leaves the identity fields and the leg's `active` flag untouched. -/
theorem syncLegMargins_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64} {s s' :
    SvmState} (hSp : StackRoom s 40) (h : syncLegMargins m p i curSlot s = .ok () s') : DMId s s' d m p ∧ (Leg.read s'
    (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active :=
  let ⟨_, _, _, _, c, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  ⟨⟨by rw [c.rd], by rw [c.rm], by rw [c.rm], by rw [c.rh], by rw [c.rh]⟩, by rw [c.rl]⟩
theorem close_idk_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q2 d m p) 16
    (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 legCloseCap => ik2
theorem close_idk_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q2 d m p) 16
    (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl2 pf) closeSingleLegSide deriveAdlU64 legCloseCap => ik2
/-- **2.** `closeSingleLegSide` (either side) only writes `Market` size/ADL fields. -/
theorem closeSingleLegSide_id {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool)
    {s s' : SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m Market.oiLongOff
    Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
    Market.adlShortOff rawB w) s = .ok () s') : DMId s s' d m p ∧ PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  cases sideLong
  · exact readPfl_of_q2 pf ((close_idk_short pf rawB w).run (fun _ => hSp) h).2
  · exact readPfl_of_q2 pf ((close_idk_long pf rawB w).run (fun _ => hSp) h).2
/-! ### Instance 1: the `Dex` + `Market` + portfolio-header + one-leg kernels -/
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
