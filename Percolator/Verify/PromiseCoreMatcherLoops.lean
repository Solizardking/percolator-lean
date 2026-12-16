/-
  Percolator.Verify.PromiseCoreMatcherLoops
  The two loops of op 23 (`TradeWithMatcher`), by induction on the leg index.
  PROVED here:
  * `settle_wall`: from a state whose `ctx` cells name the market array, the leg count `k ≤ 8` and the `args`
    buffer, and whose array entries are cursors of non-duplicate accounts, `settleMatcherOffersLoop` writes, at
    or above its entry stack pointer, only `SettleW` account bytes (solvent market bytes, the `Dex` record,
    both portfolios) and the `args` buffer.
  * `prep_ent`: `prepMatcherOffersLoop` writes, at or above its entry stack pointer, only inside the interval
    from `req` to `arr + 64` (both stack buffers and any gap between them), returns the cursor of account
    `6 + k`, and leaves every `arr[j]`, `j < k`, holding the cursor of a non-duplicate account.
  Both bounds are `SymFrame`s: bytes BELOW the entry stack pointer (callee scratch) are not constrained.
  ASSUMED: the layout facts in the statements (`SettleGeo`, the buffer order, `ValidSerializedInput`).
  NOT proved here: anything about the values written or the matcher's quotes.
-/
import Percolator.Verify.PromiseCoreMatcherFootprints

namespace Percolator.Verify.PromiseCoreMatcherLoops

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.PromiseCoreTradeFootprints Percolator.Verify.PromiseCoreMatcherFootprints

/-- Stack cell `arr[j]` holds the cursor of a non-duplicate serialized account. -/
def Ent (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (arr j : UInt64) : Prop :=
  ∃ (n : Nat) (h : n < specs.length), (specs[n]).isDup = false ∧ s.readU64 (arr + j * 8) = accPtr input specs n

/-- Account bytes the settle loop may write: solvent bytes of a non-duplicate account, the `Dex` record and
    the two portfolios. -/
def SettleW (input : Ptr) (specs : List SerializedAccSpec) (d tk lp x : Ptr) : Prop :=
  (∃ (n : Nat) (h : n < specs.length), (specs[n]).isDup = false ∧
    SolventW (AccountView.dataPtr (accPtr input specs n)) x) ∨ Rec d 136 x ∨ Rec tk 976 x ∨ Rec lp 976 x

/-- Layout facts of the settle loop: the three records and every account data pointer lie in account memory
    without wrapping, and the stack buffers `args < ctx < arr` are disjoint. -/
structure SettleGeo (input : Ptr) (specs : List SerializedAccSpec) (d tk lp ctx arr args : Ptr) : Prop where
  d0 : ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + 976 ≤ 2 ^ 64
  t0 : ACC_MEM_LO.toNat ≤ tk.toNat ∧ tk.toNat + 976 ≤ 2 ^ 64
  l0 : ACC_MEM_LO.toNat ≤ lp.toNat ∧ lp.toNat + 976 ≤ 2 ^ 64
  m0 : ∀ (n : Nat) (h : n < specs.length), (specs[n]).isDup = false →
    ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr input specs n)).toNat ∧
      (AccountView.dataPtr (accPtr input specs n)).toNat + 976 ≤ 2 ^ 64
  st : args.toNat + 40 ≤ ctx.toNat ∧ ctx.toNat + 56 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat

theorem tradeW_swap {M : Ptr → Ptr → Prop} {d m tk lp x : Ptr} {c : Prop} [Decidable c]
    (h : TradeW M d m (if c then tk else lp) (if c then lp else tk) x) :
    M m x ∨ Rec d 136 x ∨ Rec tk 976 x ∨ Rec lp 976 x := by
  simp only [TradeW] at h
  split at h
  · exact h.elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr
  · exact h.elim (fun h => .inr (.inl h)) fun h => h.imp_right fun h => .inr h.symm

/-- Every `SettleW` byte lies in account memory. -/
theorem settleW_coarse {input : Ptr} {specs : List SerializedAccSpec} {d tk lp ctx arr args x : Ptr}
    (g : SettleGeo input specs d tk lp ctx arr args) (h : SettleW input specs d tk lp x) :
    ACC_MEM_LO.toNat ≤ x.toNat := by
  have := x.toNat_lt
  have := g.d0
  have := g.t0
  have := g.l0
  rcases h with ⟨n, hn, nd, h⟩ | h | h | h
  · have := g.m0 n hn nd
    simp only [SolventW, UInt64.toNat_sub] at h
    omega
  all_goals
    simp only [Rec, UInt64.toNat_sub] at h
    omega

/-- **Settle loop.** From a state whose `ctx` cells name the market array `arr`, the count `k ≤ 8` and the
    `args` buffer, and whose array entries `i..k` are cursors of non-duplicate accounts, the loop only writes
    `SettleW` account bytes, the `args` buffer and bytes below its entry stack pointer (`SymFrame`). -/
theorem settle_wall {input : Ptr} {specs : List SerializedAccSpec} {arr args k : UInt64} (d tk lp ctx i : UInt64)
    (s t : SvmState) (g : SettleGeo input specs d tk lp ctx arr args)
    (hr : 6400 * (8 - i.toNat) ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ args.toNat)
    (c8 : s.readU64 (ctx + 8) = arr) (c24 : s.readU64 (ctx + 24) = k) (c32 : s.readU64 (ctx + 32) = args)
    (hk : k ≤ MAX_LEGS) (ent : ∀ j, i ≤ j → j < k → Ent s input specs arr j)
    (h : settleMatcherOffersLoop d tk lp ctx i s = .ok () t) :
    SymFrame (fun x => SettleW input specs d tk lp x ∨ inSpanNat args 40 x) s t ∧
      StackStep s t (6400 * (8 - i.toNat)) := by
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [validateMatcherLeg, tradeCore_foot, tradeNettedCore_foot]
  all_goals first
    | exact (show t = s from by assumption) ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩
    | skip
  all_goals
    have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Specs.succ_toNat i8
    have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have gs := g.st
    obtain ⟨n, hn, nd, en⟩ := ent i (UInt64.le_refl _) (c24 ▸ hc_1)
    rw [c8, c32, en] at hframe
    have step : SymFrame (fun x => SettleW input specs d tk lp x ∨ inSpanNat args 40 x) s _ :=
      hframe.weaken fun x hx => by
        rcases hx with hx | hx
        · have := x.toNat_lt
          simp (disch := decide) only [wspan_off, UInt64.toNat_sub, UInt64.reduceToNat] at hx
          exact .inr ⟨by omega, by omega⟩
        · exact .inl ((tradeW_swap hx).elim (fun h => .inl ⟨n, hn, nd, h⟩) .inr)
    have keep (p : Ptr) (lo : args.toNat + 40 ≤ p.toNat) (up : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (by exact s₆ : SvmState).readU64 p = s.readU64 p :=
      step.readU64_preserved (by omega) (by omega) fun x hx hw => by
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hw with hw | hw
        · have := settleW_coarse g hw
          omega
        · have := hw.2
          omega
    have a8 := u64_add_toNat_noWrap (a := ctx) (b := 8) (by
      simp only [UInt64.reduceToNat]
      omega)
    have a24 := u64_add_toNat_noWrap (a := ctx) (b := 24) (by
      simp only [UInt64.reduceToNat]
      omega)
    have a32 := u64_add_toNat_noWrap (a := ctx) (b := 32) (by
      simp only [UInt64.reduceToNat]
      omega)
    simp only [UInt64.reduceToNat] at a8 a24 a32
    simp only [StackStep] at hstack
    obtain ⟨f, st⟩ := settle_wall d tk lp ctx (i + 1) _ t g (by omega) (by omega)
      ((keep _ (by omega) (by omega)).trans c8) ((keep _ (by omega) (by omega)).trans c24)
      ((keep _ (by omega) (by omega)).trans c32) hk (fun j lo hj => by
        obtain ⟨n', hn', nd', en'⟩ := ent j (UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.le_iff_toNat_le.mp lo
          omega)) hj
        have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) (UInt64.le_iff_toNat_le.mp hk)
        have ja := cell_toNat (arr := arr) j8 (by omega)
        exact ⟨n', hn', nd', (keep _ (by omega) (by omega)).trans en'⟩) h
    refine ⟨(step.trans f).weaken fun x hx => hx.elim id id, ?_⟩
    simp only [StackStep] at st ⊢
    omega
termination_by 8 - i.toNat
decreasing_by
  all_goals omega

theorem distinct_pure (arr mid j n : UInt64) (s t : SvmState)
    (h : checkDistinctMarketIdLoop arr mid j n s = .ok () t) : t = s := by
  rw [checkDistinctMarketIdLoop] at h
  svm_symexec +split h
  · exact distinct_pure arr mid (j + 1) n _ t h
  · exact hpost
termination_by n.toNat - j.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp hc
  have := n.toNat_lt
  have : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega
instance (arr mid j n : UInt64) : PureOp (checkDistinctMarketIdLoop arr mid j n) :=
  ⟨fun s _ t h => distinct_pure arr mid j n s t h⟩

/-- **Prep loop.** Starting at the cursor of account `6 + i`, the loop only writes inside the interval from
    `req` to `arr + 64` (the request buffer, the market array and any gap between them) and below its entry
    stack pointer (`SymFrame`), returns the cursor of account `6 + k`, and leaves every `arr[j]`, `j < k`,
    holding the cursor of a non-duplicate account. `s0` is the serialized state, `s` agrees with it on account
    memory. -/
theorem prep_ent {input : Ptr} {specs : List SerializedAccSpec} {ixLen arr req k : UInt64} (cur ctx i : UInt64)
    (s0 s t : SvmState) (r : Ptr) (hv : ValidSerializedInput s0 input specs ixLen)
    (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (geo : ctx.toNat + 56 ≤ req.toNat ∧ req.toNat + 416 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (sp : s.stackSp.toNat ≤ ctx.toNat) (c24 : s.readU64 (ctx + 24) = arr) (c32 : s.readU64 (ctx + 32) = req)
    (c40 : s.readU64 (ctx + 40) = k) (hk : k ≤ MAX_LEGS) (hn : 6 + k.toNat ≤ specs.length)
    (hcur : cur = accPtr input specs (6 + i.toNat)) (hi : i ≤ k) (ent : ∀ j, j < i → Ent s input specs arr j)
    (h : prepMatcherOffersLoop cur ctx i s = .ok r t) :
    SymFrame (fun x => req.toNat ≤ x.toNat ∧ x.toNat < arr.toNat + 64) s t ∧ t.stackSp = s.stackSp ∧
      r = accPtr input specs (6 + k.toNat) ∧ ∀ j, j < k → Ent t input specs arr j := by
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  have ik := UInt64.le_iff_toNat_le.mp hi
  rw [prepMatcherOffersLoop] at h
  svm_symexec +split h using [isNonDupAcc]
  · have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Specs.succ_toNat i8
    have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have lt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (c40 ▸ hc_1)
    rw [c24] at hs₁
    rw [c32] at hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
    have m48 : (i * 48).toNat = i.toNat * 48 := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    have t32 : (32 : UInt64).toNat = 32 := rfl
    have r32 := u64_add_toNat_noWrap (a := req) (b := 32) (by omega)
    have ri := u64_add_toNat_noWrap (a := req + 32) (b := i * 48) (by omega)
    have inreq (c : UInt64) (n : Nat) (x : Ptr) (cn : c.toNat + n ≤ 48)
        (hx : WSpan (req + 32 + i * 48 + c) n x) : inSpanNat req 416 x := by
      have e := u64_add_toNat_noWrap (a := req + 32 + i * 48) (b := c) (by omega)
      have h := wspan_range hx (by omega)
      exact ⟨by omega, by omega⟩
    have f19 : SymFrame (inSpanNat req 416) s₁ s₉ :=
      (show SymFrame (fun x => WSpan (req + 32 + i * 48 + 0) 1 x ∨ WSpan (req + 32 + i * 48 + 1) 1 x ∨
        WSpan (req + 32 + i * 48 + 2) 1 x ∨ WSpan (req + 32 + i * 48 + 8) 8 x ∨ WSpan (req + 32 + i * 48 + 16) 8 x ∨
        WSpan (req + 32 + i * 48 + 24) 8 x ∨ WSpan (req + 32 + i * 48 + 32) 8 x ∨
        WSpan (req + 32 + i * 48 + 40) 8 x) s₁ s₉ by svm_frame_close).weaken fun x hx => by
          rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
          all_goals exact inreq _ _ x (by decide) hx
    have mi := cell_toNat (arr := arr) i8 (by omega)
    have step : SymFrame (fun x => inSpanNat req 416 x ∨ inSpanNat (arr + i * 8) 8 x) s s₉ :=
      ((SymFrame.of_eq_writeU64 hs₁).trans f19).weaken fun x hx =>
        hx.elim (fun h => .inr (wspan_range h (by omega))) .inl
    subst hcur
    have hlt : 6 + i.toNat < specs.length := by omega
    have ag9 (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat) : s₉.mem x = s0.mem x :=
      (step.mem x fun hc => by
        rcases hc with hc | hc | hc
        · omega
        · have := hc.2
          omega
        · have := hc.2
          omega).trans (ag x lo)
    have lo0 := hv.aboveAccLo
    have pk := hv.accPtr_toNat (Nat.le_of_lt hlt)
    have nd := nonDup_of_marker_on_validInput hv hlt ((ag _ (by omega)).symm.trans hreq)
    have room := slot_room hv hlt nd
    have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have c80 := u64_add_toNat_noWrap (a := accPtr input specs (6 + i.toNat)) (b := ABI.accDataLenOffset) (by omega)
    have hnx : nxt = accPtr input specs (6 + (i + 1).toNat) := by
      have a := ((nextCursor_ok_iff ..).mp hcursor).2
      have b := ((nextCursor_ok_iff ..).mp (hv.nextCursor_at hlt)).2
      rw [e, ← Nat.add_assoc, b, a, show s₉.readU8 _ = s0.readU8 _ from ag9 _ (by omega),
        readU64_eq_of_memEqRange (s1 := s₉) (s2 := s0) (by omega) fun x hx => ag9 x (by
          have := hx.1
          omega)]
    have keep (p : Ptr) (lo : s.stackSp.toNat ≤ p.toNat) (up : p.toNat + 8 ≤ req.toNat ∨ (arr.toNat ≤ p.toNat ∧
        p.toNat + 8 ≤ arr.toNat + 64 ∧ (p.toNat + 8 ≤ (arr + i * 8).toNat ∨ (arr + i * 8).toNat + 8 ≤ p.toNat))) :
        s₉.readU64 p = s.readU64 p :=
      step.readU64_preserved lo (by omega) fun x hx hw => by
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hw with hw | hw
        · have := hw.1
          have := hw.2
          omega
        · have := hw.1
          have := hw.2
          omega
    have ca (c : UInt64) (hc : c.toNat ≤ 48) : (ctx + c).toNat = ctx.toNat + c.toNat :=
      u64_add_toNat_noWrap (by omega)
    have a24 := ca 24 (by decide)
    have a32 := ca 32 (by decide)
    have a40 := ca 40 (by decide)
    simp only [UInt64.reduceToNat] at a24 a32 a40
    simp only [StackStep] at hstack
    obtain ⟨f, spT, hr, entT⟩ := prep_ent nxt ctx (i + 1) s0 s₉ t r hv ag9 geo (by omega)
      ((keep _ (by omega) (.inl (by omega))).trans c24) ((keep _ (by omega) (.inl (by omega))).trans c32)
      ((keep _ (by omega) (.inl (by omega))).trans c40) hk hn hnx (UInt64.le_iff_toNat_le.mpr (by omega))
      (fun j hj => by
        have jl := UInt64.lt_iff_toNat_lt.mp hj
        by_cases je : j = i
        · subst je
          refine ⟨6 + j.toNat, hlt, nd, (f19.readU64_preserved ?_ (by omega) fun x hx hw => ?_).trans
            (hs₁ ▸ SvmState.readU64_writeU64_same ..)⟩
          · rw [hs₁]
            exact Nat.le_trans sp (by omega)
          · simp only [inSpan, UInt64.reduceToNat] at hx
            have := hw.2
            omega
        · have ne : j.toNat ≠ i.toNat := fun h => je (UInt64.toNat_inj.mp h)
          obtain ⟨n', hn', nd', en'⟩ := ent j (UInt64.lt_iff_toNat_lt.mpr (by omega))
          have mj := cell_toNat (arr := arr) (j := j) (by omega) (by omega)
          exact ⟨n', hn', nd', (keep _ (by omega) (.inr ⟨by omega, by omega, by omega⟩)).trans en'⟩) h
    refine ⟨(step.trans f).weaken fun x hx => ?_, spT.trans (UInt64.toNat_inj.mp (by omega)), hr, entT⟩
    rcases hx with (hx | hx) | hx
    · have := hx.1
      have := hx.2
      exact ⟨by omega, by omega⟩
    · have := hx.1
      have := hx.2
      exact ⟨by omega, by omega⟩
    · exact hx
  all_goals
    have ie : i = k := UInt64.toNat_inj.mp (by
      first
        | (have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (c40 ▸ hc_1))
           omega)
        | (have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
           have : MAX_LEGS.toNat = 8 := rfl
           omega))
    subst ie
    subst hpost
    exact ⟨SymFrame.refl _ _, rfl, hret.trans hcur, ent⟩
termination_by 8 - i.toNat
decreasing_by
  all_goals omega

end Percolator.Verify.PromiseCoreMatcherLoops
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMatcherLoops."
