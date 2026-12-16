import Percolator.Verify.AbstractGovernanceSpecsPda
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-! ## 3. Record frames and escrow ledger sums -/
/-- A field write of `n` bytes at `off` stays inside its record. -/
theorem inSpan_of_field {p size off x : UInt64} {n : Nat} (valid : SpanValid p size)
    (fit : off.toNat + n ≤ size.toNat) (w : SymExec.WSpan (p + off) n x) : inSpan p size x := by
  grind [SymExec.WSpan, inSpan, SpanValid]
/-- `s'` agrees with `s` on the whole account input region outside the listed record data spans. -/
abbrev WritesOnly (s s' : SvmState) (written : List (Ptr × UInt64)) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → (∀ w ∈ written, ¬ inSpan w.1 w.2 x) → s'.mem x = s.mem x
/-- A field write inside a listed record is not outside the listed spans. -/
theorem outside_field {written : List (Ptr × UInt64)} {p size off x : UInt64} {n : Nat}
    (outside : ∀ w ∈ written, ¬ inSpan w.1 w.2 x) (mem : (p, size) ∈ written) (valid : SpanValid p size)
    (fit : off.toNat + n ≤ size.toNat) (w : SymExec.WSpan (p + off) n x) : False :=
  outside _ mem (inSpan_of_field valid fit w)
macro "close_writes_only " hframe:ident : tactic => `(tactic| (
  intro x_ high_ outside_
  refine SymExec.SymFrame.mem $hframe x_ ?_
  repeat' refine or_imp.mpr ⟨?_, ?_⟩
  all_goals intro w_
  all_goals first
    | omega
    | exact outside_field outside_ (by repeat first | exact .head _ | apply List.Mem.tail) (by assumption)
        (by decide) w_))
/-- A field of `n` bytes at `off` inside a valid record does not wrap. -/
theorem field_fits {p size off : UInt64} {n : Nat} (valid : SpanValid p size) (fit : off.toNat + n ≤ size.toNat) :
    (p + off).toNat + n ≤ 2 ^ 64 := by
  grind [SpanValid]
theorem wspan_of_inSpan {a n y : UInt64} (w : inSpan a n y) : SymExec.WSpan a n.toNat y := by
  grind [SymExec.WSpan, inSpan]
/-- A byte below the stack top is outside every 32-byte key of a valid record. -/
theorem below_misses_key {p size off x : UInt64} (valid : SpanValid p size) (keyFit : off.toNat + 32 ≤ size.toNat)
    (low : x.toNat < STACK_MEM_HI.toNat) : ¬ inSpan (p + off) 32 x := by
  grind [inSpan, SpanValid]
/-- `VoteEscrow.get_owner` returns the `owner` field of the typed read and leaves the state unchanged. -/
theorem get_owner_reads (e : Ptr) (t : SvmState) :
    VoteEscrow.get_owner e t = .ok (VoteEscrow.read t e).owner t := by
  simp only [VoteEscrow.get_owner, VoteEscrow.read, readPubkey, UInt64.add_assoc]
  rfl
/-- A later field write of `n` bytes at `off'` stays inside its record and misses the 32-byte key at `off`. -/
theorem field_misses_key {p size off off' x : UInt64} {n : Nat} (valid : SpanValid p size)
    (keyFit : off.toNat + 32 ≤ size.toNat) (fit : off'.toNat + n ≤ size.toNat)
    (apart : off'.toNat + n ≤ off.toNat ∨ off.toNat + 32 ≤ off'.toNat) (w : SymExec.WSpan (p + off') n x) :
    (x.toNat < STACK_MEM_HI.toNat ∨ inSpan p size x) ∧ ¬ inSpan (p + off) 32 x := by
  grind [SymExec.WSpan, inSpan, SpanValid]
/-- A key copied into a record field reads back in `s'` as the key at entry, when the key lies in the input
    region outside the record, the handler wrote only inside the record, and the writes after the copy (`W₂`)
    stayed below the stack top or inside the record and missed the field. -/
theorem copied_key_then_kept {W W₂ : Ptr → Prop} {s t u s' : SvmState} {base size off src : Ptr}
    (valid : SpanValid base size) (fit : off.toNat + 32 ≤ size.toNat) (apart : spansDisjoint base size src 32)
    (above : AboveStack src 32) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s s')
    (inside : ∀ x, W x → inSpan base size x) (copy : pubkeyCopy (base + off) src t = .ok () u)
    (after : ∀ y, ¬ W₂ y → s'.mem y = u.mem y)
    (later : ∀ y, W₂ y → (y.toNat < STACK_MEM_HI.toNat ∨ inSpan base size y) ∧ ¬ inSpan (base + off) 32 y) :
    readPubkey s' (base + off) = readPubkey s src := by
  have srcFit : src.toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt above.2
  have dstFit : (base + off).toNat + 32 ≤ 2 ^ 64 := by grind [SpanValid]
  have dj : spansDisjoint (base + off) 32 src 32 := by grind [spansDisjoint, SpanValid]
  have dst := readPubkey_eq_of_mem_eq_outside dstFit after fun x hit w => (later x w).2 hit
  have moved := readPubkey_eq_of_mem_eq_outside srcFit after fun x inSrc w => by
    grind [inSpan, spansDisjoint, SpanValid]
  have kept := readPubkey_eq_of_mem_eq_outside srcFit (WritesWithin.pubkeyCopy _ _ dstFit t () u copy)
    fun x inSrc inDst => by grind [inSpan, spansDisjoint]
  have entry := readPubkey_eq_of_mem_eq_outside srcFit frame.mem fun x inSrc bad => by
    grind [inSpan, spansDisjoint, SpanValid]
  exact dst.trans ((copyPubkeyAt_spec valid fit dj srcFit copy).1.trans (kept.symm.trans (moved.symm.trans entry)))
/-- `copied_key_then_kept` for a copy that is the last write of a handler. -/
theorem copied_key_at_entry {W : Ptr → Prop} {s t s' : SvmState} {base size off src : Ptr}
    (valid : SpanValid base size) (fit : off.toNat + 32 ≤ size.toNat) (apart : spansDisjoint base size src 32)
    (above : AboveStack src 32) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (frame : SymExec.SymFrame W s s')
    (inside : ∀ x, W x → inSpan base size x) (copy : pubkeyCopy (base + off) src t = .ok () s') :
    readPubkey s' (base + off) = readPubkey s src :=
  copied_key_then_kept (W₂ := fun _ => False) valid fit apart above top frame inside copy (fun _ _ => rfl)
    fun _ never => never.elim
/-- A span disjoint from every written span holds the same bytes afterwards. -/
theorem WritesOnly.kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e size : UInt64} (valid : SpanValid e size) (apart : ∀ w ∈ written, spansDisjoint e size w.1 w.2) (a : Ptr)
    (inside : inSpan e size a) : s'.mem a = s.mem a :=
  only a (Nat.le_trans valid.1 inside.1) fun w mem bad => by grind [spansDisjoint, inSpan]
/-- No confiscation by frame: every `VoteEscrow` record disjoint from the written spans keeps all its fields
    (`owner`, `amount`, `unlockSlot`, `realm`). -/
theorem WritesOnly.escrow_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e VoteEscrow.size)
    (apart : ∀ w ∈ written, spansDisjoint e VoteEscrow.size w.1 w.2) :
    VoteEscrow.read s' e = VoteEscrow.read s e :=
  VoteEscrow.read_congr valid (only.kept valid apart)
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
