import Percolator.Verify.AbstractExactCoreSpecTradeState
import Percolator.Verify.TypedAdlReducePrims

/-!
# Value-exact rules for the stack-only arithmetic kernels of `Trade`

Each rule peels one stack-only kernel off a monadic continuation and pins its exact return word
(`deriveAdlVal`, `postAdlAdd`, `marginReqNat`), while accumulating the frame as a `Stk` step.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeStack

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.AbstractExactCoreSpecTradeLeg (word_eq_ofNat)

/-- A stack-only step spending at most `n` bytes of stack. -/
def Stk (s t : SvmState) (n : Nat) : Prop := MemStackOr s t (fun _ => False) ∧ StackStep s t n

variable {α : Type} {a : α} {s t u : SvmState} {n k : Nat}

theorem Stk.refl (s : SvmState) : Stk s s 0 := ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩

theorem Stk.trans (x : Stk s u n) (y : Stk u t k) : Stk s t (n + k) :=
  ⟨x.1.trans_same y.1, x.2.trans y.2⟩

theorem Stk.room {need : Nat} (x : Stk s t n) (room : StackRoom s (need + n)) : StackRoom t need :=
  StackStep.room_after room x.2

/-- Exact post-ADL raw-basis increment of `postAdlRawAddU64` as a natural number. -/
def postAdlNat (qty oi raw : UInt64) : Nat :=
  if raw = 0 then qty.toNat else if oi = raw then qty.toNat
  else max qty.toNat (qty.toNat * raw.toNat / oi.toNat)

/-- Exact post-ADL raw-basis increment word returned by `postAdlRawAddU64`. -/
def postAdlAdd (qty oi raw : UInt64) : UInt64 := UInt64.ofNat (postAdlNat qty oi raw)

theorem adl_rule {oi raw : UInt64} {f : UInt64 → SolanaM α} (hadl : oi ≤ raw) (room : StackRoom s 8)
    (h : (deriveAdlU64 oi raw >>= f) s = .ok a t) :
    ∃ u, Stk s u 8 ∧ f (deriveAdlVal oi raw) u = .ok a t := by
  bdn x u hk
  obtain ⟨u', e, st, mem, -⟩ := deriveAdlU64_adl_ok oi raw s hadl room
  injection hk.symm.trans e with ex eu
  subst ex
  subst eu
  exact ⟨u, ⟨mem, st⟩, h⟩

theorem postAdl_rule {qty oi raw : UInt64} {f : UInt64 → SolanaM α} (room : StackRoom s 8)
    (h : (postAdlRawAddU64 qty oi raw >>= f) s = .ok a t) :
    ∃ u, Stk s u 8 ∧ (postAdlAdd qty oi raw).toNat = postAdlNat qty oi raw ∧
      f (postAdlAdd qty oi raw) u = .ok a t := by
  bdn x u hk
  obtain ⟨val, -, st, mem, -⟩ := postAdlRawAddU64_spec room hk
  have e : x = postAdlAdd qty oi raw := word_eq_ofNat val
  subst e
  exact ⟨u, ⟨mem, st⟩, val, h⟩

theorem marginReq_rule {qty mark bps : UInt64} {f : UInt64 → SolanaM α} (room : StackRoom s 16)
    (h : (computeMarginReq qty mark bps >>= f) s = .ok a t) :
    ∃ u, Stk s u 16 ∧
      (UInt64.ofNat (marginReqNat qty.toNat mark.toNat bps.toNat)).toNat =
        marginReqNat qty.toNat mark.toNat bps.toNat ∧
      f (UInt64.ofNat (marginReqNat qty.toNat mark.toNat bps.toNat)) u = .ok a t := by
  bdn x u hk
  obtain ⟨val, st, mem, -⟩ := computeMarginReq_spec room hk
  have e : x = UInt64.ofNat (marginReqNat qty.toNat mark.toNat bps.toNat) := word_eq_ofNat val
  subst e
  exact ⟨u, ⟨mem, st⟩, val, h⟩

theorem closeCap_rule {r oi raw : UInt64} {f : UInt64 → SolanaM α} (room : StackRoom s 8)
    (h : (legCloseCap r oi raw >>= f) s = .ok a t) : ∃ x u, Stk s u 8 ∧ f x u = .ok a t := by
  bdn x u hk
  obtain ⟨fr, st⟩ := AbstractKernelInvPfl.closeCap_frame room.1 room.2 hk
  exact ⟨x, u, ⟨fr.to_memStackOr room.2, st⟩, h⟩

theorem ceil_rule {x y z : UInt64} {f : UInt64 → SolanaM α} (room : StackRoom s 8)
    (h : (Math.mulDiv64Ceil x y z >>= f) s = .ok a t) : ∃ v u, Stk s u 8 ∧ f v u = .ok a t := by
  bdn v u hk
  obtain ⟨-, -, st, mem, -⟩ := mulDiv64Ceil_step room hk
  exact ⟨v, u, ⟨mem, st⟩, h⟩

theorem requireIm_rule {p fc cur : UInt64} {f : Unit → SolanaM α} (room : StackRoom s 320)
    (h : (requirePortfolioIm p fc cur >>= f) s = .ok a t) : ∃ u, Stk s u 320 ∧ f () u = .ok a t := by
  bdn _ u hk
  obtain ⟨mem, st⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ room hk
  exact ⟨u, ⟨mem, st⟩, h⟩

end Percolator.Verify.AbstractExactCoreSpecTradeStack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeStack."
