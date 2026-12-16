import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractTradeWire1
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of the mode-0 liquidation tail `mode0Phase` (Op 12) (Issue #171, keystone)

`mode0Phase_split` steps the mode-0 tail of `handleLiquidate` ONCE: the status read, then either
the wind-down `closeSingleLegSide ... true` call or the proportional-ADL block `adlActive`
(refined by `AbstractExactCoreSpecLiquidateAdl.adlActive_exact`), then `debitLegRaw` and
`freeLegIfEmpty` with exact arguments, the intermediate states, and the stack step of the first
link. (`TypedLiqPhases.liqTail_mode0` identifies the handler tail with `mode0Phase`.)
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidateMode0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open AbstractTradeWire1 TypedLiqPhases

/-- The mode-0 liquidation tail in source order: close or ADL from `s` to `mid`, `debitLegRaw` from
    `mid` to `v`, `freeLegIfEmpty` from `v` to `t`. -/
theorem mode0Phase_split {d m p i : Ptr} (pf : PFrame d m p) (side : UInt8) (raw cur : UInt64) {s t : SvmState}
    (room : StackRoom s 128) (h : mode0Phase m p i side raw cur s = .ok () t) :
    ∃ mid v : SvmState,
      (((Market.read s m).status = STATUS_WINDDOWN ∧
          (if (side == SIDE_LONG) = true then
              closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
            else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true) s =
            .ok () mid) ∨
        ((Market.read s m).status ≠ STATUS_WINDDOWN ∧ adlActive m side raw s = .ok () mid)) ∧
      StackStep s mid 64 ∧ debitLegRaw m p i raw cur mid = .ok () v ∧ freeLegIfEmpty p i v = .ok () t := by
  have h0 := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h0
  obtain ⟨_, mid, close, tail⟩ := (bind_ok_iff ..).mp h0
  have step : StackStep s mid 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp tail
  refine ⟨mid, v, ?_, step, debit, free⟩
  split at close
  · rename_i hWd
    exact Or.inl ⟨eq_of_beq hWd, close⟩
  · rename_i hWd
    exact Or.inr ⟨fun hEq => hWd (beq_iff_eq.mpr hEq), close⟩

end Percolator.Verify.AbstractExactCoreSpecLiquidateMode0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidateMode0."
