import Percolator.Verify.AbstractExactCoreSpecLiquidateFee
import Percolator.Verify.AbstractResolveDebtSettle
import LeanSVM.Verify.Hygiene
/-!
# Leg-position facts of the liquidation fee block, from the keystone (Op 12) (Issue #171)

`liqFee_preCpi_legPos` has the same statement as the legacy
`AbstractResolveDebtT2FeeA.liqFee_preCpi_legPos`, but it does not step `liqFeeBlock`: the post-write
records are the keystone model `feeRawQ` (`liqFeeBlock_raw`), whose leg differs from the input leg
only in `lockedMm`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqFee
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedLiqPhases AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecLiquidateFee

/-- The fee writes keep the victim leg's position fields and `entryK`, and leave the SPL CPI call. -/
theorem liqFee_preCpi_legPos {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr)
    {s sF : SvmState}
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      LegPosFieldsEq (Leg.read s (legPtrAt p slotIdx)) L' ∧
      L'.entryK = (Leg.read s (legPtrAt p slotIdx)).entryK ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  rcases liqFeeBlock_raw (m := m) pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 h with z | ⟨pos, sD, c, -, md, hsp, cpi⟩
  · exact Or.inl z
  · exact Or.inr ⟨pos, sD, _, _, c, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, md, hsp, cpi⟩

end Percolator.Verify.AbstractResolveDebtLiqFee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqFee."
