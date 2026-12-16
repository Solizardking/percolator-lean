import Percolator.Verify.AbstractExactCoreSpecLiqModel
import LeanSVM.Verify.Hygiene
/-!
# Pure algebra of the exact Liquidate / ClearDeadLeg model (Issue #171, keystone)

Exact deltas of `oi`, `rawBasis`, and the `oi ≤ rawBasis` relation for the close, ADL, debit, and
credit model functions of `AbstractExactCoreSpecLiqModel`. No lemma here mentions an `SvmState`:
invariant towers combine these with the refinement theorems instead of re-running compiled kernels.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqAlgebra
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel

/-- `closeSingleLegSide` subtracts exactly `rawB` from the chosen side's raw basis. -/
theorem closeM_rawOf (long wd : Bool) (M : Market) (rawB : UInt64) :
    rawOf long (closeM long wd M rawB) = rawOf long M - rawB := by
  cases long
  · rfl
  · rfl

/-- `closeSingleLegSide` leaves the chosen side's open interest at `closeOi`. -/
theorem closeM_oiOf (long wd : Bool) (M : Market) (rawB : UInt64) :
    oiOf long (closeM long wd M rawB) = closeOi wd rawB (oiOf long M) (rawOf long M) := by
  cases long
  · rfl
  · rfl

/-- `closeSingleLegSide` never touches the opposite side. -/
theorem closeM_other (long wd : Bool) (M : Market) (rawB : UInt64) :
    oiOf (!long) (closeM long wd M rawB) = oiOf (!long) M ∧
    rawOf (!long) (closeM long wd M rawB) = rawOf (!long) M := by
  cases long
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `closeSingleLegSide` frames every pool, debt, and lifecycle field of the market. -/
theorem closeM_frame (long wd : Bool) (M : Market) (rawB : UInt64) :
    (closeM long wd M rawB).status = M.status ∧ (closeM long wd M rawB).realizedPool = M.realizedPool ∧
    (closeM long wd M rawB).insFronted = M.insFronted ∧ (closeM long wd M rawB).totalPosPnl = M.totalPosPnl ∧
    (closeM long wd M rawB).insurance = M.insurance ∧ (closeM long wd M rawB).buffer = M.buffer ∧
    (closeM long wd M rawB).activeLegs = M.activeLegs ∧ (closeM long wd M rawB).kLong = M.kLong ∧
    (closeM long wd M rawB).kShort = M.kShort ∧ (closeM long wd M rawB).cumRepaid = M.cumRepaid ∧
    (closeM long wd M rawB).cumBadDebtPaid = M.cumBadDebtPaid := by
  cases long
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `Nat` raw-basis delta of `closeSingleLegSide` under its `rawB ≤ r` guard. -/
theorem closeM_raw_delta (long wd : Bool) (M : Market) (rawB : UInt64)
    (hLe : rawB.toNat ≤ (rawOf long M).toNat) :
    (rawOf long (closeM long wd M rawB)).toNat + rawB.toNat = (rawOf long M).toNat := by
  rw [closeM_rawOf, u64_sub_toNat hLe]
  omega

/-- A floor share of `oi` never exceeds `oi` when `rawB ≤ r`. -/
theorem share_le {rawB oi r : Nat} (hLe : rawB ≤ r) : rawB * oi / r ≤ oi := by
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi hLe)

/-- The wind-down reduction never exceeds the side's open interest. -/
theorem wdRed_le (rawB oi r : UInt64) (hLe : rawB.toNat ≤ r.toNat) : (wdRed rawB oi r).toNat ≤ oi.toNat := by
  unfold wdRed
  split
  · rw [UInt64.toNat_zero]
    exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · rw [UInt64.toNat_ofNat']
      exact Nat.le_trans (Nat.mod_le _ _) (share_le hLe)

/-- Removing a floor share keeps `oi ≤ r`: `oi - ⌊rawB * oi / r⌋ ≤ r - rawB`. -/
theorem share_keeps_le {rawB oi r : Nat} (hOi : oi ≤ r) (hLe : rawB ≤ r) (hr : 0 < r) :
    oi - rawB * oi / r ≤ r - rawB := by
  by_cases hSmall : oi ≤ r - rawB
  · exact Nat.le_trans (Nat.sub_le _ _) hSmall
  · have key : oi - (r - rawB) ≤ rawB * oi / r := by
      apply (Nat.le_div_iff_mul_le hr).mpr
      obtain ⟨a, rfl⟩ : ∃ a, r = rawB + a := ⟨r - rawB, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, oi = a + e := ⟨oi - a, by omega⟩
      have he : e ≤ rawB := by omega
      have h1 : a + e - (rawB + a - rawB) = e := by omega
      have h2 := Nat.mul_le_mul_right a he
      rw [h1, Nat.mul_add, Nat.mul_add, Nat.mul_comm rawB e]
      omega
    generalize rawB * oi / r = x at key ⊢
    omega

/-- A zero floor share with live open interest leaves room for the whole removal. -/
theorem dust_keeps_le {rawB oi r : Nat} (hDust : rawB * oi < r) (hOi : 0 < oi) (hLe : oi ≤ r) :
    oi + rawB ≤ r := by
  by_cases hz : rawB = 0
  · omega
  · obtain ⟨b, rfl⟩ : ∃ b, rawB = b + 1 := ⟨rawB - 1, by omega⟩
    obtain ⟨o, rfl⟩ : ∃ o, oi = o + 1 := ⟨oi - 1, by omega⟩
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hDust
    omega

/-- Wind-down close keeps `oi ≤ rawBasis` on the closed side. -/
theorem closeOi_wd_le (rawB oi r : UInt64) (hOi : oi.toNat ≤ r.toNat) (hLe : rawB.toNat ≤ r.toNat) :
    (closeOi true rawB oi r).toNat ≤ (r - rawB).toNat := by
  unfold closeOi
  simp only [↓reduceIte]
  rw [u64_sub_toNat (wdRed_le rawB oi r hLe), u64_sub_toNat hLe]
  unfold wdRed
  by_cases hz : oi = 0 ∨ r = 0
  · rw [ite_eq_left hz, UInt64.toNat_zero]
    rcases hz with h | h
    · rw [h, UInt64.toNat_zero]
      omega
    · rw [h, UInt64.toNat_zero] at hOi hLe ⊢
      omega
  · rw [ite_eq_right hz]
    by_cases he : rawB = r
    · rw [ite_eq_left he]
      omega
    · rw [ite_eq_right he, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (share_le hLe) oi.toNat_lt)]
      exact share_keeps_le hOi hLe (Nat.pos_of_ne_zero fun h0 => hz (Or.inr (UInt64.toNat_inj.mp h0)))

/-- Active cap-0 dust close (`#192`) keeps `oi ≤ rawBasis` on the closed side. -/
theorem closeOi_active_le (rawB oi r : UInt64) (hOi : oi.toNat ≤ r.toNat) (hLe : rawB.toNat ≤ r.toNat)
    (hCap : oi = 0 ∨ capOf rawB oi r = 0) : (closeOi false rawB oi r).toNat ≤ (r - rawB).toNat := by
  unfold closeOi
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [u64_sub_toNat hLe]
  rcases hCap with h0 | h0
  · rw [h0, UInt64.toNat_zero]
    omega
  · unfold capOf at h0
    by_cases hr : r = 0
    · rw [hr, UInt64.toNat_zero] at hOi ⊢
      omega
    · rw [ite_eq_right hr] at h0
      by_cases hge : r ≤ oi
      · rw [ite_eq_left hge] at h0
        rw [h0, UInt64.toNat_zero]
        omega
      · rw [ite_eq_right hge] at h0
        have hdiv := congrArg UInt64.toNat h0
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (share_le hLe) oi.toNat_lt),
          UInt64.toNat_zero] at hdiv
        have hrpos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr (UInt64.toNat_inj.mp h)
        have hlt : rawB.toNat * oi.toNat < r.toNat := Classical.byContradiction fun h =>
          absurd (Nat.div_pos (Nat.le_of_not_lt h) hrpos) (by omega)
        by_cases ho : oi.toNat = 0
        · omega
        · have := dust_keeps_le hlt (Nat.pos_of_ne_zero ho) hOi
          omega

/-- `closeSingleLegSide` preserves `oi ≤ rawBasis` on both sides under its exported guards. -/
theorem closeM_oiLeRaw (long wd : Bool) (M : Market) (rawB : UInt64)
    (hInv : M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat)
    (hOk : CloseOk long wd M rawB) :
    (closeM long wd M rawB).oiLong.toNat ≤ (closeM long wd M rawB).rawBasisLong.toNat ∧
    (closeM long wd M rawB).oiShort.toNat ≤ (closeM long wd M rawB).rawBasisShort.toNat := by
  obtain ⟨hLe, hCap, -⟩ := hOk
  cases long
  · cases wd
    · exact ⟨hInv.1, closeOi_active_le rawB M.oiShort M.rawBasisShort hInv.2 hLe (hCap rfl)⟩
    · exact ⟨hInv.1, closeOi_wd_le rawB M.oiShort M.rawBasisShort hInv.2 hLe⟩
  · cases wd
    · exact ⟨closeOi_active_le rawB M.oiLong M.rawBasisLong hInv.1 hLe (hCap rfl), hInv.2⟩
    · exact ⟨closeOi_wd_le rawB M.oiLong M.rawBasisLong hInv.1 hLe, hInv.2⟩

/-- The `handleClearDeadLeg` close has the `closeM` book and exactly one fewer active leg. -/
theorem clearM_book (long wd : Bool) (M : Market) (rawB : UInt64) :
    (clearM long wd M rawB).oiLong = (closeM long wd M rawB).oiLong ∧
    (clearM long wd M rawB).oiShort = (closeM long wd M rawB).oiShort ∧
    (clearM long wd M rawB).rawBasisLong = (closeM long wd M rawB).rawBasisLong ∧
    (clearM long wd M rawB).rawBasisShort = (closeM long wd M rawB).rawBasisShort ∧
    (clearM long wd M rawB).activeLegs = M.activeLegs - 1 ∧ (clearM long wd M rawB).status = M.status := by
  cases long
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `handleClearDeadLeg` (active cap-0 dust or wind-down) preserves `oi ≤ rawBasis` on both sides. -/
theorem clearM_oiLeRaw (long wd : Bool) (M : Market) (rawB : UInt64)
    (hInv : M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat)
    (hOk : CloseOk long wd M rawB) :
    (clearM long wd M rawB).oiLong.toNat ≤ (clearM long wd M rawB).rawBasisLong.toNat ∧
    (clearM long wd M rawB).oiShort.toNat ≤ (clearM long wd M rawB).rawBasisShort.toNat := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := clearM_book long wd M rawB
  rw [h1, h2, h3, h4]
  exact closeM_oiLeRaw long wd M rawB hInv hOk

/-- An active ADL above the `ADL_MIN` floor reduces both sides' open interest by the same amount. -/
theorem adlM_active_oi (side : UInt8) (M : Market) (rawClose : UInt64) (hNo : adlBelow side M rawClose = false) :
    (adlM side M rawClose).oiLong = M.oiLong - adlEff side M rawClose ∧
    (adlM side M rawClose).oiShort = M.oiShort - adlEff side M rawClose ∧
    (adlM side M rawClose).rawBasisLong = adlRawL side M rawClose ∧
    (adlM side M rawClose).rawBasisShort = adlRawS side M rawClose ∧
    (adlM side M rawClose).status = M.status := by
  have e : ¬ adlBelow side M rawClose = true := fun h => Bool.false_ne_true (hNo.symm.trans h)
  rw [adlM, ite_eq_right e]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An active ADL above the floor keeps a balanced book balanced. -/
theorem adlM_balanced (side : UInt8) (M : Market) (rawClose : UInt64) (hNo : adlBelow side M rawClose = false)
    (hBal : M.oiLong = M.oiShort) : (adlM side M rawClose).oiLong = (adlM side M rawClose).oiShort := by
  obtain ⟨h1, h2, -⟩ := adlM_active_oi side M rawClose hNo
  rw [h1, h2, hBal]

/-- An ADL below the `ADL_MIN` floor winds the market down and closes only the bankrupt leg. -/
theorem adlM_below (side : UInt8) (M : Market) (rawClose : UInt64) (hYes : adlBelow side M rawClose = true) :
    (adlM side M rawClose).status = STATUS_WINDDOWN ∧
    oiOf (!(side == SIDE_LONG)) (adlM side M rawClose) = oiOf (!(side == SIDE_LONG)) M ∧
    rawOf (!(side == SIDE_LONG)) (adlM side M rawClose) = rawOf (!(side == SIDE_LONG)) M ∧
    rawOf (side == SIDE_LONG) (adlM side M rawClose) = rawOf (side == SIDE_LONG) M - rawClose := by
  rw [adlM, ite_eq_left hYes]
  exact ⟨(closeM_frame _ true _ rawClose).1, (closeM_other _ true _ rawClose).1,
    (closeM_other _ true _ rawClose).2, closeM_rawOf _ true _ rawClose⟩

/-- The ADL block frames every pool and debt field of the market. -/
theorem adlM_frame (side : UInt8) (M : Market) (rawClose : UInt64) :
    (adlM side M rawClose).realizedPool = M.realizedPool ∧ (adlM side M rawClose).insFronted = M.insFronted ∧
    (adlM side M rawClose).totalPosPnl = M.totalPosPnl ∧ (adlM side M rawClose).insurance = M.insurance ∧
    (adlM side M rawClose).buffer = M.buffer ∧ (adlM side M rawClose).activeLegs = M.activeLegs ∧
    (adlM side M rawClose).kLong = M.kLong ∧ (adlM side M rawClose).kShort = M.kShort := by
  by_cases hb : adlBelow side M rawClose = true
  · rw [adlM, ite_eq_left hb]
    obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ :=
      closeM_frame (side == SIDE_LONG) true { M with status := STATUS_WINDDOWN } rawClose
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rw [adlM, ite_eq_right hb]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The active ADL block preserves `oi ≤ rawBasis` on both sides under its exported guards. -/
theorem adlM_oiLeRaw (side : UInt8) (M : Market) (rawClose : UInt64)
    (hInv : M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat)
    (hOk : AdlOk side M rawClose) :
    (adlM side M rawClose).oiLong.toNat ≤ (adlM side M rawClose).rawBasisLong.toNat ∧
    (adlM side M rawClose).oiShort.toNat ≤ (adlM side M rawClose).rawBasisShort.toNat := by
  by_cases hb : adlBelow side M rawClose = true
  · rw [adlM, ite_eq_left hb]
    exact closeM_oiLeRaw (side == SIDE_LONG) true { M with status := STATUS_WINDDOWN } rawClose hInv
      (hOk.2.2.2 hb)
  · have hNo : adlBelow side M rawClose = false := Bool.eq_false_iff.mpr hb
    obtain ⟨h1, h2, h3, h4, -⟩ := adlM_active_oi side M rawClose hNo
    rw [h1, h2, h3, h4]
    exact hOk.2.2.1 hNo

/-- The `mode = 0` liquidation close preserves `oi ≤ rawBasis` on both sides under its exported guards. -/
theorem mode0M_oiLeRaw (side : UInt8) (M : Market) (rawClose : UInt64)
    (hInv : M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat)
    (hOk : if M.status = STATUS_WINDDOWN then CloseOk (side == SIDE_LONG) true M rawClose
      else AdlOk side M rawClose) :
    (mode0M side M rawClose).oiLong.toNat ≤ (mode0M side M rawClose).rawBasisLong.toNat ∧
    (mode0M side M rawClose).oiShort.toNat ≤ (mode0M side M rawClose).rawBasisShort.toNat := by
  by_cases hw : M.status = STATUS_WINDDOWN
  · rw [ite_eq_left hw] at hOk
    rw [mode0M, ite_eq_left hw]
    exact closeM_oiLeRaw _ true M rawClose hInv hOk
  · rw [ite_eq_right hw] at hOk
    rw [mode0M, ite_eq_right hw]
    exact adlM_oiLeRaw side M rawClose hInv hOk

end Percolator.Verify.AbstractExactCoreSpecLiqAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqAlgebra."
