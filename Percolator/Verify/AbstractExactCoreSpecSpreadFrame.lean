import Percolator.Verify.AbstractExactCoreSpecSpread
import LeanSVM.Verify.Hygiene
/-!
# Frame facts of the exact spread and fee models (Issue #171, keystone)

Reusable projections of `spreadQ` and `feeDex`: the spread only moves `capital` between the two
headers and conserves their sum, and the fee only moves value from `totalCapital` to `totalRewards`.
Proved generically in the transferred amount, so no consumer unfolds the spread arithmetic.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSpreadFrame
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractExactCoreSpecDuo Percolator.Verify.AbstractExactCoreSpecSpread

/-- `y` differs from `x` at most in the `capital` of the two headers. -/
structure CapitalOnly (x y : Duo) : Prop where
  dex : y.dex = x.dex
  mkt : y.mkt = x.mkt
  legL : y.legL = x.legL
  legS : y.legS = x.legS
  hdrL : y.hdrL = { x.hdrL with capital := y.hdrL.capital }
  hdrS : y.hdrS = { x.hdrS with capital := y.hdrS.capital }

/-- The spread changes nothing but the two `capital` fields. -/
theorem spreadQ_frame (x : Duo) (qty execPrice : UInt64) : CapitalOnly x (spreadQ x qty execPrice) :=
  spreadQ_cases (CapitalOnly x) x qty execPrice ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- A header-only step that lands on the `spreadQ` headers carries the whole typed `Duo` view. -/
theorem spreadQ_duoAt {d m pL pS : Ptr} {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    {s t : SvmState} {x : Duo} (qty execPrice : UInt64) (hx : DuoAt s d m pL pS iL iS x)
    (st : HdrStep s t d m pL pS (spreadQ x qty execPrice).hdrL (spreadQ x qty execPrice).hdrS) :
    DuoAt t d m pL pS iL iS (spreadQ x qty execPrice) ∧ DuoFrame s t d m pL pS iL iS := by
  have fr := spreadQ_frame x qty execPrice
  exact ⟨⟨fr.dex ▸ st.rd.trans hx.rd, fr.mkt ▸ st.rm.trans hx.rm, st.rhL, fr.legL ▸ (st.legsL iL hiL).trans hx.rlL,
    st.rhS, fr.legS ▸ (st.legsS iS hiS).trans hx.rlS⟩,
    ⟨fun j hj _ => st.legsL j hj, fun j hj _ => st.legsS j hj, st.mem⟩⟩

/-- Under its success guards the spread conserves the two headers' total `capital`. -/
theorem spreadQ_capital_sum (x : Duo) (qty execPrice : UInt64) {clamp : Bool}
    (g : execPrice ≠ 0 → execPrice ≠ x.mkt.markPrice → SpreadGuards x qty execPrice clamp) :
    (spreadQ x qty execPrice).hdrL.capital.toNat + (spreadQ x qty execPrice).hdrS.capital.toNat =
      x.hdrL.capital.toNat + x.hdrS.capital.toNat := by
  unfold spreadQ
  split
  · rfl
  · rename_i h0
    split
    · rfl
    · rename_i hm
      have gs := g (fun e => h0 (beq_iff_eq.mpr e)) (fun e => hm (beq_iff_eq.mpr e))
      have hv : (UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice)).toNat =
          spreadNat qty execPrice x.mkt.markPrice := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt gs.fits]
      generalize UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice) = a at hv ⊢
      split
      · split
        · rename_i hgt
          have gp := gs.longPays hgt
          rw [← hv] at gp
          change (x.hdrL.capital - a).toNat + (x.hdrS.capital + a).toNat = _
          rw [u64_sub_toNat gp.1, u64_add_toNat gp.2]
          omega
        · rename_i hgt
          have gp := gs.shortPays hgt
          rw [← hv] at gp
          change (x.hdrL.capital + a).toNat + (x.hdrS.capital - a).toNat = _
          rw [u64_sub_toNat gp.1, u64_add_toNat gp.2]
          omega
      · rfl

/-- Under its success guards the fee conserves `totalCapital + totalRewards` of the dex. -/
theorem feeDex_sum (D : Dex) (fee : UInt64) (hc : fee.toNat ≤ D.totalCapital.toNat)
    (hr : D.totalRewards.toNat + fee.toNat < 2 ^ 64) :
    (feeDex D fee).totalCapital.toNat + (feeDex D fee).totalRewards.toNat =
      D.totalCapital.toNat + D.totalRewards.toNat := by
  change (D.totalCapital - fee).toNat + (D.totalRewards + fee).toNat = _
  rw [u64_sub_toNat hc, u64_add_toNat hr]
  omega

/-- Under its success guard the fee grows `rewardAccrued` by exactly `fee`. -/
theorem feeMkt_reward (M : Market) (fee : UInt64) (hr : M.rewardAccrued.toNat + fee.toNat < 2 ^ 64) :
    (feeMkt M fee).rewardAccrued.toNat = M.rewardAccrued.toNat + fee.toNat :=
  u64_add_toNat hr

end Percolator.Verify.AbstractExactCoreSpecSpreadFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSpreadFrame."
