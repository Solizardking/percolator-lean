/-
  Issue #161 (Same-Market Mode-0 Wind-Down & Ratio Helpers):
  Defines `Mode0MktDelta` and proves `closeSingleLegSide_wd_delta` (wind-down arm) and
  `act_ratio_step` (active ADL ratio monotonicity for same-side liquidation).
-/
import Percolator.Verify.TypedLiqSameMktMath
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqSameMktMath

namespace Percolator.Verify.TypedLiqSameMktWd

/-- Exact market-side transition of compiled `mode0Phase` (wind-down arm or active ADL arm). -/
def Mode0MktDelta (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  MarginCoreEq M M' ∧
  ((M'.status = STATUS_WINDDOWN ∧
      (if side = SIDE_LONG then
        M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort
      else
        M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong) ∧
      sideRaw side M' = sideRaw side M - rawClose ∧
      rawClose.toNat ≤ (sideRaw side M).toNat ∧
      (sideOi side M = sideRaw side M → sideOi side M' = sideRaw side M') ∧
      (sideOi side M = 0 → sideOi side M' = 0)) ∨
   (M.status ≠ STATUS_WINDDOWN ∧ M'.status = M.status ∧
      ∃ eff : UInt64,
        eff.toNat ≤ min M.oiLong.toNat M.oiShort.toNat ∧
        M'.oiLong = M.oiLong - eff ∧
        M'.oiShort = M.oiShort - eff ∧
        M'.rawBasisLong = M.rawBasisLong - (if side = SIDE_LONG then rawClose else 0) ∧
        M'.rawBasisShort = M.rawBasisShort - (if side = SIDE_SHORT then rawClose else 0) ∧
        (side = SIDE_LONG → rawClose.toNat ≤ M.rawBasisLong.toNat) ∧
        (side = SIDE_SHORT → rawClose.toNat ≤ M.rawBasisShort.toNat) ∧
        M'.oiLong ≤ M'.rawBasisLong ∧ M'.oiShort ≤ M'.rawBasisShort ∧
        ((side = SIDE_LONG ∨ side = SIDE_SHORT) → 0 < (sideRaw side M').toNat →
          (sideOi side M).toNat ≤ (sideRaw side M).toNat →
          (sideOi side M').toNat * (sideRaw side M).toNat ≤
            (sideOi side M).toNat * (sideRaw side M').toNat ∧
          (sideOi side M = sideRaw side M → sideOi side M' = sideRaw side M'))))

theorem Mode0MktDelta.with_activeLegs {side : UInt8} {rawClose a : UInt64} {M M' : Market}
    (h : Mode0MktDelta side rawClose M M') :
    Mode0MktDelta side rawClose M { M' with activeLegs := a } :=
  ⟨⟨h.1.marketId, h.1.markPrice, h.1.mmBps, h.1.minMm, h.1.kLong, h.1.kShort⟩, h.2⟩

theorem cb_adl {oi raw r : UInt64} {s s' : SvmState} (room : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  let h' := deriveAdlU64_spec room h
  ⟨h'.1, h'.2.2.1, h'.2.2.2.1⟩

theorem cb_poi {a b c r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r s') :
    r.toNat = (if b = 0 ∨ c = 0 then 0 else if b = c then min a.toNat b.toNat
      else propClampNat a.toNat b.toNat c.toNat b.toNat) ∧
    StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  let h' := proportionalOiForRawU64_spec hSp h
  ⟨h'.1, h'.2.1, h'.2.2.1⟩

theorem closeSingleLegSide_wd_delta (long : Bool) {m raw : Ptr} {s t : SvmState}
    (vm : SpanValid m Market.size) (room : StackRoom s 16)
    (run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw true s = .ok () t) :
    let M := Market.read s m
    let M' := Market.read t m
    let oi := if long then M.oiLong else M.oiShort
    let r := if long then M.rawBasisLong else M.rawBasisShort
    let oi' := if long then M'.oiLong else M'.oiShort
    MarginCoreEq M M' ∧ M'.status = M.status ∧
    (if long then M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧
        M'.rawBasisLong = M.rawBasisLong - raw
      else M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧
        M'.rawBasisShort = M.rawBasisShort - raw) ∧
    raw.toNat ≤ r.toNat ∧ (oi = r → oi' = r - raw) ∧ (oi = 0 → oi' = 0) ∧
    StackStep s t 16 := by
  obtain ⟨_, _, _, hRead, _, hSt⟩ := InvMkt.closeSide_effect long vm room run
  have hCore : MarginCoreEq (Market.read s m) (Market.read t m) := by
    rw [hRead]
    unfold InvMkt.closedSide
    cases long
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStat : (Market.read t m).status = (Market.read s m).status := by
    rw [hRead]
    unfold InvMkt.closedSide
    cases long
    · rfl
    · rfl
  have hSideEq : if long then
      (Market.read t m).oiShort = (Market.read s m).oiShort ∧
      (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
      (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong - raw
    else
      (Market.read t m).oiLong = (Market.read s m).oiLong ∧
      (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
      (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort - raw := by
    rw [hRead]
    unfold InvMkt.closedSide
    cases long
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  unfold closeSingleLegSide at run
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run
  have hOiEq : s.readU64 (m + InvMkt.sOi long) =
      (if long then (Market.read s m).oiLong else (Market.read s m).oiShort) := by
    cases long
    · rfl
    · rfl
  have hREq : s.readU64 (m + InvMkt.sRaw long) =
      (if long then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) := by
    cases long
    · rfl
    · rfl
  have hTail : ∀ (oi0 r0 oiRed : UInt64) (s4 : SvmState), StackRoom s4 8 →
      (do let oi' ← checkedSub64 oi0 oiRed
          storeU64 m (InvMkt.sOi long) oi'
          storeU64 m (InvMkt.sRaw long) (r0 - raw)
          let a' ← deriveAdlU64 oi' (r0 - raw)
          storeU64 m (InvMkt.sAdl long) a' : SolanaM Unit) s4 = .ok () t →
      oiRed.toNat ≤ oi0.toNat ∧
      (if long then (Market.read t m).oiLong else (Market.read t m).oiShort) = oi0 - oiRed := by
    intro oi0 r0 oiRed s4 hR4 hT
    obtain ⟨oi', s5, hSubO, hT1⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨hLeO, rfl, _, hS5⟩ := (checkedSub64_ok_iff ..).mp hSubO
    rw [hS5] at hT1
    obtain ⟨_, s6, hStO, hT2⟩ := (bind_ok_iff ..).mp hT1
    obtain ⟨_, s7, hStR, hT3⟩ := (bind_ok_iff ..).mp hT2
    obtain ⟨a', s8, hAdl, hStA⟩ := (bind_ok_iff ..).mp hT3
    have hAdlM := (cb_adl (StackRoom.of_sp_eq (StackRoom.of_sp_eq hR4 (storeU64_sp hStO)) (storeU64_sp hStR)) hAdl).2.2
    refine ⟨hLeO, ?_⟩
    cases long
    · have h1 := (Market.read_after_set_oiShort m (oi0 - oiRed) s4 s6 vm hStO).1
      have h2 := (Market.read_after_set_rawBasisShort m (r0 - raw) s6 s7 vm hStR).1
      have h3 := Market.read_eq_of_memStackOr vm hAdlM (fun _ _ hx => hx)
      have h4 := (Market.read_after_set_adlShort m a' s8 t vm hStA).1
      simp only [Bool.false_eq_true, ↓reduceIte, h4, h3, h2, h1]
    · have h1 := (Market.read_after_set_oiLong m (oi0 - oiRed) s4 s6 vm hStO).1
      have h2 := (Market.read_after_set_rawBasisLong m (r0 - raw) s6 s7 vm hStR).1
      have h3 := Market.read_eq_of_memStackOr vm hAdlM (fun _ _ hx => hx)
      have h4 := (Market.read_after_set_adlLong m a' s8 t vm hStA).1
      simp only [↓reduceIte, h4, h3, h2, h1]
  obtain ⟨oi0, s1, hL1, r1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hOi0, hS1⟩ := (loadU64_ok_iff ..).mp hL1
  rw [hS1] at r1
  obtain ⟨r0, s2, hL2, r2⟩ := (bind_ok_iff ..).mp r1
  obtain ⟨hR0, hS2⟩ := (loadU64_ok_iff ..).mp hL2
  rw [hS2] at r2
  obtain ⟨r', s3, hSubR, r3⟩ := (bind_ok_iff ..).mp r2
  obtain ⟨hRawLe, rfl, _, hS3⟩ := (checkedSub64_ok_iff ..).mp hSubR
  rw [hS3] at r3
  have hOi0Eq : oi0 = (if long then (Market.read s m).oiLong else (Market.read s m).oiShort) := hOi0.trans hOiEq
  have hR0Eq : r0 = (if long then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) := hR0.trans hREq
  refine ⟨hCore, hStat, hSideEq, hR0Eq ▸ hRawLe, ?_, ?_, hSt⟩
  · intro hEq
    have hEq0 : oi0 = r0 := hOi0Eq.trans (hEq.trans hR0Eq.symm)
    rw [← hR0Eq]
    split at r3
    · rename_i hc
      have hc' : oi0 = 0 ∨ r0 = 0 := by simpa [Bool.or_eq_true, beq_iff_eq] using hc
      obtain ⟨v, s4, hP, r4⟩ := (bind_ok_iff ..).mp r3
      obtain ⟨hV, hS4⟩ := (pure_ok_iff ..).mp hP
      rw [hV, hS4] at r4
      obtain ⟨_, hPost⟩ := hTail oi0 r0 0 s (room.mono (by decide)) r4
      rw [hPost, hEq0]
      have hr0 : r0 = 0 := hc'.elim (fun h => hEq0.symm.trans h) id
      subst hr0
      have hraw0 : raw = 0 := UInt64.toNat_inj.mp (Nat.le_zero.mp (by simpa using hRawLe))
      subst hraw0
      rfl
    · split at r3
      · rename_i _ heq
        have heq' : raw = r0 := beq_iff_eq.mp heq
        obtain ⟨v, s4, hP, r4⟩ := (bind_ok_iff ..).mp r3
        obtain ⟨hV, hS4⟩ := (pure_ok_iff ..).mp hP
        rw [hV, hS4] at r4
        obtain ⟨_, hPost⟩ := hTail oi0 r0 oi0 s (room.mono (by decide)) r4
        rw [hPost, hEq0, heq']
      · rename_i hc _
        have hc' : ¬ (oi0 = 0 ∨ r0 = 0) := by simpa [Bool.or_eq_true, beq_iff_eq] using hc
        obtain ⟨oiRed, s4, hMul, r4⟩ := (bind_ok_iff ..).mp r3
        obtain ⟨_, hVal, hStep4, _, _⟩ := mulDiv64_step (room.mono (by decide)) hMul
        obtain ⟨_, hPost⟩ := hTail oi0 r0 oiRed s4 (hStep4.room_after (need := 8) (room.mono (by decide))) r4
        rw [hPost, hEq0]
        have hPos : 0 < r0.toNat := Nat.pos_of_ne_zero fun h => hc' (Or.inr (UInt64.toNat_inj.mp h))
        have hRedEq : oiRed = raw := UInt64.toNat_inj.mp (by
          rw [hVal, hEq0, Nat.mul_div_cancel _ hPos])
        rw [hRedEq]
  · intro hZ
    have hZ0 : oi0 = 0 := hOi0Eq.trans hZ
    have hc : (oi0 == 0 || r0 == 0) = true := by simp [hZ0]
    simp only [hc, ↓reduceIte] at r3
    obtain ⟨v, s4, hP, r4⟩ := (bind_ok_iff ..).mp r3
    obtain ⟨hV, hS4⟩ := (pure_ok_iff ..).mp hP
    rw [hV, hS4] at r4
    obtain ⟨_, hPost⟩ := hTail oi0 r0 0 s (room.mono (by decide)) r4
    rw [hPost, hZ0]
    rfl

theorem act_ratio_step {rawClose oi raw eff : Nat}
    (hRaw : rawClose < raw) (hOiLe : oi ≤ raw) (hEffLe : eff ≤ oi)
    (hEff : eff = if oi = 0 ∨ raw = 0 then 0 else if oi = raw then min rawClose oi
      else propClampNat rawClose oi raw oi) :
    (oi - eff) * raw ≤ oi * (raw - rawClose) ∧ (oi = raw → oi - eff = raw - rawClose) := by
  by_cases hOi0 : oi = 0
  · subst hOi0
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.le_refl, true_and]
    intro hR0
    omega
  · have hRpos : 0 < raw := by omega
    have hRne : raw ≠ 0 := Nat.ne_of_gt hRpos
    by_cases hEq : oi = raw
    · subst hEq
      have hE : eff = rawClose := by
        rw [hEff]
        simp only [hOi0, or_self, ↓reduceIte]
        exact Nat.min_eq_left (Nat.le_of_lt hRaw)
      rw [hE]
      exact ⟨Nat.le_of_eq (Nat.mul_comm _ _), fun _ => rfl⟩
    · refine ⟨?_, fun h => absurd h hEq⟩
      have hE : eff = min (max 1 ((rawClose * oi + raw - 1) / raw)) oi := by
        rw [hEff]
        simp only [hOi0, hRne, or_self, hEq, ↓reduceIte, propClampNat]
      by_cases hCap : max 1 ((rawClose * oi + raw - 1) / raw) ≤ oi
      · have hCeil : (rawClose * oi + raw - 1) / raw ≤ eff := by omega
        have hMul : rawClose * oi ≤ eff * raw :=
          Nat.le_trans (MathAuto.le_ceilDiv_mul (rawClose * oi) raw hRpos)
            (Nat.mul_le_mul_right raw hCeil)
        rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.mul_comm rawClose oi] at *
        omega
      · have hEoi : eff = oi := by omega
        rw [hEoi, Nat.sub_self, Nat.zero_mul]
        exact Nat.zero_le _

end Percolator.Verify.TypedLiqSameMktWd

#print axioms Percolator.Verify.TypedLiqSameMktWd.closeSingleLegSide_wd_delta
#print axioms Percolator.Verify.TypedLiqSameMktWd.act_ratio_step
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWd."
