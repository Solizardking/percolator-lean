/-
  Percolator.Verify.AbstractKernelSpecsMath
  Credit accounting, `mulHi64` / saturating `mulDiv` specs, margin and ADL arithmetic kernels.
-/
import Percolator.Verify.AbstractKernelSpecsCtx
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
private theorem ite_lt_max {a b : UInt64} : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  grind
private theorem ite_lt_min {a b : UInt64} : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  grind
section Credit
variable {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s')
include f hD hM hH hL h
set_option hygiene false in
local notation "CreditAccounting" =>
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
      D' = { D with totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat

theorem creditMarketFromLoser_core : CreditAccounting ∧
      M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
      M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have := M.insurance.toNat_lt
  have := M.realizedPool.toNat_lt
  unfold creditMarketFromLoser at h
  ctx_peel h
  have hmin := minU_toNat capDeb M.insFronted
  have hsub := toNat_sub_eq (show (minU capDeb M.insFronted).toNat ≤ capDeb.toNat by omega)
  unfold minU at hmin hsub ⊢
  generalize (if capDeb < M.insFronted then capDeb else M.insFronted) = repay at h hmin hsub ⊢
  by_cases hp : repay > 0
  all_goals
    by_cases hq : capDeb - repay > 0
    all_goals simp only [hp, hq, ↓reduceIte] at h
  all_goals
    ctx_peel h
    fin
    try obtain rfl := u64_eq_zero_of_not_pos hp
    try rw [u64_eq_zero_of_not_pos hq] at hsub ⊢
    simp only [UInt64.add_zero, UInt64.sub_zero, UInt64.toNat_zero] at *
    refine ⟨⟨_, _, c, rfl, rfl, hmin, ?_⟩, ?_, ?_⟩
    all_goals
      try dsimp only
      subst_vars
      omega
theorem creditMarketFromLoser_spec : CreditAccounting :=
  (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).1
end Credit
/-! ### 5. `mulHi64`, `StepOK`, saturating `mulDiv64*` -/
private theorem u32_lo (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
private theorem u32_hi (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := UInt64ArithAuto.toNat_shiftRight x 32
theorem mulHi64_spec (a b : UInt64) : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hp {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
  have hA := a.toNat_lt
  have hB := b.toNat_lt
  have ha0 := (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
  have hb0 := (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
  have hP0 := hp (Nat.mod_lt a.toNat (by decide)) (Nat.mod_lt b.toNat (by decide))
  have hP1 := hp (Nat.mod_lt a.toNat (by decide)) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  have hP2 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (Nat.mod_lt b.toNat (by decide))
  have hP3 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  unfold mulHi64
  simp only [UInt64.toNat_add, UInt64.toNat_mul, u32_lo, u32_hi]
  generalize a.toNat % 2 ^ 32 = al at *
  generalize a.toNat / 2 ^ 32 = ah at *
  generalize b.toNat % 2 ^ 32 = bl at *
  generalize b.toNat / 2 ^ 32 = bh at *
  have hprod : a.toNat * b.toNat = (ah * bh) * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by grind
  have hlt := Nat.mul_lt_mul'' hA hB
  rw [hprod] at hlt ⊢
  omega
def StepOK (s s' : SvmState) (k : Nat) : Prop := StackStep s s' k ∧ MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOK.refl (s : SvmState) (k : Nat) : StepOK s s k := ⟨MathSpecs.StackStep.refl s k, MemStackOr.refl _ _, rfl⟩
theorem StepOK.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : StepOK s1 s2 k1) (h2 : StepOK s2 s3 k2) :
    StepOK s1 s3 (k1 + k2) := ⟨h1.1.trans h2.1, MemStackOr.trans_same h1.2.1 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOK.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOK s s' k1) (hle : k1 ≤ k2) : StepOK s s' k2 :=
  ⟨h.1.mono hle, h.2⟩
theorem StepOK.ofStack {s s' : SvmState} {k : Nat} (h1 : StackStep s s' k)
    (h2 : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (h3 : s'.slot = s.slot) : StepOK s s' k :=
  ⟨h1, memStackOr_false_of_stack h2, h3⟩
theorem mulDiv64_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, h5, h6, _, h8⟩ := mulDiv64_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h5 h6 h8⟩
theorem mulDiv64Ceil_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h6 h7 h9⟩
theorem mulHi_ge {a b d : UInt64} (hd : 0 < d.toNat) (h : d ≤ mulHi64 a b) : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
  have h1 := mulHi64_spec a b ▸ UInt64.le_iff_toNat_le.mp h
  exact (Nat.le_div_iff_mul_le hd).mpr (Nat.mul_comm _ _ ▸ (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp h1)
theorem mulHi_lt {a b d : UInt64} (h : mulHi64 a b < d) : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
  have h1 := mulHi64_spec a b ▸ UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  exact (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_comm d.toNat _ ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp h1)
theorem mulDiv64Sat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧ StepOK s s' 8 := by
  unfold mulDiv64Sat at h
  svm_peel_branches h using hSp
  all_goals
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    try have := mulHi_ge hd hbranch
    try have := mulHi_lt (UInt64.not_le.mp hbranch)
    exact ⟨by u64_arith, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
theorem ceilNat_eq (N d : Nat) (hd : 0 < d) : (N + d - 1) / d = if N % d = 0 then N / d else N / d + 1 :=
  if h : N % d = 0 then by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_of_dvd hd h
  else by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_add_one_of_mod_pos hd h
private theorem ka_hab {a b : UInt64} (h : (a ||| b) ≤ 0xFFFFFFFF) : (a * b).toNat = a.toNat * b.toNat := by
  have h1 : a.toNat ||| b.toNat ≤ 2 ^ 32 - 1 := UInt64.toNat_or a b ▸ UInt64.le_iff_toNat_le.mp h
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  exact toNat_mul_eq (show _ < 2 ^ 32 * 2 ^ 32 from Nat.mul_lt_mul'' (by omega) (by omega))
theorem mulDiv64CeilSat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s s' 8 := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hdm := Nat.div_add_mod' (a.toNat * b.toNat) d.toNat
  have := Nat.mod_lt (a.toNat * b.toNat) hd
  rw [ceilNat_eq _ _ hd]
  unfold mulDiv64CeilSat at h
  svm_peel_branches h using hSp
  all_goals
    refine ⟨?_, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
    try have := mulHi_ge hd hbranch
    try simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, ka_hab hbranch_2] at hbranch_3
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_zero, UInt64.toNat_add,
      UInt64.toNat_one, eM] at *
    grind
/-! ### 6. Margin requirements & ADL helpers -/
theorem c_pos_scale : POS_SCALE.toNat = 1000000 := rfl
theorem c_bps_den : BPS_DEN.toNat = 10000 := rfl
theorem c_adl_one : ADL_ONE.toNat = 1000000000 := rfl
def marginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000
set_option hygiene false in
local macro "margin_fin " d:ident " [" u:ident,* "] " r:term,* : tactic => `(tactic| (
  unfold $[$u:ident]* at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hbranch
    try rw [ite_lt_max, Nat.max_comm, $[$r:term],*] at hretNat
    exact ⟨by simpa only [$d:ident, marginReqNat, hbranch, ↓reduceIte, c_pos_scale, c_bps_den,
      UInt64.toNat_zero] using hretNat, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩))
theorem computeMarginReq_spec {eff mark bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginReq eff mark bps s = .ok r s') :
    r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat ∧ StepOK s s' 16 := by
  margin_fin marginReqNat [computeMarginReq]
def marginFloorNat (eff mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps)
theorem computeMarginWithFloor_spec {eff mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    r.toNat = marginFloorNat eff.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  margin_fin marginFloorNat [computeMarginWithFloor, computeMarginReq] hnat
def adlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps + adlDustNat eff oi raw)
theorem adlDustMargin_toNat (eff oi raw : UInt64) :
    (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat := by
  grind [adlDustMargin, adlDustNat]
theorem computeMarginWithAdlFloor_spec {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    r.toNat = marginAdlFloorNat eff.toNat oi.toNat raw.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  margin_fin marginAdlFloorNat [computeMarginWithAdlFloor, computeMarginReq] hnat_1, adlDustMargin_toNat
theorem deriveAdlU64_spec {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    r.toNat ≤ 1000000000 ∧ StepOK s s' 8 := by
  unfold deriveAdlU64 at h
  svm_peel_branches h using hSp
  all_goals
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hbranch
    rw [c_adl_one] at hretNat
    refine ⟨by simpa only [hbranch, ↓reduceIte] using hretNat, ?_, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
  · omega
  · exact hretNat ▸ Nat.div_le_of_le_mul (by u64_arith)
theorem deriveAdl_frame {oi raw r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : deriveAdlU64 oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧ r ≤ ADL_ONE := by
  refine and_assoc.mp ⟨?_, UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ (deriveAdlU64_spec ⟨lo, hi⟩ run).2.1)⟩
  svm_symexec +split run using [deriveAdlU64]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
def propClampNat (q a b rLeg : Nat) : Nat := min (max 1 ((q * a + b - 1) / b)) rLeg
private theorem prop_ratio_common {z v x k a b cap r : UInt64} {oi raw : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hv : v.toNat = min x.toNat k.toNat)
    (h : (if (oi == 0 || raw == 0) = true then pure z else if (oi == raw) = true then pure v
          else mulDiv64Ceil x a b >>= fun c => pure (if (if c == 0 then 1 else c) < cap then
            (if c == 0 then 1 else c) else cap) : SolanaM UInt64) s = .ok r s') :
    r.toNat = (if oi = 0 ∨ raw = 0 then z.toNat else if oi = raw then min x.toNat k.toNat
      else propClampNat x.toNat a.toNat b.toNat cap.toNat) ∧ StepOK s s' 8 := by
  svm_symexec +split h
  all_goals subst_vars
  any_goals exact ⟨by simp_all, StepOK.refl _ _⟩
  exact ⟨by grind [ite_lt_min, propClampNat], hstack, hframe.to_memStackOr hSp.2, hframe.slotEq⟩
theorem proportionalRawRedU64_spec {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then rawLeg.toNat
      else if oiSide = rawSide then min qty.toNat rawLeg.toNat
      else propClampNat qty.toNat rawSide.toNat oiSide.toNat rawLeg.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem proportionalOiForRawU64_spec {rawClose oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then 0 else if oiSide = rawSide then min rawClose.toNat oiSide.toNat
      else propClampNat rawClose.toNat oiSide.toNat rawSide.toNat oiSide.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem postAdlRawAddU64_spec {qty oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    r.toNat = (if rawSide = 0 then qty.toNat else if oiSide = rawSide then qty.toNat
      else max qty.toNat (qty.toNat * rawSide.toNat / oiSide.toNat)) ∧
    (rawSide ≠ 0 → 0 < oiSide.toNat ∧ oiSide.toNat ≤ rawSide.toNat) ∧ StepOK s s' 8 := by
  unfold postAdlRawAddU64 at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq] at *
    try rw [ite_lt_max, Nat.max_comm, hmulDiv_2] at hretNat
    exact ⟨by simp_all, fun _ => by first | contradiction | exact ⟨by u64_arith, by u64_arith⟩,
      hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
theorem postAdlRawAddU64_err_wipedOut {qty oiSide rawSide : UInt64} (s : SvmState)
    (hr : rawSide ≠ 0) (ho : oiSide = 0) : postAdlRawAddU64 qty oiSide rawSide s = .err PErr.adlHaircutActive s := by
  simp [postAdlRawAddU64, beq_false_of_ne hr, ho, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail]
theorem postAdlRawAddU64_err_overfull {qty oiSide rawSide : UInt64} (s : SvmState) (hr : rawSide ≠ 0)
    (ho : 0 < oiSide.toNat) (hgt : rawSide.toNat < oiSide.toNat) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.invalidParams s := by
  have h : oiSide > 0 ∧ oiSide ≠ rawSide ∧ ¬ oiSide < rawSide := by u64_arith
  simp [postAdlRawAddU64, beq_false_of_ne hr, h, Bind.bind, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.fail]
/-! ### 7. `legEffectiveQty` -/
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
