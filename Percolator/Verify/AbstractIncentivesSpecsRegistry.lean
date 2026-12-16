import Percolator.Verify.AbstractIncentivesSpecsClose
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
private theorem span_frame {s s₁ : SvmState} (hF : SymExec.SymFrame (fun _ => False) s s₁)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p : Ptr} {n : UInt64} (v : SpanValid p n) (x : Ptr)
    (hx : inSpan p n x) : s₁.mem x = s.mem x :=
  input_mem_kept hF hHi x (Nat.not_lt_of_ge (Nat.le_trans v.1 hx.1))

theorem incentives_vetoPendingActivation_spec (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    CpiHandlerFree (handleVetoPendingActivation input) ∧ ∃ n cfg ix progId origProp target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok origProp s ∧ nextCursor origProp s = .ok target s ∧
      VetoPending s s' cfg origProp target progId := by
  refine ⟨by cpi_free, ?_⟩
  run_unfolded +split h [handleVetoPendingActivation, checkRec, checkPdaKey]
  rotate_left 3
  cases h
  all_goals refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
    hreq_5, hreq_7, hreq_8, hreq_9, UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2, ?_⟩
  · refine ⟨.inl hc, fun k => absurd (k.symm.trans hc) (by decide), fun k => absurd (k.symm.trans hc) (by decide),
      fun validCfg validTarget apart => ?_⟩
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } := by svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) =
        IncentiveTarget.read s (dataPtr target) := by svm_struct_update
    have hc₁ := IncentiveConfig.read_congr validCfg (span_frame hF₁ hHi validCfg)
    have hpendEpoch : (currentEpoch s v.2.1).toNat <
        (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintActivateEpoch.toNat :=
      congrArg IncentiveConfig.pendingMintActivateEpoch hc₁ ▸ UInt64.lt_iff_toNat_lt.mp hreq_11
    refine ⟨by writes_only_close, hc' ▸ frozen_refl _, fun hle => hc' ▸ hle,
      fun ha _ => ⟨hc' ▸ ha, hc' ▸ Nat.zero_le _, fun e => hc' ▸
        (effValue_veto_pending (pending := (IncentiveConfig.read s (dataPtr v.2.1)).pendingMintBps)
          hpendEpoch ha (e := e)).2.2.2⟩,
      fun _ => ⟨hpendEpoch, (congrArg IncentiveConfig.pendingMintPropId hc₁).symm.trans hreq_12, hc', ht',
        fun e => by simp [hc', effValue]⟩,
      fun k => absurd (k.symm.trans hc) (by decide), fun k => absurd (k.symm.trans hc) (by decide)⟩
  · refine ⟨.inr (.inl hc_2), fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda hreq_15,
      fun k => absurd (k.symm.trans hc_2) (by decide), fun validCfg validTarget apart => ?_⟩
    have sp₁ := Nat.le_trans hF₁.spLe hHi
    have hc₂ := IncentiveConfig.read_congr validCfg fun x hx =>
      (span_frame hF₂ sp₁ validCfg x hx).trans (span_frame hF₁ hHi validCfg x hx)
    have ht₂ := IncentiveTarget.read_congr validTarget fun x hx =>
      (span_frame hF₂ sp₁ validTarget x hx).trans (span_frame hF₁ hHi validTarget x hx)
    rw [show s₂.readU64 (v.2.1.dataPtr + IncentiveConfig.targetCountOff) = _ from
      congrArg IncentiveConfig.targetCount hc₂] at hsub
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        targetCount := (IncentiveConfig.read s (dataPtr v.2.1)).targetCount - 1
        weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
          (IncentiveTarget.read s (dataPtr target)) } := by
      rw [← hc₂, ← ht₂]
      svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) = { IncentiveTarget.read s (dataPtr target) with
        magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by svm_struct_update
    have hzeroW := (congrArg IncentiveTarget.activeWeight ht₂).symm.trans hreq_18
    refine ⟨by writes_only_close, hc' ▸ frozen_refl _,
      fun hle => hc' ▸ Nat.le_trans (MathAuto.toNat_sub_eq (b := 1) hsub ▸ Nat.sub_le _ _) hle,
      fun ha hp => hc' ▸ ⟨ha, hp, fun _ => effValue_le (bound := 10_000) ha hp⟩,
      fun k => absurd (hc_2.symm.trans k) (by decide),
      fun _ => ⟨congrArg IncentiveTarget.pendingActivateEpoch ht₂ ▸ UInt64.lt_iff_toNat_lt.mp hreq_16,
        (congrArg IncentiveTarget.pendingPropId ht₂).symm.trans hreq_17, hzeroW,
        Nat.lt_of_lt_of_le (by decide) hsub, hc', ht', fun e => by simp [ht', effValue, hzeroW]⟩,
      fun k => absurd (hc_2.symm.trans k) (by decide)⟩
  · have hk1 : (GovProposal.read s (dataPtr origProp)).actionKind = 1 := hc_1.resolve_left hc_2
    refine ⟨.inr (.inr hk1), fun k => absurd (k.symm.trans hk1) (by decide),
      fun _ aboveTgt aboveProp =>
        (input_pubkey_kept hF₁ hHi aboveTgt).symm.trans (hreq_15.trans (input_pubkey_kept hF₁ hHi aboveProp)),
      fun validCfg validTarget apart => ?_⟩
    have hc₁ := IncentiveConfig.read_congr validCfg (span_frame hF₁ hHi validCfg)
    have ht₁ := IncentiveTarget.read_congr validTarget (span_frame hF₁ hHi validTarget)
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
          (IncentiveTarget.read s (dataPtr target)) } := by
      rw [← hc₁, ← ht₁]
      svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) = { IncentiveTarget.read s (dataPtr target) with
        pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by svm_struct_update
    refine ⟨by writes_only_close, hc' ▸ frozen_refl _, fun hle => hc' ▸ hle,
      fun ha hp => hc' ▸ ⟨ha, hp, fun _ => effValue_le (bound := 10_000) ha hp⟩,
      fun k => absurd (hk1.symm.trans k) (by decide), fun k => absurd (hk1.symm.trans k) (by decide),
      fun _ => ⟨congrArg IncentiveTarget.pendingActivateEpoch ht₁ ▸ UInt64.lt_iff_toNat_lt.mp hreq_16,
        (congrArg IncentiveTarget.pendingPropId ht₁).symm.trans hreq_17, hc', ht', fun e => by simp [ht', effValue]⟩⟩
/-- `ApplyGovProposal` for `AddTarget` (`actionKind = 0`) accepts any new `receiptProgram` pubkey from the
    finalized proposal, installs it on the fresh canonical target with `activeWeight = 0` and timelocked
    `pendingWeight` (`1 ≤ delay`), and writes ONLY `(cfg, applied, target)` — leaving every disjoint account
    (existing targets, pools, checkpoints, Core markets, vaults, insurance pools, or buffers) untouched. -/
theorem incentives_addTarget_migrates_without_mutating_existing (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      ((GovProposal.read s (dataPtr prop)).actionKind = 0 →
        AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
          (dataPtr prop + GovProposal.targetKeyOff) 32 ∧
        (ApplyGeometry cfg applied target →
          SpanValid (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size →
          spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size →
          (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
            (GovProposal.read s (dataPtr prop)).receiptProgram ∧
          weightOf (IncentiveTarget.read s' (dataPtr target)) =
            ⟨0, (GovProposal.read s (dataPtr prop)).newValue,
              currentEpoch s cfg + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs⟩ ∧
          1 ≤ (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat ∧
          WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size),
            (dataPtr applied, AppliedProposal.size), (dataPtr target, IncentiveTarget.size)] ∧
          ∀ (other : Ptr) (sz : UInt64), SpanValid other sz →
            spansDisjoint other sz (dataPtr cfg) IncentiveConfig.size →
            spansDisjoint other sz (dataPtr applied) AppliedProposal.size →
            spansDisjoint other sz (dataPtr target) IncentiveTarget.size →
            ∀ a, inSpan other sz a → s'.mem a = s.mem a)) := by
  obtain ⟨hCpi, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3,
      -, -, -, -, -, hDelay, -, -, -, -, -, hTargetPda, hGeo⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  refine ⟨hCpi, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun hKind =>
    ⟨hTargetPda hKind, fun geo validProp djCfg djApplied djTarget => ?_⟩⟩
  obtain ⟨-, -, -, hWeight, -, hWrites⟩ := hGeo geo
  refine ⟨apply_added_receiptProgram hLo hHi h hp h1 h2 h3 geo hKind validProp djCfg djApplied djTarget,
    hWeight hKind, hDelay, hWrites, fun other sz validOther djC djA djT a ha =>
      hWrites.kept validOther (by simpa using ⟨djC, djA, djT⟩) a ha⟩
/-- User story: why a 51% governance attack only hurts itself. Governance holds no custody, mint, or freeze
    authority and is strictly limited to future tail emissions (`gov_at_best_future_tail_emissions_only`,
    `gov_no_mint_authority_or_treasury`, `incentives_only_cpi_is_capped_mint`), every voter's stake stays
    locked in full-reserve non-custodial escrow until `votingEndSlot` (`gov_participation_risk_free`,
    `gov_escrow_solvency_trace`), and any pending proposal can be vetoed before activation by a strict
    `50% + 1 + ε` counter-vote (`gov_veto_requires_strict_veto_majority_and_window`,
    `incentives_vetoPendingActivation_spec`, `effValue_veto_pending`). -/
story_theorem gov_51pct_bounded_to_future_emissions_and_locked_stake :=
  gov_at_best_future_tail_emissions_only ∧ gov_no_mint_authority_or_treasury ∧
  incentives_only_cpi_is_capped_mint ∧ gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_veto_requires_strict_veto_majority_and_window ∧ incentives_vetoPendingActivation_spec ∧
  effValue_veto_pending
/-- A target owns its cap and its receipt denominator. Other targets' receipts are excluded. -/
def isolatedTargetScore (target : Nat) (receipts : List (Nat × Nat)) : Nat :=
  ((receipts.filter (fun r => r.1 == target)).map Prod.snd).sum

def targetEpochCapNat (budget weight : Nat) : Nat := budget * weight / 10_000
/-- Appending arbitrarily inflated shares of another target changes neither this target's denominator
    nor its cap nor any payout. This quantifies over the other target's complete receipt history. -/
theorem incentives_cross_target_cap_isolated (a b budget weight score : Nat)
    (receipts inflated : List (Nat × Nat)) (different : b ≠ a)
    (foreign : ∀ r ∈ inflated, r.1 = b) :
    let cap := targetEpochCapNat budget weight
    isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts ∧
    (cap, score * cap / isolatedTargetScore a (receipts ++ inflated)) =
      (cap, score * cap / isolatedTargetScore a receipts) := by
  have empty : inflated.filter (fun r => r.1 == a) = [] := List.filter_eq_nil_iff.mpr fun r member => by
    simp only [foreign r member, beq_iff_eq, different, not_false_eq_true]
  have same : isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts := by
    simp only [isolatedTargetScore, List.filter_append, empty, List.append_nil]
  exact ⟨same, by rw [same]⟩
theorem Kit.sum_map_le {α : Type} (keys : List α) {f g : α → Nat} (le : ∀ t ∈ keys, f t ≤ g t) :
    (keys.map f).sum ≤ (keys.map g).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le k List.mem_cons_self) (ih fun t mem => le t (List.mem_cons_of_mem _ mem))
private theorem targetCaps_mul_le (budget : Nat) (weights : List Nat) :
    (weights.map (targetEpochCapNat budget)).sum * 10_000 ≤ budget * weights.sum := by
  induction weights with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self (budget * w) 10_000) ih
/-- Flooring each target's slice conserves the global budget, which itself stays below the base curve. -/
theorem incentives_global_epoch_cap_conserved (init ramp terminal bps epoch : Nat) (weights : List Nat)
    (weightBound : weights.sum ≤ 10_000) (rateBound : bps ≤ 10_000) :
    let base := baseEpochMintNat init ramp terminal epoch
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ base := by
  have total := targetCaps_mul_le (effectiveEpochMintNat init ramp terminal bps epoch) weights
  have bound := Nat.mul_le_mul_left (effectiveEpochMintNat init ramp terminal bps epoch) weightBound
  exact ⟨by omega, mul_bps_div_le rateBound⟩
/-- Every epoch's selectable weight fits its stored reservation, including epochs before activation. -/
theorem incentives_effective_weight_le_reservation (active pending activate epoch : UInt64) :
    (effValue active pending activate epoch).toNat ≤ (targetWeightBound active pending activate).toNat := by
  unfold effValue targetWeightBound
  grind
/-- Summing effective weights cannot exceed the sum of reservations. -/
theorem incentives_effective_weights_le_reserve (targets : List IncentiveTarget) (epoch : UInt64) :
    (targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).sum ≤
      (targets.map (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum :=
  sum_map_le targets fun _ _ => incentives_effective_weight_le_reservation ..
/-- The reservation invariant implies the global cap for the actual target schedules at every epoch. -/
theorem incentives_reserved_global_epoch_cap (targets : List IncentiveTarget) (epoch : UInt64)
    (init ramp terminal bps : Nat) (reserve : Nat)
    (accounted : (targets.map
      (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum = reserve)
    (reserved : reserve ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    ((targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).map
      (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  exact incentives_global_epoch_cap_conserved _ _ _ _ _ _
    (Nat.le_trans (incentives_effective_weights_le_reserve targets epoch) (accounted ▸ reserved)) rate
/-- Registry schedules are the target records whose reservation fields the handlers update. -/
abbrev TargetSchedule := IncentiveTarget

def scheduleBound (t : TargetSchedule) : Nat :=
  (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat

def sumBounds (targets : List TargetSchedule) : Nat := (targets.map scheduleBound).sum
/-- Exact reservation accounting, together with the checked global basis-point bound. -/
def TargetRegistryInv (cfgReserve : Nat) (targets : List TargetSchedule) : Prop :=
  cfgReserve = sumBounds targets ∧ cfgReserve ≤ BPS_DEN.toNat
private theorem active_le_scheduleBound (t : TargetSchedule) : t.activeWeight.toNat ≤ scheduleBound t := by
  unfold scheduleBound targetWeightBound
  grind
/-- Checked transitions mirror genesis insertion, AddTarget, SetWeight, and both target veto actions.
    Permutation lets any registered target be selected without assuming a particular registry order. -/
inductive RegistryStep : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | genesis (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.pendingWeight = 0 → t.pendingActivateEpoch = 0 →
      r + t.activeWeight.toNat ≤ BPS_DEN.toNat →
      RegistryStep r ts (r + t.activeWeight.toNat) (t :: ts)
  | addTarget (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.activeWeight = 0 → t.pendingActivateEpoch ≠ 0 →
      r + scheduleBound t ≤ BPS_DEN.toNat → RegistryStep r ts (r + scheduleBound t) (t :: ts)
  | setWeight (r : Nat) (ts : List TargetSchedule) (old next : TargetSchedule) :
      scheduleBound old ≤ r → r - scheduleBound old + scheduleBound next ≤ BPS_DEN.toNat →
      RegistryStep r (old :: ts) (r - scheduleBound old + scheduleBound next) (next :: ts)
  | vetoAdd (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      old.activeWeight = 0 → scheduleBound old ≤ r →
      RegistryStep r (old :: ts) (r - scheduleBound old) ts
  | vetoWeight (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      scheduleBound old ≤ r →
      RegistryStep r (old :: ts) (r - scheduleBound old + old.activeWeight.toNat)
        ({ old with pendingWeight := 0, pendingActivateEpoch := 0 } :: ts)
  | reorder (r : Nat) (ts us : List TargetSchedule) : ts.Perm us → RegistryStep r ts r us

theorem incentives_registry_empty : TargetRegistryInv 0 [] :=
  ⟨rfl, by decide⟩
/-- Every checked registry operation preserves exact accounting and the global bound. -/
theorem incentives_registry_step_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (step : RegistryStep r ts r' us) : TargetRegistryInv r' us := by
  obtain ⟨accounted, bounded⟩ := inv
  unfold TargetRegistryInv
  cases step with
  | reorder ts us perm =>
    refine ⟨accounted.trans ?_, bounded⟩
    clear accounted bounded
    induction perm with
    | nil => rfl
    | cons t _ ih =>
      simp only [sumBounds, List.map_cons, List.sum_cons] at ih ⊢
      omega
    | swap => simp [sumBounds, Nat.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | genesis ts t _ idle checked =>
    have bound : scheduleBound t = t.activeWeight.toNat := by
      simp [scheduleBound, targetWeightBound, idle]
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    omega
  | vetoWeight ts old _ =>
    have active := active_le_scheduleBound old
    have cleared : scheduleBound { old with pendingWeight := 0, pendingActivateEpoch := 0 } =
        old.activeWeight.toNat := rfl
    simp only [sumBounds, List.map_cons, List.sum_cons, cleared] at accounted ⊢
    omega
  | _ =>
    simp only [sumBounds, List.map_cons, List.sum_cons] at accounted ⊢
    omega

inductive RegistryTrace : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | start (r : Nat) (ts : List TargetSchedule) : RegistryTrace r ts r ts
  | step {r r' r'' : Nat} {ts us vs : List TargetSchedule} :
      RegistryTrace r ts r' us → RegistryStep r' us r'' vs → RegistryTrace r ts r'' vs

theorem incentives_registry_trace_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (trace : RegistryTrace r ts r' us) : TargetRegistryInv r' us := by
  induction trace with
  | start => exact inv
  | step _ move ih => exact incentives_registry_step_preserved (ih inv) move
/-- Cancellation returns the active reservation, with ordinary natural arithmetic and no wrapping. -/
theorem incentives_veto_reserve_nat (c : IncentiveConfig) (t : TargetSchedule)
    (oldFits : scheduleBound t ≤ c.weightReserve.toNat) (bounded : c.weightReserve.toNat ≤ BPS_DEN.toNat) :
    (vetoWeightReserve c t).toNat = c.weightReserve.toNat - scheduleBound t + t.activeWeight.toNat ∧
    (vetoWeightReserve c t).toNat ≤ BPS_DEN.toNat := by
  have active := active_le_scheduleBound t
  change c.weightReserve.toNat ≤ 10_000 at bounded
  change (_ - _ + _ : UInt64).toNat = _ ∧ (_ - _ + _ : UInt64).toNat ≤ 10_000
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr oldFits)]
  unfold scheduleBound at *
  omega
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
