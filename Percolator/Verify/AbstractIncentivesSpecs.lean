import Percolator.Verify.AbstractIncentivesSpecsRegistry
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
/-- From empty genesis, arbitrarily many insertions, reweights and vetoes conserve every epoch's budget. -/
theorem incentives_registry_trace_global_cap {reserve : Nat} {targets : List TargetSchedule}
    (trace : RegistryTrace 0 [] reserve targets) (epoch : UInt64) (init ramp terminal bps : Nat)
    (rate : bps ≤ 10_000) :
    let weights := targets.map
      (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    weights.sum ≤ BPS_DEN.toNat ∧ (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧
      budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  have inv := incentives_registry_trace_preserved incentives_registry_empty trace
  have bound := Nat.le_trans (incentives_effective_weights_le_reserve targets epoch)
    (Nat.le_trans (Nat.le_of_eq inv.1.symm) inv.2)
  exact ⟨bound, incentives_global_epoch_cap_conserved init ramp terminal bps epoch.toNat _ bound rate⟩
/-- The birth postcondition starts the registry trace with no reserved weight. -/
theorem incentives_born_registry (s : SvmState) (cfg : AccountView) (born : Born s cfg) :
    TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat [] := by
  rw [born.2.2.2.2.2.2.2.2]
  exact incentives_registry_empty
/-- The genesis loop's immediately active targets form the initial segment of a registry trace. -/
theorem incentives_genesis_registry (targets : List TargetSchedule)
    (idle : ∀ t ∈ targets, t.pendingWeight = 0 ∧ t.pendingActivateEpoch = 0)
    (bounded : sumBounds targets ≤ BPS_DEN.toNat) : RegistryTrace 0 [] (sumBounds targets) targets := by
  induction targets with
  | nil => exact .start 0 []
  | cons t ts ih =>
    obtain ⟨pending, activate⟩ := idle t (by simp)
    have total : sumBounds (t :: ts) = sumBounds ts + t.activeWeight.toNat := by
      simp [sumBounds, scheduleBound, targetWeightBound, activate, Nat.add_comm]
    rw [total] at bounded ⊢
    exact .step (ih (fun u member => idle u (by simp [member])) (by omega)) (.genesis _ ts t pending activate bounded)
/-- Both target veto actions preserve registry accounting using the compiled handler's `VetoPending` postcondition. -/
theorem incentives_veto_registry_preserved (s s' : SvmState) (cfg prop target : AccountView) (progId : Ptr)
    (post : VetoPending s s' cfg prop target progId)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size)
    (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest)) :
    let kind := (GovProposal.read s (dataPtr prop)).actionKind
    (kind = 0 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat rest) ∧
    (kind = 1 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, geometry⟩ := post
  obtain ⟨_, _, _, _, _, add, weight⟩ := geometry validCfg validTarget apart
  have accounted : _ = scheduleBound (IncentiveTarget.read s (dataPtr target)) + sumBounds rest := inv.1
  have oldFits : scheduleBound (IncentiveTarget.read s (dataPtr target)) ≤
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat := Nat.le.intro accounted.symm
  have released := incentives_veto_reserve_nat _ _ oldFits inv.2
  refine ⟨fun kind => ?_, fun kind => ?_⟩
  · obtain ⟨_, _, zero, _, config, _⟩ := add kind
    rw [config]
    change TargetRegistryInv (vetoWeightReserve _ _).toNat rest
    rw [released.1, zero]
    exact incentives_registry_step_preserved inv (.vetoAdd _ _ _ zero oldFits)
  · obtain ⟨_, _, config, targetEq, _⟩ := weight kind
    rw [config, targetEq]
    refine ⟨?_, released.2⟩
    change (vetoWeightReserve _ _).toNat =
      scheduleBound { (IncentiveTarget.read s (dataPtr target)) with
        pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } + sumBounds rest
    rw [released.1]
    change _ = (IncentiveTarget.read s (dataPtr target)).activeWeight.toNat + sumBounds rest
    omega
/-- Target-indexed claims retain separate cumulative ledgers, only registered keys can claim, and
    `cumMinted` is the running total of all payouts. -/
inductive TargetClaimTrace (keys : List Nat) (cap : Nat → Nat) : (Nat → Nat) → Nat → Prop
  | nil : TargetClaimTrace keys cap (fun _ => 0) 0
  | claim {minted : Nat → Nat} {cumMinted : Nat} (t payout : Nat) :
      TargetClaimTrace keys cap minted cumMinted → t ∈ keys → minted t + payout ≤ cap t →
      TargetClaimTrace keys cap (fun u => if u = t then minted t + payout else minted u) (cumMinted + payout)
private theorem sum_update_of_mem {keys : List Nat} (nodup : keys.Nodup) {t : Nat} (mem : t ∈ keys)
    (minted : Nat → Nat) (payout : Nat) :
    (keys.map (fun u => if u = t then minted t + payout else minted u)).sum =
      (keys.map minted).sum + payout := by
  induction keys with
  | nil => exact absurd mem List.not_mem_nil
  | cons k ks ih =>
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = t
    · subst hk
      rw [List.map_congr_left (g := minted) fun u hu => ite_eq_right fun eq : u = k => notin (eq ▸ hu),
        ite_eq_left rfl]
      omega
    · rw [ite_eq_right hk, ih rest ((List.mem_cons.mp mem).resolve_left (Ne.symm hk))]
      omega

theorem incentives_target_claim_trace_bounded {keys : List Nat} {cap minted : Nat → Nat} {cumMinted : Nat}
    (trace : TargetClaimTrace keys cap minted cumMinted) : ∀ target, minted target ≤ cap target := by
  induction trace with
  | nil => exact fun _ => Nat.zero_le _
  | claim t payout _ _ checked ih =>
    intro target
    dsimp only
    split
    next same => exact same ▸ checked
    next => exact ih target
/-- The running payout total of a claim trace over distinct registered keys is exactly the per-key sum. -/
theorem incentives_target_claim_trace_exact {keys : List Nat} (nodup : keys.Nodup) {cap minted : Nat → Nat}
    {cumMinted : Nat} (trace : TargetClaimTrace keys cap minted cumMinted) :
    cumMinted = (keys.map minted).sum := by
  induction trace with
  | nil =>
    simp [List.map_const']
  | claim t payout _ mem _ ih =>
    rw [sum_update_of_mem nodup mem, ih]
/-- Any number and order of claims across registered target pools pays out exactly the per-key sum, which stays
    below their summed caps and the epoch budget. -/
theorem incentives_target_indexed_global_issuance (keys : List Nat) (nodup : keys.Nodup)
    (weight minted : Nat → Nat) (cumMinted : Nat)
    (init ramp terminal bps epoch : Nat)
    (trace : TargetClaimTrace keys (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t)) minted cumMinted)
    (weights : (keys.map weight).sum ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    cumMinted = (keys.map minted).sum ∧
    cumMinted ≤ (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ∧
    (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ≤ budget ∧
    budget ≤ baseEpochMintNat init ramp terminal epoch := by
  have exact := incentives_target_claim_trace_exact nodup trace
  have conserved := incentives_global_epoch_cap_conserved init ramp terminal bps epoch
    (keys.map weight) weights rate
  dsimp only at conserved
  rw [List.map_map] at conserved
  exact ⟨exact, exact ▸ sum_map_le keys fun t _ => incentives_target_claim_trace_bounded trace t, conserved⟩
/-- Registry conservation from genesis supplies the weight bound for arbitrary target-indexed claim histories. -/
theorem incentives_genesis_to_target_indexed_issuance (keys : List Nat) (schedule : Nat → TargetSchedule)
    (reserve : Nat) (registry : RegistryTrace 0 [] reserve (keys.map schedule))
    (nodup : keys.Nodup) (init ramp terminal bps : Nat) (epoch : UInt64) (minted : Nat → Nat) (cumMinted : Nat)
    (rate : bps ≤ 10_000)
    (claims : TargetClaimTrace keys (fun key => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch.toNat)
      (effValue (schedule key).activeWeight (schedule key).pendingWeight
        (schedule key).pendingActivateEpoch epoch).toNat) minted cumMinted) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    let caps := keys.map (fun key => targetEpochCapNat budget
      (effValue (schedule key).activeWeight (schedule key).pendingWeight
        (schedule key).pendingActivateEpoch epoch).toNat)
    cumMinted = (keys.map minted).sum ∧ cumMinted ≤ caps.sum ∧ caps.sum ≤ budget ∧
      budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  have conserved := incentives_registry_trace_global_cap registry epoch init ramp terminal bps rate
  dsimp only at conserved
  have weights := conserved.1
  rw [List.map_map] at weights
  exact incentives_target_indexed_global_issuance keys nodup _ minted cumMinted init ramp terminal bps
    epoch.toNat claims weights rate
/-- Pool creation and receipt submission use the same target identity in their stored records. -/
theorem incentives_pool_submission_target_bound
    (birth created submitted claimed : SvmState) (cfg target pool chk receipt : AccountView) (ix progId : Ptr)
    (forfeit : UInt8) (opened : PoolOpened birth created cfg target pool ix progId)
    (sent : Submitted submitted claimed cfg target pool chk receipt progId forfeit)
    (validChk : SpanValid (dataPtr chk) ReceiptCheckpoint.size)
    (validPool : SpanValid (dataPtr pool) EpochPool.size)
    (apart : spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size)
    (above : AboveStack (keyPtr target) 32)
    (fromChk : spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32)
    (fromPool : spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32) :
    (EpochPool.read created (dataPtr pool)).target = readPubkey birth (keyPtr target) ∧
    (EpochPool.read submitted (dataPtr pool)).target = readPubkey submitted (keyPtr target) ∧
    (ReceiptCheckpoint.read claimed (dataPtr chk)).target = readPubkey submitted (keyPtr target) := by
  exact ⟨(opened.2.2.2.2 validPool).2.2.2 above fromPool, sent.2.2.1,
    (sent.2.2.2.2.2.2.2.2 validChk validPool apart).2.2.2.2.2.2 above fromChk fromPool⟩
/-- The compiled receipt handler leaves every other target pool's complete record unchanged.
    Its frozen cap, denominator and every pro-rata payout are unchanged. `Submitted` binds the pool and
    checkpoint to the submitted target, while `PoolOpened` binds creation to that target's PDA seeds.
    Distinct seed tuples having distinct PDA addresses is the standard runtime collision-resistance assumption.
    The memory separation premises below are supplied by Solana's account serialization. -/
theorem incentives_cross_target_handler_isolated (input : Ptr) (s s' : SvmState) (other : Ptr)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) ∧
      (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
        spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
        SpanValid other EpochPool.size →
        spansDisjoint other EpochPool.size (dataPtr chk) ReceiptCheckpoint.size →
        spansDisjoint other EpochPool.size (dataPtr pool) EpochPool.size →
        EpochPool.read s' other = EpochPool.read s other ∧
        ∀ score : Nat,
          score * (EpochPool.read s' other).epochMintCap.toNat / (EpochPool.read s' other).totalScore.toNat =
            score * (EpochPool.read s other).epochMintCap.toNat / (EpochPool.read s other).totalScore.toNat) := by
  obtain ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info,
    fun validChk validPool disjoint validOther fromChk fromPool => ?_⟩
  have same := WritesOnly.pool_kept (info.2.2.2.2.2.2.2.2 validChk validPool disjoint).1 validOther
    (by simpa using ⟨fromChk, fromPool⟩)
  exact ⟨same, fun _ => same ▸ rfl⟩
/-- The compiled reweight operation subtracts the old reservation and adds the new maximum exactly,
    with checked subtraction/addition and a global 10,000 bps guard. -/
theorem incentives_setWeight_reserve_accounted (cfg target : AccountView) (progId pData : Ptr)
    (newValue cur activation proposal : UInt64) (graceOver : Bool) (s s' : SvmState)
    (_validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (_validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (_apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (h : applySetWeight cfg target progId pData newValue cur activation proposal graceOver s = .ok () s') :
    let c := IncentiveConfig.read s (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
    let active := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
    let newBound := if newValue > active then newValue else active
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat =
      c.weightReserve.toNat - oldBound.toNat + newBound.toNat ∧
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat ≤ 10_000 := by
  intro c t oldBound active newBound
  run_unfolded h [applySetWeight, checkRec, promotable]
  have value : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve = c.weightReserve - oldBound + newBound := by
    svm_struct_update
  rw [value]
  exact ⟨(MathAuto.toNat_add_eq hadd).trans (congrArg (· + _) (MathAuto.toNat_sub_eq hsub)),
    UInt64.le_iff_toNat_le.mp (by assumption)⟩
/-- The compiled AddTarget writes exactly the reservation needed by its new timelocked target. -/
theorem incentives_addTarget_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (count maxTargets weight activate proposal : UInt64) (kind : UInt8) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat rest)
    (h : applyAddTarget cfg target progId pData count maxTargets weight activate proposal kind s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  run_unfolded h [applyAddTarget, checkSized]
  have reserve : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve =
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve + weight := by svm_struct_update
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight = 0 := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  have bound : scheduleBound (IncentiveTarget.read s' (dataPtr target)) = weight.toNat := by
    unfold scheduleBound targetWeightBound
    rw [active, pending, epoch]
    grind
  have sum := MathAuto.toNat_add_eq hadd
  have checked := sum ▸ UInt64.le_iff_toNat_le.mp hreq_6
  rw [(congrArg UInt64.toNat reserve).trans sum]
  rw [← bound] at checked ⊢
  exact incentives_registry_step_preserved inv (.addTarget _ _ _ active (epoch ▸ activation) checked)
/-- The compiled SetWeight replaces the old target reservation with its new selectable maximum. -/
theorem incentives_setWeight_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (weight cur activate proposal : UInt64) (grace : Bool) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest))
    (h : applySetWeight cfg target progId pData weight cur activate proposal grace s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  have reserve := incentives_setWeight_reserve_accounted cfg target progId pData weight cur activate proposal grace
    s s' validCfg validTarget apart h
  run_unfolded h [applySetWeight, checkRec, promotable]
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight =
      effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
        (IncentiveTarget.read s (dataPtr target)).pendingWeight
        (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch cur := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  have bound : scheduleBound (IncentiveTarget.read s' (dataPtr target)) =
      (if weight > (IncentiveTarget.read s' (dataPtr target)).activeWeight then weight
        else (IncentiveTarget.read s' (dataPtr target)).activeWeight).toNat := by
    unfold scheduleBound targetWeightBound
    rw [pending, epoch]
    grind
  rw [active] at bound
  have oldFits : scheduleBound (IncentiveTarget.read s (dataPtr target)) ≤
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat := Nat.le.intro inv.1.symm
  have update : _ = _ - scheduleBound (IncentiveTarget.read s (dataPtr target)) + _ := reserve.1
  rw [← bound] at update
  rw [update]
  exact incentives_registry_step_preserved inv (.setWeight _ _ _ _ oldFits (update ▸ reserve.2))
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
