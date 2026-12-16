import Percolator.Verify.AbstractIncentivesSpecsSchedule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
/-- The birth-frozen fields of a config are the same in `c` and `c'`. -/
abbrev Frozen (c c' : IncentiveConfig) : Prop :=
  c'.pdaBump = c.pdaBump ∧ c'.mint = c.mint ∧ c'.govProgram = c.govProgram ∧ c'.govRealm = c.govRealm ∧
  c'.initEpochMint = c.initEpochMint ∧ c'.rampStep = c.rampStep ∧
  c'.terminalEpochMint = c.terminalEpochMint ∧ c'.epochLenSlots = c.epochLenSlots ∧
  c'.genesisSlot = c.genesisSlot ∧ c'.activationDelayEpochs = c.activationDelayEpochs ∧
  c'.maxTargets = c.maxTargets
/-- Config-level effect of an applied proposal: exactly one of the three governance actions. -/
abbrev GovStep (c c' : IncentiveConfig) (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) : Prop :=
  (p.actionKind = 1 ∧ c' = { c with weightReserve := c'.weightReserve } ∧
    c'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
    ∃ oldB newB : Nat,
      oldB = (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat ∧
      newB = (if p.newValue > effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
        then p.newValue else effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur).toNat ∧
      oldB ≤ c.weightReserve.toNat ∧ c'.weightReserve.toNat = c.weightReserve.toNat - oldB + newB) ∨
  (p.actionKind = 0 ∧ c.targetCount.toNat < c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧
    c' = { c with
      targetCount := c.targetCount + 1
      weightReserve := c.weightReserve + p.newValue }) ∨
  (p.actionKind = 2 ∧ c' = { c with
    activeMintBps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
    pendingMintBps := p.newValue
    pendingMintActivateEpoch := cur + c.activationDelayEpochs
    pendingMintPropId := p.proposalId })
/-- Safety of a governance step: the birth-frozen fields are preserved, the target count stays within
    `maxTargets ≤ 1024`, the pending rate stays `≤ 10_000`, and the rate in force at the current epoch is
    unchanged because any new rate activates at `cur + activationDelayEpochs`. -/
abbrev GovSafe (c c' : IncentiveConfig) (cur : UInt64) : Prop :=
  Frozen c c' ∧
  (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
  (c'.targetCount ≠ c.targetCount → c'.maxTargets.toNat ≤ 1024) ∧
  (c.pendingMintBps.toNat ≤ 10_000 → c'.pendingMintBps.toNat ≤ 10_000) ∧
  (c'.pendingMintActivateEpoch = c.pendingMintActivateEpoch ∨
    c'.pendingMintActivateEpoch.toNat = cur.toNat + c.activationDelayEpochs.toNat) ∧
  effValue c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch cur =
    effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
theorem Kit.frozen_refl (c : IncentiveConfig) : Frozen c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem govStep_safe {c c' : IncentiveConfig} {t : IncentiveTarget} {p : GovProposal} {cur : UInt64}
    (step : GovStep c c' t p cur)
    (one : 1 ≤ c.activationDelayEpochs.toNat) (fits : cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64)
    (rate : p.newValue.toNat ≤ 10_000) : GovSafe c c' cur := by
  rcases step with ⟨-, same, -⟩ | ⟨-, room, top, rfl⟩ | ⟨-, rfl⟩
  · rw [same]
    exact ⟨frozen_refl _, id, fun ne => (ne rfl).elim, id, .inl rfl, rfl⟩
  · refine ⟨frozen_refl _, fun _ => ?_, fun _ => top, id, .inl rfl, rfl⟩
    have next : (c.targetCount + 1).toNat = c.targetCount.toNat + 1 :=
      MathAuto.toNat_add_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt room) c.maxTargets.toNat_lt)
    exact next ▸ room
  · exact ⟨frozen_refl _, id, fun ne => (ne rfl).elim, fun _ => rate,
      .inr (MathAuto.toNat_add_eq fits), effValue_timelocked one fits⟩
/-- Any sequence of applied proposals on one config, each at a current epoch in `[lo, hi)`. Every step carries
    exactly the facts `ApplyGovProposal` is proven to check: its `GovStep`, a delay of at least one epoch, no
    epoch overflow, and a new value of at most `10_000`. -/
inductive GovTrace (lo hi : Nat) : IncentiveConfig → IncentiveConfig → Prop
  | start (c : IncentiveConfig) : GovTrace lo hi c c
  | step {c c' c'' : IncentiveConfig} (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) :
      GovTrace lo hi c c' → GovStep c' c'' t p cur → lo ≤ cur.toNat → cur.toNat < hi →
      1 ≤ c'.activationDelayEpochs.toNat →
      cur.toNat + c'.activationDelayEpochs.toNat < 2 ^ 64 → p.newValue.toNat ≤ 10_000 → GovTrace lo hi c c''
/-- Over any sequence of applied proposals the birth-frozen fields never change, the target count stays within
    `maxTargets`, and the mint rate evolves only by timelocked writes of at most `10_000`. -/
theorem govTrace_safe {lo hi : Nat} {c c' : IncentiveConfig} (trace : GovTrace lo hi c c') :
    Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs lo hi (rateOf c) (rateOf c') := by
  induction trace with
  | start => exact ⟨frozen_refl _, id, .start _⟩
  | step t p cur _ move low high one fits rate ih =>
    obtain ⟨f, count, sched⟩ := ih
    obtain ⟨g, room, -⟩ := govStep_safe move one fits rate
    refine ⟨by grind, fun le => room (count le), ?_⟩
    rcases move with ⟨-, same, -⟩ | ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact same ▸ sched
    · exact sched
    · exact f.2.2.2.2.2.2.2.2.2.1 ▸ sched.apply cur p.newValue low high (f.2.2.2.2.2.2.2.2.2.1 ▸ fits) rate
/-- The three records written by `ApplyGovProposal` are valid, pairwise disjoint account data spans. -/
abbrev ApplyGeometry (cfg applied target : AccountView) : Prop :=
  SpanValid (dataPtr cfg) IncentiveConfig.size ∧ SpanValid (dataPtr applied) AppliedProposal.size ∧
  SpanValid (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr cfg) IncentiveConfig.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size
/-- The current epoch read by `ApplyGovProposal`. -/
abbrev currentEpoch (s : SvmState) (cfg : AccountView) : UInt64 :=
  (s.slot - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot) / (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots
theorem Kit.applyDeadline_toNat {endSlot delay epochLen : UInt64}
    (hadd : delay.toNat + 2 < 2 ^ 64)
    (hmul : (delay + 2).toNat * epochLen.toNat < 2 ^ 64)
    (hadd_1 : endSlot.toNat + ((delay + 2) * epochLen).toNat < 2 ^ 64) :
    endSlot.toNat + (delay.toNat + 2) * epochLen.toNat < 2 ^ 64 ∧
    (endSlot + (delay + 2) * epochLen).toNat = endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
  have heq : (endSlot + (delay + 2) * epochLen).toNat = endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
    rw [MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_mul_eq hmul, MathAuto.toNat_add_eq hadd]
    rfl
  exact ⟨heq ▸ (endSlot + (delay + 2) * epochLen).toNat_lt, heq⟩
section Apply
variable {input : Ptr} {s s' : SvmState} {n : UInt64} {cfg prop applied target : AccountView}
  {ix : LeanSVM.ByteSlice} {progId : Ptr} (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
  (h : handleApplyGovProposal input s = .ok () s') (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
  (h1 : nextCursor cfg s = .ok prop s) (h2 : nextCursor prop s = .ok applied s)
  (h3 : nextCursor applied s = .ok target s) (geo : ApplyGeometry cfg applied target)
include hLo hHi h hp h1 h2 h3 geo
set_option hygiene false in
/-- Run every branch of `ApplyGovProposal` on the named accounts, with slots read at entry. -/
local macro "apply_run" : tactic => `(tactic| (
  unfold handleApplyGovProposal applyAddTarget applySetWeight applyDeadlineSlot promotable checkRec checkSized
    checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  rotate_left 3
  cases h
  all_goals
    cases hparse.symm.trans hp
    cases hcursor.symm.trans h1
    cases hcursor_1.symm.trans h2
    cases hcursor_2.symm.trans h3
    try simp only [hF₂.slotEq] at *
    simp only [hF₁.slotEq] at *))
omit geo in
/-- Checks of `ApplyGovProposal` that follow its first branch: fresh marker, delay, bound on the new value, no
    epoch overflow, and for `AddTarget` the canonical target address. -/
theorem Kit.apply_checks :
    (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧
    1 ≤ (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat ∧
    (GovProposal.read s (dataPtr prop)).newValue.toNat ≤ 10_000 ∧
    (currentEpoch s cfg).toNat + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat < 2 ^ 64 ∧
    (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
    s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
      (dataPtr prop + GovProposal.targetKeyOff) 32) := by
  apply_run
  all_goals obtain ⟨hfit, heq⟩ := applyDeadline_toNat hadd hmul hadd_1
  · exact ⟨hreq_15, UInt64.le_iff_toNat_le.mp hreq_17.1, UInt64.le_iff_toNat_le.mp hreq_17.2, hadd_2, hfit,
      heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_18,
      fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_14⟩
  all_goals exact ⟨hreq_14, UInt64.le_iff_toNat_le.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2, hadd_2, hfit,
    heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, fun kind => absurd kind hc⟩
set_option hygiene false in
/-- `apply_run`, then name the record spans and drop the facts the readbacks do not use. -/
local macro "apply_exec" : tactic => `(tactic| (
  apply_run
  all_goals
    obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
    try clear hderivePda_1
    clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13
      hreq_14 hreq_15 hreq_16 hparse hcursor hcursor_1 hcursor_2 hrequireNonDup hrequireNonDup_1
      hrequireNonDup_2 hp h1 h2 h3 hadd hderivePda))
theorem Kit.apply_added_receiptProgram (kind : (GovProposal.read s (dataPtr prop)).actionKind = 0)
    (validProp : SpanValid (dataPtr prop) GovProposal.size)
    (djCfg : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size)
    (djApplied : spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size)
    (djTarget : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size) :
    (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
      (GovProposal.read s (dataPtr prop)).receiptProgram := by
  apply_exec
  · have srcFits := (validProp.field_noWrap (off := GovProposal.receiptProgramOff) (w := 32) (by decide)).2.1
    have copy := (copyPubkeyAt_spec validTarget (by decide) (spansDisjoint_sub_left validProp (by decide)
      (spansDisjoint_sub_left validTarget (by decide) djTarget).symm).symm srcFits hcopy_4).1
    have dst : (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
        (IncentiveTarget.read s₁₃ (dataPtr target)).receiptProgram := by svm_struct_update
    have src : (GovProposal.read s₁₂ (dataPtr prop)).receiptProgram =
        (GovProposal.read s (dataPtr prop)).receiptProgram := by svm_struct_update
    exact dst.trans (copy.trans src)
  all_goals exact absurd kind hc
theorem Kit.apply_post :
    let c := IncentiveConfig.read s (dataPtr cfg)
    let p := GovProposal.read s (dataPtr prop)
    let cur := currentEpoch s cfg
    (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)] := by
  apply_exec
  · have kept : IncentiveConfig.read s₁₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have keptR : IncentiveConfig.read s₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    refine ⟨by svm_struct_update, .inr (.inl ⟨hc, UInt64.lt_iff_toNat_lt.mp hreq_24.1,
      UInt64.le_iff_toNat_le.mp hreq_24.2, ?_⟩), fun _ => ?_, fun k => absurd (hc.symm.trans k) (by decide),
      by writes_only_close⟩
    · rw [hs₂₀, (IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1,
        hs₁₉, (IncentiveConfig.read_after_set_targetCount _ _ _ _ validCfg rfl).1, kept,
        show s₈.readU64 (dataPtr cfg + IncentiveConfig.weightReserveOff) = _ from
          congrArg IncentiveConfig.weightReserve keptR]
      rfl
    · refine congr (congr (congrArg Sched.mk ?_) ?_) ?_
      all_goals
        show _ = _
        svm_struct_update
  · have keptC : IncentiveConfig.read s₁₁ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have keptC7 : (IncentiveConfig.read s₇ (dataPtr cfg)).weightReserve =
        (IncentiveConfig.read s (dataPtr cfg)).weightReserve := by svm_struct_update
    have keptT : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    have hFin : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s₁₁ (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr cfg + IncentiveConfig.weightReserveOff) = _ from keptC7] at hs₁₂ hreq_24 hadd_3 hsub
    have hSum := MathAuto.toNat_add_eq hadd_3
    rw [MathAuto.toNat_sub_eq hsub] at hSum
    have hR : IncentiveConfig.read s' (dataPtr cfg) = _ :=
      hs₁₂ ▸ (IncentiveConfig.read_after_set_weightReserve _ _ s₁₁ _ validCfg rfl).1
    rw [keptC] at hR
    refine keptT ▸ ?_
    refine ⟨by svm_struct_update, .inl ⟨hc_1, ?_, ?_, _, _, rfl, rfl, hsub, ?_⟩, fun k => absurd k hc, fun _ => ?_,
      by writes_only_close⟩
    any_goals rw [hR]
    · exact UInt64.le_iff_toNat_le.mp hreq_24
    · exact hSum
    · rw [hFin, hs₁₁, (IncentiveTarget.read_after_set_pendingPropId _ _ _ _ validTarget rfl).1,
        hs₁₀, (IncentiveTarget.read_after_set_pendingActivateEpoch _ _ _ _ validTarget rfl).1,
        hs₉, (IncentiveTarget.read_after_set_pendingWeight _ _ _ _ validTarget rfl).1,
        hs₈, (IncentiveTarget.read_after_set_activeWeight _ _ s₇ _ validTarget rfl).1]
      rfl
  · have kept : IncentiveConfig.read s₇ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    refine ⟨by svm_struct_update, .inr (.inr ⟨hc_2, ?_⟩), fun k => absurd k hc, fun k => absurd k hc_1,
      by writes_only_close⟩
    rw [hs₁₁, (IncentiveConfig.read_after_set_pendingMintPropId _ _ _ _ validCfg rfl).1,
      hs₁₀, (IncentiveConfig.read_after_set_pendingMintActivateEpoch _ _ _ _ validCfg rfl).1,
      hs₉, (IncentiveConfig.read_after_set_pendingMintBps _ _ _ _ validCfg rfl).1,
      hs₈, (IncentiveConfig.read_after_set_activeMintBps _ _ s₇ _ validCfg rfl).1, kept]
    rfl
/-- The grace-window rule in machine words, as `ApplyGovProposal` evaluates it. -/
abbrev GraceWord (s : SvmState) (cfg : AccountView) (activate : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  (activate = 0 ∨ activate ≠ currentEpoch s cfg) ∨
    (s.slot - c.genesisSlot) % c.epochLenSlots ≥ submitGraceSlots c.epochLenSlots
/-- Checks of `ApplyGovProposal` behind its second branch: the epoch clock is running, a weight or rate action
    passed the grace-window rule on the slot pair it promotes, an added target was not a target before, and a
    rate action leaves the target record untouched. -/
theorem Kit.apply_guard :
    0 < (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 1 →
      GraceWord s cfg (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 2 →
      GraceWord s cfg (IncentiveConfig.read s (dataPtr cfg)).pendingMintActivateEpoch ∧
      IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target)) := by
  apply_run
  all_goals obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
  · have kept : IncentiveTarget.read s₈ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2,
      fun _ => (congrArg IncentiveTarget.magic kept).symm.trans hreq_22,
      fun k => absurd (hc.symm.trans k) (by decide), fun k => absurd (hc.symm.trans k) (by decide)⟩
  · have kept : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
      congrArg IncentiveTarget.pendingActivateEpoch kept] at hreq_23
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun k => absurd k hc,
      fun _ => hreq_23, fun k => absurd (hc_1.symm.trans k) (by decide)⟩
  · have hTgt : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun k => absurd k hc,
      fun k => absurd k hc_1, fun _ => ⟨hreq_18, hTgt⟩⟩
end Apply
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
