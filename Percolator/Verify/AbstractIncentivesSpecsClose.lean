import Percolator.Verify.AbstractIncentivesSpecsMint
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit

theorem incentives_closeReceiptCheckpoint_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseReceiptCheckpoint input s = .ok () s') :
    ∃ n cfg ix progId chk owner dest target pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok chk s ∧
      nextCursor chk s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).cfg = readPubkey s (keyPtr cfg) ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).owner = readPubkey s (keyPtr owner) ∧
      claimOpenSlotNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat
        (ReceiptCheckpoint.read s (dataPtr chk)).lastEpoch.toNat ≤ s.slot.toNat ∧
      ((ReceiptCheckpoint.read s (dataPtr chk)).hasClaimed = 1 ∨
        (ReceiptCheckpoint.read s (dataPtr chk)).epochScore = 0 ∨
        (if 2 ≤ ix.len.toNat then s.readU8 (ix.ptr + 1) else 0) = 1) ∧
      IncentivesDrainTargetChoice pre owner dest target 2 ∧
      (SpanValid (dataPtr chk) ReceiptCheckpoint.size →
        (ReceiptCheckpoint.read pre (dataPtr chk)).epochScore = 0 ∧
        (ReceiptCheckpoint.read pre (dataPtr chk)).hasClaimed = 0) ∧
      IncentivesModule.drainClosedAccount chk target pre = .ok () s' := by
  run_unfolded +split h [handleCloseReceiptCheckpoint, claimOpenSlot, checkRec]
  all_goals
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at hc
    run_unfolded +split h [IncentivesModule.resolveDrainDest]
    all_goals exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, s₃, hparse, hcursor,
      hcursor_1, hcursor_2, hreq_8, hkey, hkey_1,
      claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.le_iff_toNat_le.mp hreq_9,
      (or_assoc.mp hreq_10).imp_right (.imp_right fun forfeit => by first | cases forfeit | simpa [hc] using forfeit),
      by first | exact .inl rfl | exact .inr rfl,
      fun valid => ⟨by svm_struct_update, by svm_struct_update⟩, h⟩

theorem incentives_closeReceiptCheckpoint_later_slots_cannot_resubmit_last_epoch
    (inputClose inputSub : Ptr) (sClose sClose' sSub sSub' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoSub : 265 ≤ sSub.stackSp.toNat) (hHiSub : sSub.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseReceiptCheckpoint inputClose sClose = .ok () sClose')
    (sub : handleSubmitReceipt inputSub sSub = .ok () sSub') :
    ∃ nClose cfgClose ixClose progIdClose chkClose ownerClose destClose
      nSub cfgSub ixSub progIdSub targetSub poolSub chkSub receiptSub,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok chkClose sClose ∧
      nextCursor chkClose sClose = .ok ownerClose sClose ∧
      nextCursor ownerClose sClose = .ok destClose sClose ∧
      parseIxOnly inputSub sSub = .ok (nSub, cfgSub, ixSub, progIdSub) sSub ∧
      nextCursor cfgSub sSub = .ok targetSub sSub ∧
      nextCursor targetSub sSub = .ok poolSub sSub ∧
      nextCursor poolSub sSub = .ok chkSub sSub ∧
      nextCursor chkSub sSub = .ok receiptSub sSub ∧
      (sClose.slot.toNat ≤ sSub.slot.toNat →
        (IncentiveConfig.read sClose (dataPtr cfgClose)).genesisSlot =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).genesisSlot →
        (IncentiveConfig.read sClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).epochLenSlots →
        (ReceiptCheckpoint.read sClose (dataPtr chkClose)).lastEpoch =
          (EpochPool.read sSub (dataPtr poolSub)).epoch →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, -, -, -, hCloseLate, -⟩ :=
    incentives_closeReceiptCheckpoint_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨_, _, _, _, _, _, _, _, hpSub, hs1, hs2, hs3, hs4, -, -, -, -, hSubEarly, -⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count inputSub sSub sSub' hLoSub hHiSub sub
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hpSub, hs1, hs2, hs3, hs4,
    fun hLater gEq lEq eEq => ?_⟩
  rw [gEq, lEq, eEq] at hCloseLate
  omega

theorem incentives_closeAppliedProposal_drains_after_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseAppliedProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied dest entry pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧
      nextCursor applied s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      readPubkey s (ownerPtr prop) =
        readPubkey s (dataPtr cfg + IncentiveConfig.govProgramOff) ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC ∧
      readPubkey s (dataPtr prop + GovProposal.realmOff) =
        readPubkey s (dataPtr cfg + IncentiveConfig.govRealmOff) ∧
      readPubkey s (dataPtr applied + AppliedProposal.cfgOff) = readPubkey s (keyPtr cfg) ∧
      AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
      (AppliedProposal.read entry (dataPtr applied)).proposalId =
        (GovProposal.read entry (dataPtr prop)).proposalId ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat ≤ entry.slot.toNat ∧
      (SpanValid (dataPtr applied) AppliedProposal.size →
        (AppliedProposal.read pre (dataPtr applied)).applied = 0) ∧
      IncentivesModule.drainClosedAccount applied dest pre = .ok () s' := by
  run_unfolded h [handleCloseAppliedProposal, applyDeadlineSlot, checkRec, checkPdaKey]
  all_goals try omega
  obtain ⟨fitDeadline, heq⟩ := applyDeadline_toNat hadd hmul hadd_1
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, s₁, s₃, hparse, hcursor,
    hcursor_1, hcursor_2, hF₁, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, hreq_14, fitDeadline,
    heq ▸ UInt64.le_iff_toNat_le.mp hreq_15, fun valid => by svm_struct_update, h⟩

theorem incentives_closeAppliedProposal_later_slots_cannot_reapply
    (inputClose inputApp : Ptr) (sClose sClose' sApp sApp' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoApp : 249 ≤ sApp.stackSp.toNat) (hHiApp : sApp.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseAppliedProposal inputClose sClose = .ok () sClose')
    (app : handleApplyGovProposal inputApp sApp = .ok () sApp') :
    ∃ nClose cfgClose ixClose progIdClose propClose appliedClose destClose entryClose
      nApp cfgApp ixApp progIdApp propApp appliedApp targetApp,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok appliedClose sClose ∧
      nextCursor appliedClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputApp sApp = .ok (nApp, cfgApp, ixApp, progIdApp) sApp ∧
      nextCursor cfgApp sApp = .ok propApp sApp ∧
      nextCursor propApp sApp = .ok appliedApp sApp ∧
      nextCursor appliedApp sApp = .ok targetApp sApp ∧
      (sClose.slot.toNat ≤ sApp.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sApp (dataPtr propApp)).votingEndSlot →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).activationDelayEpochs =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).activationDelayEpochs →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).epochLenSlots →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, -, -, -, -, hCloseLate, -⟩ :=
    incentives_closeAppliedProposal_drains_after_deadline inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨_, _, _, _, _, _, _, hpApp, ha1, ha2, ha3, hAppEarly⟩ :=
    incentives_applyGov_before_deadline inputApp sApp sApp' hLoApp hHiApp app
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpApp, ha1, ha2, ha3,
    fun hLater sEnd sDelay sLen => ?_⟩
  rw [hEntryClose.slotEq, sEnd, sDelay, sLen] at hCloseLate
  omega
/-- User story: governance reaches future emissions only. It cannot mint, move funds, change the frozen curve or
    lift any epoch above it, a new value is not in force before `currentEpoch + delay`
    (`gov_at_best_future_tail_emissions_only`), and no epoch that still accepts receipts has its weight or rate
    rewritten (`incentives_no_open_epoch_rewrite`). -/
story_theorem story_gov_future_emissions_only := gov_at_best_future_tail_emissions_only ∧
  incentives_no_open_epoch_rewrite
/-- User story: issuance is strictly capped. A pool opens only during its own epoch with a cap inside the
    birth-frozen schedule, a claim keeps the pool within that cap, any sequence of claims mints at most the summed
    schedule, the mint's only authority is this program's address and it has no freeze authority, the only token
    CPI is the capped `MintTo`, and record allocation calls only the System program. -/
story_theorem story_incentives_issuance_strictly_capped := incentives_initEpochPool_cap_within_schedule ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_cumulative_issuance_bounded ∧
  incentives_init_checks_mint_and_freeze_auth ∧ incentives_only_cpi_is_capped_mint ∧
  incentives_allocRecord_system_only_and_canonical_pda
/-- User story: earning needs no close or move of a position, and the split is fair. `SubmitReceipt` reads the
    live receipt and writes only the checkpoint and the pool, every submission of an epoch precedes every claim of
    it so all claimants of a target's pool share that target's score denominator (the pool pays at most
    `targetCap = floor(epochBudget * targetWeight / 10_000)`), and governance cannot change the weight or rate of
    an epoch that still accepts receipts. -/
story_theorem story_incentives_no_close_and_fair_split := incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_submit_claim_disjoint_windows ∧ incentives_no_open_epoch_rewrite
/-- User story: no fake receipt and no receipt spent twice, over the compiled handlers and the live receipt
    layouts. -/
story_theorem story_incentives_no_fake_or_double_spend_receipt := incentives_receipt_no_fake_and_no_double_spend ∧
  incentives_receipt_layout_parity
/-- Canceling a pending change (`pending := 0, activate := 0`) before it activates (`cur < activate`)
    preserves every current and past epoch (`e ≤ cur`) and eliminates the pending change for all future
    epochs (`activate ≤ e`), leaving `active` in force everywhere while keeping it bounded by `10_000`. -/
theorem effValue_veto_pending {active pending activate cur e : UInt64}
    (hpend : cur.toNat < activate.toNat) (hact : active.toNat ≤ 10_000) :
    effValue active 0 0 e = active ∧
    (e.toNat ≤ cur.toNat → effValue active 0 0 e = effValue active pending activate e) ∧
    (activate.toNat ≤ e.toNat → effValue active 0 0 e = active) ∧
    (effValue active 0 0 e).toNat ≤ 10_000 := by
  have hz : effValue active 0 0 e = active := by simp [effValue]
  refine ⟨hz, fun hpast => ?_, fun _ => hz, hz.symm ▸ hact⟩
  simp [effValue, UInt64.le_iff_toNat_le]
  omega
/-- A vetoed proposal (`passed = 2`) can never pass `ApplyGovProposal`. -/
theorem incentives_applyGov_rejects_vetoed {input : Ptr} {s s' : SvmState}
    {n : UInt64} {cfg prop : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
    (hc : nextCursor cfg s = .ok prop s)
    (hveto : (GovProposal.read s (dataPtr prop)).passed = 2) :
    handleApplyGovProposal input s ≠ .ok () s' := by
  intro h
  obtain ⟨-, _, _, _, _, prop', _, _, hp', hc', -, -, hApplied⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  cases hp'.symm.trans hp
  cases hc'.symm.trans hc
  exact absurd (hveto.symm.trans hApplied.2.2.2.1) (by decide)
/-- Releasing a target's pending reservation restores its active bound. -/
abbrev vetoWeightReserve (c : IncentiveConfig) (t : IncentiveTarget) : UInt64 :=
  let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
  c.weightReserve - oldBound + t.activeWeight
/-- What a successful `VetoPendingActivation` checked in `s` and wrote in `s'`. -/
abbrev VetoPending (s s' : SvmState) (cfg origProp target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr origProp)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr origProp) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧
  p.realm = c.govRealm ∧ p.passed = 2 ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ s.slot.toNat ∧
  (p.actionKind = 2 ∨ p.actionKind = 0 ∨ p.actionKind = 1) ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr origProp + GovProposal.targetKeyOff) 32) ∧
  (p.actionKind = 1 → AboveStack (keyPtr target) 32 →
    AboveStack (dataPtr origProp + GovProposal.targetKeyOff) 32 →
    readPubkey s (keyPtr target) = p.targetKey) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size →
    SpanValid (dataPtr target) IncentiveTarget.size →
    spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size →
    let c' := IncentiveConfig.read s' (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let t' := IncentiveTarget.read s' (dataPtr target)
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size),
      (dataPtr target, IncentiveTarget.size)] ∧
    Frozen c c' ∧
    (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 →
      (c'.activeMintBps.toNat ≤ 10_000 ∧ c'.pendingMintBps.toNat ≤ 10_000 ∧
        ∀ e : UInt64, (effValue c'.activeMintBps c'.pendingMintBps
          c'.pendingMintActivateEpoch e).toNat ≤ 10_000)) ∧
    (p.actionKind = 2 →
      cur.toNat < c.pendingMintActivateEpoch.toNat ∧
      c.pendingMintPropId = p.proposalId ∧
      c' = { c with
        pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
      t' = t ∧
      ∀ e : UInt64, effValue c'.activeMintBps c'.pendingMintBps
        c'.pendingMintActivateEpoch e = c.activeMintBps) ∧
    (p.actionKind = 0 →
      cur.toNat < t.pendingActivateEpoch.toNat ∧
      t.pendingPropId = p.proposalId ∧
      t.activeWeight = 0 ∧ 0 < c.targetCount.toNat ∧
      c' = { c with
        targetCount := c.targetCount - 1
        weightReserve := vetoWeightReserve c t } ∧
      t' = { t with
        magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = 0) ∧
    (p.actionKind = 1 →
      cur.toNat < t.pendingActivateEpoch.toNat ∧
      t.pendingPropId = p.proposalId ∧
      c' = { c with weightReserve := vetoWeightReserve c t } ∧
      t' = { t with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = t.activeWeight))
/-- Smooth warm-up: epoch 0 starts at `init` (when `init ≤ terminal`) and each epoch rises by at most `ramp`,
    both in `Nat` and in the compiled `baseEpochMint`. -/
theorem incentives_warmup_epoch0_and_step_bound (init ramp terminal : Nat) (hInit : init ≤ terminal) :
    baseEpochMintNat init ramp terminal 0 = init ∧
    (∀ e, baseEpochMintNat init ramp terminal (e + 1) ≤ baseEpochMintNat init ramp terminal e + ramp) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat →
      (baseEpochMint i r t 0).toNat = i.toNat ∧
      (baseEpochMint i r t (e + 1)).toNat ≤ (baseEpochMint i r t e).toNat + r.toNat := by
  refine ⟨?_, fun e => ?_, fun i r t e hLe => ?_⟩
  · unfold baseEpochMintNat
    omega
  · unfold baseEpochMintNat
    have hMul : (e + 1) * ramp = e * ramp + ramp := Nat.succ_mul e ramp
    omega
  · rw [baseEpochMint_toNat i r t 0 hLe, baseEpochMint_toNat i r t (e + 1) hLe,
      baseEpochMint_toNat i r t e hLe]
    unfold baseEpochMintNat
    have hStep : (e + 1).toNat ≤ e.toNat + 1 := UInt64.toNat_add e 1 ▸ Nat.mod_le _ _
    have hMul := Nat.succ_mul e.toNat r.toNat ▸ Nat.mul_le_mul_right r.toNat hStep
    rw [show (0 : UInt64).toNat = 0 from rfl]
    omega
/-- Replacing one reservation preserves exact accounting and the checked global bound. -/
theorem incentives_weight_reserve_replaced (rest : List Nat) (reserve oldBound newBound : Nat)
    (accounted : reserve = oldBound + rest.sum) (checked : reserve - oldBound + newBound ≤ 10_000) :
    newBound + rest.sum = reserve - oldBound + newBound ∧ newBound + rest.sum ≤ 10_000 := by
  omega
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
