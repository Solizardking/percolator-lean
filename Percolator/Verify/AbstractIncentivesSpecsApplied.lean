import Percolator.Verify.AbstractIncentivesSpecsApply
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
/-- What a successful `ApplyGovProposal` checked in `s` and wrote in `s'`. The replay marker sits at the canonical
    address of `["inca", cfg.key, prop.key]`, so a proposal has exactly one marker per distributor, and an added
    target sits at the canonical address of `["inct", cfg.key, prop.targetKey]`. The handler writes only the
    config, the marker and the target record, so by `WritesOnly.kept` every `EpochPool` and `ReceiptCheckpoint`
    is untouched. A weight change is the timelocked write `Sched.apply` on the target, a new target starts at
    weight zero, and a rate change is the same write on the config (`GovStep`). -/
abbrev Applied (s s' : SvmState) (cfg prop applied target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr prop)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr prop) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧ p.realm = c.govRealm ∧ p.passed = 1 ∧
  (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  p.newValue.toNat ≤ 10_000 ∧ cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat ∧
  AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr prop + GovProposal.targetKeyOff) 32) ∧
  (ApplyGeometry cfg applied target →
    (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    GovSafe c (IncentiveConfig.read s' (dataPtr cfg)) cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)])
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      Applied s s' cfg prop applied target progId := by
  refine ⟨by cpi_free, ?_⟩
  have run := h
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨fresh, one, rate, fits, deadlineFit, deadlineLt, placed⟩ :=
    apply_checks hLo hHi run hparse hcursor hcursor_1 hcursor_2
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2, hreq_8,
    hreq_10, hreq_11, hreq_12, fresh, one, rate, fits, deadlineFit, deadlineLt,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, placed, fun geo => ?_⟩
  obtain ⟨hMarks, step, hAdd, hRew, hFrame⟩ := apply_post hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo
  exact ⟨hMarks, step, govStep_safe step one fits rate, hAdd, hRew, hFrame⟩

theorem incentives_applyGov_before_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧
      nextCursor applied s = .ok target s ∧
      s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
        ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
          (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, -, -, -, -, deadlineLt, -⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  exact ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, deadlineLt⟩
/-- The machine-word grace rule is the natural-number `GraceRule` at the handler's current epoch. -/
theorem graceWord_rule {s : SvmState} {cfg : AccountView} {x : Sched}
    (started : (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat)
    (word : GraceWord s cfg x.activate) :
    (currentEpoch s cfg).toNat = (s.slot.toNat - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat) /
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    GraceRule x (currentEpoch s cfg) s.slot.toNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  refine ⟨by rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started],
    or_assoc.mp (word.imp_right fun closed => ?_)⟩
  rwa [ge_iff_le, UInt64.le_iff_toNat_le, submitGraceSlots_toNat, UInt64.toNat_mod,
    MathAuto.toNat_sub_eq started] at closed
/-- No open submission epoch is rewritten by governance, directly over the compiled `ApplyGovProposal`.
    Take any started epoch `e ≤ currentEpoch` that still accepts `SubmitReceipt` at the slot of the call
    (`nowSlot < claimOpenSlot(e)`). By `open_submission_epochs` that is the current epoch, or the previous one
    during its grace window. After the call, the mint rate in force at `e` and the weight in force at `e` of the
    target record are exactly what they were before the call, for every action kind. An `AddTarget` writes a
    record that was not a target before (`magic = 0`), so no receipt could be scored against it.
    Epochs after the current one have no pool yet (`InitEpochPool` needs `epoch = currentEpoch`), so no epoch
    that can take a submission ever has its `effValue` weight or rate changed by this instruction. -/
theorem incentives_no_open_epoch_rewrite (input : Ptr) (s s' : SvmState) (hLo : 249 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        let c := IncentiveConfig.read s (dataPtr cfg)
        let kind := (GovProposal.read s (dataPtr prop)).actionKind
        (kind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
        ∀ e : UInt64, e.toNat ≤ (currentEpoch s cfg).toNat →
          s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat →
          (currentEpoch s cfg).toNat ≤ e.toNat + 1 ∧
          effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
            effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch e ∧
          (kind ≠ 0 → effValue (IncentiveTarget.read s' (dataPtr target)).activeWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch e =
            effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
              (IncentiveTarget.read s (dataPtr target)).pendingWeight
              (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch e)) := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, one, -, fits,
    -, -, -, -, post⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun geo => ?_⟩
  obtain ⟨-, step, -, -, reweigh, -⟩ := post geo
  obtain ⟨pos, started, fresh, weightRule, rateRule⟩ := apply_guard hLo hHi h hp h1 h2 h3 geo
  refine ⟨fresh, fun e past open_ => ⟨?_, ?_⟩⟩
  · rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started]
    exact (open_submission_epochs pos started open_).1
  · rcases step with ⟨kind, same, -⟩ | ⟨kind, -, -, same⟩ | ⟨kind, same⟩
    · refine ⟨by rw [same], fun _ => ?_⟩
      obtain ⟨current, rule⟩ := graceWord_rule (x := weightOf (IncentiveTarget.read s (dataPtr target))) started
        (weightRule kind)
      exact (congrArg (Sched.inForce · e) (reweigh kind)).trans
        (Sched.apply_keeps_open_epoch one fits pos started current past open_ rule)
    · exact ⟨by rw [same], fun targeted => absurd kind targeted⟩
    · obtain ⟨rule2, keptT⟩ := rateRule kind
      obtain ⟨current, rule⟩ :=
        graceWord_rule (x := rateOf (IncentiveConfig.read s (dataPtr cfg))) started rule2
      exact ⟨same ▸ Sched.apply_keeps_open_epoch one fits pos started current past open_ rule,
        fun _ => by rw [keptT]⟩
/-- A nonzero `forfeitPrev` needs a sixth account that signed and whose key is the receipt owner at `ownerKey`. -/
abbrev ForfeitSigned (s : SvmState) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : Prop :=
  forfeitPrev ≠ 0 → ∃ owner, nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr owner) = readPubkey s ownerKey
@[svm_symexec_rule]
theorem step_checkForfeit {β : Type} {n : UInt64} {receipt : AccountView} {ownerKey : Ptr} {forfeitPrev : UInt8}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (h : (checkForfeit n receipt ownerKey forfeitPrev >>= f) s = .ok r t) :
    ForfeitSigned s receipt ownerKey forfeitPrev ∧ f () s = .ok r t := by
  obtain ⟨u, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  unfold checkForfeit at run
  svm_symexec +split run
  all_goals cases hpost
  · exact ⟨fun _ => ⟨owner, hcursor, hreq_1, hreq_2⟩, rest⟩
  · exact ⟨fun live => (hc live).elim, rest⟩
/-- Score credited for `dt` uncounted slots: `floor(shares * dt / epochLen)`. -/
def receiptScoreNat (shares dt epochLen : Nat) : Nat := shares * dt / epochLen
/-- Once the watermark has advanced to `max(min(now, epochEnd), counted)`, a resubmission at the same slot
    finds zero uncounted slots, whatever the receipt start and epoch start. -/
theorem uncountedSlots_resubmit (start epochStart counted now epochEnd req : UInt64) :
    uncountedSlots start epochStart (maxU64 (minU64 now epochEnd) counted) now epochEnd req = 0 := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- Queued shares are excluded: the scored share count is `shares - pendingWithdrawShares`, floored at zero. -/
theorem activeShares_toNat (shares pending : UInt64) :
    (activeShares shares pending).toNat = shares.toNat - pending.toNat := by
  unfold activeShares
  split
  · rename_i more
    exact MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp more))
  · rename_i less
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, Nat.not_lt] at less
    exact (Nat.sub_eq_zero_of_le less).symm
/-- Counted slots never reach past `min(now, epochEnd)`, and once a withdrawal was requested before the epoch
    ended (`req ≠ 0`, `req < epochEnd`) they never reach past the request slot. -/
theorem uncountedSlots_clipped (start epochStart counted now epochEnd req : UInt64) :
    (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
    (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      req.toNat - max (max start.toNat epochStart.toNat) counted.toNat) := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- No pool or checkpoint is touched by frame: an `EpochPool` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.pool_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e EpochPool.size) (apart : ∀ w ∈ written, spansDisjoint e EpochPool.size w.1 w.2) :
    EpochPool.read s' e = EpochPool.read s e :=
  EpochPool.read_congr valid (only.kept valid apart)
/-- A `ReceiptCheckpoint` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.checkpoint_kept {s s' : SvmState} {written : List (Ptr × UInt64)}
    (only : WritesOnly s s' written) {e : Ptr} (valid : SpanValid e ReceiptCheckpoint.size)
    (apart : ∀ w ∈ written, spansDisjoint e ReceiptCheckpoint.size w.1 w.2) :
    ReceiptCheckpoint.read s' e = ReceiptCheckpoint.read s e :=
  ReceiptCheckpoint.read_congr valid (only.kept valid apart)
/-- No fake receipt: what `SubmitReceipt` checked of the target and of the external receipt. The target is a
    program-owned record at the canonical address of `["inct", cfg.key, targetKey]`. The receipt is owned by the
    target's receipt program, has the exact size and live magic of its layout (so an uninitialized or closed
    receipt is rejected), and names the target's vault or pool key. -/
abbrev ReceiptGenuine (s : SvmState) (cfg target receipt : AccountView) (progId : Ptr) : Prop :=
  let t := IncentiveTarget.read s (dataPtr target)
  readPubkey s (ownerPtr target) = readPubkey s progId ∧ t.magic = INC_TARGET_MAGIC ∧
  t.cfg = readPubkey s (keyPtr cfg) ∧
  AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg) (dataPtr target + IncentiveTarget.targetKeyOff) 32 ∧
  readPubkey s (ownerPtr receipt) = t.receiptProgram ∧
  s.readU64 (receipt + ABI.accDataLenOffset) = (if t.targetKind = 0 then 152 else 136) ∧
  s.readU32 (dataPtr receipt + 0) = (if t.targetKind = 0 then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC) ∧
  readPubkey s (dataPtr receipt + if t.targetKind = 0 then 8 else 16) = t.targetKey
/-- What `SubmitReceipt` checked of an already initialized checkpoint: it belongs to this config, receipt and
    target, its epoch never moves backwards, it is unclaimed when it stays in its epoch, and moving it to a newer
    epoch with an unclaimed nonzero score needs `forfeitPrev = 1`. -/
abbrev CheckpointBound (s : SvmState) (cfg target pool chk receipt : AccountView) (forfeitPrev : UInt8) : Prop :=
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  k.magic ≠ 0 → k.magic = INC_CHK_MAGIC ∧ k.cfg = readPubkey s (keyPtr cfg) ∧
    k.receiptKey = readPubkey s (keyPtr receipt) ∧ k.target = readPubkey s (keyPtr target) ∧
    k.lastEpoch.toNat ≤ p.epoch.toNat ∧ (k.lastEpoch = p.epoch → k.hasClaimed = 0) ∧
    (k.lastEpoch ≠ p.epoch → k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ forfeitPrev = 1)
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
