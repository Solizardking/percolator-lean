import Percolator.Verify.AbstractIncentivesSpecsApplied
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
/-- What a successful `SubmitReceipt` read in `s` and wrote in `s'`. `prevCounted` is the watermark in force
    (zero for a fresh checkpoint) and `epochEnd` the first slot after the pool's epoch. The checkpoint sits at the
    canonical address of `["incc", cfg.key, receipt.key]`, so a receipt has exactly one checkpoint per
    distributor, and the submission ran strictly before `claimOpenSlot` of the pool's epoch. The credited score
    uses only the shares not queued for withdrawal and the slots clipped by `uncountedSlots`. A positive score
    advances the watermark past every credited slot. Zero score preserves the watermark and both score ledgers
    relative to the checkpoint's epoch-adjusted previous score. -/
abbrev Submitted (s s' : SvmState) (cfg target pool chk receipt : AccountView) (progId : Ptr) (forfeitPrev : UInt8) :
    Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let t := IncentiveTarget.read s (dataPtr target)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
  let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
  let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
    (s.readU64 (dataPtr receipt + 88))
  let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
    (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
  let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
  let prevScore := if k.magic = 0 ∨ k.lastEpoch < p.epoch then 0 else k.epochScore
  ReceiptGenuine s cfg target receipt progId ∧ p.cfg = readPubkey s (keyPtr cfg) ∧
  p.target = readPubkey s (keyPtr target) ∧ p.epochMintCap.toNat > 0 ∧
  s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ∧
  AtCanonicalPda s chk progId TAG_INC_CHK (keyPtr cfg) (keyPtr receipt) 32 ∧
  CheckpointBound s cfg target pool chk receipt forfeitPrev ∧
  ForfeitSigned s receipt (dataPtr receipt + if t.targetKind = 0 then 40 else 48) forfeitPrev ∧
  (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch = p.epoch ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot =
      (if delta > 0 then maxU64 (minU64 s.slot (epochStart + c.epochLenSlots)) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot.toNat ∧
    (EpochPool.read s' (dataPtr pool)).totalScore.toNat = p.totalScore.toNat +
      receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat ∧
    ((delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = prevScore ∧
      (EpochPool.read s' (dataPtr pool)).totalScore = p.totalScore) ∧
    (delta > 0 → ∀ start later req : UInt64,
      uncountedSlots start later (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot
        s.slot (epochStart + c.epochLenSlots) req = 0)) ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target)))
/-- Every successful submission authenticates account five against the live receipt's stored owner. -/
theorem submitReceipt_requires_owner_signer (input : Ptr) (s s' : SvmState)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt owner,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ n ≥ 6 ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      nextCursor receipt s = .ok owner s ∧
      s.readU8 owner = 255 ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr owner) = readPubkey s
        (dataPtr receipt + if (IncentiveTarget.read s (dataPtr target)).targetKind = 0 then 40 else 48) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hreq_20, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, ?_, hreq_21, hreq_22⟩
  unfold AccountView.requireNonDup at hrequireNonDup_5
  svm_symexec hrequireNonDup_5
  assumption

theorem incentives_submitReceipt_readonly_and_anti_double_count (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧
      nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  simp only [hF₂.slotEq, hF₁.slotEq] at *
  have early := claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.lt_iff_toNat_lt.mp hreq_26
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    ⟨hreq_4, hreq_6, hkey, atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_23, hreq_14, hreq_16, hreq_17, hreq_18⟩,
    hkey_1, hkey_2, UInt64.lt_iff_toNat_lt.mp hreq_30,
    early, atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_24, fun live => ?_,
    (fun _ => ⟨owner, hcursor_4, hreq_21, hreq_22⟩), fun validChk validPool disjoint => ?_⟩
  · obtain ⟨⟨sameCfg, sameReceipt⟩, sameTarget⟩ := hreq_19.resolve_left live
    obtain ⟨magic, order⟩ := hreq_27.resolve_left live
    refine ⟨magic, sameCfg, sameReceipt, sameTarget, UInt64.le_iff_toNat_le.mp order, fun same => ?_, fun moved => ?_⟩
    · exact hreq_29.resolve_left fun stale => stale.elim live fun before => UInt64.ne_of_lt before same
    · exact or_assoc.mp (hreq_28.imp_left (Or.imp_left fun stale => stale.resolve_left (Or.rec live moved)))
  clear hderivePda hderivePda_1
  have frame : WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] := by
    writes_only_close
  have boundTarget : AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target) := by
    intro above fromChk _
    have validKey : SpanValid (keyPtr target) 32 := above
    have dst : (ReceiptCheckpoint.read s' (dataPtr chk)).target =
        (ReceiptCheckpoint.read s₈ (dataPtr chk)).target := by svm_struct_update
    have src : readPubkey s₇ (keyPtr target) = readPubkey s (keyPtr target) := by svm_struct_update
    exact dst.trans ((copyPubkeyAt_spec validChk (by decide) (spansDisjoint_sub_left validChk (by decide) fromChk)
      (Nat.le_of_lt above.2) hcopy_1).1.trans src)
  simp only [beq_iff_eq] at hs₁₂
  generalize mark : (if delta > 0 then maxU64 _ _ else _) = watermark at hs₁₂
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs₁₃
  generalize scoreMark : (if s.readU32 (dataPtr chk + ReceiptCheckpoint.magicOff) = 0 ∨
    s.readU64 (dataPtr chk + ReceiptCheckpoint.lastEpochOff) <
      s.readU64 (dataPtr pool + EpochPool.epochOff) then (0 : UInt64)
    else s.readU64 (dataPtr chk + ReceiptCheckpoint.epochScoreOff)) = previousScore at hs₁₃
  revert hmulDiv_2 hadd_4
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13 hreq_14
  have epoch : (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch =
      s.readU64 (dataPtr pool + EpochPool.epochOff) := by svm_struct_update
  have counted : (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = watermark := by svm_struct_update
  have total : (EpochPool.read s' (dataPtr pool)).totalScore =
      (EpochPool.read s (dataPtr pool)).totalScore + delta := by svm_struct_update
  have checkpointScore : (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = previousScore + delta := by
    svm_struct_update
  intro fits score
  rw [counted, total, ← mark]
  dsimp +instances only [IncentiveConfig.read, IncentiveTarget.read, EpochPool.read,
    ReceiptCheckpoint.read, receiptScoreNat] at checkpointScore ⊢
  rw [MathAuto.toNat_add_eq fits, score]
  have positive : delta > 0 ↔ delta.toNat > 0 := UInt64.lt_iff_toNat_lt
  simp only [positive, score]
  refine ⟨frame, epoch, True.intro, ?_, True.intro, ⟨?_, ?_⟩, boundTarget⟩
  · by_cases pos : delta.toNat > 0
    · rw [score] at pos
      rw [ite_eq_left pos, maxU64_toNat]
      exact Nat.le_max_right ..
    · rw [score] at pos
      rw [ite_eq_right pos]
      exact Nat.le_refl _
  · intro zero
    have empty : delta = 0 := UInt64.toNat_inj.mp (score.trans zero)
    rw [checkpointScore, empty, UInt64.add_zero, ← scoreMark]
    exact ⟨rfl, UInt64.add_zero _⟩
  · intro pos
    simp only [ite_eq_left pos]
    exact fun _ _ _ => uncountedSlots_resubmit ..
/-- A successful zero-score submission retains the previous watermark, including zero for a fresh checkpoint.
    The checked score increment is the natural-number `delta` below. -/
theorem submitReceipt_zero_delta_preserves_watermark (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let t := IncentiveTarget.read s (dataPtr target)
      let p := EpochPool.read s (dataPtr pool)
      let k := ReceiptCheckpoint.read s (dataPtr chk)
      let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
      let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
      let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
        (s.readU64 (dataPtr receipt + 88))
      let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
        (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
      let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
      SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
      delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = prevCounted := by
  obtain ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, ?_⟩
  dsimp only
  intro validChk validPool apart zero
  obtain ⟨_, _, watermark, _⟩ := info.2.2.2.2.2.2.2.2 validChk validPool apart
  simpa only [zero, Nat.lt_irrefl, ite_false] using watermark
/-- What a successful `InitEpochPool` wrote: the pool cap is this target's share
    `targetCap = floor(epochBudget * targetWeight / 10_000)` of the effective emission of the pool's epoch (not the
    whole epoch budget), within the birth-frozen schedule, and nothing is minted yet. The pool's epoch is the
    current epoch, so the cap uses the rate in force while that epoch runs, which no governance write changes
    (`effValue_timelocked`), and a past epoch can never be opened later at a different rate. The pool sits at the
    canonical address of
    `["incp", target.key, epoch]`, so each target has exactly one pool per epoch. -/
abbrev PoolOpened (s s' : SvmState) (cfg target pool : AccountView) (ix progId : Ptr) : Prop :=
  let epoch := s.readU64 (ix + 1)
  let c := IncentiveConfig.read s (dataPtr cfg)
  let bps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch epoch
  let t := IncentiveTarget.read s (dataPtr target)
  let weight := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch
  let base := baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat epoch.toNat
  bps.toNat ≤ 10_000 ∧ base ≤ c.terminalEpochMint.toNat ∧ epoch = currentEpoch s cfg ∧
  AtCanonicalPda s pool progId TAG_INC_POOL (keyPtr target) (ix + 1) 8 ∧
  (SpanValid (dataPtr pool) EpochPool.size →
    (EpochPool.read s' (dataPtr pool)).totalMinted = 0 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat =
      base * bps.toNat / 10_000 * weight.toNat / 10_000 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat ≤ base ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (EpochPool.read s' (dataPtr pool)).target = readPubkey s (keyPtr target)))
theorem incentives_initEpochPool_cap_within_schedule (input : Ptr) (s s' : SvmState)
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      PoolOpened s s' cfg target pool ix.ptr progId := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have rate : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_14.2
  have weight : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_15
  rw [baseEpochMint_toNat _ _ _ _ (UInt64.le_iff_toNat_le.mp hreq_14.1),
    show IncentivesModule.BPS_DEN.toNat = 10_000 from rfl] at hmulDiv_2
  rw [hF₁.slotEq] at hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    rate, Nat.min_le_left .., hreq_13, atCanonicalPda (len := 8) hF₁ hHi hderivePda hreq_10, fun validPool => ?_⟩
  have minted : (EpochPool.read s' (dataPtr pool)).totalMinted = 0 := by svm_struct_update
  have capEq : (EpochPool.read s' (dataPtr pool)).epochMintCap = targetCap := by svm_struct_update
  refine ⟨minted, capEq ▸ hmulDiv_2_1.trans (hmulDiv_2 ▸ rfl),
    capEq ▸ hmulDiv_2_1.symm ▸ Nat.le_trans (mul_bps_div_le weight) (hmulDiv_2.symm ▸ mul_bps_div_le rate),
    fun above apart => copied_key_at_entry validPool (by decide) apart above hHi hframe (fun x => by
      split_or_imp
      all_goals exact fun w => inSpan_of_field validPool (by decide) w) hcopy_1⟩
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
