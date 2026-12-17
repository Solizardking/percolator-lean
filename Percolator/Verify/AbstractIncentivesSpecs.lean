import Percolator.Verify.AbstractIncentivesSpecsCore
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
open Kit
/-- Unfold the listed definitions in `h`, flatten its binds and symbolically execute it. -/
scoped macro "run_unfolded" c:optConfig h:ident "[" ds:ident,* "]" : tactic => `(tactic| (
  unfold $ds.getElems* at $h:ident
  simp only [bind_assoc] at $h:ident
  svm_symexec $c $h:ident))
/-- Freeze before claim. A successful `SubmitReceipt` ran strictly before `claimOpenSlot` of its pool's epoch and
    a successful `ClaimEpoch` ran at or after it. For one schedule and epoch every accepted submission therefore
    precedes every claim: the target's `totalScore` cannot grow once claims are open, so all claimants of that
    target's pool share one per-target score denominator (other targets' pools have their own).
    The grace window `epochLen / 2` is at least one slot and shorter than an epoch once `epochLen ≥ 2`. -/
theorem incentives_submit_claim_disjoint_windows (input input' : Ptr) (s s' t t' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLo' : 49 ≤ t.stackSp.toNat)
    (hHi' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (submit : handleSubmitReceipt input s = .ok () s')
    (claim : handleClaimEpoch input' t = .ok () t') :
    ∃ n cfg ix progId target pool n' cfg' ix' progId' pool', parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      parseIxOnly input' t = .ok (n', cfg', ix', progId') t ∧ nextCursor cfg' t = .ok pool' t ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let c' := IncentiveConfig.read t (dataPtr cfg')
      let e := (EpochPool.read s (dataPtr pool)).epoch
      let e' := (EpochPool.read t (dataPtr pool')).epoch
      s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat ∧
      claimOpenSlotNat c'.genesisSlot.toNat c'.epochLenSlots.toNat e'.toNat ≤ t.slot.toNat ∧
      (c'.genesisSlot = c.genesisSlot → c'.epochLenSlots = c.epochLenSlots → e' = e → s.slot.toNat < t.slot.toNat) ∧
      (2 ≤ c.epochLenSlots.toNat → 1 ≤ c.epochLenSlots.toNat / 2 ∧ c.epochLenSlots.toNat / 2 < c.epochLenSlots.toNat ∧
        (submitGraceSlots c.epochLenSlots).toNat = c.epochLenSlots.toNat / 2) := by
  obtain ⟨n, cfg, ix, progId, target, pool, _, _, hp, h1, h2, _, _, _, _, _, _, early, _⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi submit
  obtain ⟨n', cfg', ix', progId', pool', _, _, _, _, hp', h1', _, _, _, _, _, _, _, _, _, _, late, _⟩ :=
    incentives_claimEpoch_strictly_bounded input' t t' hLo' hHi' claim
  refine ⟨n, cfg, ix, progId, target, pool, n', cfg', ix', progId', pool', hp, h1, h2, hp', h1', early, late,
    fun genesis len epoch => Nat.lt_of_lt_of_le early (genesis ▸ len ▸ epoch ▸ late :),
    fun two => ⟨by omega, by omega, submitGraceSlots_toNat _⟩⟩
/-- What a successful `InitIncentives` wrote: an empty target set, a target bound within `1 ..= 1024`, a delay of
    at least one epoch, epochs of at least two slots, the full emission rate and no pending rate. -/
abbrev Born (s' : SvmState) (cfg : AccountView) : Prop :=
  let c := IncentiveConfig.read s' (dataPtr cfg)
  c.targetCount = 0 ∧ 1 ≤ c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  c.activeMintBps = 10_000 ∧ 2 ≤ c.epochLenSlots.toNat ∧ c.pendingMintActivateEpoch = 0 ∧
  c.pendingMintBps = 0 ∧ c.weightReserve = 0
theorem incentives_init_birth_bounds (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      (SpanValid (dataPtr cfg) IncentiveConfig.size → Born s' cfg) := by
  run_unfolded h [handleInitIncentives, checkRec, checkSplMint]
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hparse, fun _ => ?_⟩
  revert hreq_11 hreq_12
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_13 hreq_14
    hparse hcursor hcursor_1 hrequireNonDup hrequireNonDup_1 hrequireNonDup_2 htokProg hderivePda
  have most : (IncentiveConfig.read s' (dataPtr v.2.1)).maxTargets = s.readU64 (v.2.2.1.ptr + 41) := by
    svm_struct_update
  have wait : (IncentiveConfig.read s' (dataPtr v.2.1)).activationDelayEpochs = s.readU64 (v.2.2.1.ptr + 33) := by
    svm_struct_update
  have span : (IncentiveConfig.read s' (dataPtr v.2.1)).epochLenSlots = s.readU64 (v.2.2.1.ptr + 25) := by
    svm_struct_update
  simp only [UInt64.le_iff_toNat_le]
  intro ⟨len, delay⟩ ⟨low, top⟩
  rw [Born, most, wait, span]
  exact ⟨by svm_struct_update, low, top, delay, by svm_struct_update, len, by svm_struct_update,
    by svm_struct_update, by svm_struct_update⟩
/-- The receipt offsets read by `SubmitReceipt` are the live `PvReceipt` and `InsReceipt` layouts, including the
    queued-withdrawal fields at `88` and `112`, and neither live magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity :
    PercolatorVault.PvRecOff.size = 152 ∧ PercolatorVault.PvRecOff.vault = 8 ∧
    PercolatorVault.PvRecOff.owner = 40 ∧ PercolatorVault.PvRecOff.shares = 72 ∧
    PercolatorVault.PvRecOff.startSlot = 104 ∧ PercolatorVault.MAGIC_PVREC = VAULT_RECEIPT_MAGIC ∧
    InsuranceModule.InsRecOff.size = 136 ∧ InsuranceModule.InsRecOff.pool = 16 ∧
    InsuranceModule.InsRecOff.owner = 48 ∧ InsuranceModule.InsRecOff.shares = 8 ∧
    InsuranceModule.InsRecOff.startSlot = 104 ∧ InsuranceModule.MAGIC_INS_RECPT = INS_RECEIPT_MAGIC ∧
    PercolatorVault.PvRecOff.pendingWithdrawShares = 88 ∧ PercolatorVault.PvRecOff.withdrawRequestSlot = 112 ∧
    InsuranceModule.InsRecOff.pendingWithdrawShares = 88 ∧ InsuranceModule.InsRecOff.withdrawRequestSlot = 112 ∧
    VAULT_RECEIPT_MAGIC ≠ 0 ∧ VAULT_RECEIPT_MAGIC ≠ MAGIC_CLOSED ∧ INS_RECEIPT_MAGIC ≠ 0 ∧
    INS_RECEIPT_MAGIC ≠ MAGIC_CLOSED := by
  decide
/-- The only token-program CPI of the incentives program is the capped `MintTo` of `ClaimEpoch`, reached after a
    CPI-free prefix. Initialization, pool creation, receipt submission and governance application are CPI-free.
    `AllocRecord` invokes only the System program (`incentives_allocRecord_system_only_and_canonical_pda`). -/
theorem incentives_only_cpi_is_capped_mint (input : Ptr) :
    CpiHandlerFree (handleInitIncentives input) ∧ CpiHandlerFree (handleInitEpochPool input) ∧
    CpiHandlerFree (handleSubmitReceipt input) ∧ CpiHandlerFree (handleApplyGovProposal input) ∧
    CpiHandlerFree (claimPrefix input) ∧
    handleClaimEpoch input = (claimPrefix input >>= fun a =>
      tokenMintToSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 TAG_INC_MINT a.2.2.2.2.2.1 a.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl⟩
/-- Governance can at best reallocate weights among at most `maxTargets` targets or dial future emissions down.
    1. Compiled step: `ApplyGovProposal` is CPI-free (it cannot mint or move funds), writes only the config, the
       applied marker and the target record (`Applied`, so every `EpochPool` and `ReceiptCheckpoint` is
       untouched), keeps every birth-frozen field (`GovSafe`), and changes a rate or weight only by the
       timelocked write `Sched.apply` at `currentEpoch + activationDelayEpochs`.
    2. One write: every epoch before `cur + delay`, the current one included, reads the value that was in force at
       `cur`. A past epoch `e ≤ cur` reads exactly what it read before whenever its pending value was settled.
       `effValue_unsettled_past_epoch_can_change` shows that this side condition is needed, and
       `incentives_no_open_epoch_rewrite` shows the handler enforces it for every epoch still open to receipts.
    3. Any sequence of applied proposals: the frozen fields never change, the target count stays within
       `maxTargets`, and at every epoch `0 ≤ effectiveEpochMint ≤ baseEpochMint ≤ terminalEpochMint`. While all
       writes land within one delay window, every epoch before its end keeps its value.
    4. The same bound and timelock hold for the weight of any target. -/
theorem gov_at_best_future_tail_emissions_only :
    (∀ input s s', 249 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleApplyGovProposal input s = .ok () s' → CpiHandlerFree (handleApplyGovProposal input) ∧
        ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧
        nextCursor applied s = .ok target s ∧ Applied s s' cfg prop applied target progId) ∧
    (∀ (x : Sched) (cur delay next e : UInt64), cur.toNat + delay.toNat < 2 ^ 64 →
      (e.toNat < cur.toNat + delay.toNat → (x.apply cur delay next).inForce e = x.inForce cur) ∧
      (e.toNat ≤ cur.toNat → 1 ≤ delay.toNat →
        x.activate = 0 ∨ x.activate.toNat ≤ e.toNat ∨ cur.toNat < x.activate.toNat →
        (x.apply cur delay next).inForce e = x.inForce e)) ∧
    (∀ (lo hi : Nat) (c c' : IncentiveConfig), GovTrace lo hi c c' →
      Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
      (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 → ∀ e : UInt64,
        effectiveEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat
            ((rateOf c').inForce e).toNat e.toNat ≤
          baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ∧
        baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ≤
          c.terminalEpochMint.toNat) ∧
      (hi ≤ lo + c.activationDelayEpochs.toNat → ∀ v : UInt64,
        (∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c).inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c').inForce e = v)) ∧
    (∀ (delay : UInt64) (lo hi : Nat) (x y : Sched), SchedTrace delay lo hi x y →
      (x.active.toNat ≤ 10_000 → x.pending.toNat ≤ 10_000 → ∀ e : UInt64, (y.inForce e).toNat ≤ 10_000) ∧
      (hi ≤ lo + delay.toNat → ∀ v : UInt64, (∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v)) := by
  refine ⟨incentives_applyGov_cpi_free_timelocked_and_schedule_immutable, fun x cur delay next e fits =>
    ⟨fun early => effValue_window fits early, fun past one settled =>
      Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past settled).symm⟩,
    fun lo hi c c' trace => ?_, fun delay lo hi x y trace =>
      ⟨fun ha hp => schedTrace_bounded trace ha hp, fun short v held => schedTrace_timelocked trace short held⟩⟩
  obtain ⟨frozen, count, sched⟩ := govTrace_safe trace
  exact ⟨frozen, count, fun ha hp e =>
    (incentives_effectiveEpochMint_bounded_and_zero_capable _ _ _ _ _).1 (schedTrace_bounded sched ha hp e),
    fun short v held => schedTrace_timelocked sched short held⟩
/-- Receipts cannot be faked or spent twice, directly over the compiled handlers.
    No fake receipt (`ReceiptGenuine` in `Submitted`): the target is a program-owned record at the canonical
    address of `["inct", cfg, targetKey]`, the receipt is owned by `target.receiptProgram`, has the exact size
    (`152` or `136`) and live magic of its layout, and names `target.targetKey`. By
    `incentives_receipt_layout_parity` a live magic is neither zero nor the closed-receipt tombstone.
    No double spend: the checkpoint sits at the canonical address of `["incc", cfg, receipt]`, the pool at that of
    `["incp", target.key, epoch]` (`PoolOpened`), and one key tuple has one canonical address. An existing checkpoint is
    bound to its config, receipt and target, `lastEpoch` never decreases, the counted-slot watermark only grows
    and a resubmission at the same or an earlier slot scores zero, only shares not queued for withdrawal score
    and only up to the request slot, `forfeitPrev ≠ 0` needs the receipt owner's signature (`ForfeitSigned`),
    and a claim needs `hasClaimed = 0` and sets it to `1` (`Claimed`). -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    (∀ input s s', 265 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleSubmitReceipt input s = .ok () s' → ∃ n cfg ix progId target pool chk receipt,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
        Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1))) ∧
    (∀ input s s', 49 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleClaimEpoch input s = .ok () s' → ∃ n cfg ix progId pool chk owner args mid,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok pool s ∧
        nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧ claimPrefix input s = .ok args mid ∧
        Claimed s mid cfg pool chk owner args.2.2.2.2.1) ∧
    (∀ input s s', 161 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitEpochPool input s = .ok () s' → ∃ n cfg ix progId target pool,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ PoolOpened s s' cfg target pool ix.ptr progId) ∧
    (∀ (s : SvmState) (tag : UInt32) (k1 k2 len pid : UInt64) (a b : Pubkey),
      CanonicalPda s tag k1 k2 len pid a → CanonicalPda s tag k1 k2 len pid b → a = b) ∧
    (∀ shares pending : UInt64, (activeShares shares pending).toNat = shares.toNat - pending.toNat) ∧
    (∀ start epochStart counted now epochEnd req : UInt64,
      (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
      (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        req.toNat - max (max start.toNat epochStart.toNat) counted.toNat)) :=
  ⟨incentives_submitReceipt_readonly_and_anti_double_count, incentives_claimEpoch_strictly_bounded,
    incentives_initEpochPool_cap_within_schedule, fun _ _ _ _ _ _ _ _ => canonicalPda_unique, activeShares_toNat,
    uncountedSlots_clipped⟩
/-- What `InitIncentives` checked of the reward mint in `s` and stored in `s'`. The mint is a classic SPL mint
    account (owned by the pinned token program, `82` bytes, initialized). Its `mint_authority` is
    `COption::Some` (tag `1` at offset `0`) of the canonical program address of `["incm", cfg.key]` (key at offset
    `4`), so only this program's `ClaimEpoch` can mint. Its `freeze_authority` is `COption::None` (tag `0` at
    offset `46`), so no holder's token account can be frozen: a plain SPL mint, the kind `RewardModule` burns
    with `burnMode = 0`. The config stores exactly this mint's key. -/
abbrev MintBound (s s' : SvmState) (cfg mint tokProg : AccountView) (progId : Ptr) : Prop :=
  accKey s tokProg = splTokenProgId ∧ readPubkey s (ownerPtr mint) = readPubkey s (keyPtr tokProg) ∧
  s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ s.readU8 (dataPtr mint + 45) = 1 ∧
  s.readU32 (dataPtr mint + 0) = 1 ∧ s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (keyPtr cfg) 32 → AboveStack progId 32 → AboveStack (dataPtr mint + 4) 32 →
    CanonicalPda s TAG_INC_MINT (keyPtr cfg) (keyPtr cfg) 0 progId (readPubkey s (dataPtr mint + 4))) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size →
    spansDisjoint (dataPtr cfg) IncentiveConfig.size (keyPtr mint) 32 → AboveStack (keyPtr mint) 32 →
    (IncentiveConfig.read s' (dataPtr cfg)).mint = readPubkey s (keyPtr mint))
theorem incentives_init_checks_mint_and_freeze_auth (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId mint tokProg, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok mint s ∧ nextCursor mint s = .ok tokProg s ∧
      MintBound s s' cfg mint tokProg progId := by
  run_unfolded h [handleInitIncentives, checkRec, checkSplMint]
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, tokProg, hparse, hcursor, hcursor_1, htokProg, hreq_6, hreq_7, hreq_8,
    hreq_13, hreq_9, fun aboveCfg aboveProg aboveAuth => ?_, fun valid apart aboveKey => ?_⟩
  · have found := hderivePda aboveCfg ⟨aboveCfg.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) aboveCfg.2⟩ aboveProg
    rwa [← hreq_14, input_pubkey_kept hF₁ hHi aboveAuth] at found
  · refine copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x => by
      split_or_imp
      all_goals exact fun w => inSpan_of_field valid (by decide) w) hcopy_2
/-- `AllocRecord` (op 5) checks the canonical record address and invokes only the System program, for each of
    the four record kinds: `0` epoch pool `["incp", target, epoch]` (8-byte second seed), `1` checkpoint
    `["incc", cfg, receipt]`, `2` applied marker `["inca", cfg, proposal]` and `3` target `["inct", cfg, targetKey]`.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `record` at that canonical
    address and writes no account data (`Allocated`). The rest of the instruction is `allocTail`: SDK `Transfer`,
    `Allocate` and `Assign` calls, and every invocation in the CPI trace names `sysProg.key`. No token-program
    call exists on this path, so it cannot `MintTo`, and by `WritesOnly.kept` no `IncentiveConfig` or `EpochPool`
    byte is written by the program. -/
theorem incentives_allocRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocRecord input s = .ok () s') :
    CpiHandlerFree (allocRecPrefix input) ∧
    handleAllocRecord input = (allocRecPrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    ∃ n payer ix progId record sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok record s ∧ nextCursor record s = .ok sysProg s ∧
      allocRecPrefix input s = .ok args mid ∧ args.2.1 = record ∧ args.2.2.1 = sysProg ∧
      s.readU8 (ix.ptr + 1) ≤ 3 ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Allocated s mid s' record sysProg progId TAG_INC_POOL (ix.ptr + 10) (ix.ptr + 42) 8) ∧
      (s.readU8 (ix.ptr + 1) = 1 →
        Allocated s mid s' record sysProg progId TAG_INC_CHK (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 2 →
        Allocated s mid s' record sysProg progId TAG_INC_APPLIED (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 3 →
        Allocated s mid s' record sysProg progId TAG_INC_TARGET (ix.ptr + 10) (ix.ptr + 42) 32) := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocRecPrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, done⟩ := (bind_ok_iff ..).mp pre
  obtain ⟨ret, same⟩ := SvmStep.ok.inj (show SvmStep.ok _ u = _ from done)
  subst ret same
  have all := allocated hLo hHi alloc tail
  refine ⟨n, payer, ix, progId, record, sysProg, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, hreq_1,
    fun k => (k ▸ all :), fun k => (k ▸ all :), fun k => (k ▸ all :), fun k => (k ▸ all :)⟩
theorem incentives_drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : IncentivesModule.drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = IncentivesModule.DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold IncentivesModule.drainClosedAccount at h
  svm_symexec h
  have keepU64 {p : Ptr} (hp : p.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint p 8 (dataPtr acc) 4) :
      (s₂.writeU32 (acc.dataPtr + 0) IncentivesModule.DEAD_MAGIC).readU64 p = s₂.readU64 p :=
    readU64_eq_of_memEqRange hp fun x hx =>
      mem_writeU32_outside s₂ (acc.dataPtr + 0) x IncentivesModule.DEAD_MAGIC (by simpa using hMagic) fun hin =>
        disj_inSpan (by simpa [AccountView.dataPtr] using hd) hx hin
  subst hs₃ hs₂ hs₁
  refine ⟨by simp, ?_, ?_⟩
  · rw [keepU64 hAccLam hAccMagicDisj, SvmState.readU64_writeU64_same]
  · rw [keepU64 hDestLam hDestMagicDisj, readU64_writeU64_disjoint_span _ _ _ _ hAccLam hDestLam hLamDisj,
      SvmState.readU64_writeU64_same]

abbrev IncentivesDrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner

theorem incentives_future_epoch_starts_after_last_counted {genesis epochLen lastEpoch epoch lastCounted : Nat}
    (hEpoch : lastEpoch < epoch)
    (hCounted : lastCounted ≤ genesis + lastEpoch * epochLen + epochLen) :
    genesis + lastEpoch * epochLen + epochLen ≤ genesis + epoch * epochLen ∧
    lastCounted ≤ genesis + epoch * epochLen := by
  have hStart : genesis + lastEpoch * epochLen + epochLen ≤ genesis + epoch * epochLen := by
    simpa [Nat.succ_mul, Nat.add_assoc] using
      Nat.add_le_add_left (Nat.mul_le_mul_right epochLen (Nat.succ_le_of_lt hEpoch)) genesis
  exact ⟨hStart, Nat.le_trans hCounted hStart⟩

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
