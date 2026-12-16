import Percolator.Verify.AbstractIncentivesSpecsSubmit
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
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
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
