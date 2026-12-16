import Percolator.Verify.AbstractShareLedgerVaultTakeoverD
namespace Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
/-- Sweep preparation preserves account memory and spends precisely its stack allocation budget. -/
theorem takeover_sweep_accounts_stack {dex pfl auth fee mint dexVault token accs : AccountView}
    {s t : SvmState} (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : takeoverSweepAccounts dex pfl auth fee mint dexVault token s = .ok accs t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => t.readU64 (accs + k)) =
        [dex, pfl, auth, fee, mint, dexVault, token] := by
  unfold takeoverSweepAccounts at run
  svm_symexec run
  refine ⟨?_, hstack, ?_⟩
  · svm_frame_close
  · rw [hret]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close
private abbrev takeoverFinishBody (vault pfl : AccountView) (preFee postFee : UInt64) :
    SolanaM Unit := do
  if (← AccountView.isWritable vault) then
    let gained := if postFee > preFee then postFee - preFee else 0
    storeU64 vault.dataPtr PvOff.totalTakeoverCount
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
    storeU64 vault.dataPtr PvOff.totalTakeoverFees
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
  let postCap ← loadU64 pfl.dataPtr PflOff.capital
  let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
  let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
  let postEq ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded
private theorem takeover_sweep_branch {vault pfl perc fee : AccountView} {dex auth mint dexVault token : AccountView}
    {vk : Ptr} {bump : UInt8} {preFee postFee : UInt64} {s2 t : SvmState}
    (run : (do
      if postFee > preFee then
        let gained := postFee - preFee
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 pfl
        storeU64 accs7 16 auth
        storeU64 accs7 24 fee
        storeU64 accs7 32 mint
        storeU64 accs7 40 dexVault
        storeU64 accs7 48 token
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral gained vk bump 1
      takeoverFinishBody vault pfl preFee postFee) s2 = .ok () t) : ∃ s3, ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts dex pfl auth fee mint dexVault token s2 = .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      takeoverFinishBody vault pfl preFee postFee s3 = .ok () t := by
  split at run
  · rename_i gained
    have run' : (takeoverSweepAccounts dex pfl auth fee mint dexVault token >>= fun accs7 =>
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 >>=
        fun _ => takeoverFinishBody vault pfl preFee postFee) s2 = .ok () t := by
      simpa only [takeoverSweepAccounts, bind_assoc, pure_bind] using run
    obtain ⟨accs7, u, prep, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run'
    exact ⟨s3, Or.inl ⟨gained, accs7, u, prep, sweep⟩, finish⟩
  · exact ⟨s2, Or.inr ⟨‹_›, rfl⟩, run⟩
/-- Shared phase decomposition including runtime CPI config and market size. -/
theorem takeover_handler_commit_phases_core {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim, count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧ ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧ ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 = .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl :=
    ⟨n, ix, progId, ammCtx, dex, mkt, mint, dexVault, tokProg, vaultAuthPda, feedAcc,
      hparse, hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
      hcursor_7, hcursor_8, hcursor_9, hcursor_10, hcursor_11, fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals assumption, hreq_14, hreq_15, hreq_16⟩
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gapHandler, gapLinked⟩ := takeover_spot_config_core (by omega) hi gapRun
  have ⟨gapFrame, gapStack⟩ := takeover_spot_stack (by omega) hi gapRun
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := ⟨by
      have := gapStack.1
      have := hstack.1
      omega, by
      have := gapStack.2
      have := hstack.2
      omega⟩
    first
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok trailStart g₁₀) ∨
          (¬ 0 < n - 13 ∧ trailStart = 0)) := Or.inl ⟨hc, hcursor_12⟩
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok 0 g₁₀) ∨
          (¬ 0 < n - 13 ∧ (0 : Ptr) = 0)) := Or.inr ⟨hc, rfl⟩
    have pointers : ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
        (fun k => g₁₀.readU64 (accs9 + k)) =
        [dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals svm_pres_close
    obtain ⟨_, s1, liquidate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, feeRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨s3, sweepBranch, finish⟩ := takeover_sweep_branch run
    refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
      postFee, _, s1, s2, s3, entry, rfl, prefixStack, trailing, pointers,
      by svm_frame_close, ?_, ?_, by assumption, liquidate, feeRun, sweepBranch, finish⟩
    · simp only [*]
      exact gapHandler
    · simp only [*]
      exact gapLinked
/-- Successful takeover execution separates both CPI phases from the counter suffix. -/
theorem takeover_handler_execution_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim, count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧ ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧ ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 = .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  obtain ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, _, _, _, h6, h7, h8, h9⟩ :=
    takeover_handler_commit_phases_core room hi run
  exact ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
/-- The realized-fee check changes only stack scratch and spends at most eight bytes. -/
theorem takeover_fee_check_stack {fee : AccountView} {victim mid gap preFee preRaw postFee : Ptr}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCheckTakeoverFee fee victim mid gap preFee preRaw s = .ok postFee t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers at run
  svm_symexec run
  refine ⟨?_, hstack.mono (by decide)⟩
  svm_frame_close
/-- Reverting the compiled takeover handler rolls back its CPI and counter effects. -/
theorem vault_compiled_takeover_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {error : UInt64} {post : SvmState} (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId handleVaultTakeoverLiquidate metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  rw [run]
  exact inv
/-- Dispatch composition, with the successful takeover refinement stated explicitly. -/
theorem vault_compiled_nonliquidity_preserves_of_takeover {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (takeover : ∀ t, handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t))
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 9)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  by_cases op4 : byteArrayRead ix 0 = 4
  · have nonempty : 0 < ix.size := by omega
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, op4] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error post => exact inv
    | ok result t =>
      cases result
      exact takeover t (vault_dispatch_takeover_run parsed read run)
  · exact vault_compiled_nontrading_preserves bounds env (Or.inr ⟨opcode.1, opcode.2.1, op4, opcode.2.2⟩) inv
end Percolator.Verify.AbstractShareLedgerVaultTakeover
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeover."
