import Percolator.Verify.AbstractShareLedgerVaultE
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps CpiInvokeAuto
private theorem vault_amm_exit_cancel_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleCancelVaultAmmExit ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix caller hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  unfold handleCancelVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  exact vault_amm_exit_5slots bounds env hparse ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, trivial⟩
    hreq (mem5 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5) (hreq_15.trans hreq_9.symm) (fun _ _ => rfl)
    (by decide : 337 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run inv
/-- Successful opcode 8 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_cancel_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleCancelVaultAmmExit ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
  vault_amm_exit_cancel_impl bounds env run inv
/-- Opcode 7 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 7) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_request_amm_exit_run
    fun _ run => vault_amm_exit_request_commit_preserves bounds env run inv
/-- Opcode 8 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 8) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_cancel_amm_exit_run
    fun _ run => vault_amm_exit_cancel_commit_preserves bounds env run inv
/-- Both queue opcodes and invalid instructions retain the exact keys and dead shares. -/
theorem vault_compiled_queue_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | request | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_request_preserves bounds (by omega) request inv, Or.inr rfl⟩
  · exact vault_compiled_cancel_or_invalid_preserves_share_ledger bounds (Or.inr (Or.inl cancel)) inv
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv
open LeanSVM.CPI LeanSVM.Verify.DoStep
private def vault_matcher_cpi (percProg vaultPfl vaultAuthPda mc : AccountView)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        vaultPfl     1 0
  writeMeta (metas + 16) vaultAuthPda 0 1
  writeMeta (metas + 32) mc           0 0
  writeAccountInfo infos         vaultPfl
  writeAccountInfo (infos + 56)  vaultAuthPda
  writeAccountInfo (infos + 112) mc
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vk bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc
theorem vault_matcher_wire {matcher amm pfl auth : AccountView} {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : vault_matcher_cpi matcher amm pfl auth vk bump s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧ CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run
theorem vault_matcher_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice} (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm :=
  vault_3acc_first_only_writable wire pflKey authKey
theorem vault_matcher_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 6)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 2) = accKey s (b.slotPtr 4))
    (run : vault_matcher_cpi (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 5) vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_matcher_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 2)) (bundle_accWindow b (nd 3)) (bundle_accWindow b (nd 5))) run
  exact vault_3acc_first_commit_preserves b 4 2 3 5 (by decide) (by decide) nd prep env hi owned
    wire ok scratch inv
private theorem vault_subset_pure (vData markets : Ptr) (count i n : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets count i n) := by
  induction i using checkSubsetMarketsLoop.induct (mcCount := n) with
  | case1 i hi ih =>
    rw [checkSubsetMarketsLoop, dite_eq_left hi]
    exact .bind (.loadU64 _ _) fun _ =>
      .bind (Percolator.Verify.AbstractVaultAmmRewards.pure_checkPvMarketAllowedLoop _ _ _ _) fun _ => ih
  | case2 i hi =>
    rw [checkSubsetMarketsLoop, dite_eq_right hi]
    exact PureM.pure _
private theorem vault_no_custom_pure (d : Ptr) (i n : UInt64) :
    PureM (checkAmmNoCustomFeedLoop d i n) := by
  induction i using checkAmmNoCustomFeedLoop.induct d n with
  | case1 i hi ih =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_left hi]
    exact .bind (.loadU8 _ _) fun _ => .bind (.loadU64 _ _) fun _ =>
      .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
  | case2 i hi =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_right hi]
    exact PureM.pure _
private theorem vault_set_matcher_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1) (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead
      (executeChainTxnWithCpi c caller PercolatorVault.dispatch metas signers ix hCpi) := by
  refine vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_set_matcher_run ?_
  intro _ hrun
  unfold handleSetVaultMatcher at hrun
  svm_symexec hrun using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  obtain ⟨⟨⟩, _, hrun⟩ := (do_bind_pure_ok_iff (vault_subset_pure _ _ _ _ _) ..).mp hrun
  obtain ⟨⟨⟩, _, hrun⟩ := (do_bind_pure_ok_iff (vault_no_custom_pure _ _ _) ..).mp hrun
  svm_peel_ext_all hrun
  change vault_matcher_cpi percProg vaultPfl vaultAuthPda mc vault.keyPtr
    ((serializeTxWithCpi c metas signers ix caller hCpi).readU8 (vault.dataPtr + PvOff.pdaBump))
    (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () _ at hrun
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  obtain ⟨b, nd, slots, _⟩ := bundle_of_cursors [vault, payer, vaultPfl, vaultAuthPda, percProg, mc]
    (by simp) bounds hparse rfl ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, trivial⟩
    (UInt64.le_iff_toNat_le.mp hreq) (mem6 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6)
  have h2 : vaultPfl = b.slotPtr 2 := slots 2
  have h3 : vaultAuthPda = b.slotPtr 3 := slots 3
  have h4 : percProg = b.slotPtr 4 := slots 4
  have h5 : mc = b.slotPtr 5 := slots 5
  rw [h2, h3, h4] at hreq_14
  rw [h2, h3, h4, h5] at hrun
  exact vault_matcher_commit_preserves b (s := serializeTxWithCpi c metas signers ix caller hCpi)
    nd (fun _ _ => rfl) env (by change 337 ≤ STACK_MEM_HI.toNat
                                decide) (Nat.le_refl _) hreq_14 hrun inv
/-- Opcode 1 retains the same receipt keys and exact dead shares through Core opcode 22. -/
theorem vault_compiled_set_matcher_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_set_matcher_impl bounds env nonempty opcode inv
private def vault_init_fill (vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg : AccountView)
    (pdaBump nAllowed8 : UInt8) (lockupSlots depositCap minDeposit withdrawDelaySlots : UInt64)
    (markets : Ptr) : SolanaM Unit := do
  let nAllowed := nAllowed8.toUInt64
  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) markets 0 nAllowed
theorem vault_init_wire {matcher amm pfl auth : AccountView} {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiInitPvPortfolio matcher amm pfl auth vk bump s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 1, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧ CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run
private theorem vault_opt_pure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)
theorem vault_init_split {input : Ptr} {s t : SvmState} (run : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee core matcher : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (delay : UInt64) (u : SvmState), Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, core, matcher, ix, pid) s ∧
      s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 vault.dataPtr = 0 ∧ (s.readU8 (ix.ptr + 2)).toUInt64 ≤ MAX_LEGS ∧
      vault_init_fill vault dex pfl fee core matcher (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
        (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) s = .ok () u ∧
      cpiInitPvPortfolio core dex pfl auth vault.keyPtr (s.readU8 (ix.ptr + 1)) u = .ok () t := by
  unfold handleInitVault at run
  svm_symexec run
  obtain ⟨delay, _, run⟩ := (do_bind_pure_ok_iff (vault_opt_pure _ _ _) ..).mp run
  unfold checkSplTokenOwnerPtr at run
  svm_peel_ext_all run
  have joined : (vault_init_fill vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg
    (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU64 (ix.ptr + 4))
    (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) >>= fun _ =>
      cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda vault.keyPtr (s.readU8 (ix.ptr + 1))) s = .ok () t := by
    simpa only [vault_init_fill, bind_assoc] using run
  obtain ⟨⟨⟩, u, fill, cpi⟩ := (bind_ok_iff ..).mp joined
  exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg,
    ix, progId, delay, u, hparse, hreq_2, hreq_3, hreq_4, by simpa only [u64_add_0] using hreq_5,
    hreq_6.1.2, fill, cpi⟩
private theorem vault_copy_frame (d src : Ptr) (i n : UInt64) (bound : n ≤ MAX_LEGS) (valid : SpanValid d 64) : ∀ s t,
    copyPvMarketsLoop d src i n s = .ok () t →
    MemStackOr s t (inSpan d 64) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  induction i using copyPvMarketsLoop.induct (count := n) with
  | case1 i hi ih =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_left hi] at run
    svm_symexec run
    have index : i.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hi) (UInt64.le_iff_toNat_le.mp bound)
    have mul : (i * 8).toNat = i.toNat * 8 := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have storeFrame : MemStackOr s s₁ (inSpan d 64) := by svm_pres_close
    obtain ⟨frame, stack, handler⟩ := ih _ _ run
    exact ⟨storeFrame.trans_same frame, stack.trans (hs₁ ▸ rfl), handler.trans (hs₁ ▸ rfl)⟩
  | case2 i hi =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_right hi] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨MemStackOr.refl _ _, rfl, rfl⟩
private theorem vault_copy_handler {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold pubkeyCopy at run
  svm_symexec run
  rw [hs₄, hs₃, hs₂, hs₁]
  rfl
theorem vault_init_fill_frame {vault dex pfl fee core matcher : AccountView} {bump count : UInt8}
    {lockup cap minimum delay : UInt64} {markets : Ptr} {s t : SvmState}
    (valid : SpanValid vault.dataPtr PvOff.size) (bound : count.toUInt64 ≤ MAX_LEGS)
    (run : vault_init_fill vault dex pfl fee core matcher bump count lockup cap minimum delay markets s = .ok () t) :
    MemStackOr s t (inSpan vault.dataPtr PvOff.size) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold vault_init_fill at run
  svm_symexec run
  obtain ⟨copyFrame, stack, handler⟩ := vault_copy_frame _ _ _ _ bound
    (valid.subspan (off := PvOff.allowedMarkets) (by decide)) _ _ run
  have fillFrame : MemStackOr s s₁₃ (inSpan vault.dataPtr PvOff.size) := by svm_pres_close
  refine ⟨fillFrame.trans_same (copyFrame.weaken fun _ h => valid.inSpan_sub (by decide) h),
    stack.trans (UInt64.toNat_inj.mp (by have := hstack.1
                                         have := hstack.2
                                         omega)), ?_⟩
  have z := (zeroWords_metaPres _ _ _).cpiHandler hzero
  have before : s₁₃.cpiHandler = s.cpiHandler := by
    simp only [hs₁₃, hs₁₂, hs₁₁, hs₁₀, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [vault_copy_handler hcopy_4, vault_copy_handler hcopy_3, vault_copy_handler hcopy_2,
      vault_copy_handler hcopy_1, vault_copy_handler hcopy]
    simpa only [hs₄, hs₃, hs₂, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] using z
  exact handler.trans before
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
