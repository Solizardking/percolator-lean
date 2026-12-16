import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitD
namespace Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover
/-- The successful compiled handler refines to original-slot calls followed by its counter-only suffix. -/
theorem takeover_handler_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
    handler0, linked0, marketSize, liquidate, feeRun, sweep, finish⟩ :=
    takeover_handler_commit_phases (by
      change 256 ≤ pre.stackSp.toNat
      rw [initSp]
      decide) (Nat.le_of_eq initSp) run
  obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle bounds entry
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have inFixed : ∀ x ∈ [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint,
      entry.dexVault, entry.token, pfl, entry.auth, perc, entry.feed], ∃ i, x = L.slotPtr i := by
    intro x hx
    rw [fixed] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨idx ⟨j, List.mem_range.mp hj⟩, rfl⟩
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11, b.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, _, dexEq, marketEq, _, _, _, _, _, _, _, _, feedEq⟩ := fixed
  have slot (j : Fin 13) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have low0 := prefixStack.1
  have high0 := prefixStack.2
  change pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat at low0
  change s0.stackSp.toNat ≤ pre.stackSp.toNat at high0
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i :=
    mem_slots_of_eqs pointers fun x hx => inFixed x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp)
  have countNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have countFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [countNat, txAccSpecs_length]
    have := b.hLen
    omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have current := takeover_cursor_stack prep (slot_accWindow L (idx 12))
        (b.nextCursor_at_cpi hCpi (i := 12) (by
          have := b.hLen
          omega))
      change AccountView.nextCursor (b.slotPtr 12) s0 = .ok (b.slotPtr 13) s0 at current
      rw [feedEq, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)
    prep 13 countFit trailEq room0 hi0 (accWindows_of_slots slots) liquidate
  let full := mkCanonBundle (progId := progId) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (low : 13 ≤ j.val) (high : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact checked.2 j.val low high
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have trailLength : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
  have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat (by simpa only [txAccSpecs_length] using countFit) trailNd
  have path : TakeoverTrailPath s0 trail trails := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep
        (takeover_bundle_trail_path full hCpi 13 count.toNat (by simpa only [txAccSpecs_length] using countFit) trailNd)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  have lengthEq := congrArg ByteArray.size (takeover_stack_readback (idx 3) Pubkey.zero false cap prep).2
  simp only [readChainAcctFromSlot_size] at lengthEq
  have lengthWord := UInt64.toNat_inj.mp lengthEq
  change s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
    pre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) at lengthWord
  have marketLen : s0.readU64 (s0.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size := by
    rw [fields.2.1, marketEq, lengthWord]
    simpa only [marketEq] using marketSize
  have hKeySlot (j : Fin 13) : accKey s0 (b.slotPtr j.val) = b.key j := by
    have fit := L.fits (idx j)
    have abv := L.above (idx j)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have kOff : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 := by
      rw [slot, AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        change (L.slotPtr (idx j)).toNat + 8 < 2 ^ 64
        omega), h8]
    have rd := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr j.val))
      (s1 := s0) (s2 := pre) (by
        rw [kOff, slot]
        omega) fun x hx =>
      prep x (by
        unfold inSpan at hx
        simp only [stackOrRegion, or_false]
        change x.toNat < STACK_MEM_HI.toNat → False
        rw [kOff, slot] at hx
        omega)
    exact rd.trans ((b.sPreCpi_readPubkey hCpi _).trans (b.slot_info (nd j)).2.2.2.1)
  have dexNeMarket : accKey s0 (s0.readU64 (accs + 0)) ≠ accKey s0 (s0.readU64 (accs + 8)) := by
    rw [fields.1, fields.2.1, dexEq, marketEq]
    change accKey s0 (b.slotPtr (2 : Fin 13).val) ≠ accKey s0 (b.slotPtr (3 : Fin 13).val)
    rw [hKeySlot 2, hKeySlot 3]
    exact b.key_ne (by decide : (2 : Fin 13) ≠ 3) (nd 2) (nd 3)
  have env0 : CpiAgaveTxStrict progId L s0.cpiHandler := handler0 ▸ env
  have unlinked0 : s0.linkedCalleeProgs = [] := linked0.trans rfl
  obtain ⟨calls1, stack1, handler1, linked1⟩ := takeover_liquidate_calls env0 unlinked0 room0 hi0
    slots checked.1 trailLength path trailSlots marketLen dexNeMarket liquidate
  have low1 := stack1.1
  have high1 := stack1.2
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeRun
  have low2 := feeStack.1
  have high2 := feeStack.2
  have vaultSpan : SpanValid v.dataPtr PvOff.size := by
    rw [vEq]
    apply b.slot_dataSpanValid_of_eq (nd 0)
    have len : (b.sPreCpi hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      simpa only [TxSlotBundle.sPreCpi, vEq] using entry.size
    simpa using (b.sPreCpi_readU64 hCpi (b.slotPtr 0 + ABI.accDataLenOffset)).symm.trans len
  have vaultData : v.dataPtr = L.dataPtr (idx 0) := by
    rw [vEq]
    simpa only [OriginalSlotLayout.dataPtr, Fin.val_zero] using congrArg AccountView.dataPtr (slot 0)
  have finish_of (calls : TakeoverCalls L progId pre s3) (hi3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
    takeover_cpi_counter_commit_preserves bounds (idx 0) calls
      (by simpa only [vaultData] using takeover_finish_frame vaultSpan hi3 finish) inv
  rcases sweep with ⟨gained, accs7, u, sweepPrep, deposit⟩ | ⟨_, same⟩
  · obtain ⟨sweepFrame, sweepStack, sweepPointers⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config entry.dex pfl entry.auth fee entry.mint entry.dexVault
      entry.token s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have envU : CpiAgaveTxStrict progId L u.cpiHandler := by
      rw [sweepCfg.1, feeCfg.1, handler1]
      exact env0
    have unlinkedU : u.linkedCalleeProgs = [] := by
      rw [sweepCfg.2, feeCfg.2, linked1]
      exact unlinked0
    have sweepSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, u.readU64 (accs7 + k) = L.slotPtr i :=
      mem_slots_of_eqs sweepPointers fun x hx => inFixed x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp)
    obtain ⟨calls2, stack2, _, _⟩ := takeover_deposit_calls envU unlinkedU (by omega) (by omega)
      sweepSlots deposit
    have high3 := stack2.2
    exact finish_of
      (.seq (.stack prep) (.seq calls1 (.seq (.stack feeFrame) (.seq (.stack sweepFrame) calls2))))
      (by omega)
  · subst s3
    exact finish_of (.seq (.stack prep) (.seq calls1 (.stack feeFrame))) (by omega)
/-- Opcode four preserves the exact receipt enumeration and dead shares, including CPI rollback. -/
theorem vault_compiled_takeover_liq_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 4) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact takeover_handler_commit_preserves bounds env (vault_dispatch_takeover_run parsed read run) inv
/-- Every vault opcode other than deposit, withdrawal and the Op 9 permissionless settle (a withdrawal,
    Issue #194) preserves the exact committed share ledger. -/
theorem vault_compiled_nonliquidity_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 9)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_nonliquidity_preserves_of_takeover bounds env.1
    (fun _ run => takeover_handler_commit_preserves bounds env run inv) opcode inv
/-- Two per-call growth allowances can exceed the portfolio's original slot capacity. -/
theorem takeover_portfolio_repeated_growth_exceeds_original_capacity :
    cpiWritebackDataLen PflOff.size (PflOff.size + MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + MAX_PERMITTED_DATA_INCREASE ∧ cpiWritebackDataLen (PflOff.size + MAX_PERMITTED_DATA_INCREASE)
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE) = PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE ∧
    PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE).toNat := by
  decide
end Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit."
