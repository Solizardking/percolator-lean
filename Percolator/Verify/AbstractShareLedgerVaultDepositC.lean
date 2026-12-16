import Percolator.Verify.AbstractShareLedgerVaultDepositB
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
/-- Decoding the compiled handler reaches the actual initialization and pricing suffix. -/
theorem deposit_handler_split {input : Ptr} {s t : SvmState} (run : handleDepositVault input s = .ok () t) :
    ∃ a, DepositAdmission a input s ∧
      depositBody a (s.readU64 (a.ix.ptr + 1)) (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t := by
  unfold handleDepositVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  refine ⟨⟨n, vault, receipt, depositor, depositorTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    ix, progId⟩, ?_, ?_⟩
  · refine ⟨hparse, ?_, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.le_iff_toNat_le.mp hreq.1
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    all_goals assumption
  · exact run
theorem deposit_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) := fun _ _ => ⟨by
    unfold OracleAdapter.scaleU64ToE6
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) := fun _ _ => ⟨by
    unfold OracleAdapter.scaleU64ToE6Ceil
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.divU128By64
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.divU128By64Ceil
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.scaleU128ToE6
    exact SvmPeel.PureOp.pureM⟩
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_
def DepositCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
theorem deposit_mul_step {β : Type} {f : UInt64 → SolanaM β} {r : β} {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d).preserves_cfg head, tail⟩
/-- One live market/feed validation uses only arithmetic scratch on the stack. -/
theorem deposit_pair_stack {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨deposit_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup]
  all_goals
    first
    | exact ⟨hframe, hstack⟩
    | subst t
      exact ⟨.refl _ _, .refl _ _⟩
private theorem deposit_pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_pair_stack room hi head
  exact ⟨u, head, effect.1, effect.2, tail⟩
/-- Every market/feed pair frames all account memory, including vault and receipt queues. -/
theorem deposit_pairs_stack {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : rem.toNat * 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (rem.toNat * 8) := by
  by_cases active : rem > 0
  · have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp active
    have next : (rem - 1).toNat = rem.toNat - 1 := u64_sub_toNat_noWrap (by
      change 1 ≤ rem.toNat
      exact pos)
    unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte] at run
    svm_symexec run using [deposit_pair_step]
    have tail := deposit_pairs_stack (s := s₁) (by
        rw [next]
        have := hstack.1
        omega) (Nat.le_trans hstack.2 hi) run
    have lo := tail.2.1
    rw [next] at lo
    exact ⟨hframe.trans_same tail.1, by
      have := hstack.1
      have := hstack.2
      omega, Nat.le_trans tail.2.2 hstack.2⟩
  · unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte, pure_ok_iff] at run
    rcases run with ⟨_, rfl⟩
    exact ⟨.refl _ _, .refl _ _⟩
termination_by rem.toNat
decreasing_by omega
theorem deposit_initialize_frame {a : DepositAccounts} {priced initialized : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size) (receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32) (_ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (run : (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr PvRecOff.magic MAGIC_PVREC
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr) VErr.vaultMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized) : MemStackOr priced initialized (inSpan a.receipt.dataPtr PvRecOff.size) ∧
      initialized.stackSp = priced.stackSp ∧ initialized.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.shares)) ∧
      initialized.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      initialized.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey initialized (a.receipt.dataPtr + PvRecOff.vault) = accKey priced a.vault ∧
      initialized.cpiHandler = priced.cpiHandler := by
  split at run
  · rename_i fresh
    svm_symexec run
    have zero := zeroWords_span receiptSpan (by decide) (by assumption)
    have zeroHandler := zeroWords_cpiPres a.receipt.dataPtr 0 (PvRecOff.size >>> 3) priced () _ (by assumption)
    refine ⟨by svm_pres_close, by svm_pres_close, ?_, ?_, by svm_pres_close, by svm_pres_close,
      Eq.trans (by svm_pres_close) zeroHandler⟩
    · simp only [fresh, ite_true]
      rw [← readU64_zero_of_span receiptSpan (off := PvRecOff.shares) (by decide) zero.1]
      svm_pres_close
    · simp only [fresh, ite_true]
      rw [← readU64_zero_of_span receiptSpan (off := PvRecOff.pendingWithdrawShares) (by decide) zero.1]
      svm_pres_close
  · rename_i old
    svm_symexec run
    subst initialized
    exact ⟨MemStackOr.refl _ _, rfl, by simp [old], by simp [old], hreq, hreq_1, rfl⟩
theorem deposit_skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s r t run
  induction cur, rem using pvSkipAccounts.induct generalizing s r t with
  | case1 cur rem hp ih =>
    rw [pvSkipAccounts] at run
    svm_symexec run
    exact ih nxt s r t run
  | case2 cur rem hp =>
    rw [pvSkipAccounts] at run
    svm_symexec run
    exact hpost
/-- The open-vault spot gate frames all account bytes, for the serialized account-count bound. -/
theorem deposit_spot_stack {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState} {isWithdraw : Bool}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (mCtx + 16)).toNat ≤ 255)
    (run : pvCheckDepositSpotAligned vData pfl perc mCtx isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2080 := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  · have effect := deposit_pairs_stack (s := s₂) (rem := s.readU64 (mCtx + 16))
      (by
        have := hstack.1
        omega) (Nat.le_trans hstack.2 hi) run
    have pairFrame := effect.1
    have lo := effect.2.1
    exact ⟨by svm_pres_close, by
      have := hstack.1
      omega, Nat.le_trans effect.2.2 hstack.2⟩
  · subst t
    exact ⟨.refl _ _, .refl _ _⟩
/-- Atomic rollback preserves the complete ledger and exact aggregate pending shares. -/
theorem vault_compiled_deposit_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (handler : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧ vaultTotalPendingShares
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
  exact ⟨inv, rfl⟩
/-- Exact pending sums and the two ledger equations force the stored aggregate to stay unchanged. -/
theorem deposit_total_pending_exact {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (pendingSum : vaultPendingSum post keys' = vaultPendingSum c keys) :
    vaultTotalPendingShares post vault = vaultTotalPendingShares c vault := by
  rw [after.totalPendingShares_eq, pendingSum, inv.totalPendingShares_eq]
structure DepositLayout (a : DepositAccounts) : Prop where
  poolSpan : SpanValid a.vault.dataPtr PvOff.size
  receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size
  separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  poolKey : SpanValid a.vault.keyPtr 32
  ownerKey : SpanValid a.depositor.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32
structure DepositSlots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  nd : ∀ i, b.nonDup i = true
  pool : a.vault = b.slotPtr 0
  receipt : a.receipt = b.slotPtr 1
  owner : a.depositor = b.slotPtr 2
  token : a.depositorTok = b.slotPtr 3
  dex : a.dex = b.slotPtr 4
  pfl : a.vaultPfl = b.slotPtr 5
  mint : a.mint = b.slotPtr 6
  vault : a.dexVault = b.slotPtr 7
  tokProg : a.tokProg = b.slotPtr 8
  core : a.percProg = b.slotPtr 9
  program : a.progId = b.progIdPtr
theorem deposit_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : DepositAccounts} (pool : a.vault = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.depositor = b.slotPtr 2) (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) : DepositLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := PvOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := PvRecOff.size) (nd 1)
    (Nat.le_trans recSize (Nat.le_add_right _ _))
  have key (i : Fin 10) : FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i)
      (by
          change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
          omega)
  exact ⟨pool ▸ FrameAuto.slot_spanValid p (nd 0), rec ▸ FrameAuto.slot_spanValid r (nd 1),
    pool ▸ rec ▸ FrameAuto.slots_disjoint p r (by decide) (nd 0) (nd 1),
    pool ▸ FrameAuto.slot_spanValid (key 0) (nd 0), owner ▸ FrameAuto.slot_spanValid (key 2) (nd 2),
    rec ▸ pool ▸ FrameAuto.slots_disjoint r (key 0) (by decide) (nd 1) (nd 0),
    rec ▸ owner ▸ FrameAuto.slots_disjoint r (key 2) (by decide) (nd 1) (nd 2)⟩
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
