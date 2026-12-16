import Percolator.Verify.AbstractShareLedgerInsWithdrawC
namespace Percolator.Verify.AbstractShareLedgerInsWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open MathSpecs LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)
private theorem withdraw_success_preserves {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers instruction) (env : CpiAgaveStrict pid hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction pid hCpi) = .ok () t)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers t) ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c (commitTx c metas signers t) keys tracked target receiptKey
          (byteArrayReadU64 instruction 1).toNat := by
  generalize initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 1000 := by
    rw [← initialEq]
    exact ⟨by
      change 1000 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict pid initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  have same := ins_peek_readonly peek
  subst u
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := AbstractInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  let a : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have admission : InsLiquidityAdmission a ACC_MEM_LO initial :=
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
     by simp only [a, List.forall_mem_cons]
        exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
          hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
          hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩,
     hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admissionTx
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (initialHeader i)
  have programInitial : readPubkey initial a.program = pid := by
    rw [eprogram, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = pid
    exact serializeTx_progId_eq c metas signers instruction pid bounds
  have hdr0 := hdr 0
  have hdr1 := hdr 1
  simp only [Fin.val_zero, Fin.val_one] at hdr0 hdr1
  have poolOwner : (b.acct 0).owner = pid := hdr0.2.1.symm.trans (by rw [← epool, admission.poolOwner, programInitial])
  have recOwner : (b.acct 1).owner = pid := by
    have owner : accOwner initial a.receipt = readPubkey initial a.program := hreq_11
    rw [erec, hdr1.2.1, programInitial] at owner
    exact owner
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have bound := UInt64.le_iff_toNat_le.mp admission.poolSize
    rwa [epool, hdr0.2.2.1, bundle_acct_size_toNat b (nd 0)] at bound
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have length : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = InsRecOff.size := by
      rw [← erec]
      exact hreq_12
    rw [hdr1.2.2.1] at length
    exact (bundle_acct_size_toNat b (nd 1)).symm.trans (congrArg UInt64.toNat length)
  have recFits := Nat.le_of_eq recSize.symm
  have layout := deposit_bundle_layout b nd epool erec eowner poolSize recFits
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact hdr0.1
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  obtain ⟨cool, coolFrame, coolStep, coolCfg, _, run⟩ := withdrawCooldown (by
    have := room.1
    omega) run
  svm_symexec run using [exitCapOfRun]
  replace run := readLiveCash run
  svm_symexec run using [commitExitQueue_step]
  have effectFrame : MemStackOr initial cool₆ (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) := by
    have frame : MemStackOr initial cool₆ (fun x => inSpan pool.dataPtr InsPoolOff.size x ∨
        inSpan (AccountView.dataPtr receipt) InsRecOff.size x) := by svm_pres_close
    simpa only [← epoolData, ← erecData, a] using frame
  have dirty : MemStackOr b.sPre cool₆ (b.inDirtyDataSlots [0, 1]) := fun x out =>
    (effectFrame x (fun hit => out (hit.imp id (fun h => h.elim
      (fun h0 => ⟨0, by simp, nd 0, h0.1, Nat.lt_of_lt_of_le h0.2
        (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩)
      (fun h1 => ⟨1, by simp, nd 1, h1.1, Nat.lt_of_lt_of_le h1.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩))))).trans
      (congrFun initialMem x)
  have headers (i : Fin 10) (canon : b.nonDup i = true) := b.hdr_unchanged_of_inDirtyDataSlots dirty canon
  have beforeFrame := ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem effectFrame
  have suffixRoom : MathSpecs.StackRoom cool₆ 849 :=
    ⟨by have := room.1
        have := coolStep.1
        have := hstack.1
        omega, Nat.le_trans hstack.2 (Nat.le_trans coolStep.2 room.2)⟩
  have cfg : CfgEq initial cool₆ :=
    ⟨by rw [hcommitExitQueue, hcool₅, hcool₄, hcool₃]
        exact (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans (hexitCapLimit.1.trans coolCfg.1),
     by rw [hcommitExitQueue_1, hcool₅, hcool₄, hcool₃]
        exact (withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans (hexitCapLimit.2.trans coolCfg.2)⟩
  let payout := if livePayout ≤ capLimit then livePayout else capLimit
  let cash := if
      (decide (readPubkey cool₁ (AccountView.ownerPtr mkt) = readPubkey cool₁ (AccountView.keyPtr percProg)) &&
        decide (cool₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        cool₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        cool₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
          cool₁.readU64 (pool.dataPtr + InsPoolOff.marketId)) then
      cool₁.readU64 (AccountView.dataPtr mkt + poolCashOff kind) else 0
  have grouped : (WithdrawSuffix a kind payout >>= fun _ =>
      log64 EVT_INS_WITHDRAW (initial.readU64 (ix.ptr + 1)) payout
        (initial.readU64 (pool.dataPtr + InsPoolOff.totalShares) - initial.readU64 (ix.ptr + 1)) cash)
      cool₆ = .ok () t := by
    unfold WithdrawSuffix
    by_cases hp : payout > 0
    · simpa only [a, payout, cash, hp, ite_true, bind_assoc] using run
    · simpa only [a, payout, cash, hp, ite_false, pure_bind] using run
  obtain ⟨⟨⟩, final, suffix, logged⟩ := (bind_ok_iff ..).mp grouped
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  rw [deposit_commit_mem c metas signers loggedMem]
  obtain ⟨readback, poolRead, recRead, poolFrame, identity, owned⟩ :=
    withdraw_suffix_effect (pool := tracked) b nd epool erec edex emarket etoken emint evault etokProg ecore
      suffixRoom (cfg.1 ▸ initialEnv) (cfg.2.trans initialLinked) headers beforeFrame dirty
      (writable 0 (epool ▸ admission.poolWritable)) (writable 1 (erec ▸ admission.receiptWritable))
      poolOwner recOwner poolSize recFits suffix
  obtain ⟨oldDelay, oldPending, totalField, sharesField, delayField, magicEq, bindingEq,
    poolMagicEq, queueField⟩ := withdraw_field_readbacks layout.poolSpan layout.receiptSpan layout.separate
      room.2 coolFrame (coolFrame.trans_false_left (hF₁.trans_false_left hF₂))
      hcool₃ hcool₄ hcool₅ hF₆ (hcommitExitQueue_2 layout.receiptSpan)
  have queueCovered : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      (initial.readU64 (ix.ptr + 1)).toNat ≤
        (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat := fun nz => by
    have pos : 0 < (cool.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat := by
      rw [oldDelay, epoolData]
      exact Nat.pos_of_ne_zero (fun eq => nz (UInt64.toNat_inj.mp eq))
    have bound := (hexitCapLimit_2 layout.receiptSpan pos).2.1
    rwa [oldPending, erecData] at bound
  apply withdraw_bind_accounting (a := a) b bounds initialEq admission
  apply withdraw_ledger_commit b nd initialMem poolOwner recOwner poolSize recSize
    (by simpa only [← erecData] using hreq_13)
    (by simpa only [← erecData] using hreq_14.trans keyPool)
    (burn := initial.readU64 (ix.ptr + 1))
  · simpa only [← erecData] using hreq_18
  · simpa only [← erecData, ← epoolData] using hreq_17
  · simpa only [← epoolData] using totalField
  · simpa only [← erecData] using sharesField
  · simpa only [← erecData, ← epoolData] using queueField
  · exact queueCovered
  · simpa only [← epoolData] using delayField
  · simpa only [← erecData] using magicEq.trans hreq_13
  · simpa only [← erecData] using bindingEq.trans (hreq_14.trans keyPool)
  · simpa only [← epoolData] using poolMagicEq.trans hreq_6
  · exact readback
  · exact poolRead
  · exact recRead
  · exact poolFrame
  · exact identity
  · exact owned
  · exact inv
/-- Compiled opcode 2 preserves exact dead shares for both pool kinds, with or without a Core CPI.
The queue delay selects instant or queued burns, and failed handlers roll the transaction back. -/
theorem ins_compiled_withdraw_accounting {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
      | .err _ _ => insPendingSum
          (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys = insPendingSum c keys
      | .ok _ _ =>
        let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
        let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
        (metas[0]?).map TxAccMeta.key = some target ∧
          (metas[1]?).map TxAccMeta.key = some receiptKey ∧
          InsWithdrawPending c
            (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
            keys pool target receiptKey (byteArrayReadU64 ix 1).toNat) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact ⟨inv, rfl⟩
  | ok _ _ =>
    exact withdraw_success_preserves bounds env (withdraw_dispatch_step bounds nonempty opcode dispatched) inv
/-- Withdrawal preserves the exact dead amount and complete ledger. -/
theorem ins_compiled_withdraw_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  (ins_compiled_withdraw_accounting bounds env nonempty opcode inv).1
/-- Every compiled dispatch preserves complete receipt enumeration, exact supply and queue coverage.
Only the first deposit can change the reserved dead-share amount. -/
theorem ins_compiled_dispatch_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c) : ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  by_cases short : ix.size = 0
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨keys, dead, inv, Or.inr rfl⟩
  have nonempty : 0 < ix.size := by omega
  by_cases deposit : byteArrayRead ix 0 = 1
  · obtain ⟨ks, d, ledger, fixed, _⟩ :=
      Percolator.Verify.AbstractShareLedgerInsDeposit.ins_compiled_deposit_preserves bounds env nonempty deposit inv
    exact ⟨ks, d, ledger, fixed⟩
  by_cases withdraw : byteArrayRead ix 0 = 2
  · exact ⟨keys, dead, ins_compiled_withdraw_preserves bounds env nonempty withdraw inv, Or.inr rfl⟩
  obtain ⟨keys', ledger⟩ := ins_compiled_nonliquidity_preserves bounds env (Or.inr ⟨deposit, withdraw⟩) inv
  exact ⟨keys', dead, ledger, Or.inr rfl⟩
/-- Inductive preservation across compiled dispatch, slot ticks and external non-module transactions.
`ins_compiled_trace_state_changing_witness` below exhibits a compiled trace that changes supply. -/
theorem ins_compiled_trace_preserves_shareLedgerInv {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | snoc _ step ih =>
    rename_i middleChain finalChain prior
    obtain ⟨middleKeys, middleDead, middle, fixed⟩ := ih
    have next : ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' finalChain ∧
        (middleDead = 0 ∨ dead' = middleDead) := by
      cases step with
      | execute metas signers ix hCpi bounds env _ =>
        exact ins_compiled_dispatch_preserves bounds env middle
      | external _ different _ _ _ run =>
        exact ⟨middleKeys, middleDead, ins_external_preserves different run middle, Or.inr rfl⟩
      | frame accounts =>
        exact ⟨middleKeys, middleDead, ins_frame_preserves accounts middle, Or.inr rfl⟩
    obtain ⟨finalKeys, finalDead, final, nextFixed⟩ := next
    exact ⟨finalKeys, finalDead, final, fixed.elim Or.inl (fun h => h ▸ nextFixed)⟩
/-- Every post-bootstrap compiled transaction preserves the exact reserved dead amount. -/
theorem ins_compiled_dispatch_dead_immutable {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c) (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have nonzero : dead ≠ 0 := bootstrapped.elim id fun ht => by
    rcases inv.phase with virgin | reserved
    · exact False.elim (ht virgin.2)
    · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
      omega
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_dispatch_preserves bounds env inv
  exact ⟨ks, (fixed.resolve_left nonzero) ▸ ledger⟩
/-- Any post-ledger of a post-bootstrap dispatch has precisely the same dead amount. -/
theorem ins_compiled_dispatch_exact_dead {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (inv : InsShareLedgerInv progId pool keys dead c) (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0)
    (after : InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)) : dead' = dead :=
  let ⟨_, ledger⟩ := ins_compiled_dispatch_dead_immutable bounds env inv bootstrapped
  ledger.dead_unique_keys after
end Percolator.Verify.AbstractShareLedgerInsWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsWithdraw."
