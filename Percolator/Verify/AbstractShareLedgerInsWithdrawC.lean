import Percolator.Verify.AbstractShareLedgerInsWithdrawB
namespace Percolator.Verify.AbstractShareLedgerInsWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open MathSpecs LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)
private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  let ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  ⟨w, ⟨SvmMetaPres.getClockSlot.cpiHandler hw, withdraw_getClock_linked room hw⟩, hF, hS, hn⟩
theorem exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock]
  · refine ⟨_, _, hframe, hstack, ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot.1,
      (withdraw_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans hgetClockSlot.2⟩,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
theorem readLiveCash {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h ⊢
    exact h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
theorem withdrawCooldown {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok () s' := by
  svm_symexec +split h using [ins_clock]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩
theorem ins_peek_readonly {input : Ptr} {s t : SvmState} {kind : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok kind t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl
theorem withdraw_ledger_commit {pid tracked : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    (b : TxSlotBundle c metas signers instruction pid 10)
    {initial written final : SvmState} {keys : List Pubkey} {dead : Nat} {burn : UInt64} (nd : ∀ i, b.nonDup i = true)
    (initialMem : initial.mem = (serializeTx c metas signers instruction pid).mem)
    (poolOwner : (b.acct 0).owner = pid) (recOwner : (b.acct 1).owner = pid)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recSize : (b.acct 1).data.size = InsRecOff.size.toNat)
    (receiptMagic : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (receiptBinding : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (burnCovered : burn ≤ initial.readU64 (b.dataPtr 1 + InsRecOff.shares))
    (receiptCovered : initial.readU64 (b.dataPtr 1 + InsRecOff.shares) ≤
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares))
    (totalField : written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) - burn)
    (sharesField : written.readU64 (b.dataPtr 1 + InsRecOff.shares) =
      initial.readU64 (b.dataPtr 1 + InsRecOff.shares) - burn)
    (queueField : written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
      if initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 then
        initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) - burn
      else initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares))
    (queueCovered : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) ≠ 0 →
      burn.toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat)
    (delayField : written.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
      initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots))
    (magicField : written.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT)
    (bindingField : readPubkey written (b.dataPtr 1 + InsRecOff.pool) = b.key 0)
    (poolMagicField : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL)
    (readback : DepositReadback b written final)
    (poolRead : TxCommitFrame.SlotReadback b final 0) (recRead : TxCommitFrame.SlotReadback b final 1)
    (poolFrame : AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size))
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound pid tracked (commitTx c metas signers final) k ↔ InsRecBound pid tracked c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = pid →
      ∃ a', (commitTx c metas signers final).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (inv : InsShareLedgerInv pid tracked keys dead c) :
    InsShareLedgerInv pid tracked keys dead (commitTx c metas signers final) ∧
      InsWithdrawPending c (commitTx c metas signers final) keys tracked (b.key 0) (b.key 1) burn.toNat := by
  have recFits := Nat.le_of_eq recSize.symm
  have magicRead := bundle_readU32 b initialMem 1 (by decide) (nd 1) InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have bindingRead :=
    bundle_readPubkey b initialMem 1 (by decide) (nd 1) InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have sharesRead :=
    bundle_readU64 b initialMem 1 (by decide) (nd 1) InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have pendingRead := bundle_readU64 b initialMem 1 (by decide) (nd 1) InsRecOff.pendingWithdrawShares
    (Nat.le_trans (by decide) recFits)
  have totalRead :=
    bundle_readU64 b initialMem 0 (by decide) (nd 0) InsPoolOff.totalShares (Nat.le_trans (by decide) poolSize)
  have delayRead := bundle_readU64 b initialMem 0 (by decide) (nd 0) InsPoolOff.withdrawDelaySlots
    (Nat.le_trans (by decide) poolSize)
  have oldLookup := SlotFrameAuto.present_of_data_size_pos (c := c) (k := b.key 1) (by
    change 0 < (b.acct 1).data.size
    rw [recSize]
    decide)
  have oldReceipt : InsRecBound pid (b.key 0) c (b.key 1) :=
    ⟨b.acct 1, oldLookup, recOwner, recSize, magicRead.symm.trans receiptMagic, bindingRead.symm.trans receiptBinding⟩
  have covered : burn.toNat ≤ insSharesOf c (b.key 1) := by
    have bound := UInt64.le_iff_toNat_le.mp burnCovered
    rwa [show initial.readU64 (b.dataPtr 1 + InsRecOff.shares) =
      byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat from sharesRead] at bound
  have totalWritten : (written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat =
      insTotalShares c (b.key 0) - burn.toNat := by
    rw [totalField, u64_sub_toNat_noWrap
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp burnCovered) (UInt64.le_iff_toNat_le.mp receiptCovered)), totalRead]
    rfl
  have sharesWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat =
      insSharesOf c (b.key 1) - burn.toNat := by
    rw [sharesField, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp burnCovered), sharesRead]
    rfl
  have pendingWritten : (written.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat =
      if insDelayOf c (b.key 0) = 0 then insPendingOf c (b.key 1)
      else insPendingOf c (b.key 1) - burn.toNat := by
    rw [queueField, pending_toNat_sub queueCovered]
    rw [show insDelayOf c (b.key 0) =
      (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat from by
        rw [delayRead]
        rfl]
    rw [pendingRead]
    rfl
  have poolPostMagic : byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_INS_POOL := by
    rw [poolRead.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) poolSize) (by
        have := poolRead.span_valid.2
        omega)]
    exact (poolFrame.readU32 (b.slot_spanValid (nd 0)).1 (off := InsPoolOff.magic) (by
      rw [bundle_acct_size_toNat b (nd 0)]
      exact Nat.le_trans (by decide) poolSize)).symm.trans poolMagicField
  obtain ⟨totalPost, sharesPost, pendingPost, magicPost, bindingPost, delayPost⟩ := readback
  refine ins_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1) (burn := burn.toNat) inv
    poolSize (poolRead.data_size_eq ▸ poolSize) (fun trackedEq => by
      obtain ⟨oldPool, lookup, _, size, _⟩ := inv.poolLive
      have account : b.acct 0 = oldPool := by
        change c.acctOrEmpty (b.key 0) = oldPool
        rw [trackedEq, AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
      exact ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
        poolRead.data_size_eq.trans (congrArg (fun a => a.data.size) account |>.trans size), poolPostMagic⟩)
    recSize oldReceipt ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize,
      magicPost.trans magicField, bindingPost.trans bindingField⟩
    identity owned covered (totalPost.trans totalWritten) (sharesPost.trans sharesWritten)
    (pendingPost.trans pendingWritten) (fun nz => by
      have bound := queueCovered (fun eq => nz (by
        rw [show insDelayOf c (b.key 0) =
          (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat from
          (congrArg UInt64.toNat delayRead).symm, eq]
        rfl))
      rwa [show initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
        byteArrayReadU64 (b.acct 1).data InsRecOff.pendingWithdrawShares.toNat from pendingRead] at bound)
    (delayPost.trans (by
      rw [delayField]
      exact congrArg UInt64.toNat delayRead))
theorem withdraw_field_readbacks {s cool priced s₃ s₄ s₅ written : SvmState} {p r : Ptr} {burn minimum : UInt64}
    (poolSpan : SpanValid p InsPoolOff.size) (recSpan : SpanValid r InsRecOff.size)
    (separate : spansDisjoint p InsPoolOff.size r InsRecOff.size) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (preCool : SymExec.SymFrame (fun _ => False) s cool)
    (prePrice : SymExec.SymFrame (fun _ => False) s priced)
    (storeShares : s₃ = priced.writeU64 (r + InsRecOff.shares) (s.readU64 (r + InsRecOff.shares) - burn))
    (storeMinimum : s₄ = s₃.writeU64 (r + InsRecOff.minShares) minimum)
    (storeTotal : s₅ = s₄.writeU64 (p + InsPoolOff.totalShares) (s.readU64 (p + InsPoolOff.totalShares) - burn))
    (queueFrame : SymExec.SymFrame (SymExec.WSpan (r + InsRecOff.pendingWithdrawShares) 40) s₅ written)
    (pending : written.readU64 (r + InsRecOff.pendingWithdrawShares) =
      if cool.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then
        s₅.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
      else s₅.readU64 (r + InsRecOff.pendingWithdrawShares)) :
    cool.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      cool.readU64 (r + InsRecOff.pendingWithdrawShares) = s.readU64 (r + InsRecOff.pendingWithdrawShares) ∧
      written.readU64 (p + InsPoolOff.totalShares) = s.readU64 (p + InsPoolOff.totalShares) - burn ∧
      written.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) - burn ∧
      written.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) ∧
      written.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey written (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      written.readU32 (p + InsPoolOff.magic) = s.readU32 (p + InsPoolOff.magic) ∧
      written.readU64 (r + InsRecOff.pendingWithdrawShares) =
        if s.readU64 (p + InsPoolOff.withdrawDelaySlots) > 0 then s.readU64 (r + InsRecOff.pendingWithdrawShares) - burn
        else s.readU64 (r + InsRecOff.pendingWithdrawShares) := by
  have oldDelay : cool.readU64 (p + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  have oldPending : cool.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  have beforePending : s₅.readU64 (r + InsRecOff.pendingWithdrawShares) =
      s.readU64 (r + InsRecOff.pendingWithdrawShares) := by svm_pres_close
  exact ⟨oldDelay, oldPending, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by simpa only [oldDelay, beforePending] using pending⟩
theorem withdraw_bind_accounting {pid tracked : Pubkey} {c post : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {initial : SvmState} {a : InsLiquidityAccounts}
    {keys : List Pubkey} {dead : Nat} (b : TxSlotBundle c metas signers instruction pid 10)
    (bounds : AgaveTxBounds c metas signers instruction)
    (initialEq : serializeTxWithCpi c metas signers instruction pid hCpi = initial)
    (admission : InsLiquidityAdmission a ACC_MEM_LO initial) (ledger : InsShareLedgerInv pid tracked keys dead post ∧
      InsWithdrawPending c post keys tracked (b.key 0) (b.key 1) (initial.readU64 (a.ix.ptr + 1)).toNat) :
    InsShareLedgerInv pid tracked keys dead post ∧
      let target := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some target ∧
        (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        InsWithdrawPending c post keys tracked target receiptKey (byteArrayReadU64 instruction 1).toNat := by
  have metaKey (i : Nat) (hi : i < 10) : (metas[i]?).map TxAccMeta.key = some (b.key ⟨i, hi⟩) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (by
      have := b.hLen
      omega)]
    rfl
  have decoded : initial.readU64 (a.ix.ptr + 1) = byteArrayReadU64 instruction 1 := by
    subst initial
    have parsedEq := (SvmStep.ok.inj ((serializeTxWithCpi_valid_input_of_bounds c metas signers
      instruction pid hCpi bounds).parseIxOnly_valid.symm.trans admission.parsed.1)).1
    have sliceEq := congrArg (fun r => r.2.2.1) parsedEq
    change _ = a.ix at sliceEq
    have fits := admission.parsed.2.2.1
    rw [← sliceEq] at fits ⊢
    change 9 ≤ (UInt64.ofNat instruction.size).toNat at fits
    rw [UInt64.toNat_ofNat'] at fits
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (Nat.le_trans fits (Nat.mod_le _ _))
  refine ⟨ledger.1, ?_⟩
  dsimp only
  have targetMeta : (metas[0]?).map TxAccMeta.key = some (b.key 0) := metaKey 0 (by decide)
  have recMeta : (metas[1]?).map TxAccMeta.key = some (b.key 1) := metaKey 1 (by decide)
  rw [targetMeta, recMeta]
  exact ⟨rfl, rfl, by simpa only [Option.getD, decoded] using ledger.2⟩
end Percolator.Verify.AbstractShareLedgerInsWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsWithdraw."
