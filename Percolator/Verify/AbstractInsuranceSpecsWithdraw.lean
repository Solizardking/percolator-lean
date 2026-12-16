import Percolator.Verify.AbstractInsuranceSpecsDeposit
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
open TypedModuleMathAndIns
set_option hygiene false in
scoped macro "withdrawGate% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       (0 < withdrawPayoutNat s pool receipt mkt ix cashOff → SplTokenSpecs.accCallerWritable s mkt = true) →
       ∃ payout : UInt64, $rest))
theorem Kit.withdrawalRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)) ∧
    (withdrawGate% let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F' := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S' := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout) ∧
       (burn < S → (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       WithdrawConsumeBody s s' receipt ix)) ∧
    (withdrawGate% let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       payout.toNat = withdrawPayoutNat s pool receipt mkt ix cashOff ∧ payout.toNat ≤ I ∧ I' = I - payout.toNat ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout)) := by
  subst cashOff op tag contract
  replace h := runOfPoolKind (g := handleWithdrawK) hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, hCpA, hCt, hCdOk, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨⟨n, pool, receipt, owner, ix, progId, hparse, hcursor, hcursor_1, hreq_3, fun hPM hRM hD => ?_⟩, ?_⟩
  · have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
    have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_3
    obtain ⟨-, hLe, hSl, -⟩ := hexitCapLimit_3 hvR hD
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16, hLe, hFA.slotEq ▸ hSl⟩
  replace h := peel_optLoadBool h
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  have pre := stackOnly_of_memEqOutside hM1
  svm_symexec h using [commitExitFrame]
  generalize hp : (if livePayout ≤ capLimit then livePayout else capLimit) = payout at h
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  have tailAll (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hLk : s.linkedCalleeProgs = [])
      (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k)) :
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (AccountView.dataPtr receipt + roff) = sA₆.readU64 (AccountView.dataPtr receipt + roff)) ∧
      ((0 < payout.toNat → SplTokenSpecs.accCallerWritable s mkt = true) →
        debit.effects s sA₆ s' pool receipt mkt (poolCashOff k) payout ∧
        (0 < payout.toNat →
          PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout)) := by
    obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
    have hF : MemStackOr s sA₆ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    have ⟨hlo, hhi⟩ : StackRoom sA₆ 793 := (hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩
    have hPv : sA₆.callerSlotPrivileges = s.callerSlotPrivileges := by
      have a := hcommitExitQueue
      have b := hexitCapLimit
      have c := hCpA
      simp only [CfgEq] at a b c
      simp only [a, b, c, hsA₅, hsA₄, hsA₃, writeU64_priv, PrivPres.mulDiv64 _ _ _ _ _ _ hmulDiv]
    svm_symexec +split h using [peel_accs7_alloc]
    · obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
      svm_symexec h
      simp only [CfgEq] at hstackAlloc_1 hcommitExitQueue hexitCapLimit hCpA
      obtain ⟨effects, receiptEq, signed⟩ := signedWithdrawal
        (by simp only [hstackAlloc_1, hcommitExitQueue, hsA₅, hsA₄, hsA₃, writeU64_link, hexitCapLimit, hCpA,
          LinkPres.mulDiv _ _ _ _ _ _ hmulDiv, hLk]) hL
        (fun x hx => (hstackAlloc_2 x (fun h => hx (Or.inl h))).trans (hF x hx)) (by omega) (by omega)
        (by simp only [hstackAlloc_1, hcommitExitQueue, hsA₅, hsA₄, hsA₃, writeU64_cpi, hexitCapLimit, hCpA,
          (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2]) (hstackAlloc_1.2.2.trans hPv) hstackAlloc_3
        hMktOwn hMktLen hCore hCpi
      have logEq := readsOfMemEq hlog_1
      have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
        ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho) hstackAlloc_2))
      refine ⟨receiptKept, fun wrt => ?_⟩
      obtain ⟨allowed, cash, front, status, shares, -⟩ := effects (wrt (UInt64.lt_iff_toNat_lt.mp hc))
      exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
        ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hstackAlloc_2)),
        receiptKept⟩, fun _ => signed⟩
    · have zero : payout = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp hc)
      have market := (withdrawLayoutAfterWrites hL hF hPv).2.2.2.1
      have logEq := readsOfMemEq hlog_1
      exact ⟨fun _ _ => (logEq _).1, fun _ => ⟨⟨zero ▸ Nat.zero_le _,
        by rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
          ← market.readU64 hvM (poolCashOff_fit k)], ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
        ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩,
        by simp [zero]⟩⟩
  refine ⟨?bind, ?live, ?consume, ?exact⟩
  all_goals refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    ?_⟩
  case' live | exact => refine ⟨UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, ?_⟩
  all_goals refine ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    ?_⟩
  case bind => exact hreq_9
  case' live | exact => refine ⟨hreq_3, hreq_4, hreq_6, hreq_7, hreq_9, hreq_11, hreq_13, hreq_14, hreq_15, ?_⟩
  all_goals intro hMktOwn hMktLen hMktMag
  case' live | exact => intro hMktId
  all_goals intro hL hLk hCore
  all_goals obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  all_goals obtain ⟨receiptEq, tail⟩ := tailAll hMktOwn hMktLen hL hLk hCore
  all_goals simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_2 hexitCapLimit_3 hCdOk
  all_goals have hD5 := hL.poolRecDisj
  case' live | exact =>
    have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hL.mktMem (by decide))
    have ph := stackOnly_preserves_hdr pre hL.percMem
    rw [ite_eq_left ⟨⟨⟨mh.owner.trans (hMktOwn.trans ph.key.symm), mh.dataLen ▸ UInt64.le_iff_toNat_le.mpr hMktLen⟩,
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩,
      by rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide), hMktId]⟩,
      stackWord hvM hM1 (poolCashOff_fit k)] at hmulDiv_2
    have hPay : payout.toNat = withdrawPayoutNat s pool receipt mkt ix (poolCashOff k) := by
      simp only [withdrawPayoutNat]
      split
      · rename_i hd
        exact (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp hd)))).trans hmulDiv_2
      · rename_i hd
        refine .trans ?_ (congr (congrArg min hmulDiv_2) (hexitCapLimit_3 hvR (Nat.pos_of_ne_zero hd)).2.2.2)
        rw [← hp, apply_ite UInt64.toNat, Nat.min_def]
        simp only [UInt64.le_iff_toNat_le]
    intro wrt
    obtain ⟨⟨hPayLe, cash, front, status, shares, -⟩, signed⟩ := tail fun pos => wrt (hPay ▸ pos)
  case live =>
    have hPI := Nat.le_trans hPL (Nat.le_of_eq hmulDiv_2)
    exact ⟨payout, UInt64.lt_iff_toNat_lt.mp hreq_16, UInt64.le_iff_toNat_le.mp hreq_18,
      UInt64.le_iff_toNat_le.mp hreq_17, hmulDiv_1, hCdOk,
      ⟨hPI, fun h0 => (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp h0)))).trans hmulDiv_2,
        fun hd => Nat.le_trans hPC (Nat.le_of_eq (hexitCapLimit_3 hvR hd).2.2.2)⟩,
      withdrawPost hmulDiv_1 (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17) hPI cash
        (congrArg UInt64.toNat front) (shares.trans (by svm_frame_close)) (by rw [status])
        ((receiptEq _ (by decide)).trans (by svm_frame_close)) signed⟩
  case consume =>
    intro hD
    have k5 (off : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128) :
        sA₅.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
      svm_frame_close
    simp (disch := decide) only [stackWord hvP hM, k5, ← receiptEq] at hexitCapLimit_3 hcommitExitQueue_1
    obtain ⟨_, hLe, -, hCap⟩ := hexitCapLimit_3 hvR hD
    obtain ⟨hP6, hClr, hPart⟩ := hcommitExitQueue_1 hvR hD
    refine ⟨hLe, hP6, fun he => hClr (by simp [he]), fun hne => ?_⟩
    obtain ⟨a, b, c⟩ := hPart fun h0 => hne (by simpa using UInt64.sub_eq_iff_eq_add.mp h0)
    exact ⟨a, b, by rw [c, u64_sub_toNat_noWrap (Nat.le_trans (Nat.le_of_eq hCap) (Nat.div_le_of_le_mul
      (Nat.mul_le_mul_right _ hLe))), hCap]⟩
  case exact =>
    exact ⟨payout, hPay, hPayLe, (congrArg UInt64.toNat cash).trans (u64_sub_toNat_noWrap hPayLe), signed⟩
section
variable {input : Ptr} {k : UInt8} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok k s)
  (h : InsuranceModule.handleWithdraw input s = .ok () s')
include hSpLo hSpHi hK h
theorem compiled_insWithdraw_refines_gen : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_withdraw_timer_gate : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1
theorem compiled_withdraw_consumes_pending :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1
theorem compiled_withdraw_exact_payout :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2
end
-- Conditional marketId binding for `handleWithdraw` is proven at `compiled_withdraw_live_binds_marketId` (final leaf).
theorem withdraw_exact_payout_nonzero {burn dly xCap pend I S payout : Nat}
    (hEq : payout = if dly = 0 then mulDivNat burn I S else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (hS : 0 < S) (hLive : S ≤ burn * I) (hPend : 0 < dly → 0 < pend)
    (hCap : 0 < dly → pend ≤ burn * xCap) : 0 < payout := by
  subst hEq
  split
  · exact Nat.div_pos hLive hS
  · rename_i hd
    exact Nat.lt_min.mpr ⟨Nat.div_pos hLive hS, Nat.div_pos (hCap (Nat.pos_of_ne_zero hd))
      (hPend (Nat.pos_of_ne_zero hd))⟩

theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun (contract := CoreInsWithdrawCpiContract) poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (type_of% ((withdrawalRun (contract := fun pid cpi => CoreWithdrawCpiContract pid cpi IxOp.withdrawBuffer
      MktOff.buffer) poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1)) ∧
      TAG_BUF_POOL ≠ TAG_INS_POOL ∧ (type_of% (compiled_withdraw_timer_gate hSpLo hSpHi hK h)) :=
  ⟨(withdrawalRun poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1,
    by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧ 9 ≤ ix.len.toNat ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ 0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat = MathSpecs.floorMulDiv
           (s.readU64 (ix.ptr + 1)).toNat nav.toNat
           (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK requestNav at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.le_iff_toNat_le.mp hreq, hreq_2, hreq_10, hreq_9,
      hreq_13, UInt64.lt_iff_toNat_lt.mp hreq_11, UInt64.le_iff_toNat_le.mp hreq_15, hreq_16,
      UInt64.lt_iff_toNat_lt.mp hreq_12, fun (_ : SpanValid _ InsRecOff.size) (_ : SpanValid _ 8) _ _ => ?_⟩
    rw [hF₁.slotEq] at *
    refine ⟨by svm_frame_close, by svm_frame_close, (congrArg UInt64.toNat (by svm_frame_close)).trans
      (u64_add_toNat_noWrap ‹s.slot.toNat + _ < 2 ^ 64›), ?_, by svm_frame_close, by svm_frame_close⟩
  · exact ⟨_, Nat.le_of_eq (u64_add_toNat_noWrap hadd), (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
  · exact ⟨0, Nat.zero_le _, (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
theorem compiled_requestWithdraw_requires_delay {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat :=
  let ⟨pool, receipt, owner, mkt, ix, progId, hP4, _, _, _, _, _, _, _, _, hDelay, _⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  ⟨pool, receipt, owner, mkt, ix, progId, hP4, hDelay⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
