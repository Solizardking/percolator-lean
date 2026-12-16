import Percolator.Verify.AbstractSameSlotPoolInsInit

/-!
Same-slot preservation of pool timing, pool kind, and non-increasing `rights`
across `InsuranceModule` Op 4 (`RequestWithdraw`), plus shared insurance/buffer
`PoolLedger`, `timing`, `receipt`, clock, and receipt-readback helpers.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsRequest

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractSameSlotPoolTypes

theorem poolKind_eq_of_frame {p : Pool} {c d : Chain} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P p.key) :
    byteArrayRead (d.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  cases hc : c.accts p.key with
  | none =>
      cases hd : d.accts p.key with
      | none => simp only [Chain.acctOrEmpty, hc, hd]
      | some a' =>
          simp only [Chain.acctOrEmpty, hc, hd, ByteArray.size_eq_zero_iff.mp (frame.absent p.key clean hc a' hd).2]
  | some a =>
      obtain ⟨b, hb, _, hdata, _⟩ := frame.present p.key a clean hc
      simp only [Chain.acctOrEmpty, hc, hb, hdata]

theorem ins_live_of_ledger {p : Pool} {c : Chain} (hk : p.kind = .insurance ∨ p.kind = .buffer) (inv : PoolLedger p c) :
    ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c := by
  rcases hk with h | h
  all_goals
    simp only [PoolLedger, h] at inv
    exact inv.2

theorem ins_timing_eq {p : Pool} {c : Chain} (hk : p.kind = .insurance ∨ p.kind = .buffer) :
    timing p c = ⟨(byteArrayReadU64 (c.acctOrEmpty p.key).data InsPoolOff.cooldownSlots.toNat).toNat,
      (byteArrayReadU64 (c.acctOrEmpty p.key).data InsPoolOff.withdrawDelaySlots.toNat).toNat⟩ := by
  rcases hk with h | h
  all_goals simp only [timing, h]

theorem ins_receipt_eq {p : Pool} {c : Chain} {r : Pubkey} (hk : p.kind = .insurance ∨ p.kind = .buffer) :
    receipt p c r = if liveReceiptB insReceiptLayout p.program p.key c r &&
        (byteArrayReadPubkey (c.acctOrEmpty r).data InsRecOff.owner.toNat == p.owner) then
      ⟨(byteArrayReadU64 (c.acctOrEmpty r).data InsRecOff.shares.toNat).toNat,
       (byteArrayReadU64 (c.acctOrEmpty r).data InsRecOff.pendingWithdrawShares.toNat).toNat,
       (byteArrayReadU64 (c.acctOrEmpty r).data InsRecOff.lastDepositSlot.toNat).toNat,
       (byteArrayReadU64 (c.acctOrEmpty r).data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩
    else ⟨0, 0, 0, 0⟩ := by
  rcases hk with h | h
  all_goals simp only [receipt, h]

theorem ins_ledger_update {p : Pool} {c d : Chain} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (inv : PoolLedger p c) (hpk : byteArrayRead (d.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat)
    {keys : List Pubkey} {dead : Nat} (led : InsShareLedgerInv p.program p.key keys dead d) : PoolLedger p d := by
  rcases hk with h | h
  all_goals
    simp only [PoolLedger, h] at inv ⊢
    exact ⟨hpk.trans inv.1, keys, dead, led⟩

theorem ins_nePool_of_recSize {p : Pool} {recKey : Pubkey} {c : Chain} {a : ChainAcct}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (inv : PoolLedger p c)
    (ha : c.accts recKey = some a) (hsz : a.data.size = InsRecOff.size.toNat) : p.key ≠ recKey := by
  intro eq
  subst eq
  obtain ⟨_, _, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨pa, hpa, _, hpsz, _⟩ := led.poolLive
  have same := Option.some.inj (hpa.symm.trans ha)
  subst same
  exact (by decide : (168 : Nat) ≠ 136) (hpsz.symm.trans hsz)

theorem ins_not_live_of_magic_pool {p : Pool} {c : Chain} {k : Pubkey}
    (hmag : byteArrayReadU32 (c.acctOrEmpty k).data InsPoolOff.magic.toNat = MAGIC_INS_POOL) :
    liveReceiptB insReceiptLayout p.program p.key c k = false := by
  cases hl : liveReceiptB insReceiptLayout p.program p.key c k
  · rfl
  · obtain ⟨a, ha, _, _, hrec, _⟩ := liveReceiptB_iff.mp hl
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha] at hmag
    exact False.elim ((by decide : MAGIC_INS_RECPT ≠ MAGIC_INS_POOL) (hrec.symm.trans hmag))

theorem ins_rec_live_of_fields {p : Pool} {c : Chain} {k : Pubkey}
    (hsz : (c.acctOrEmpty k).data.size = InsRecOff.size.toNat) (hown : (c.acctOrEmpty k).owner = p.program)
    (hmag : byteArrayReadU32 (c.acctOrEmpty k).data InsRecOff.magic.toNat = MAGIC_INS_RECPT)
    (hpool : byteArrayReadPubkey (c.acctOrEmpty k).data InsRecOff.pool.toNat = p.key) :
    liveReceiptB insReceiptLayout p.program p.key c k = true := by
  cases hc : c.accts k with
  | none =>
      exact False.elim ((by decide : InsRecOff.size.toNat ≠ 0)
        (hsz.symm.trans (by simp only [Chain.acctOrEmpty, hc, ByteArray.size_empty])))
  | some a =>
      have hae := AgaveAuto.acctOrEmpty_eq_of_lookup hc
      exact liveReceiptB_iff.mpr ⟨a, hc, hae ▸ hown, hae ▸ hsz, hae ▸ hmag, hae ▸ hpool⟩

theorem ins_clock_step {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (hrm : 41 ≤ s.stackSp.toNat) (hr : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ w, (w.cpiHandler = s.cpiHandler ∧ w.linkedCalleeProgs = s.linkedCalleeProgs) ∧
      SymExec.SymFrame (fun _ => False) s w ∧ MathSpecs.StackStep s w 40 ∧ f s.slot w = .ok r t := by
  have heq : (LeanSVM.getClockSlot >>= f) s = .ok r t := by
    obtain ⟨v0, w, hc, ht⟩ := (bind_ok_iff ..).mp hr
    refine (bind_ok_iff ..).mpr ⟨v0, w, ?_, ht⟩
    unfold InsuranceModule.getClockSlot at hc
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot hrm heq
  have hln : w.linkedCalleeProgs = s.linkedCalleeProgs := by
    unfold LeanSVM.getClockSlot LeanSVM.getClock at hw
    svm_symexec hw using [sysGetClock]
    all_goals try exact Nat.le_trans (by decide) hrm
    unfold sysGetClock at hclock
    split at hclock
    · cases hclock
      exact hs₁ ▸ rfl
    · split at hclock
      · cases hclock
      · cases hclock
        exact hs₁ ▸ rfl
  exact ⟨w, ⟨SvmMetaPres.getClockSlot.cpiHandler hw, hln⟩, hF, hS, hn⟩

theorem ins_rec_slot_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid recKey : Pubkey} {t : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (j : Nat) (hj : j < n)
    {a a' : ChainAcct} (hm : (metas[j]?).map TxAccMeta.key = some recKey)
    (ha : c.accts recKey = some a) (ha' : (commitTx c metas signers t).accts recKey = some a')
    (hsz : a.data.size = InsRecOff.size.toNat) (nd : b.nonDup ⟨j, hj⟩ = true)
    (hnd : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le hj b.hLen)).isDup = false)
    (hw : metaIsWritable metas (b.key ⟨j, hj⟩) = true) :
    b.key ⟨j, hj⟩ = recKey ∧ SpanValid (b.dataPtr j) InsRecOff.size ∧
      a'.data = readByteArray t (b.dataPtr j) a'.data.size := by
  have hrecKey : b.key ⟨j, hj⟩ = recKey := Option.some.inj ((by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj b.hLen)]
    rfl : (metas[j]?).map TxAccMeta.key = some (b.key ⟨j, hj⟩)).symm.trans hm)
  have span := FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := ⟨j, hj⟩) nd (by
    change InsRecOff.size.toNat ≤ (b.acct ⟨j, hj⟩).data.size + 10240
    rw [show b.acct ⟨j, hj⟩ = a from AgaveAuto.acctOrEmpty_eq_of_lookup (hrecKey ▸ ha), hsz]
    decide)) nd
  have hSame := Option.some.inj ((commitTx_writable_at_slot c metas signers t hw
    (Nat.lt_of_lt_of_le hj b.hLen) rfl hnd).symm.trans (hrecKey ▸ ha'))
  exact ⟨hrecKey, span, by
    rw [← hSame, readChainAcctFromSlot_size]
    rfl⟩

private theorem ins_request_unlock {input : Ptr} {kind : UInt8} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleRequestWithdrawK kind input s = .ok () t) :
    ∃ (pool receipt owner market : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, market, ix, pid) s ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        (t.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat) := by
  unfold InsuranceModule.handleRequestWithdrawK at run
  svm_symexec run using [InsuranceModule.checkInsPool]
  have navBranch : ∀ {β : Type} {cond : Bool} {k : UInt8} {base : Ptr} {f : UInt64 → SolanaM β}
      {r : β} {u v : SvmState}, (if cond then InsuranceModule.requestNav k base >>= f else pure 0 >>= f) u = .ok r v →
      ∃ x, f x u = .ok r v := by
    intro _ cond k base _ _ _ _ hr
    cases cond
    · exact ⟨0, hr⟩
    · obtain ⟨x, w, hnav, htail⟩ := (bind_ok_iff ..).mp hr
      unfold InsuranceModule.requestNav at hnav
      split at hnav
      all_goals
        svm_symexec hnav
        exact ⟨x, hpost ▸ htail⟩
  obtain ⟨nav, run⟩ := navBranch run
  have stackRoom : MathSpecs.StackRoom s 8 := ⟨by omega, stackHi⟩
  svm_symexec run using [ins_clock_step]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.lt_iff_toNat_lt.mp hreq_12, fun valid => ?_⟩
  have hread : t.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s₁.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) := by svm_pres_close
  rw [hread, u64_add_toNat_noWrap hadd, (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).1]

theorem ins_request_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, _, a'sz, _, a'pool, _, _, hdelay, frame, hm1, _⟩ :=
    ins_request_commit_effect bounds run
  have nePool := ins_nePool_of_recSize hk inv ha hsz
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, fun r => ?_, poolKind_eq_of_frame frame nePool⟩
  by_cases hr : r = recKey
  · subst r
    by_cases hbound : byteArrayReadPubkey a.data InsRecOff.pool.toNat = p.key
    · have hdl : 0 < (timing p c).delay := by
        simpa only [ins_timing_eq hk, insDelayOf] using (hbound ▸ hdelay : 0 < insDelayOf c p.key)
      obtain ⟨_, _, _, _, _, _, parsed, _, hunlock⟩ :=
        ins_request_unlock (by decide : 49 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run
      obtain ⟨_, count, rfl, rfl, _, _, _, rfl, nd0, nd1, nd2, nd3⟩ :=
        (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseStrict4_ok parsed
      let b : TxSlotBundle c metas signers ix p.program 4 := {
        hB := bounds, hLen := by simpa only [txAccSpecs_length] using count
        hNonDup := fun i _ => by
          rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with eq | eq | eq | eq
          · simpa only [eq] using nd0
          · simpa only [eq] using nd1
          · simpa only [eq] using nd2
          · simpa only [eq] using nd3 }
      have hWr1 : metaIsWritable metas (b.key 1) = true := by
        obtain ⟨_, _, _, _, _, _, p2eq, hw1, _⟩ :=
          ins_request_effect (by decide : 49 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run
        rw [parsed] at p2eq
        cases p2eq
        exact (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.2.1.mp hw1
      obtain ⟨_, span1, hdata⟩ := ins_rec_slot_readback b 1 (by decide) hm1 ha ha' hsz rfl nd1 hWr1
      have hUnlByte : (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat =
          (t.readU64 (b.dataPtr 1 + InsRecOff.withdrawUnlockSlot)).toNat := by
        have hlt : (b.dataPtr 1).toNat + InsRecOff.withdrawUnlockSlot.toNat + 8 ≤ 2 ^ 64 := by
          have := span1.2
          change (b.dataPtr 1).toNat + 136 < 2 ^ 64 at this
          change (b.dataPtr 1).toNat + 96 + 8 ≤ 2 ^ 64
          omega
        rw [hdata, byteArrayReadU64_readByteArray t (b.dataPtr 1) a'.data.size
          InsRecOff.withdrawUnlockSlot.toNat ((a'sz.trans hsz) ▸ by decide) hlt]
        rfl
      have hUnlGt : c.slot.toNat < (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat := by
        rw [hUnlByte]
        change c.slot.toNat < (t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c metas signers) 1) + InsRecOff.withdrawUnlockSlot)).toNat
        rw [hunlock span1]
        change c.slot.toNat < c.slot.toNat + _
        omega
      by_cases hLive : (liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey &&
          (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
            InsRecOff.owner.toNat == p.owner)) = true
      · have hRecUnl : (receipt p (commitTx c metas signers t) recKey).unlock =
            (byteArrayReadU64 a'.data InsRecOff.withdrawUnlockSlot.toNat).toNat := by
          rw [ins_receipt_eq hk, ite_eq_left hLive, congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha')]
        unfold rights
        rw [htime, show (commitTx c metas signers t).slot = c.slot from rfl,
          eligible_after_request (timing p c) c.slot.toNat _ hdl (hRecUnl.symm ▸ hUnlGt)]
        exact Nat.zero_le _
      · unfold rights
        rw [ins_receipt_eq hk, ite_eq_right hLive, eligible_zero_clock]
        exact Nat.zero_le _
    · have notLive : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨b, hb, _, _, _, hbpool⟩ := liveReceiptB_iff.mp h
          have same := Option.some.inj (hb.symm.trans ha')
          subst same
          exact hbound (a'pool.symm.trans hbpool)
      rw [ins_rights_zero_of_not_live hk notLive]
      exact Nat.zero_le _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

end Percolator.Verify.AbstractSameSlotPoolInsRequest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsRequest."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsRequest.ins_request_step
