import Percolator.Verify.AbstractSameSlotPoolInsRequest

/-!
Same-slot timing, ledger, and non-increasing `rights` preservation for
`InsuranceModule` Op 5 (`CancelWithdraw`) and unified non-liquidity step
`ins_nonliq_step`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsNonLiq

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerIns
open Percolator.Verify.AbstractSameSlotPoolTypes AbstractSameSlotPoolTrace AbstractSameSlotPoolInsInit
open Percolator.Verify.AbstractSameSlotPoolInsRequest

private theorem handler_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

private theorem handler_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    SvmState.readU64 { s with cpiHandler := h } p = s.readU64 p := rfl

theorem ins_cancel_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, a'o, a'sz, a'm, a'pool, a'sh, a'pend, frame, hm0⟩ :=
    ins_cancel_commit_effect bounds run
  have nePool := ins_nePool_of_recSize hk inv ha hsz
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, fun r => ?_, poolKind_eq_of_frame frame nePool⟩
  by_cases hr : r = recKey
  · subst r
    obtain ⟨_, _, _, _, parsed, hw0, _, _, _, heff⟩ :=
      ins_cancel_effect (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run
    obtain ⟨_, count, rfl, rfl, _, rfl, nd0, nd1⟩ :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseStrict2_ok parsed
    let b : TxSlotBundle c metas signers ix p.program 2 := {
      hB := bounds, hLen := by simpa only [txAccSpecs_length] using count
      hNonDup := fun i _ => by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with eq | eq
        · simpa only [eq] using nd0
        · simpa only [eq] using nd1 }
    have hWr0 := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.2.1.mp hw0
    obtain ⟨hrecKey, span0, hDataEq⟩ := ins_rec_slot_readback b 0 (by decide) hm0 ha ha' hsz rfl nd0 hWr0
    obtain ⟨mfr, _⟩ := heff span0
    have hszA : a'.data.size = 136 := a'sz.trans hsz
    have hszP : a.data.size = 136 := hsz
    have hOwnEq : byteArrayReadPubkey a'.data InsRecOff.owner.toNat =
        byteArrayReadPubkey a.data InsRecOff.owner.toNat := by
      rw [hDataEq, byteArrayReadPubkey_readByteArray t (b.dataPtr 0) a'.data.size InsRecOff.owner.toNat
        (hszA ▸ by decide) (hszA ▸ span0.2)]
      have hfr := mfr.readPubkey_outside span0 (off := InsRecOff.owner) (by decide) (fun x hx =>
        not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 48) (w₁ := 32)
          (o₂ := 88) (w₂ := 40) span0 (by decide) (by decide) (by decide)).symm hx)
      rw [show UInt64.ofNat InsRecOff.owner.toNat = InsRecOff.owner from rfl, hfr]
      simp only [serializeTxWithCpi, handler_readPubkey]
      exact ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix p.program bounds
        (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) nd0 (hrecKey ▸ ha)
        InsRecOff.owner (hszP ▸ by decide)
    have hLastEq : byteArrayReadU64 a'.data InsRecOff.lastDepositSlot.toNat =
        byteArrayReadU64 a.data InsRecOff.lastDepositSlot.toNat := by
      have hlt : (b.dataPtr 0).toNat + InsRecOff.lastDepositSlot.toNat + 8 ≤ 2 ^ 64 := by
        have := span0.2
        change (b.dataPtr 0).toNat + 136 < 2 ^ 64 at this
        change (b.dataPtr 0).toNat + 80 + 8 ≤ 2 ^ 64
        omega
      rw [hDataEq, byteArrayReadU64_readByteArray t (b.dataPtr 0) a'.data.size InsRecOff.lastDepositSlot.toNat
        (hszA ▸ by decide) hlt]
      have hfr := mfr.readU64_outside span0 (off := InsRecOff.lastDepositSlot) (by decide) (fun x hx =>
        not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (o₁ := 80) (w₁ := 8)
          (o₂ := 88) (w₂ := 40) span0 (by decide) (by decide) (by decide)).symm hx)
      rw [show UInt64.ofNat InsRecOff.lastDepositSlot.toNat = InsRecOff.lastDepositSlot from rfl, hfr]
      simp only [serializeTxWithCpi, handler_readU64]
      exact ChainLiveness.serializeTx_slot_readU64_at c metas signers ix p.program bounds
        (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) nd0 (hrecKey ▸ ha)
        InsRecOff.lastDepositSlot (hszP ▸ by decide)
    have hae := congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha)
    have ha'e := congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup ha')
    have hLiveEq : (liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey &&
        (byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty recKey).data
          InsRecOff.owner.toNat == p.owner)) =
        (liveReceiptB insReceiptLayout p.program p.key c recKey &&
          (byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat == p.owner)) := by
      simp only [liveReceiptB, ha, ha', a'o, a'sz, a'm, a'pool, hae, ha'e, hOwnEq, insReceiptLayout]
    unfold rights
    rw [htime, show (commitTx c metas signers t).slot = c.slot from rfl]
    by_cases hL : (liveReceiptB insReceiptLayout p.program p.key c recKey &&
        (byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat == p.owner)) = true
    · rw [ins_receipt_eq hk, ins_receipt_eq hk, ite_eq_left hL, ite_eq_left (hLiveEq.trans hL), hae, ha'e]
      exact eligible_after_cancel (timing p c) c.slot.toNat _ _ (by simp only [a'sh])
        (by simp only [hLastEq]) (by simp only [a'pend, UInt64.toNat_zero])
    · have hL' : _ ≠ true := fun eq => hL (hLiveEq.symm.trans eq)
      rw [ins_receipt_eq hk, ins_receipt_eq hk, ite_eq_right hL, ite_eq_right hL']
      exact Nat.le_refl _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

private theorem ins_init_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi) (inv : PoolLedger p c)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨_, _, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨fresh, empty, noRec, frame⟩ := ins_init_commit_frame bounds env.policy run
  have nePool : p.key ≠ fresh := fun eq => by
    subst eq
    obtain ⟨a, ha, _, hsz, _⟩ := led.poolLive
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha] at empty
    exact (by decide : (168 : Nat) ≠ 0) (hsz.symm.trans empty)
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, fun r => ?_, poolKind_eq_of_frame frame nePool⟩
  by_cases hr : r = fresh
  · subst r
    have notAfter : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) fresh = false :=
      Bool.eq_false_iff.mpr fun h => noRec p.key (liveReceiptB_iff.mp h)
    rw [ins_rights_zero_of_not_live hk notAfter]
    exact Nat.zero_le _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

private theorem ins_close_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : InsuranceModule.handleCloseReceipt ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    let post := commitTx c metas signers t
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  obtain ⟨recKey, a, a', ha, ha', _, hsz, _, _, hclosed, frame⟩ := ins_close_commit_effect bounds run
  have nePool := ins_nePool_of_recSize hk inv ha hsz
  have htime := timing_eq_of_frame frame nePool
  refine ⟨htime, fun r => ?_, poolKind_eq_of_frame frame nePool⟩
  by_cases hr : r = recKey
  · subst r
    have notLive : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers t) recKey = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨b, hb, _, _, hmag, _⟩ := liveReceiptB_iff.mp h
        have same := Option.some.inj (hb.symm.trans ha')
        subst same
        exact (by decide : MAGIC_CLOSED ≠ MAGIC_INS_RECPT) (hclosed ▸ hmag)
    rw [ins_rights_zero_of_not_live hk notLive]
    exact Nat.zero_le _
  · unfold rights
    rw [htime, receipt_eq_of_frame frame hr]
    exact Nat.le_refl _

theorem ins_dispatch_err_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {err : UInt64} {u : SvmState} (inv : PoolLedger p c)
    (hrun : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) = .err err u) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hpost : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi = c := by
    unfold executeChainTxnWithCpi
    dsimp only
    rw [hrun]
  have hflow0 : (insStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold insStepFlow
    rw [hrun]
  rw [hpost]
  exact ⟨rfl, inv, fun _ => Nat.le_of_eq (by rw [hflow0, ite_self, Nat.add_zero])⟩

theorem ins_nonliq_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (nonLiq : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2)) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hflow0 : (insStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold insStepFlow mkStepFlow
    cases InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => rfl
    | ok _ _ =>
        rcases nonLiq with hz | ⟨hn1, hn2⟩
        · simp only [show ¬ (0 < ix.size) by omega, false_and, ite_false]
        · simp only [hn1, hn2, ite_false, ite_self]
  obtain ⟨_, dead, led⟩ := ins_live_of_ledger hk inv
  obtain ⟨keys', led'⟩ := ins_compiled_nonliquidity_preserves bounds env nonLiq led
  have finish (post : Chain)
      (hpeq : post = executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi)
      (htime : timing p post = timing p c) (hrights : ∀ r, rights p post r ≤ rights p c r)
      (hpk : byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat) :
      timing p post = timing p c ∧ PoolLedger p post ∧
        (∀ r, rights p post r + (if (insStepFlow p c metas signers ix hCpi).receipt = r then
          (insStepFlow p c metas signers ix hCpi).burn else 0) ≤ rights p c r) := by
    subst post
    exact ⟨htime, ins_ledger_update hk inv hpk led', fun r => by
      rw [hflow0, ite_self, Nat.add_zero]
      exact hrights r⟩
  have noop (heq : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi = c) :=
    finish _ rfl (by rw [heq]) (fun _ => Nat.le_of_eq (by rw [heq])) (by rw [heq])
  rcases nonLiq with hsz0 | ⟨hn1, hn2⟩
  · exact noop (ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inl hsz0))
  · by_cases hsz0 : ix.size = 0
    · exact noop (ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inl hsz0))
    · have hpos : 0 < ix.size := by omega
      have parsed :=
        (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 hpos
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      cases hrun : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
      | err _ _ => exact ins_dispatch_err_step inv hrun
      | ok res t =>
          cases res
          have hpost : executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi =
              commitTx c metas signers t := by
            unfold executeChainTxnWithCpi
            dsimp only
            rw [hrun]
          by_cases hop0 : byteArrayRead ix 0 = 0
          · obtain ⟨ht, hr, hpk⟩ :=
              ins_init_step hk bounds env inv (ins_dispatch_init_run parsed (read.trans hop0) hrun)
            exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
          · by_cases hop3 : byteArrayRead ix 0 = 3
            · obtain ⟨ht, hr, hpk⟩ :=
                ins_close_step hk bounds inv (ins_dispatch_close_run parsed (read.trans hop3) hrun)
              exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
            · by_cases hop4 : byteArrayRead ix 0 = 4
              · have h4w := ins_dispatch_request_run parsed (read.trans hop4) hrun
                unfold InsuranceModule.handleRequestWithdraw at h4w
                obtain ⟨kind, u, hpeek, h4⟩ := (bind_ok_iff ..).mp h4w
                have hu : u = serializeTxWithCpi c metas signers ix p.program hCpi := by
                  unfold InsuranceModule.peekPoolKind at hpeek
                  svm_symexec +split hpeek
                  all_goals exact hpost_1
                subst u
                obtain ⟨ht, hr, hpk⟩ := ins_request_step hk bounds inv h4
                exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
              · by_cases hop5 : byteArrayRead ix 0 = 5
                · obtain ⟨ht, hr, hpk⟩ :=
                    ins_cancel_step hk bounds inv (ins_dispatch_cancel_run parsed (read.trans hop5) hrun)
                  exact finish _ rfl (hpost ▸ ht) (fun r => hpost ▸ hr r) (hpost ▸ hpk)
                · have hgt : 5 < (byteArrayRead ix 0).toNat := by
                    have hc (k : Nat) (hk : k < 256) (hne : byteArrayRead ix 0 ≠ UInt8.ofNat k) :
                        (byteArrayRead ix 0).toNat ≠ k := fun h => hne (UInt8.toNat_inj.mp (by
                      rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]))
                    have := hc 0 (by decide) hop0
                    have := hc 1 (by decide) hn1
                    have := hc 2 (by decide) hn2
                    have := hc 3 (by decide) hop3
                    have := hc 4 (by decide) hop4
                    have := hc 5 (by decide) hop5
                    omega
                  exact noop (ins_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inr hgt))

end Percolator.Verify.AbstractSameSlotPoolInsNonLiq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsNonLiq."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsNonLiq.ins_cancel_step
#print axioms Percolator.Verify.AbstractSameSlotPoolInsNonLiq.ins_nonliq_step
