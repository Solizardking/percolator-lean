import Percolator.Verify.AbstractSameSlotPoolInsWdSetup
import Percolator.Verify.AbstractSameSlotPoolInsDeposit
import Percolator.Verify.AbstractSameSlotPoolInsNonLiq

/-!
Same-slot timing, ledger, and withdrawal-rights preservation for
`InsuranceModule` Op 2 (`Withdraw`), plus the unified `ins_dispatch_step`
covering every opcode of `InsuranceModule.dispatch`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsWithdraw

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsWithdraw AbstractSameSlotPoolTypes AbstractSameSlotPoolTrace
open Percolator.Verify.AbstractSameSlotPoolInsRequest AbstractSameSlotPoolInsCpiHelper AbstractSameSlotPoolInsNonLiq
open Percolator.Verify.AbstractSameSlotPoolInsDeposit AbstractSameSlotPoolInsWdHelper
open Percolator.Verify.AbstractSameSlotPoolInsWdSetup

private theorem ins_wd_of_readback {p : Pool} {c post : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (inv : PoolLedger p c)
    (hslot : post.slot = c.slot) (rb : InsWdReadback p c post metas ix) :
    timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat ∧
      (∀ r, rights p post r +
        (if rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = r then
          (byteArrayReadU64 ix 1).toNat else 0) ≤ rights p c r) := by
  have hpool := ins_pool_of_rb hk inv rb.recSize rb.poolCool rb.poolDelay rb.poolKind rb.otherPool
  refine ⟨hpool.1, hpool.2, fun r => ?_⟩
  have hne01 : rb.poolKey ≠ rb.recKey := fun h => by
    have h1 := rb.poolMagic
    rw [h] at h1
    exact (by decide : MAGIC_INS_RECPT ≠ MAGIC_INS_POOL) (rb.recPostMagic.symm.trans h1)
  by_cases hr0 : r = rb.poolKey
  · rw [hr0, ins_rights_zero_of_not_live hk (ins_not_live_of_magic_pool rb.poolMagic)]
    simp only [show ¬ (rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = rb.poolKey) from
      fun h => hne01 h.2.2.symm, ite_false]
    exact Nat.zero_le _
  · by_cases hr1 : r = rb.recKey
    · rw [hr1]
      by_cases hmatch : rb.poolKey = p.key ∧ rb.ownKey = p.owner
      · obtain ⟨hp0, ho0⟩ := hmatch
        have hcond : rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = rb.recKey := ⟨hp0, ho0, rfl⟩
        simp only [hcond]
        have hpreLive := ins_rec_live_of_fields rb.recSize rb.recOwner rb.recPreMagic (rb.recPrePool.trans hp0)
        have hpreOwn : (byteArrayReadPubkey (c.acctOrEmpty rb.recKey).data InsRecOff.owner.toNat == p.owner) = true :=
          beq_iff_eq.mpr (rb.recPreOwn.trans ho0)
        have hrcPre : receipt p c rb.recKey =
            ⟨(byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat,
             (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat,
             (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.lastDepositSlot.toNat).toNat,
             (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
          simp only [ins_receipt_eq hk, hpreLive, hpreOwn, Bool.and_self, ite_true]
        have htime : timing p c =
            ⟨(byteArrayReadU64 (c.acctOrEmpty rb.poolKey).data InsPoolOff.cooldownSlots.toNat).toNat,
             (byteArrayReadU64 (c.acctOrEmpty rb.poolKey).data InsPoolOff.withdrawDelaySlots.toNat).toNat⟩ := by
          rw [ins_timing_eq hk, ← hp0]
        have hrcPostLe : (receipt p post rb.recKey).pending ≤
              (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat ∧
            (receipt p post rb.recKey).shares ≤
              (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat := by
          rw [ins_receipt_eq hk]
          split
          · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        unfold rights
        rw [hpool.1, hslot]
        apply eligible_after_withdraw (timing p c) c.slot.toNat (byteArrayReadU64 ix 1).toNat
          (receipt p c rb.recKey) (receipt p post rb.recKey)
        · intro hcd
          rw [htime] at hcd
          rw [hrcPre, htime]
          exact rb.hcool hcd
        · intro hdl
          rw [htime] at hdl
          obtain ⟨hbp, hun, hsub⟩ := rb.hdelay hdl
          rw [hrcPre]
          exact ⟨hbp, hun, Nat.le_trans hrcPostLe.1 hsub⟩
        · intro _
          rw [hrcPre]
          exact ⟨rb.hshares.1, Nat.le_trans hrcPostLe.2 rb.hshares.2⟩
      · have hnot : ¬ (rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = rb.recKey) := fun h => hmatch ⟨h.1, h.2.1⟩
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h)), Nat.add_zero]
        by_cases hp0 : rb.poolKey = p.key
        · rw [ins_rights_zero_of_not_owner hk (beq_false_of_ne (rb.recPostOwn.symm ▸ fun h => hmatch ⟨hp0, h⟩))]
          exact Nat.zero_le _
        · have hnl : liveReceiptB insReceiptLayout p.program p.key post rb.recKey = false :=
            Bool.eq_false_iff.mpr fun hl => by
              obtain ⟨a, ha, _, _, _, hbp⟩ := liveReceiptB_iff.mp hl
              have h1 := rb.recPostPool
              change byteArrayReadPubkey a.data InsRecOff.pool.toNat = p.key at hbp
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, hbp] at h1
              exact hp0 h1.symm
          rw [ins_rights_zero_of_not_live hk hnl]
          exact Nat.zero_le _
    · simp only [show ¬ (rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = r) from fun h => hr1 h.2.2.symm,
        ite_false, Nat.add_zero]
      unfold rights
      rw [hpool.1, hslot, rb.otherRec r hr0 hr1]
      exact Nat.le_refl _

/-- Compiled `InsuranceModule` Op 2 (`Withdraw`) preserves pool timing, pool ledger,
and decreases same-slot `rights` by at least the burned shares. -/
theorem ins_withdraw_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c) (hpos : 0 < ix.size) (hop2 : byteArrayRead ix 0 = 2) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  obtain ⟨keys, dead, invLed⟩ := ins_live_of_ledger hk inv
  have led' := ins_compiled_withdraw_preserves bounds env hpos hop2 invLed
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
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
      obtain ⟨rb⟩ := ins_wd_post_readback hk bounds env (ins_dispatch_withdraw_run parsed (read.trans hop2) hrun)
      obtain ⟨htime, hpk, hrights⟩ := ins_wd_of_readback (post := commitTx c metas signers t) hk inv rfl rb
      refine ⟨hpost ▸ htime, ins_ledger_update hk inv (hpost ▸ hpk) led', fun r => ?_⟩
      have hflow : (if (insStepFlow p c metas signers ix hCpi).receipt = r then
            (insStepFlow p c metas signers ix hCpi).burn else 0) =
            (if rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = r then
              (byteArrayReadU64 ix 1).toNat else 0) := by
        unfold insStepFlow mkStepFlow
        rw [hrun, rb.meta0, rb.meta1, rb.meta2, hop2]
        by_cases hm : rb.poolKey = p.key ∧ rb.ownKey = p.owner
        · have h2ne1 : ¬ ((2 : UInt8) = 1) := by decide
          simp only [hpos, hm.1, hm.2, and_self, ite_true, h2ne1, ite_false, Option.getD_some]
          by_cases hr : rb.recKey = r
          · simp only [hr, and_self, ite_true]
          · simp only [hr, and_false, ite_false]
        · have hnc : ¬ (0 < ix.size ∧ some rb.poolKey = some p.key ∧ some rb.ownKey = some p.owner) :=
            fun h => hm ⟨Option.some.inj h.2.1, Option.some.inj h.2.2⟩
          simp only [hnc, show ¬ (rb.poolKey = p.key ∧ rb.ownKey = p.owner ∧ rb.recKey = r) from
            fun h => hm ⟨h.1, h.2.1⟩, ite_false, ite_self]
      rw [hpost, hflow]
      exact hrights r

/-- Unified compiled `InsuranceModule.dispatch` step across all opcodes. -/
theorem ins_dispatch_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (hprot : (timing p c).protectedPool)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  by_cases hsz : ix.size = 0
  · exact ins_nonliq_step hk bounds env (Or.inl hsz) inv
  · have hpos : 0 < ix.size := by omega
    by_cases h1 : byteArrayRead ix 0 = 1
    · exact ins_deposit_step hk hprot bounds env inv hpos h1
    · by_cases h2 : byteArrayRead ix 0 = 2
      · exact ins_withdraw_step hk bounds env inv hpos h2
      · exact ins_nonliq_step hk bounds env (Or.inr ⟨h1, h2⟩) inv

end Percolator.Verify.AbstractSameSlotPoolInsWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsWithdraw."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsWithdraw.ins_withdraw_step
#print axioms Percolator.Verify.AbstractSameSlotPoolInsWithdraw.ins_dispatch_step
