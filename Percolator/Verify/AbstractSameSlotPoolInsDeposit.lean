import Percolator.Verify.AbstractSameSlotPoolInsDepSetup

/-!
Same-slot timing, ledger, and withdrawal-rights preservation for
`InsuranceModule` Op 1 (`Deposit`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsDeposit

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit AbstractSameSlotPoolTypes AbstractSameSlotPoolTrace
open Percolator.Verify.AbstractSameSlotPoolInsRequest AbstractSameSlotPoolInsNonLiq
open Percolator.Verify.AbstractSameSlotPoolInsCpiHelper AbstractSameSlotPoolInsDepHelper
open Percolator.Verify.AbstractSameSlotPoolInsDepSetup

private theorem ins_deposit_of_readback {p : Pool} {c post : Chain}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (hprot : (timing p c).protectedPool)
    (inv : PoolLedger p c) (hslot : post.slot = c.slot) (rb : InsDepReadback p c post) :
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat := by
  have hpool := ins_pool_of_rb hk inv rb.recSize rb.poolCool rb.poolDelay rb.poolKind rb.otherPool
  refine ⟨hpool.1, fun r => ?_, hpool.2⟩
  by_cases hr0 : r = rb.poolKey
  · rw [hr0, ins_rights_zero_of_not_live hk (ins_not_live_of_magic_pool rb.poolMagic)]
    exact Nat.zero_le _
  · by_cases hr1 : r = rb.recKey
    · rw [hr1]
      by_cases hlive : liveReceiptB insReceiptLayout p.program p.key post rb.recKey = true
      · by_cases hown : (byteArrayReadPubkey (post.acctOrEmpty rb.recKey).data InsRecOff.owner.toNat == p.owner) = true
        · by_cases hp0 : rb.poolKey = p.key
          · have hrcPost : receipt p post rb.recKey =
                ⟨(byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.lastDepositSlot.toNat).toNat,
                 (byteArrayReadU64 (post.acctOrEmpty rb.recKey).data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
              simp only [ins_receipt_eq hk, hlive, hown, Bool.and_self, ite_true]
            unfold rights
            rw [hpool.1, hslot]
            apply eligible_after_deposit_protected (timing p c) c.slot.toNat _ _ hprot
            · rw [hrcPost, rb.recPostLast]
            · rcases rb.recPre with h0 | ⟨hmag, hbp⟩
              · left
                rw [hrcPost]
                dsimp only
                rw [rb.recPostPending, h0]
                rfl
              · have hne : byteArrayReadU32 (c.acctOrEmpty rb.recKey).data InsRecOff.magic.toNat ≠ 0 := by
                  rw [hmag]
                  decide
                have hne0 : (byteArrayReadU32 (c.acctOrEmpty rb.recKey).data
                    InsRecOff.magic.toNat == 0) = false := beq_false_of_ne hne
                have hpreLive := ins_rec_live_of_fields rb.recSize rb.recOwner hmag (hbp.trans hp0)
                have hpreOwn : (byteArrayReadPubkey (c.acctOrEmpty rb.recKey).data
                    InsRecOff.owner.toNat == p.owner) = true := rb.recOwnerEq hne ▸ hown
                have hrcPre : receipt p c rb.recKey =
                    ⟨(byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.shares.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.lastDepositSlot.toNat).toNat,
                     (byteArrayReadU64 (c.acctOrEmpty rb.recKey).data InsRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
                  simp only [ins_receipt_eq hk, hpreLive, hpreOwn, Bool.and_self, ite_true]
                right
                refine ⟨?_, ?_⟩
                all_goals
                  rw [hrcPost, hrcPre]
                  dsimp only
                · rw [rb.recPostPending, hne0]
                  rfl
                · rw [rb.recPostUnlock, hne0]
                  rfl
          · obtain ⟨a, ha, _, _, _, hbp⟩ := liveReceiptB_iff.mp hlive
            have h1 := rb.recPostPool
            change byteArrayReadPubkey a.data InsRecOff.pool.toNat = p.key at hbp
            rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, hbp] at h1
            exact False.elim (hp0 h1.symm)
        · rw [ins_rights_zero_of_not_owner hk (Bool.eq_false_iff.mpr hown)]
          exact Nat.zero_le _
      · rw [ins_rights_zero_of_not_live hk (Bool.eq_false_iff.mpr hlive)]
        exact Nat.zero_le _
    · unfold rights
      rw [hpool.1, hslot, rb.otherRec r hr0 hr1]
      exact Nat.le_refl _

/-- Compiled `InsuranceModule` Op 1 (`Deposit`) preserves pool timing, pool ledger,
and never increases same-slot withdrawal `rights` on any protected pool. -/
theorem ins_deposit_step {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (hprot : (timing p c).protectedPool)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c) (hpos : 0 < ix.size) (hop1 : byteArrayRead ix 0 = 1) :
    let post := executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi
    let f := insStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧ PoolLedger p post ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hflow0 : (insStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold insStepFlow mkStepFlow
    split
    · rfl
    · split
      · dsimp only
        rw [hop1]
        rfl
      · rfl
  obtain ⟨_, _, invLed⟩ := ins_live_of_ledger hk inv
  obtain ⟨keys', dead', led', _, _, _⟩ := ins_compiled_deposit_preserves bounds env hpos hop1 invLed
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
      obtain ⟨rb⟩ := ins_dep_post_readback hk bounds env (ins_dispatch_deposit_run parsed (read.trans hop1) hrun)
      obtain ⟨htime, hrights, hpk⟩ :=
        ins_deposit_of_readback (post := commitTx c metas signers t) hk hprot inv rfl rb
      exact ⟨hpost ▸ htime, ins_ledger_update hk inv (hpost ▸ hpk) led', fun r => by
        rw [hflow0, ite_self, Nat.add_zero, hpost]
        exact hrights r⟩

end Percolator.Verify.AbstractSameSlotPoolInsDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsDeposit."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsDeposit.ins_deposit_step
