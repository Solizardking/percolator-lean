import Percolator.Verify.TypedSameSlotPoolInsWdPre

/-!
Post-commit readback translation for `InsuranceModule` Op 2 (`Withdraw`),
converting `InsWdCpiBundle` into `InsWdReadback` on `commitTx`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsWdSetup

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsWdPre

/-- Post-commit field readbacks for a successful `InsuranceModule.handleWithdraw`. -/
structure InsWdReadback (p : Pool) (c post : Chain) (metas : List TxAccMeta) (ix : ByteArray) where
  poolKey : Pubkey
  recKey : Pubkey
  ownKey : Pubkey
  meta0 : (metas[0]?).map TxAccMeta.key = some poolKey
  meta1 : (metas[1]?).map TxAccMeta.key = some recKey
  meta2 : (metas[2]?).map TxAccMeta.key = some ownKey
  recSize : (c.acctOrEmpty recKey).data.size = InsRecOff.size.toNat
  recOwner : (c.acctOrEmpty recKey).owner = p.program
  poolCool : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat
  poolDelay : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat
  poolKind : byteArrayRead (post.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat =
    byteArrayRead (c.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat
  poolMagic : byteArrayReadU32 (post.acctOrEmpty poolKey).data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  recPreMagic : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPrePool : byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPreOwn : byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat = ownKey
  recPostMagic : byteArrayReadU32 (post.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPostPool : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPostOwn : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.owner.toNat = ownKey
  hcool : 0 < (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat).toNat →
    (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.lastDepositSlot.toNat).toNat +
      (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat).toNat ≤ c.slot.toNat
  hdelay : 0 < (byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat).toNat →
    (byteArrayReadU64 ix 1).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat ∧
    (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat).toNat ≤ c.slot.toNat ∧
    (byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat).toNat -
        (byteArrayReadU64 ix 1).toNat
  hshares : (byteArrayReadU64 ix 1).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat ∧
    (byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat ≤
      (byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.shares.toNat).toNat -
        (byteArrayReadU64 ix 1).toNat
  otherRec : ∀ r, r ≠ poolKey → r ≠ recKey → receipt p post r = receipt p c r
  otherPool : p.key ≠ poolKey → p.key ≠ recKey → (c.acctOrEmpty p.key).owner = p.program →
    timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat

theorem ins_wd_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsWdReadback p c (commitTx c metas signers t) metas ix) := by
  obtain ⟨B⟩ := ins_wd_cpi_bundle (p := p) hk bounds env run
  rw [commitTx_mem_eq c metas signers B.loggedMem]
  have recFits : InsRecOff.size.toNat ≤ (B.b.acct 1).data.size := Nat.le_of_eq B.recSize.symm
  have metaAt (i : Fin 10) : (metas[i.val]?).map TxAccMeta.key = some (B.b.key i) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt B.b.hLen)]
    rfl
  have hCoolPre : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.cooldownSlots) =
      byteArrayReadU64 (B.b.acct 0).data InsPoolOff.cooldownSlots.toNat :=
    slot_pre_readU64 B.b (B.nd 0) B.initialMem InsPoolOff.cooldownSlots (Nat.le_trans (by decide) B.poolSize)
  have hDelPre : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
      byteArrayReadU64 (B.b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat :=
    slot_pre_readU64 B.b (B.nd 0) B.initialMem InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) B.poolSize)
  have hShPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.shares) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.shares.toNat :=
    slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have hLastPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.lastDepositSlot) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.lastDepositSlot.toNat :=
    slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.lastDepositSlot (Nat.le_trans (by decide) recFits)
  have hPendPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.pendingWithdrawShares.toNat :=
    slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  have hUnlPre : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.withdrawUnlockSlot) =
      byteArrayReadU64 (B.b.acct 1).data InsRecOff.withdrawUnlockSlot.toNat :=
    slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.withdrawUnlockSlot (Nat.le_trans (by decide) recFits)
  refine ⟨⟨B.b.key 0, B.b.key 1, B.b.key 2, metaAt 0, metaAt 1, metaAt 2, B.recSize, B.recOwner,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, B.otherRec, B.otherPool⟩⟩
  · rw [slot_post_readU64 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.cooldownSlots
        (Nat.le_trans (by decide) B.poolSize), Fin.val_zero, B.poolCoolW, hCoolPre]
    rfl
  · rw [slot_post_readU64 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.withdrawDelaySlots
        (Nat.le_trans (by decide) B.poolSize), Fin.val_zero, B.poolDelayW, hDelPre]
    rfl
  · rw [slot_post_readU8 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.poolKind
        (Nat.lt_of_lt_of_le (by decide) B.poolSize), Fin.val_zero, B.poolKindW]
    exact slot_pre_readU8 B.b (B.nd 0) B.initialMem InsPoolOff.poolKind
      (Nat.lt_of_lt_of_le (by decide) B.poolSize)
  · rw [slot_post_readU32 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.magic
        (Nat.le_trans (by decide) B.poolSize), Fin.val_zero]
    exact B.poolMagicW.trans B.poolMagicPre
  · exact (slot_pre_readU32 B.b (B.nd 1) B.initialMem InsRecOff.magic
      (Nat.le_trans (by decide) recFits)).symm.trans B.recMagicPre
  · exact (slot_pre_readPubkey B.b (B.nd 1) B.initialMem InsRecOff.pool
      (Nat.le_trans (by decide) recFits)).symm.trans B.recPoolPre
  · exact (slot_pre_readPubkey B.b (B.nd 1) B.initialMem InsRecOff.owner
      (Nat.le_trans (by decide) recFits)).symm.trans B.recOwnPre
  · rw [slot_post_readU32 B.b (B.nd 1) B.recRb B.recUnch InsRecOff.magic
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact B.recMagicW.trans B.recMagicPre
  · rw [slot_post_readPubkey B.b (B.nd 1) B.recRb B.recUnch InsRecOff.pool
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact B.recPoolW.trans B.recPoolPre
  · rw [slot_post_readPubkey B.b (B.nd 1) B.recRb B.recUnch InsRecOff.owner
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact B.recOwnW.trans B.recOwnPre
  · intro hgt
    have hc := B.hcool (hCoolPre.symm ▸ hgt)
    rwa [hLastPre, hCoolPre] at hc
  · intro hgt
    have hgt' : 0 < (B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat :=
      hDelPre.symm ▸ hgt
    obtain ⟨hbp, hun⟩ := B.hdelay hgt'
    have hpos : B.initial.readU64 (B.b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 :=
      (UInt64.lt_iff_toNat_lt (a := 0)).mpr hgt'
    rw [B.burnEq, hPendPre] at hbp
    rw [hUnlPre] at hun
    refine ⟨hbp, hun, ?_⟩
    rw [slot_post_readU64 B.b (B.nd 1) B.recRb B.recUnch InsRecOff.pendingWithdrawShares
        (Nat.le_trans (by decide) recFits), Fin.val_one, B.recPendW]
    simp only [hpos, ite_true]
    rw [hPendPre, B.burnEq, u64_sub_toNat_noWrap hbp]
    exact Nat.le_refl _
  · have hbs : (byteArrayReadU64 ix 1).toNat ≤
        (byteArrayReadU64 (B.b.acct 1).data InsRecOff.shares.toNat).toNat := by
      have h := B.burnLeShares
      rwa [B.burnEq, hShPre] at h
    refine ⟨hbs, ?_⟩
    rw [slot_post_readU64 B.b (B.nd 1) B.recRb B.recUnch InsRecOff.shares
        (Nat.le_trans (by decide) recFits), Fin.val_one, B.sharesW, hShPre, B.burnEq,
      u64_sub_toNat_noWrap hbs]
    exact Nat.le_refl _

end Percolator.Verify.TypedSameSlotPoolInsWdSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsWdSetup."

#print axioms Percolator.Verify.TypedSameSlotPoolInsWdSetup.ins_wd_post_readback
