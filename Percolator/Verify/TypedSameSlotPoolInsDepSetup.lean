import Percolator.Verify.TypedSameSlotPoolInsDepBundle

/-!
Post-commit readback translation for `InsuranceModule` Op 1 (`Deposit`),
converting `InsDepCpiBundle` into `InsDepReadback` on `commitTx`.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsDepSetup

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolInsDepBundle

/-- Post-commit field readbacks for a successful `InsuranceModule.handleDeposit`. -/
structure InsDepReadback (p : Pool) (c post : Chain) where
  poolKey : Pubkey
  recKey : Pubkey
  recSize : (c.acctOrEmpty recKey).data.size = InsRecOff.size.toNat
  recOwner : (c.acctOrEmpty recKey).owner = p.program
  poolCool : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat
  poolDelay : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat
  poolKind : byteArrayRead (post.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat =
    byteArrayRead (c.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat
  poolMagic : byteArrayReadU32 (post.acctOrEmpty poolKey).data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  recPostMagic : byteArrayReadU32 (post.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPostPool : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPostLast : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.lastDepositSlot.toNat = c.slot
  recPostPending : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat
  recPostUnlock : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat
  recOwnerEq : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat ≠ 0 →
    byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.owner.toNat =
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat
  recPre : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = 0 ∨
    (byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey)
  otherRec : ∀ r, r ≠ poolKey → r ≠ recKey → receipt p post r = receipt p c r
  otherPool : p.key ≠ poolKey → p.key ≠ recKey → (c.acctOrEmpty p.key).owner = p.program →
    timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat

private def ins_dep_post_readback_aux {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (B : InsDepCpiBundle p c metas signers ix t) :
    InsDepReadback p c (commitTx c metas signers B.final) := by
  have recFits : InsRecOff.size.toNat ≤ (B.b.acct 1).data.size := Nat.le_of_eq B.recSize.symm
  have poolSpan : SpanValid (B.b.dataPtr 0) InsPoolOff.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := B.b) (i := 0) (w := InsPoolOff.size)
      (B.nd 0) (Nat.le_trans B.poolSize (Nat.le_add_right _ _))) (B.nd 0)
  have recSpan : SpanValid (B.b.dataPtr 1) InsRecOff.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := B.b) (i := 1) (w := InsRecOff.size)
      (B.nd 1) (Nat.le_trans recFits (Nat.le_add_right _ _))) (B.nd 1)
  have postP64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers B.final).acctOrEmpty (B.b.key 0)).data off.toNat =
        B.written.readU64 (B.b.dataPtr 0 + off) :=
    slot_post_readU64 B.b (B.nd 0) B.poolRb B.poolUnch off (Nat.le_trans fit B.poolSize)
  have postR64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      byteArrayReadU64 ((commitTx c metas signers B.final).acctOrEmpty (B.b.key 1)).data off.toNat =
        B.written.readU64 (B.b.dataPtr 1 + off) :=
    slot_post_readU64 B.b (B.nd 1) B.recRb B.recUnch off (Nat.le_trans fit recFits)
  have oldMagicEq : B.priced.readU32 (B.b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (B.b.acct 1).data InsRecOff.magic.toNat := by
    rw [← (B.cleanBefore recSpan).readU32 recSpan (off := InsRecOff.magic) (by decide)]
    exact slot_pre_readU32 B.b (B.nd 1) B.initialMem InsRecOff.magic (Nat.le_trans (by decide) recFits)
  refine ⟨B.b.key 0, B.b.key 1, B.recSize, B.recOwner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    B.otherRec, B.otherPool⟩
  · rw [postP64 InsPoolOff.cooldownSlots (by decide), B.poolCoolW,
      ← B.initPoolUnch.readU64 poolSpan (off := InsPoolOff.cooldownSlots) (by decide),
      ← (B.cleanBefore poolSpan).readU64 poolSpan (off := InsPoolOff.cooldownSlots) (by decide)]
    exact slot_pre_readU64 B.b (B.nd 0) B.initialMem InsPoolOff.cooldownSlots
      (Nat.le_trans (by decide) B.poolSize)
  · rw [postP64 InsPoolOff.withdrawDelaySlots (by decide), B.poolDelayW,
      ← (B.cleanBefore poolSpan).readU64 poolSpan (off := InsPoolOff.withdrawDelaySlots) (by decide)]
    exact slot_pre_readU64 B.b (B.nd 0) B.initialMem InsPoolOff.withdrawDelaySlots
      (Nat.le_trans (by decide) B.poolSize)
  · rw [slot_post_readU8 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.poolKind
        (Nat.lt_of_lt_of_le (by decide) B.poolSize), Fin.val_zero, B.poolKindW,
      ← B.initPoolUnch.readU8 poolSpan (off := InsPoolOff.poolKind) (by decide),
      ← (B.cleanBefore poolSpan).readU8 poolSpan (off := InsPoolOff.poolKind) (by decide)]
    exact slot_pre_readU8 B.b (B.nd 0) B.initialMem InsPoolOff.poolKind
      (Nat.lt_of_lt_of_le (by decide) B.poolSize)
  · rw [slot_post_readU32 B.b (B.nd 0) B.poolRb B.poolUnch InsPoolOff.magic
        (Nat.le_trans (by decide) B.poolSize), Fin.val_zero, B.poolMagicW,
      ← B.initPoolUnch.readU32 poolSpan (off := InsPoolOff.magic) (by decide),
      ← (B.cleanBefore poolSpan).readU32 poolSpan (off := InsPoolOff.magic) (by decide)]
    exact B.poolMagicPre
  · rw [slot_post_readU32 B.b (B.nd 1) B.recRb B.recUnch InsRecOff.magic
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact B.recMagicW
  · rw [slot_post_readPubkey B.b (B.nd 1) B.recRb B.recUnch InsRecOff.pool
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact B.recPoolW
  · rw [postR64 InsRecOff.lastDepositSlot (by decide), B.recLastW, B.initSlotEq]
  · have hp : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
        byteArrayReadU64 (B.b.acct 1).data InsRecOff.pendingWithdrawShares.toNat :=
      slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.pendingWithdrawShares
        (Nat.le_trans (by decide) recFits)
    rw [postR64 InsRecOff.pendingWithdrawShares (by decide), B.recPendW, oldMagicEq,
      ← (B.cleanBefore recSpan).readU64 recSpan (off := InsRecOff.pendingWithdrawShares) (by decide), hp]
    rfl
  · have hu : B.initial.readU64 (B.b.dataPtr 1 + InsRecOff.withdrawUnlockSlot) =
        byteArrayReadU64 (B.b.acct 1).data InsRecOff.withdrawUnlockSlot.toNat :=
      slot_pre_readU64 B.b (B.nd 1) B.initialMem InsRecOff.withdrawUnlockSlot
        (Nat.le_trans (by decide) recFits)
    rw [postR64 InsRecOff.withdrawUnlockSlot (by decide), B.recUnlW, oldMagicEq,
      ← (B.cleanBefore recSpan).readU64 recSpan (off := InsRecOff.withdrawUnlockSlot) (by decide), hu]
    rfl
  · intro hne
    rw [slot_post_readPubkey B.b (B.nd 1) B.recRb B.recUnch InsRecOff.owner
        (Nat.le_trans (by decide) recFits), Fin.val_one]
    exact (B.recOwnW (oldMagicEq.symm ▸ hne)).trans
      (((B.cleanBefore recSpan).readPubkey recSpan (off := InsRecOff.owner) (by decide)).symm.trans
        (slot_pre_readPubkey B.b (B.nd 1) B.initialMem InsRecOff.owner
          (Nat.le_trans (by decide) recFits)))
  · rcases B.recPre with h0 | ⟨hmag, hbp⟩
    · exact Or.inl (oldMagicEq ▸ h0)
    · refine Or.inr ⟨oldMagicEq ▸ hmag, ?_⟩
      change byteArrayReadPubkey (B.b.acct 1).data InsRecOff.pool.toNat = B.b.key 0
      rw [← slot_pre_readPubkey B.b (B.nd 1) B.initialMem InsRecOff.pool
            (Nat.le_trans (by decide) recFits), Fin.val_one,
        (B.cleanBefore recSpan).readPubkey recSpan (off := InsRecOff.pool) (by decide)]
      exact hbp

theorem ins_dep_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsDepReadback p c (commitTx c metas signers t)) := by
  obtain ⟨B⟩ := ins_dep_cpi_bundle (p := p) hk bounds env run
  rw [commitTx_mem_eq c metas signers B.loggedMem]
  exact ⟨ins_dep_post_readback_aux B⟩

end Percolator.Verify.TypedSameSlotPoolInsDepSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsDepSetup."

#print axioms Percolator.Verify.TypedSameSlotPoolInsDepSetup.ins_dep_post_readback
