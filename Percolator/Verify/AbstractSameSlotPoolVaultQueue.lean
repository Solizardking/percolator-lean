import Percolator.Verify.AbstractSameSlotPoolVaultQueueHelper
import Percolator.Verify.AbstractVaultAmmRewards

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 5 (`RequestWithdrawVault`) and Op 6 (`CancelWithdrawVault`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultQueue

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractVaultAmmRewards Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolTrace Percolator.Verify.AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultQueueHelper

private theorem rec_queue_rights {p : Pool} {c post : Chain} {rk : Pubkey}
    (hk : p.kind = .vault) (htim : timing p post = timing p c) (hslot : post.slot = c.slot)
    (hlive : liveReceiptB vaultReceiptLayout p.program p.key post rk =
      liveReceiptB vaultReceiptLayout p.program p.key c rk)
    (hown : byteArrayReadPubkey (post.acctOrEmpty rk).data PvRecOff.owner.toNat =
      byteArrayReadPubkey (c.acctOrEmpty rk).data PvRecOff.owner.toNat)
    (hsh : byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.shares.toNat =
      byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.shares.toNat)
    (hlast : byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat =
      byteArrayReadU64 (c.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat)
    (hstep : liveReceiptB vaultReceiptLayout p.program p.key c rk = true →
      byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.pendingWithdrawShares.toNat = 0 ∨
      (0 < (timing p c).delay →
        c.slot.toNat < (byteArrayReadU64 (post.acctOrEmpty rk).data PvRecOff.withdrawUnlockSlot.toNat).toNat)) :
    rights p post rk ≤ rights p c rk := by
  unfold rights
  rw [htim, hslot]
  cases hc : (liveReceiptB vaultReceiptLayout p.program p.key c rk &&
      (byteArrayReadPubkey (c.acctOrEmpty rk).data PvRecOff.owner.toNat == p.owner))
  · have hrec : receipt p post rk = ⟨0, 0, 0, 0⟩ := by
      unfold receipt
      simp only [hk, hlive, hown, hc, Bool.false_eq_true, ite_false]
    rw [hrec, eligible_zero_clock]
    exact Nat.zero_le _
  · have hlivePre := (Bool.and_eq_true ..).mp hc |>.1
    have hrc (ch : Chain) (cond : (liveReceiptB vaultReceiptLayout p.program p.key ch rk &&
        (byteArrayReadPubkey (ch.acctOrEmpty rk).data PvRecOff.owner.toNat == p.owner)) = true) :
        receipt p ch rk = ⟨(byteArrayReadU64 (ch.acctOrEmpty rk).data PvRecOff.shares.toNat).toNat,
          (byteArrayReadU64 (ch.acctOrEmpty rk).data PvRecOff.pendingWithdrawShares.toNat).toNat,
          (byteArrayReadU64 (ch.acctOrEmpty rk).data PvRecOff.lastDepositSlot.toNat).toNat,
          (byteArrayReadU64 (ch.acctOrEmpty rk).data PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
      unfold receipt
      simp only [hk, cond, ite_true]
    have hrcPost := hrc post (by simp only [hlive, hown, hc])
    rcases hstep hlivePre with hpend | hunl
    · rw [hrc c hc, hrcPost]
      exact eligible_after_cancel (timing p c) c.slot.toNat _ _
        (congrArg UInt64.toNat hsh) (congrArg UInt64.toNat hlast) (by
          rw [hpend]
          rfl)
    · by_cases hdel : 0 < (timing p c).delay
      · rw [hrcPost, eligible_after_request (timing p c) c.slot.toNat _ hdel (hunl hdel)]
        exact Nat.zero_le _
      · rw [hrc c hc, hrcPost]
        unfold eligible
        simp only [hsh, hlast, hdel, ite_false]
        exact Nat.le_refl _

private theorem vault_queue_step_core {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {n : Nat} {t : SvmState}
    (hn : 2 ≤ n) (hk : p.kind = .vault) (inv : PoolLedger p c)
    (b : TxSlotBundle c metas signers ix p.program n) (nd : ∀ i, b.nonDup i = true)
    (vlen : (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
      (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size)
    (rlen : (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
      (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size)
    (rw1 : (serializeTxWithCpi c metas signers ix p.program hCpi).readU8
      (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (eff : SpanValid (b.dataPtr 0) PvOff.size → SpanValid (b.dataPtr 1) PvRecOff.size →
      spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size →
      STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat →
      (serializeTxWithCpi c metas signers ix p.program hCpi).readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      MemStackOr (serializeTxWithCpi c metas signers ix p.program hCpi) t
        (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
          inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x))
    (hstep : SpanValid (b.dataPtr 0) PvOff.size → SpanValid (b.dataPtr 1) PvRecOff.size →
      spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size →
      STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat →
      (b.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat →
      (b.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat →
      liveReceiptB vaultReceiptLayout p.program p.key c (b.key ⟨1, by omega⟩) = true →
      (∀ off : Ptr, off.toNat + 8 ≤ PvRecOff.size.toNat →
        byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key ⟨1, by omega⟩)).data off.toNat =
          t.readU64 (b.dataPtr 1 + off)) →
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key ⟨1, by omega⟩)).data
        PvRecOff.pendingWithdrawShares.toNat = 0 ∨
      (0 < (timing p c).delay → c.slot.toNat < (byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty
        (b.key ⟨1, by omega⟩)).data PvRecOff.withdrawUnlockSlot.toNat).toNat)) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have vsz : (b.acct i0).data.size = PvOff.size.toNat := slot_size_eq_of_hdr b (nd i0) (fun _ _ => rfl)
    (by simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i0] using vlen)
  have rsz : (b.acct i1).data.size = PvRecOff.size.toNat := slot_size_eq_of_hdr b (nd i1) (fun _ _ => rfl)
    (by simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr,
      TxSlotBundle.specs, i1] using rlen)
  have vs := FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := i0) (w := PvOff.size) (nd i0)
    (by omega)) (nd i0)
  have rs := FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b) (i := i1) (w := PvRecOff.size) (nd i1)
    (by omega)) (nd i1)
  have disj := b.lift_disj_data (fun h => by cases Fin.mk.inj h) (nd i0) (nd i1)
    (Nat.le_of_eq vsz.symm) (Nat.le_of_eq rsz.symm)
  have hdrAbove : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd i0)
    have h0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := info.1
    have h1 : (b.slotPtr 0).toNat + 88 + (b.acct i0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
    have fit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
    have add := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  obtain ⟨vw, frame⟩ := eff vs rs disj hdrAbove
  obtain ⟨htim, hoth, hlive, hown, hsh, hlast, hpost64⟩ := vault_queue_commit_common b hn hk inv nd vsz rsz
    (by simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.specs] using vw)
    (by simpa only [serializeTxWithCpi_readU8, TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.specs] using rw1)
    vs rs disj (fun x hx => (frame x hx).trans (congrFun (serializeTxWithCpi_mem c metas signers ix p.program hCpi) x))
  refine ⟨htim, fun r => ?_⟩
  by_cases hr : r = b.key i1
  · subst r
    exact rec_queue_rights hk htim rfl hlive hown hsh hlast (fun hl => hstep vs rs disj hdrAbove vsz rsz hl hpost64)
  · exact hoth r hr

theorem vault_cancel_step {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have room : 41 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨_, _, _, _, _, parsed, rw1, _, vlen, _, _, rlen, _, _, eff⟩ :=
    vault_cancel_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, rfl, nd0, nd1, nd2⟩ := valid.parseStrict3_ok parsed
  let b : TxSlotBundle c metas signers ix p.program 3 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := fun i _ => match i with | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 }
  exact vault_queue_step_core (by decide) hk inv b (fun _ => rfl) vlen rlen rw1
    (fun vs rs disj ha => ⟨(eff vs rs disj ha).1, (eff vs rs disj ha).2.1⟩)
    (fun vs rs disj ha _ _ _ hp => Or.inl ((hp PvRecOff.pendingWithdrawShares (by decide)).trans
      (eff vs rs disj ha).2.2.1))

theorem vault_request_step {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have room : 272 ≤ (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨_, _, _, _, _, _, _, _, parsed, c1, c2, c3, c4, count, markers, rw1, _, vlen, _, _, rlen, _,
    binding, eff⟩ := vault_request_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  let b : TxSlotBundle c metas signers ix p.program 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  exact vault_queue_step_core (by decide) hk inv b (fun _ => rfl) vlen rlen rw1
    (fun vs rs disj ha => ⟨(eff vs rs disj ha).1, (eff vs rs disj ha).2.1⟩)
    (fun vs rs _ _ vsz rsz hl hp => Or.inr fun hdel => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp2, hc1', _, _, _, _, _, _, _, _, _, _, hres⟩ :=
        compiled_pv_requestWithdraw_locks_timer_and_cap (by omega) (Nat.le_refl _) run
      rw [valid.parseIxOnly_valid] at hp2
      cases hp2
      rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at hc1'
      cases hc1'
      have hslotEq : (serializeTxWithCpi c metas signers ix p.program hCpi).slot = c.slot := rfl
      have hunl : (t.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat =
          c.slot.toNat + (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat := by
        simpa only [serializeTxWithCpi_readU64, hslotEq, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          TxSlotBundle.slotPtr, TxSlotBundle.specs] using (hres rs vs).2.2.1
      obtain ⟨_, hra, _, _, _, hrBind⟩ := liveReceiptB_iff.mp hl
      have hb1 := slot_pre_readPubkey b (i := ⟨1, by decide⟩) rfl (s := b.sPre) rfl PvRecOff.vault
        (by rw [rsz]
            decide)
      have hb3 : byteArrayReadPubkey (b.acct ⟨1, by decide⟩).data PvRecOff.vault.toNat = p.key := by
        change byteArrayReadPubkey (c.acctOrEmpty (b.key ⟨1, by decide⟩)).data PvRecOff.vault.toNat = p.key
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup hra]
        exact hrBind
      have hbind' : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
          readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := by
        simpa only [serializeTxWithCpi_readPubkey, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          TxSlotBundle.slotPtr, TxSlotBundle.specs] using binding
      have hkey0 : b.key ⟨0, by decide⟩ = p.key :=
        ((b.slot_info (i := ⟨0, by decide⟩) rfl).2.2.2.1).symm.trans (hbind'.symm.trans (hb1.trans hb3))
      have hd0 := slot_pre_readU64 b (i := ⟨0, by decide⟩) rfl (s := b.sPre) rfl PvOff.withdrawDelaySlots
        (by rw [vsz]
            decide)
      have hdelEq : (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat = (timing p c).delay := by
        rw [hd0]
        unfold timing
        have hdEq : (b.acct ⟨0, by decide⟩).data = (c.acctOrEmpty p.key).data :=
          congrArg (fun k => (c.acctOrEmpty k).data) hkey0
        simp only [hk, hdEq]
      rw [hp PvRecOff.withdrawUnlockSlot (by decide), hunl, hdelEq]
      exact request_not_mature _ _ hdel)

end Percolator.Verify.AbstractSameSlotPoolVaultQueue

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultQueue."
