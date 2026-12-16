/-
  Percolator.Verify.AbstractCoreShareFrameMaint
  Derived companion share frame for the maintenance Core opcodes 13 and 15 (Issue #176).

  Op 13 (`ClearDeadLeg`) writes the data of its Dex / Market / Portfolio accounts only. Op 15
  (`CloseAccount`) writes the data of the closed Core account and two lamport words. In both cases the dirty
  accounts are Core-owned and keep their owner at commit, and every other account is framed, so `sharesOf`
  is unchanged whenever Core is untracked.
-/
import Percolator.Verify.AbstractCoreShareFrameSimple
import Percolator.Verify.AbstractCoreMaintOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrameMaint

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleWire
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreMaintBridge
open Percolator.Verify.AbstractCoreOp13 Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreShareFrameSimple
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.TypedCloseAccountExists

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {post : SvmState} {track : List Pubkey}

theorem clearDeadLeg_sharesFrame {hCpi : VerifyCpiHandler} (hC : p ∉ track)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨u, _, _, _, _, hCert, _⟩ := clearDeadLeg_core_poly hB hRun
  have hMem := serializeTxWithCpi_mem c metas signers ix p hCpi
  have hDirty : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => ((hCert.1.weaken (fun _ hf => dmp_foot_dirty u hf)) x hx).trans (congrFun hMem x)
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) (u.b.inDirtyDataSlots [0, 1, 2]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ =>
      match idx, hlt with
      | 0, _ => Or.inl rfl
      | 1, _ => Or.inr (Or.inl rfl)
      | 2, _ => Or.inr (Or.inr rfl)
  have hN0 := slot_none u.b hDirty (u.hnd 0) u.hD (u.ownD ▸ hC)
  have hN1 := slot_none u.b hDirty (u.hnd 1) u.hM (u.ownM ▸ hC)
  have hN2 := slot_none u.b hDirty (u.hnd 2) u.hP (u.ownP ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk.elim (fun h => h ▸ hN0.1) fun h => h.elim (fun h => h ▸ hN1.1) (fun h => h ▸ hN2.1))
    (fun k hk => hk.elim (fun h => h ▸ hN0.2) fun h => h.elim (fun h => h ▸ hN1.2) (fun h => h ▸ hN2.2))

theorem closeAccount_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨b, _, _, _, hKind, size, hSzDisj, hLen, hFits, hWrtAcc, _, hOwn, _, hMem, hMagClosed, _⟩ :=
    handleCloseAccount_guard_spec hB hRun
  have hBr := close_account_branch_guards b hB hRun
  have ni := b.acc_nonDup
  have hInfo := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at hInfo
  rw [hLen] at hInfo
  have hSzEq : (b.tx.acct 0).data.size = size.toNat := hInfo.symm
  have hFit4 : 4 ≤ size.toNat := hSzDisj.elim (· ▸ by decide) (· ▸ by decide)
  have hOld : c.accts b.accKey = some (b.tx.acct 0) :=
    AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have hFrame : MemStackOr b.tx.sPre post (fun x => b.tx.inDirtyDataSlots [0] x ∨
      inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) :=
    hMem.weaken fun x hx => hx.imp
      (fun h => ⟨0, by simp, ni, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans hFits (Nat.le_add_right _ _)) _)⟩⟩) id
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.accKey)
      (fun x => b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) :=
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl).union
      ((maint_lamports_avoid b.tx b.dest_canon_nonDup).union (maint_lamports_avoid b.tx ni))
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.accKey) := by
    svm_agave_close
  have hSlot := b.tx.slot_info ni
  have hHdrEq {x : UInt64} (hx : inSpan (b.tx.slotPtr 0 + 40) 32 x ∨ inSpan (b.tx.slotPtr 0 + 80) 8 x) :
      post.mem x = b.tx.sPre.mem x := by
    have hIn : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x :=
      hx.elim Or.inl (fun h => Or.inr (Or.inl h))
    have hLo := inSlotHeaderOrData_ge_accLo hSlot.1 hSlot.2.1 hIn
    have hN1 := maint_lamports_avoid b.tx b.dest_canon_nonDup (D := fun _ => False) 0
      (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hIn
    have hN2 := maint_lamports_avoid b.tx ni (D := fun _ => False) 0
      (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hIn
    have hN0 : ¬ inSpan (b.tx.dataPtr 0) size x := by
      have hHi0 : (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSlot.2.1
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan TxSlotBundle.dataPtr AccountView.dataPtr at *
      rw [u64_add_toNat_noWrap (by omega)]
      rcases hx with h | h
      · rw [u64_add_toNat_noWrap (by omega)] at h
        omega
      · rw [u64_add_toNat_noWrap (by omega)] at h
        omega
    exact hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hLo),
      not_or.mpr ⟨hN0, not_or.mpr ⟨hN1, hN2⟩⟩⟩)
  obtain ⟨aPost, haPost, hPostOwn, _⟩ := b.tx.commitTx_dirty_readback post
    (i := 0) ni hOld hWrtAcc (fun _ hx => hHdrEq (Or.inl hx)) (fun _ hx => hHdrEq (Or.inr hx))
  refine sharesOf_eq_of_accountFrame hAg (fun k hk => ?_) (fun k hk => ?_)
  · subst hk
    refine sharesOf_none_of_owner fun a ha => ?_
    rw [Option.some.inj (ha.symm.trans hOld), hOwn]
    exact hC
  · subst hk
    refine sharesOf_none_of_owner fun a ha => ?_
    rw [Option.some.inj (ha.symm.trans haPost), hPostOwn, hOwn]
    exact hC

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrameMaint."
end Percolator.Verify.AbstractCoreShareFrameMaint
