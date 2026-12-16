import Percolator.Verify.AbstractSameSlotPoolVaultWdPre

/-!
Bookkeeping readback helpers for `PercolatorVault` Op 3 (`WithdrawVault`)
in Issue #138: burn-share decode, pool timing invariance, trailing cursor
identity, and PFL account size exclusion.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolTypes Percolator.Verify.AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultWdPre

theorem wd_u64_out {s t : SvmState} {W : Ptr → Prop} {p off : Ptr} {sz : UInt64}
    (hfr : MemStackOr s t W) (hsp : SpanValid p sz) (hfit : off.toNat + 8 ≤ sz.toNat)
    (hdisj : ∀ x, inSpan (p + off) 8 x → ¬ W x) : t.readU64 (p + off) = s.readU64 (p + off) :=
  hfr.readU64_outside hsp hfit hdisj

theorem wd_burn_read {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix progId 11} {slice : LeanSVM.ByteSlice}
    {aligned : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nd : ∀ i, b.nonDup i = true)
    (hixEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩)
    (hIxLen : 9 ≤ ix.size) (hPreAl : MemStackOr b.sPre aligned (withdrawFootprint b)) :
    aligned.readU64 (slice.ptr + 1) = byteArrayReadU64 ix 1 := by
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hSufPre := Percolator.Verify.AbstractShareLedgerVaultTrace.withdraw_suffix_frame b nd hPreAl
  have hBnd := bounds.2.2
  have haa : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) :=
    hvalid.accPtr_toNat (Nat.le_refl _)
  have h8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 := by
    have : (8 : UInt64).toNat = 8 := rfl
    exact u64_add_toNat_noWrap (by omega)
  have h3le : (b.slotPtr 3).toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat := by
    have hl : 3 ≤ (txAccSpecs c metas signers).length := by
      have := b.hLen
      rw [txAccSpecs_length]
      omega
    have hle := accOffsetNat_le_total hl
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ _
    rw [hvalid.accPtr_toNat hl, h8, haa]
    omega
  have hAgree : AccMemUnchanged (serializeTx c metas signers ix progId) aligned
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat ix.size) :=
    fun x hx => (hSufPre x (Nat.le_trans h3le hx.1)).symm
  rw [hixEq]
  simpa only [show (1 : UInt64) = UInt64.ofNat 1 from rfl] using
    serializeTx_ix_readU64 bounds hAgree (off := 1) (by omega)

theorem wd_timing_eq {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (poolWr : TxCommitFrame.WritableSlot b 0)
    (poolSz : (b.acct 0).data.size = PvOff.size.toNat)
    (recSz : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hFrame : MemStackOr b.sPre u (withdrawFootprint b))
    (hLock : u.readU64 (b.dataPtr 0 + PvOff.lockupSlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots))
    (hDelay : u.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)) :
    timing p (commitTx c metas signers u) = timing p c := by
  let _ := bounds
  have hFacts := withdraw_pre_cpi_facts b nd hFrame
  by_cases hk0 : p.key = b.key 0
  · have hrb := TxCommitFrame.readback_of_fields poolWr (hFacts.1 0).1 (hFacts.1 0).2
    have hpost (off : UInt64) (hf : off.toNat + 8 ≤ 304) :=
      slot_post_readU64 b (nd 0) hrb (fun _ _ => rfl) off (poolSz.symm ▸ hf)
    have hpre64 (off : UInt64) (hf : off.toNat + 8 ≤ 304) :=
      slot_pre_readU64 b (nd 0) (s := b.sPre) rfl off (poolSz.symm ▸ hf)
    unfold timing
    simp only [hk, hk0]
    rw [hpost PvOff.lockupSlots (by decide), hpost PvOff.withdrawDelaySlots (by decide),
      Fin.val_zero, hLock, hDelay, ← Fin.val_zero (n := 11),
      hpre64 PvOff.lockupSlots (by decide), hpre64 PvOff.withdrawDelaySlots (by decide)]
    rfl
  · by_cases hk1 : p.key = b.key 1
    · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
      obtain ⟨v, hv, _, hvsz, _⟩ := hInv.vaultLive
      have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
        change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
        rw [← hk1, Chain.acctOrEmpty, hv]
        exact hvsz
      exact absurd (recSz.symm.trans hsz) (by decide)
    · exact timing_eq_of_frame hFacts.2 (fun hc => hc.elim hk0 hk1)

theorem wd_trail_eq {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState} {mk : AccountView}
    (bounds : AgaveTxBounds c metas signers ix) (nd : ∀ i, b.nonDup i = true)
    (hwWide : MemStackOr b.sPre w (withdrawFootprint b))
    (hCur : AccountView.nextCursor (b.slotPtr 10) w = .ok mk w) :
    mk = b.slotPtr 11 := by
  have hvalid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hSufW := Percolator.Verify.AbstractShareLedgerVaultTrace.withdraw_suffix_frame b nd hwWide
  have hl : 11 ≤ (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact b.hLen
  have hNext := b.nextCursor_at (i := 10) b.hLen
  have hge : (b.slotPtr 3).toNat ≤ (b.slotPtr 10).toNat := by
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10).toNat
    rw [hvalid.accPtr_toNat (by omega), hvalid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := txAccSpecs c metas signers) (by decide : 3 ≤ 10) (by omega)
    omega
  have h10 := (b.slot_info (nd 10)).2.1
  change (b.slotPtr 10).toNat + 88 + (b.acct 10).data.size + ABI.maxPermittedDataIncrease.toNat <
    2 ^ 64 at h10
  have h80 : (b.slotPtr 10 + ABI.accDataLenOffset).toNat = (b.slotPtr 10).toNat + 80 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 10).toNat + 80 < 2 ^ 64
                             omega)
  have h8 := hSufW (b.slotPtr 10) hge
  have h64 : w.readU64 (b.slotPtr 10 + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr 10 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) (fun x hx => hSufW x (by unfold inSpan at hx
                                                                 omega))
  simp only [AccountView.nextCursor, bind, SolanaM.bind, pure, rawLoadU8, SvmState.readU8] at hCur hNext
  rw [h8] at hCur
  by_cases hm : (b.sPre.mem (b.slotPtr 10) == ABI.nonDupMarker) = true
  all_goals
    simp only [hm, ite_true, SolanaM.bind, rawLoadU64, SolanaM.pure, h64] at hCur hNext
    exact (SvmStep.ok.inj hCur).1.symm.trans (SvmStep.ok.inj hNext).1

theorem wd_pfl_size {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState}
    (nd : ∀ i, b.nonDup i = true) (hwWide : MemStackOr b.sPre w (withdrawFootprint b))
    (hSz : w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size) :
    (b.acct 5).data.size ≠ 165 :=
  fun hbad => (by decide : PflOff.size.toNat ≠ 165) ((congrArg UInt64.toNat hSz).symm.trans
    ((((withdraw_pre_cpi_facts b nd hwWide).1 5).2).trans hbad))

theorem wd_vault_u64_pres {pre clocked qSt vSt aligned booked u : SvmState}
    {p0 p1 p2 : Ptr}
    (vspan : SpanValid (p0 + 88) PvOff.size) (rspan : SpanValid (p1 + 88) PvRecOff.size)
    (rFull : SpanValid p1 240) (oSpan : SpanValid p2 88)
    (disjVR : spansDisjoint (p0 + 88) PvOff.size (p1 + 88) PvRecOff.size)
    (disjV1 : spansDisjoint (p0 + 88) PvOff.size p1 240)
    (disjV2 : spansDisjoint (p0 + 88) PvOff.size p2 88)
    (hPreClk : MemStackOr pre clocked (fun _ => False))
    (hQFr : MemStackOr clocked qSt (inSpan (p0 + 88 + PvOff.totalPendingShares) 8))
    (hNavFr : SymExec.SymFrame (fun _ => False) qSt vSt) (hQHi : qSt.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpotFr : SymExec.SymFrame (fun _ => False) vSt aligned)
    (hVHi : vSt.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hB1Fr : MemStackOr aligned booked (fun x => inSpan (p0 + 88 + PvOff.totalShares) 8 x ∨
      inSpan (p1 + 88 + PvRecOff.cumShareSlots) 16 x))
    (hB2Fr : MemStackOr booked u (fun x => inSpan (p1 + 88) PvRecOff.size x ∨
      inSpan (p1 + ABI.accLamportsOffset) 8 x ∨ inSpan (p2 + ABI.accLamportsOffset) 8 x))
    {off : UInt64} (hf : off.toNat + 8 ≤ PvOff.size.toNat)
    (hd1 : off.toNat + 8 ≤ PvOff.totalShares.toNat ∨ PvOff.totalShares.toNat + 8 ≤ off.toNat)
    (hd2 : off.toNat + 8 ≤ PvOff.totalPendingShares.toNat) :
    clocked.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) ∧
    aligned.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) ∧
    u.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) := by
  have h1 : clocked.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    wd_u64_out hPreClk vspan hf (fun _ _ h => h)
  have h2 : aligned.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    (hSpotFr.accMemUnchanged (Nat.le_trans hVHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm.trans
    ((hNavFr.accMemUnchanged (Nat.le_trans hQHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm.trans
    ((wd_u64_out hQFr vspan hf (fun _ hx hw => not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint vspan hf (by decide) (Or.inl hd2)) hw hx)).trans h1))
  have h3 : u.readU64 (p0 + 88 + off) = pre.readU64 (p0 + 88 + off) :=
    (wd_u64_out hB2Fr vspan hf (fun x hx hw => by
      rcases hw with hw1 | hw2 | hw3
      · exact not_inSpan_of_spansDisjoint disjVR hw1 (vspan.inSpan_sub hf hx)
      · exact not_inSpan_of_spansDisjoint disjV1 (rFull.inSpan_sub (by decide) hw2)
          (vspan.inSpan_sub hf hx)
      · exact not_inSpan_of_spansDisjoint disjV2 (oSpan.inSpan_sub (by decide) hw3)
          (vspan.inSpan_sub hf hx))).trans
    ((wd_u64_out hB1Fr vspan hf (fun x hx hw => by
      rcases hw with hw0 | hw1
      · exact not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint vspan hf (by decide) hd1) hw0 hx
      · exact not_inSpan_of_spansDisjoint disjVR (rspan.inSpan_sub (by decide) hw1)
          (vspan.inSpan_sub hf hx))).trans h2)
  exact ⟨h1, h2, h3⟩

theorem stc_fields (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix progId hCpi).stackSp = STACK_MEM_HI ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).slot = c.slot ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).cpiHandler = hCpi ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).linkedCalleeProgs = [] := by
  unfold serializeTxWithCpi
  exact ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper."
