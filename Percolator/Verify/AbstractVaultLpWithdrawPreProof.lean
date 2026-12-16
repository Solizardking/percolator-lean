import Percolator.Verify.AbstractVaultLpWithdrawPreAux
import Percolator.Verify.AbstractVaultQueueLiveWdFrame

/-!
Commit-ready pre-CPI bounds for deterministic `pvWithdrawPreCpi`, giving the exact 11-slot
bundle, burn bounds, pro-rata payout cap on the UNIQUE `payout`, `BelowSlot3` memory frame,
92-byte slot-0 header invariance, stack headroom for `hwCpi`, and `cpiHandler` preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWithdrawPreProof

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.LinkedCpiAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractVaultQueueNiSteps Percolator.Verify.AbstractVaultQueueNiWithdrawAux
open Percolator.Verify.AbstractVaultLpWithdrawPre Percolator.Verify.AbstractVaultLpWithdrawPreAux
open Percolator.Verify.AbstractSameSlotPoolVaultWdPre Percolator.Verify.AbstractVaultQueueLiveWdFrame

private theorem unlink_ok {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {s : SvmState} {linked : List (List UInt8)} {a : α}
    (h : m { s with linkedCalleeProgs := linked } = .ok a { s with linkedCalleeProgs := linked }) :
    m s = .ok a s := by
  have h1 := hm.ok s.cpiHandler s.linkedCalleeProgs h
  cases s
  exact h1

private theorem readU64_linked (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    (p : Ptr) :
    (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked).readU64 p =
      (serializeTx c metas sg ix progId).readU64 p := rfl

private theorem nav_linked (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    (p : AccountView) :
    vaultNavNat (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) p =
      vaultNavNat (serializeTx c metas sg ix progId) p := by
  unfold vaultNavNat
  rw [readU64_linked, readU64_linked]

private def withdrawEntry_unlink {s : SvmState} {linked : List (List UInt8)}
    {a : AbstractVaultWithdrawExists.Accs}
    (e : WithdrawEntry ACC_MEM_LO { s with linkedCalleeProgs := linked } a) :
    WithdrawEntry ACC_MEM_LO s a :=
  ⟨e.count, e.slice, e.program, unlink_ok (SwapCpiFree.parseIxOnly ACC_MEM_LO) e.parsed, e.enough,
    unlink_ok (SwapCpiFree.nextCursor a.vault) e.cursor0,
    unlink_ok (SwapCpiFree.nextCursor a.receipt) e.cursor1,
    unlink_ok (SwapCpiFree.nextCursor a.owner) e.cursor2,
    unlink_ok (SwapCpiFree.nextCursor a.destTok) e.cursor3,
    unlink_ok (SwapCpiFree.nextCursor a.dex) e.cursor4,
    unlink_ok (SwapCpiFree.nextCursor a.vaultPfl) e.cursor5,
    unlink_ok (SwapCpiFree.nextCursor a.vaultAuthPda) e.cursor6,
    unlink_ok (SwapCpiFree.nextCursor a.mint) e.cursor7,
    unlink_ok (SwapCpiFree.nextCursor a.dexVault) e.cursor8,
    unlink_ok (SwapCpiFree.nextCursor a.tokProg) e.cursor9,
    e.markers, e.vaultWritable, e.receiptWritable, e.ownerWritable, e.vaultOwner, e.vaultSize,
    e.vaultMagic, e.receiptOwner, e.receiptSize, e.receiptMagic, e.receiptVault⟩

private theorem own_unlink {s : SvmState} {linked : List (List UInt8)} {p : Ptr} {o : AccountView}
    (h : readPubkey { s with linkedCalleeProgs := linked } p =
      accKey { s with linkedCalleeProgs := linked } o) : readPubkey s p = accKey s o := h

/-- Any `pvWithdrawPreCpi` execution on a linked-CPI serialized transaction yields the exact
canonical 11-slot bundle, burn bounds, pro-rata cap on THAT EXACT `payout`, `BelowSlot3 b`
memory frame, unchanged 92-byte slot-0 prefix, stack room for `hwCpi`, and `uB2.cpiHandler = hCpi`. -/
theorem pvWithdrawPreCpi_bounds_linked {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {a : AbstractVaultWithdrawExists.Accs}
    {payout mk nm : UInt64} {uB2 : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix vaultProgId hCpi linked) =
        .ok (a, payout, mk, nm) uB2) :
    ∃ (b : TxSlotBundle c metas sg ix vaultProgId 11) (burn : UInt64),
      let s0 := serializeTxWithLinkedCpi c metas sg ix vaultProgId hCpi linked
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧ a.vault = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧ a.destTok = b.slotPtr 3 ∧
      a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧ a.vaultAuthPda = b.slotPtr 6 ∧
      a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧ a.tokProg = b.slotPtr 9 ∧
      a.percProg = b.slotPtr 10 ∧ burn = byteArrayReadU64 ix 1 ∧ 0 < burn.toNat ∧
      burn.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      DEAD_PV_SHARES.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * vaultNavNat s0 (b.slotPtr 5) /
        (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        s0.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn ∧
      MemStackOr b.sPre uB2 (BelowSlot3 b) ∧ AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 ∧
      1264 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      uB2.cpiHandler = hCpi := by
  let s0 := serializeTxWithLinkedCpi c metas sg ix vaultProgId hCpi linked
  obtain ⟨a0, entry, slot, uClk, hOwn, hClk, hNavRun⟩ := pvWithdrawPreCpi_entry_own hPre
  obtain ⟨b, pb⟩ := wd_pre_bundle bounds (withdrawEntry_unlink entry) (own_unlink hOwn)
  have evD : a0.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr pb.ev
  obtain ⟨hClkLo, hClkHi, hClkFr⟩ := withdraw_clk_frame (s0 := s0) rfl hClk
  have hStkLo : 3640 ≤ STACK_MEM_HI.toNat := by decide
  have hVSpan : SpanValid (b.dataPtr 0) PvOff.size := evD ▸ pb.vspan
  obtain ⟨mkt, ctx, cap, nav, nm0, uPend, vNav, aligned, hPendFr, hAlFr, hUpLo, hUpHi,
      hNavOk, ⟨hAlLo, hAlHi⟩, hAlCpi, hB1Run⟩ :=
    pvWNavPre_facts (UInt64.le_iff_toNat_le.mp entry.enough.1) (Nat.le_trans (Nat.le_of_eq pb.cntNat) bounds.1)
      (by omega) hClkHi hNavRun
  have hPreFr {u : SvmState}
      (h : MemStackOr uClk u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8)) :
      MemStackOr b.sPre u (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    rw [pb.ev] at h
    have hInit : MemStackOr b.sPre s0 (fun _ => False) := fun _ _ => rfl
    exact (hInit.trans_union ((hClkFr.trans_union h).weaken (fun _ h => h.elim False.elim id))).weaken
      (fun _ h => h.elim False.elim id)
  have hB3Of {u : SvmState}
      (h : MemStackOr b.sPre u (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8)) :
      MemStackOr b.sPre u (BelowSlot3 b) :=
    h.weaken (fun _ => data_belowSlot3 b pb.nd (j := 0) (by decide) (by rw [pb.poolSz]
                                                                        decide))
  have hFrAl := hPreFr hAlFr
  have hPendB3 := hB3Of (hPreFr hPendFr)
  have hAlB3 := hB3Of hFrAl
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (pb.nd 5)).2.1
  have hSz5 : (b.acct 5).data.size = PflOff.size.toNat := by
    have hLen : uPend.readU64 (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset) = PflOff.size := by
      unfold loadFreshPvNav at hNavOk
      svm_symexec hNavOk 10
      exact pb.epfl ▸ hreq_2
    have hAdd : (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset).toNat =
        (b.slotPtr 5).toNat + 80 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 80 < 2 ^ 64
                               omega)
    exact slot_len_eq_pre b pb.nd 5
      ((belowSlot3_readU64 b pb.nd hPendB3 (by omega) (by omega)).symm.trans hLen)
  have hPflSpan : SpanValid (b.dataPtr 5) PflOff.size :=
    slot_data_spanValid b pb.nd 5 (Nat.le_of_eq hSz5.symm)
  have hNavCap : vaultNavNat b.sPre (b.slotPtr 5) = cap.toNat := by
    have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
    have hRd : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        uPend.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) =
          b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) :=
      fun off hFit => by
        have hSub := hPflSpan.field_noWrap hFit
        exact belowSlot3_readU64 b pb.nd hPendB3 (p := b.dataPtr 5 + off) (by omega) (by omega)
    rw [loadFreshPvNav_totCap hUpLo hUpHi (pb.epfl ▸ hPflSpan) hNavOk, pb.epfl]
    unfold vaultNavNat
    rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
  obtain ⟨rfl, rfl, rfl, uB1, hB1Fr, ⟨hB1Lo, hB1Hi⟩, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe, hTot1,
      hB1Cpi, hAppRun⟩ :=
    pvWB1Pre_bounds pb.vspan pb.rspan (by omega) (by omega) hB1Run
  have hBurnS0 : s0.readU64 (entry.slice.ptr + 1) = byteArrayReadU64 ix 1 := by
    rw [show entry.slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 from congrArg ByteSlice.ptr pb.ixEq]
    exact (readU64_linked ..).trans
      (serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) pb.ixLen)
  have hIxGe := wd_ix_ge_3 b pb.ixEq
  have hBurnEq : aligned.readU64 (entry.slice.ptr + 1) = s0.readU64 (entry.slice.ptr + 1) :=
    (belowSlot3_readU64 b pb.nd hAlB3 hIxGe.1 hIxGe.2).trans (readU64_linked ..).symm
  have hTotEq : aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      s0.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    (hFrAl.readU64_outside hVSpan (by decide) (fun _ hx =>
      hVSpan.field_disj (by decide) (by decide) (by decide) hx)).trans (readU64_linked ..).symm
  have hZero := AbstractVaultWithdrawExists.cpi_zero a mk nm uB2
    (wd_cap_noWrap pb hAlB3 hB1Fr hPflSpan hNavCap (by omega) (by omega) hAppRun)
  obtain ⟨uB2', hGate, hSh2, hB2B3, hHdr0, hB2Cpi⟩ :=
    withdraw_pre_cpi_post (hCpi := hCpi) pb.nd pb.ev pb.er pb.eo pb.poolSz pb.recSz hVSpan hFrAl hB1Fr
      (by omega) (by omega) (by unfold AbstractVaultWithdrawExists.hwB2
                                exact (bind_ok_iff ..).mpr ⟨(), uB2, hAppRun, hZero⟩)
      (hTot1.trans (by rw [evD, hTotEq]
                       exact congrArg (fun v => v - _)
                         ((readU64_linked ..).trans (serializeTxWithCpi_readU64 ..).symm)))
  obtain rfl : uB2 = uB2' := by
    unfold AbstractVaultWithdrawExists.hwCpi AbstractVaultWithdrawExists.hwGate pvRequireExitGate at hGate
    svm_symexec hGate
    exact hpost
  obtain ⟨hApLo, hApHi⟩ := applyWithdraw_stackStep (by omega) (by omega) hAppRun
  rw [hBurnEq, evD, hTotEq] at hDead hPayLe
  have hNavS0 : vaultNavNat s0 (b.slotPtr 5) = cap.toNat := (nav_linked ..).trans hNavCap
  rw [← hNavS0] at hPayLe
  rw [hBurnEq] at hBurnPos hBurnCur hSh2
  rw [evD, hTotEq] at hCurTot
  exact ⟨b, s0.readU64 (entry.slice.ptr + 1), pb.nd, pb.poolWr, pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl,
    pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr, hBurnS0, hBurnPos, Nat.le_trans hBurnCur hCurTot,
    hDead, hPayLe, hSh2.trans (congrArg (fun v => v - _)
      ((serializeTxWithCpi_readU64 ..).trans (readU64_linked ..).symm)), hB2B3, hHdr0, by omega, by omega,
    hB2Cpi.trans (hB1Cpi.trans (hAlCpi.trans
      (Percolator.Verify.AbstractVaultQueueNiWithdrawCfg.getClockSlot_cpi
        (by change 40 ≤ STACK_MEM_HI.toNat
            decide) hClk)))⟩

/-- Specialization of `pvWithdrawPreCpi_bounds_linked` to `linked = []` (`serializeTxWithCpi`). -/
theorem pvWithdrawPreCpi_bounds {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok (a, payout, mk, nm) uB2) :
    ∃ (b : TxSlotBundle c metas sg ix vaultProgId 11) (burn : UInt64),
      let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧ a.vault = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧ a.destTok = b.slotPtr 3 ∧
      a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧ a.vaultAuthPda = b.slotPtr 6 ∧
      a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧ a.tokProg = b.slotPtr 9 ∧
      a.percProg = b.slotPtr 10 ∧ burn = byteArrayReadU64 ix 1 ∧ 0 < burn.toNat ∧
      burn.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      DEAD_PV_SHARES.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * vaultNavNat s0 (b.slotPtr 5) /
        (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        s0.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn ∧
      MemStackOr b.sPre uB2 (BelowSlot3 b) ∧ AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 ∧
      1264 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      uB2.cpiHandler = hCpi := by
  rw [← serializeTxWithLinkedCpi_nil] at hPre
  simpa only [serializeTxWithLinkedCpi_nil] using
    pvWithdrawPreCpi_bounds_linked (linked := []) bounds hPre

#print axioms pvWithdrawPreCpi_bounds_linked
#print axioms pvWithdrawPreCpi_bounds

end Percolator.Verify.AbstractVaultLpWithdrawPreProof

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWithdrawPreProof."
