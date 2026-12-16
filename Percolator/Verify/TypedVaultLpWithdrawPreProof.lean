import Percolator.Verify.TypedVaultLpWithdrawPreAux

/-!
Commit-ready pre-CPI bounds for deterministic `pvWithdrawPreCpi`, giving the exact 11-slot
bundle, burn bounds, pro-rata payout cap on the UNIQUE `payout`, `BelowSlot3` memory frame,
92-byte slot-0 header invariance, stack headroom for `hwCpi`, and `cpiHandler` preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawPreProof

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawPreAux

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

private theorem readU64_linked_cpi (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8))
    (p : Ptr) :
    (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked).readU64 p =
      (serializeTxWithCpi c metas sg ix progId hCpi).readU64 p := rfl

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
  have hV := serializeTxWithLinkedCpi_valid_input_of_bounds c metas sg ix vaultProgId hCpi linked bounds
  have parsed := hV.parseIxOnly_valid
  obtain ⟨a0, entry, slot, uClk, hClk, hNavRun⟩ := pvWithdrawPreCpi_entry hPre
  obtain ⟨b, hNd, ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc⟩ :=
    withdrawBundleAll bounds (withdrawEntry_unlink entry)
  have evD : a0.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr ev
  have hClkFr := withdraw_clk_frame (s0 := s0) rfl hClk
  have hSz0 := slot_len_eq_pre b hNd 0 ((readU64_linked ..).symm.trans (ev ▸ entry.vaultSize))
  have hSz1 := slot_len_eq_pre b hNd 1 ((readU64_linked ..).symm.trans (er ▸ entry.receiptSize))
  have hVSpan : SpanValid (b.dataPtr 0) PvOff.size :=
    slot_data_spanValid b hNd 0 (Nat.le_of_eq hSz0.symm)
  have hRSpan : SpanValid (b.dataPtr 1) PvRecOff.size :=
    slot_data_spanValid b hNd 1 (Nat.le_of_eq hSz1.symm)
  have hParsedEq := (SvmStep.ok.inj (parsed.symm.trans entry.parsed)).1
  have hCountLe : entry.count.toNat ≤ 255 := by
    have hEq := congrArg Prod.fst hParsedEq
    dsimp only at hEq
    rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hV.lenLt64, txAccSpecs_length]
    exact bounds.1
  have hSpLo : 2296 ≤ uClk.stackSp.toNat := by
    have h1 := hClkFr.1
    have h2 : 2296 ≤ STACK_MEM_HI.toNat - 40 := by decide
    omega
  obtain ⟨mkt, ctx, cap, nav, nm0, uPend, vNav, aligned, hPendFr, hAlFr, hUpLo, hUpHi,
      hNavOk, hAlSt, hAlCpi, hB1Run⟩ :=
    pvWNavPre_facts (UInt64.le_iff_toNat_le.mp entry.enough.1) hCountLe hSpLo hClkFr.2.1 hNavRun
  have hInitFr : MemStackOr b.sPre s0 (fun _ => False) := fun _ _ => rfl
  have hFrPend : MemStackOr s0 uPend (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    rw [ev] at hPendFr
    exact (hClkFr.2.2.trans_union hPendFr).weaken (fun _ h => h.elim False.elim id)
  have hFrAl : MemStackOr s0 aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    rw [ev] at hAlFr
    exact (hClkFr.2.2.trans_union hAlFr).weaken (fun _ h => h.elim False.elim id)
  have hPendB3 : MemStackOr b.sPre uPend (BelowSlot3 b) :=
    (hInitFr.trans_union hFrPend).weaken (fun _ h =>
      h.elim False.elim (data_belowSlot3 b hNd (j := 0) (by decide) (by rw [hSz0]
                                                                        decide)))
  have hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b) :=
    (hInitFr.trans_union hFrAl).weaken (fun _ h =>
      h.elim False.elim (data_belowSlot3 b hNd (j := 0) (by decide) (by rw [hSz0]
                                                                        decide)))
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info (hNd 5)).2.1
  have hSz5 : (b.acct 5).data.size = PflOff.size.toNat := by
    have hLen : uPend.readU64 (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset) = PflOff.size := by
      unfold loadFreshPvNav at hNavOk
      svm_symexec hNavOk 10
      exact epfl ▸ hreq_2
    have hAdd : (b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset).toNat =
        (b.slotPtr 5).toNat + 80 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 80 < 2 ^ 64
                               omega)
    have hHdr := belowSlot3_readU64 b hNd hPendB3
      (p := b.slotPtr (5 : Fin 11).val + ABI.accDataLenOffset) (by omega) (by omega)
    exact slot_len_eq_pre b hNd 5 (hHdr.symm.trans hLen)
  have hPflSpan : SpanValid (b.dataPtr 5) PflOff.size :=
    slot_data_spanValid b hNd 5 (Nat.le_of_eq hSz5.symm)
  have hPflNavOf {u : SvmState} (hB3 : MemStackOr b.sPre u (BelowSlot3 b)) :
      vaultNavNat u (b.slotPtr 5) = vaultNavNat s0 (b.slotPtr 5) := by
    have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
    have hRd : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        u.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) =
          s0.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) :=
      fun off hFit => by
        have hSub := hPflSpan.field_noWrap hFit
        have hEq := belowSlot3_readU64 b hNd hB3 (p := b.dataPtr 5 + off) (by omega) (by omega)
        exact hEq.trans (readU64_linked ..).symm
    unfold vaultNavNat
    rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
  have hCapEq := loadFreshPvNav_totCap hUpLo hUpHi (epfl ▸ hPflSpan) hNavOk
  have hAlSp : 1304 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hLo : 3640 ≤ STACK_MEM_HI.toNat := by decide
    have := hAlSt.1
    have := hAlSt.2
    have := hClkFr.1
    have := hClkFr.2.1
    exact ⟨by omega, by omega⟩
  obtain ⟨rfl, rfl, rfl, uB1, hB1Fr, hB1St, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe, hTot1,
      hB1Cpi, hAppRun⟩ :=
    pvWB1Pre_bounds (ev ▸ hVSpan) (er ▸ hRSpan) (by omega) hAlSp.2 hB1Run
  have hNavPend := hPflNavOf hPendB3
  have hPtrEq : entry.slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 :=
    (congrArg (fun r => r.2.2.1.ptr) hParsedEq).symm
  have hLenEq : entry.slice.len = UInt64.ofNat ix.size :=
    (congrArg (fun r => r.2.2.1.len) hParsedEq).symm
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hEndNat : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    (b.validInputWithCpi hCpi).accPtr_toNat (Nat.le_refl b.specs.length)
  have hPtrNat : entry.slice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [hPtrEq, u64_add_toNat_noWrap (by change _ + 8 < 2 ^ 64
                                         rw [hEndNat]
                                         omega)]
    change _ + 8 = _
    rw [hEndNat]
  have hIx9 : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp entry.enough.2
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h9
    exact h9
  have hBurnS0 : s0.readU64 (entry.slice.ptr + 1) = byteArrayReadU64 ix 1 := by
    rw [hPtrEq]
    exact (readU64_linked ..).trans
      (serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) hIx9)
  have hBurnEq : aligned.readU64 (entry.slice.ptr + 1) = s0.readU64 (entry.slice.ptr + 1) := by
    have hSlot3 : (b.slotPtr 3).toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs).toNat := by
      have hL : 11 ≤ b.specs.length := by
        simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs b.specs.length).toNat
      rw [(b.validInputWithCpi hCpi).accPtr_toNat (by omega),
        (b.validInputWithCpi hCpi).accPtr_toNat (Nat.le_refl _)]
      have := accOffsetNat_mono (accs := b.specs) (by omega : 3 ≤ b.specs.length) (Nat.le_refl _)
      omega
    have hAdd : (entry.slice.ptr + 1).toNat = entry.slice.ptr.toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (by change _ + 1 < 2 ^ 64
                                     omega)
    exact (belowSlot3_readU64 b hNd hAlB3 (p := entry.slice.ptr + 1) (by omega) (by omega)).trans
      (readU64_linked ..).symm
  have hTotEq : aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      s0.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    hFrAl.readU64_outside hVSpan (by decide) (fun x hx hw => by
      have h1 := hVSpan.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
      have h2 := hVSpan.field_noWrap
        (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
      unfold inSpan at hx hw
      rw [h1.1] at hx
      rw [h2.1] at hw
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at hx
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
      omega)
  have hBurnLe : (s0.readU64 (entry.slice.ptr + 1)).toNat ≤
      (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD]
    exact Nat.le_trans hBurnCur hCurTot
  have hDead' : DEAD_PV_SHARES.toNat ≤ (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat -
      (s0.readU64 (entry.slice.ptr + 1)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD]
    exact hDead
  have hPayLe' : payout.toNat ≤ (s0.readU64 (entry.slice.ptr + 1)).toNat *
      vaultNavNat s0 (b.slotPtr 5) / (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := by
    rw [← hBurnEq, ← hTotEq, ← evD, ← hNavPend, ← epfl, ← hCapEq]
    exact hPayLe
  have hWrt0 : WritableSlot b 0 := ⟨hNd 0, metaIsWritable_of_slot_writable c metas sg ix
    vaultProgId b.hB (Nat.lt_of_lt_of_le (0 : Fin 11).isLt b.hLen) (b.hNonDup 0 (hNd 0)) (by
      have hw := entry.vaultWritable
      rw [ev] at hw
      exact hw)⟩
  have hFrAlPre : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) :=
    (hInitFr.trans_union hFrAl).weaken (fun _ h => h.elim False.elim id)
  obtain ⟨hSh2, hB2B3, hHdr0, hB2Cpi⟩ :=
    apply_post_frame (hCpi := hCpi) hNd ev er eo hSz0 hSz1 hVSpan hFrAlPre hB1Fr
      (by have := hB1St.1
          omega) (by have := hB1St.2
                     omega) (hBurnEq ▸ hAppRun) (by
        rw [hTot1, evD, hTotEq, hBurnEq]
        change _ = (serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64 _ - _
        rw [← readU64_linked_cpi c metas sg ix vaultProgId hCpi linked])
  have hSh2L : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      s0.readU64 (b.dataPtr 0 + PvOff.totalShares) - s0.readU64 (entry.slice.ptr + 1) :=
    hSh2.trans (congrArg (fun v => v - _) (readU64_linked_cpi ..).symm)
  have hAppSt := applyWithdraw_stackStep (by have := hB1St.1
                                             omega) (by have := hB1St.2
                                                        omega) hAppRun
  have hU2Cpi : uB2.cpiHandler = hCpi :=
    hB2Cpi.trans (hB1Cpi.trans (hAlCpi.trans
      (Percolator.Verify.TypedVaultQueueNiWithdrawCfg.getClockSlot_cpi
        (by change 40 ≤ STACK_MEM_HI.toNat
            decide) hClk)))
  have hSpLo2 : 1264 ≤ uB2.stackSp.toNat := by
    have := hB1St.1
    have := hAppSt.1
    omega
  have hSpHi2 : uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hB1St.2
    have := hAppSt.2
    omega
  exact ⟨b, s0.readU64 (entry.slice.ptr + 1), hNd, hWrt0, ev, er, eo, ed, edx, epfl, eauth, em,
    edv, etp, eperc, hBurnS0, by simpa only [hBurnEq] using hBurnPos, hBurnLe, hDead', hPayLe',
    hSh2L, hB2B3, hHdr0, hSpLo2, hSpHi2, hU2Cpi⟩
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
end Percolator.Verify.TypedVaultLpWithdrawPreProof
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawPreProof."
