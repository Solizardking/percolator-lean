import Percolator.Verify.TypedVaultQueueCpiWdKeys
import Percolator.Verify.TypedVaultQueueCpiWdFrame
import Percolator.Verify.TypedVaultQueueCpiWdMid
import Percolator.Verify.TypedVaultQueueCpiStagePriv
import Percolator.Verify.TypedVaultQueueLiveMath
import Percolator.Verify.TypedVaultQueueNiFixture
import LeanSVM.Verify.Hygiene

/-!
Pre-CPI extraction for compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`) on
`serializeTxWithLinkedCpi`: derives the 11-slot bundle, pinned `percProg`/`vaultPfl` keys,
exact share burn & payout bounds (plus exact queued payout formula when `delay > 0`),
`PrivCfg`, `withdrawFootprint`, slot-0 `[0..240)` preservation, and `hwCpi` continuation.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolVaultWdHelper Percolator.Verify.TypedSameSlotPoolVaultWdSteps
open Percolator.Verify.TypedSameSlotPoolVaultWdPre
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueCpiPriv
open Percolator.Verify.TypedVaultQueueCpiStagePriv Percolator.Verify.TypedVaultQueueCpiDepKeys
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiWdMid
open Percolator.Verify.TypedVaultQueueCpiWdKeys Percolator.Verify.TypedVaultQueueCpiWdFrame

/-- Extracts the full pre-CPI Op 3 (`WithdrawVault`) bundle, pinned keys, share/payout bounds,
exact queued payout formula (when `delay > 0`), `PrivCfg`, `withdrawFootprint`, slot-0 preservation
on `[0..240)`, and `hwCpi` continuation directly from `PercolatorVault.dispatch`. -/
theorem wd_dispatch_to_pre_cpi {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 3)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hLive : VaultLiveBound cfg c)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) = .ok () post) :
    let s0 := serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked
    ∃ (b : TxSlotBundle c metas sg ix cfg.vaultProgId 11)
      (a : Percolator.Verify.TypedVaultWithdrawExists.Accs)
      (burn payout mk nm : UInt64) (uB2 : SvmState),
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧
      [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
        [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
         b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧
      b.key 0 = cfg.vaultKey ∧ b.key 5 = cfg.lpPflKey ∧ b.key 10 = cfg.w.progId ∧
      burn = byteArrayReadU64 ix 1 ∧ 0 < burn.toNat ∧
      burn.toNat ≤ vaultTotalShares c cfg.vaultKey ∧
      DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burn.toNat ∧
      payout.toNat ≤ burn.toNat * vaultCapNav c cfg.lpPflKey / vaultTotalShares c cfg.vaultKey ∧
      (0 < (byteArrayReadU64 (c.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat →
        payout.toNat = proratedClaimPayout burn.toNat (vaultCapNav c cfg.lpPflKey)
          (vaultTotalShares c cfg.vaultKey)
          (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.exitCapPayout.toNat).toNat
          (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.pendingWithdrawShares.toNat).toNat) ∧
      MemStackOr b.sPre uB2 (withdrawFootprint b) ∧
      PrivCfg s0 uB2 ∧ 1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      11 + nm.toNat ≤ metas.length ∧ (0 < nm → mk = b.slotPtr 11) ∧
      AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 240 ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post := by
  have hHand := wd_dispatch_to_handler bounds hIx hOp run
  obtain ⟨a, entry0, slot, uClk, hRecOwn0, hClk, hNavRun⟩ := wd_entry_extra hHand
  have hPercKeyEq := wd_entry_perc_eq entry0 hHand
  let sCpi := serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix cfg.vaultProgId hCpi bounds
  have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := cfg.vaultProgId) bounds
  have hP0 := (SvmStep.ok.inj (hVL.parseIxOnly_valid.symm.trans entry0.parsed)).1
  have hMem0 : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).mem =
      (serializeTx c metas sg ix cfg.vaultProgId).mem :=
    serializeTxWithCpi_mem c metas sg ix cfg.vaultProgId hCpi
  have hSp0 : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).stackSp =
      STACK_MEM_HI := rfl
  let entry : WithdrawEntry ACC_MEM_LO sCpi a :=
    wdEntry_of_mem (linked_mem_eq c metas sg ix cfg.vaultProgId hCpi linked) entry0
      (by rw [← hP0]
          exact hV.parseIxOnly_valid)
  have hRecOwnCpi : readPubkey sCpi (a.receipt.dataPtr + PvRecOff.owner) = accKey sCpi a.owner := by
    simpa only [accKey, linked_readPubkey_eq] using hRecOwn0
  obtain ⟨b, pb⟩ := wd_pre_bundle bounds entry hRecOwnCpi
  have hCnt0 : entry0.count.toNat = metas.length := pb.cntNat
  have hSlice0 : entry0.slice = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ := pb.ixEq
  have hK0 : b.key 0 = cfg.vaultKey :=
    head_key_eq (Nat.lt_of_lt_of_le (by decide) b.hLen) hVaultMeta
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have evD : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr pb.ev
  have erD : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr pb.er
  have epflD : a.vaultPfl.dataPtr = b.dataPtr 5 := congrArg AccountView.dataPtr pb.epfl
  have hPreTot : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey := by
    have h := bundle_pre_vaultTotalShares_linked (hCpi := hCpi) (linked := linked) b 0 (pb.nd 0) hK0 hLive.1.1
    rw [linked_readU64_eq] at h
    exact h
  have hPreSlotU64 (k : Fin 11) (off : Nat) (hFit : off + 8 ≤ (b.acct k).data.size) :
      b.sPre.readU64 (b.dataPtr k.val + UInt64.ofNat off) =
        byteArrayReadU64 (c.acctOrEmpty (b.key k)).data off :=
    tx_data_u64 rfl bounds (Nat.lt_of_lt_of_le k.isLt b.hLen) (b.hNonDup k (pb.nd k)) hFit
  have hPreDel : b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
      byteArrayReadU64 (c.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat := by
    rw [← hK0]
    exact hPreSlotU64 0 PvOff.withdrawDelaySlots.toNat (by rw [pb.poolSz]
                                                           decide)
  have hPreCap : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout) =
      byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.exitCapPayout.toNat :=
    hPreSlotU64 1 PvRecOff.exitCapPayout.toNat (by rw [pb.recSz]
                                                   decide)
  have hPrePend : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
      byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.pendingWithdrawShares.toNat :=
    hPreSlotU64 1 PvRecOff.pendingWithdrawShares.toNat (by rw [pb.recSz]
                                                           decide)
  have hPrePerc : readPubkey b.sPre (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSz PvOff.percProg (by decide)).trans hLive.2.2.1
  have hPreVPfl : readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSz PvOff.vaultPortfolio (by decide)).trans hLive.2.2.2
  have hPreBurn : b.sPre.readU64 (entry0.slice.ptr + 1) = byteArrayReadU64 ix 1 := by
    rw [hSlice0]
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) pb.ixLen
  have hNavPreC : b.key 5 = cfg.lpPflKey → vaultNavNat b.sPre (b.slotPtr 5) = vaultCapNav c cfg.lpPflKey := by
    intro hK5
    have h := bundle_pre_vaultCapNav_linked (hCpi := hCpi) (linked := linked) b 5 (pb.nd 5) hK5 hLive.1.2.1
    unfold vaultNavNat at h ⊢
    rw [linked_readU64_eq, linked_readU64_eq] at h
    exact h
  have hK10 : b.key 10 = cfg.w.progId := by
    have hEq : accKey b.sPre (b.slotPtr 10) = readPubkey b.sPre (b.dataPtr 0 + PvOff.percProg) := by
      have h := hPercKeyEq
      rw [pb.epr, pb.ev] at h
      simp only [accKey, linked_readPubkey_eq, serializeTxWithCpi_readPubkey] at h
      exact h
    exact (b.slot_info (pb.nd 10)).2.2.2.1.symm.trans (hEq.trans hPrePerc)
  have hCountLe : entry0.count.toNat ≤ 255 := by
    have := bounds.1
    omega
  have hCount11 : 11 ≤ entry0.count.toNat := UInt64.le_iff_toNat_le.mp entry0.enough.1
  have hIxGe3 := wd_ix_ge_3 b hSlice0
  generalize serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked = s0 at hClk hSp0 hMem0 ⊢
  have hSpHi : s0.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat hSp0
  have hClkP := getClockSlot_priv (by rw [hSp0]
                                      decide) hClk
  have hClkE := wd_clock_extra (by rw [hSp0]
                                   decide) (by rw [hSp0]
                                               exact Nat.le_refl _) hClk
  have hClkSp : 2296 ≤ uClk.stackSp.toNat ∧ uClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hClkE.2.2.1.1
    have := hClkE.2.2.1.2
    have hHi : 2296 + 40 ≤ STACK_MEM_HI.toNat := by decide
    omega
  obtain ⟨mkt, ctx, cap, nav, nm, uPend, vNav, aligned, hPendFr, hAlFr, hUpLo, hUpHi,
      hNavOk, hAlSt, hFitN, hMktCur, hAlPriv, hB1Run⟩ :=
    wd_nav_priv_cap hCount11 hCountLe hClkSp.1 hClkSp.2 hNavRun
  have hClkFr0 : MemStackOr b.sPre uClk (fun _ => False) :=
    fun x hx => (hClkE.2.1 x hx).trans (congrFun hMem0 x)
  have hPendFr0 : MemStackOr b.sPre uPend (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) :=
    (hClkFr0.trans_union (evD ▸ hPendFr)).weaken (fun _ h => h.elim False.elim id)
  have hAlFr0 : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) :=
    (hClkFr0.trans_union (evD ▸ hAlFr)).weaken (fun _ h => h.elim False.elim id)
  have hPendB3 : MemStackOr b.sPre uPend (BelowSlot3 b) :=
    hPendFr0.weaken (fun _ h => data_belowSlot3 b pb.nd (j := 0) (by decide) (by rw [pb.poolSz]
                                                                                 decide) h)
  have hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b) :=
    hAlFr0.weaken (fun _ h => data_belowSlot3 b pb.nd (j := 0) (by decide) (by rw [pb.poolSz]
                                                                               decide) h)
  obtain ⟨hPflKeyU, hPflSzU⟩ := loadFreshPvNav_pfl_key hNavOk
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 := (b.slot_info (pb.nd 5)).2.1
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hV0Span : SpanValid (b.dataPtr 0) PvOff.size := evD ▸ pb.vspan
  have hR1Span : SpanValid (b.dataPtr 1) PvRecOff.size := erD ▸ pb.rspan
  have hK5 : b.key 5 = cfg.lpPflKey := by
    have hK5Add : (AccountView.keyPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (by change (b.slotPtr 5).toNat + 8 < 2 ^ 64
                                     omega)
    have hK5U : accKey uPend (b.slotPtr 5) = b.key 5 :=
      (readPubkey_eq_of_memEqRange (by omega) (fun x hx => belowSlot3_mem_ge b pb.nd hPendB3 (by
        unfold inSpan at hx
        rw [hK5Add] at hx
        omega))).trans (b.slot_info (pb.nd 5)).2.2.2.1
    have hVPflU : readPubkey uPend (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey :=
      (hPendFr0.readPubkey_outside hV0Span (by decide) (fun x hx hw => by
        have h1 := hV0Span.field_noWrap (by decide : PvOff.vaultPortfolio.toNat + 32 ≤ PvOff.size.toNat)
        have h2 := hV0Span.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
        unfold inSpan at hx hw
        rw [h1.1] at hx
        rw [h2.1] at hw
        change _ + 72 ≤ _ ∧ _ < _ + 72 + 32 at hx
        change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
        omega)).trans hPreVPfl
    rw [pb.epfl, evD] at hPflKeyU
    exact hK5U.symm.trans (hPflKeyU.trans hVPflU)
  have hSz5 : (b.acct 5).data.size = PflOff.size.toNat := by
    have hAdd : (b.slotPtr 5 + ABI.accDataLenOffset).toNat = (b.slotPtr 5).toNat + 80 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 80 < 2 ^ 64
                               omega)
    have hHdr := belowSlot3_readU64 b pb.nd hPendB3 (p := b.slotPtr 5 + ABI.accDataLenOffset) (by omega) (by omega)
    exact slot_len_eq_pre b pb.nd 5 (hHdr.symm.trans (pb.epfl ▸ hPflSzU))
  have hPflSpan : SpanValid (b.dataPtr 5) PflOff.size := slot_data_spanValid b pb.nd 5 (Nat.le_of_eq hSz5.symm)
  have hCapEq : cap.toNat = vaultCapNav c cfg.lpPflKey := by
    have h1 := loadFreshPvNav_totCap hUpLo hUpHi (epflD ▸ hPflSpan) hNavOk
    have hRd (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
        uPend.readU64 (b.dataPtr 5 + off) = b.sPre.readU64 (b.dataPtr 5 + off) := by
      have hSub := hPflSpan.field_noWrap hFit
      exact belowSlot3_readU64 b pb.nd hPendB3 (p := b.dataPtr 5 + off) (by omega) (by omega)
    rw [h1, pb.epfl, ← hNavPreC hK5]
    change (uPend.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
      (uPend.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat =
      (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
      (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat
    rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
  have hAlSp : 32 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hClkE.2.2.1.1
    have := hAlSt.1
    have := hAlSt.2
    have hLo : 32 + 40 + 2296 ≤ STACK_MEM_HI.toNat := by decide
    omega
  obtain ⟨payout, uB1, hB1Fr, hB1St, hB1Priv, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe,
      hQExact, hTot1, hB2Run⟩ := wd_b1_exact_queued pb.vspan pb.rspan hAlSp.1 hAlSp.2 hB1Run
  have hBurnAl : aligned.readU64 (entry0.slice.ptr + 1) = byteArrayReadU64 ix 1 :=
    (belowSlot3_readU64 b pb.nd hAlB3 hIxGe3.1 hIxGe3.2).trans hPreBurn
  obtain ⟨hV0Al, hR1Al⟩ := wd_al_v0_r1_read hV0Span hR1Span (evD ▸ erD ▸ pb.disjVR) hAlFr0
  have hB1Sp : 8 ≤ uB1.stackSp.toNat ∧ uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hB1St.1
    have := hB1St.2
    omega
  obtain ⟨uB2, hAppFr, hAppSt, hAppPriv, hCpiRun⟩ :=
    wd_b2_priv_frame pb.rFull pb.oSpan pb.disjRO hB1Sp.1 hB1Sp.2
      (UInt64.le_iff_toNat_le.mpr hBurnCur)
      (fun u hAppU => wd_cap_noWrap pb hAlB3 hB1Fr hPflSpan
        ((hNavPreC hK5).trans hCapEq.symm) hB1Sp.1 hB1Sp.2 hAppU) hB2Run
  have hU2Sp : 1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hAlSt.1
    have := hB1St.1
    have := hAppSt.1
    have := hAppSt.2
    have := hClkE.2.2.1.1
    have hBig : 1265 + 40 + 2296 + 24 + 8 ≤ STACK_MEM_HI.toNat := by decide
    omega
  obtain ⟨hFrB2, hS0240, hTotRd⟩ := wd_slot0_240_and_tot pb hAlFr0 hB1Fr hAppFr
  have hTot2 : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - byteArrayReadU64 ix 1 := by
    rw [hTotRd, ← evD, hTot1, evD, hV0Al PvOff.totalShares (by decide), hBurnAl]
  have hMk11 : 0 < nm → mkt = b.slotPtr 11 := fun hPos => by
    obtain ⟨w, hFrW, hCurW⟩ := hMktCur hPos
    exact wd_nextCursor_11 pb.nd
      (((hClkFr0.trans_union (evD ▸ hFrW)).weaken (fun _ h => h.elim False.elim id)).weaken
        (fun _ h => data_belowSlot3 b pb.nd (j := 0) (by decide) (by rw [pb.poolSz]
                                                                     decide) h))
      (hCnt0 ▸ hFitN) hPos (pb.epr ▸ hCurW)
  have hPrivAll : PrivCfg s0 uB2 :=
    ⟨hAppPriv.1.trans (hB1Priv.1.trans (hAlPriv.1.trans hClkP.1)),
     hAppPriv.2.1.trans (hB1Priv.2.1.trans (hAlPriv.2.1.trans hClkP.2.1)),
     hAppPriv.2.2.trans (hB1Priv.2.2.trans (hAlPriv.2.2.trans hClkP.2.2))⟩
  have hTotAl : (aligned.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = vaultTotalShares c cfg.vaultKey := by
    rw [evD, hV0Al PvOff.totalShares (by decide), hPreTot]
  refine ⟨b, a, byteArrayReadU64 ix 1, payout, mkt, nm, uB2, pb.nd, pb.poolWr, hBind, pb.poolSz,
    hK0, hK5, hK10, rfl, hBurnAl ▸ hBurnPos, hBurnAl ▸ hTotAl ▸ Nat.le_trans hBurnCur hCurTot,
    hBurnAl ▸ hTotAl ▸ hDead, hBurnAl ▸ hTotAl ▸ hCapEq ▸ hPayLe, ?_, hFrB2, hPrivAll,
    hU2Sp.1, hU2Sp.2, hCnt0 ▸ hFitN, hMk11, hS0240, hTot2, hCpiRun⟩
  intro hDelPos
  have hD : 0 < (aligned.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat := by
    rw [evD, hV0Al PvOff.withdrawDelaySlots (by decide), hPreDel]
    exact hDelPos
  have hQ := (hQExact hD).2.2
  rw [hBurnAl, hCapEq, hTotAl, erD, hR1Al PvRecOff.exitCapPayout (by decide),
    hR1Al PvRecOff.pendingWithdrawShares (by decide), hPreCap, hPrePend] at hQ
  exact hQ

#print axioms wd_dispatch_to_pre_cpi

end Percolator.Verify.TypedVaultQueueCpiWdPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdPre."
