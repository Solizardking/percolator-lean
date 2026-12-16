import Percolator.Verify.AbstractVaultQueueLiveWdPre
import Percolator.Verify.AbstractVaultLinkedWithdrawStage
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 from the handler run to the state before the receipt update (Issue #176).

`wd_run_to_b1` reads a successful compiled `handleWithdrawVault` on a linked transaction with no premise on
the vault: the eleven canonical slots, the writable vault and receipt owned by the vault program, and the
state `uB1` reached after the clock, the pending-share update, the NAV and spot checks, the pricing and the
supply write. At `uB1` memory above the stack differs from the entry state only inside the vault and receipt
data, the CPI configuration and `txDataAllocated` are those of the entry state, and the remaining run is
`hwB2` (receipt update, payment CPI, exit gate). It is `AbstractVaultQueueLiveWdPre.wd_dispatch_to_pre_cpi`
without the `VaultLiveBound` premise, stopped one stage earlier, with `TxKeep` added.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame Percolator Percolator.PercolatorVault
open AbstractShareLedgerTrace AbstractShareLedgerVaultWithdraw AbstractShareLedgerVaultWithdrawCommit
open AbstractSameSlotPoolVaultWdHelper AbstractSameSlotPoolVaultWdSteps
open AbstractSameSlotPoolVaultWdPre AbstractVaultLpDelta
open AbstractVaultDeposit AbstractVaultQueueNiSteps TypedQueueNiMath AbstractVaultQueueNiReadback
open AbstractVaultQueueNiWithdrawAux AbstractVaultQueueNiFixture AbstractVaultQueueLiveMath AbstractVaultQueueCpiPriv
open AbstractVaultQueueLiveStagePriv AbstractVaultQueueCpiDepKeys
open AbstractVaultQueueCpiDepFrame AbstractVaultQueueLiveWdMid
open AbstractVaultQueueLiveWdKeys AbstractVaultQueueLiveWdFrame AbstractVaultLinkedDepositTx
open AbstractVaultLinkedWithdrawStage

theorem wd_run_to_b1 {vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix vaultId hCpi linked) = .ok () post) :
    let s0 := serializeTxWithLinkedCpi c metas sg ix vaultId hCpi linked
    ∃ (b : TxSlotBundle c metas sg ix vaultId 11) (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs)
      (payout mk nm : UInt64) (uB1 : SvmState),
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧ WritableSlot b 1 ∧
      [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
        [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
         b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] ∧
      (b.acct 0).owner = vaultId ∧ (b.acct 1).owner = vaultId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      SpanValid (b.dataPtr 1) PvRecOff.size ∧
      b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
      uB1.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
        b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ∧
      MemStackOr b.sPre uB1 (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) ∧
      PrivCfg s0 uB1 ∧ TxKeep s0 uB1 ∧ 1273 ≤ uB1.stackSp.toNat ∧ uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      11 + nm.toNat ≤ metas.length ∧
      byteArrayReadU64 ix 1 ≤ b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a (byteArrayReadU64 ix 1)
        (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)) payout mk nm uB1 = .ok () post := by
  obtain ⟨a, entry0, slot, uClk, hRecOwn0, hClk, hNavRun⟩ := wd_entry_extra run
  let sCpi := serializeTxWithCpi c metas sg ix vaultId hCpi
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix vaultId hCpi bounds
  have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := vaultId) bounds
  have hP0 := (SvmStep.ok.inj (hVL.parseIxOnly_valid.symm.trans entry0.parsed)).1
  have hMem0 : (serializeTxWithLinkedCpi c metas sg ix vaultId hCpi linked).mem =
      (serializeTx c metas sg ix vaultId).mem :=
    serializeTxWithCpi_mem c metas sg ix vaultId hCpi
  have hSp0 : (serializeTxWithLinkedCpi c metas sg ix vaultId hCpi linked).stackSp = STACK_MEM_HI := rfl
  let entry : WithdrawEntry ACC_MEM_LO sCpi a :=
    wdEntry_of_mem (linked_mem_eq c metas sg ix vaultId hCpi linked) entry0
      (by
        rw [← hP0]
        exact hV.parseIxOnly_valid)
  have hRecOwnCpi : readPubkey sCpi (a.receipt.dataPtr + PvRecOff.owner) = accKey sCpi a.owner := by
    simpa only [accKey, linked_readPubkey_eq] using hRecOwn0
  obtain ⟨b, pb⟩ := wd_pre_bundle bounds entry hRecOwnCpi
  have hCnt0 : entry0.count.toNat = metas.length := pb.cntNat
  have hSlice0 : entry0.slice = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ := pb.ixEq
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have evD : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr pb.ev
  have erD : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr pb.er
  have hPreBurn : b.sPre.readU64 (entry0.slice.ptr + 1) = byteArrayReadU64 ix 1 := by
    rw [hSlice0]
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) pb.ixLen
  have hCountLe : entry0.count.toNat ≤ 255 := by
    have := bounds.1
    omega
  have hCount11 : 11 ≤ entry0.count.toNat := UInt64.le_iff_toNat_le.mp entry0.enough.1
  have hIxGe3 := wd_ix_ge_3 b hSlice0
  intro s0
  have hClkP := getClockSlot_priv (by
    rw [hSp0]
    decide) hClk
  have hClkT := getClockSlot_tx (by
    rw [hSp0]
    decide) hClk
  have hClkE := wd_clock_extra (by
    rw [hSp0]
    decide) (by
    rw [hSp0]
    exact Nat.le_refl _) hClk
  have hSpHi : s0.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat hSp0
  have hClkSp : 2296 ≤ uClk.stackSp.toNat ∧ uClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hClkE.2.2.1.1
    have h2 := hClkE.2.2.1.2
    have hHi : 2296 + 40 ≤ STACK_MEM_HI.toNat := by decide
    change s0.stackSp.toNat - 40 ≤ _ at h1
    change _ ≤ s0.stackSp.toNat at h2
    omega
  obtain ⟨mkt, ctx, cap, nav, nm, uPend, vNav, aligned, hPendFr, hAlFr, hUpLo, hUpHi,
      hNavOk, hAlSt, hFitN, hMktCur, hAlPriv, hAlTx, hB1Run⟩ :=
    wd_nav_keep hCount11 hCountLe hClkSp.1 hClkSp.2 hNavRun
  have hClkFr0 : MemStackOr b.sPre uClk (fun _ => False) :=
    fun x hx => (hClkE.2.1 x hx).trans (congrFun hMem0 x)
  have hAlFr0 : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) :=
    (hClkFr0.trans_union (evD ▸ hAlFr)).weaken (fun _ h => h.elim False.elim id)
  have hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b) :=
    hAlFr0.weaken (fun _ h => data_belowSlot3 b pb.nd (j := 0) (by decide) (by
      rw [pb.poolSz]
      decide) h)
  have hV0Span : SpanValid (b.dataPtr 0) PvOff.size := evD ▸ pb.vspan
  have hR1Span : SpanValid (b.dataPtr 1) PvRecOff.size := erD ▸ pb.rspan
  have hAlSp : 32 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hClkE.2.2.1.1
    change s0.stackSp.toNat - 40 ≤ _ at h1
    have := hAlSt.1
    have := hAlSt.2
    have hLo : 32 + 40 + 2296 ≤ STACK_MEM_HI.toNat := by decide
    omega
  obtain ⟨payout, uB1, hB1Fr, hB1St, hB1Priv, hB1Tx, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe,
      hQExact, hTot1, hB2Run⟩ := wd_b1_keep pb.vspan pb.rspan hAlSp.1 hAlSp.2 hB1Run
  have hBurnAl : aligned.readU64 (entry0.slice.ptr + 1) = byteArrayReadU64 ix 1 :=
    (belowSlot3_readU64 b pb.nd hAlB3 hIxGe3.1 hIxGe3.2).trans hPreBurn
  obtain ⟨hV0Al, hR1Al⟩ := wd_al_v0_r1_read hV0Span hR1Span (evD ▸ erD ▸ pb.disjVR) hAlFr0
  have hB1Sp : 1273 ≤ uB1.stackSp.toNat ∧ uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hClkE.2.2.1.1
    change s0.stackSp.toNat - 40 ≤ _ at h1
    have := hAlSt.1
    have := hAlSt.2
    have := hB1St.1
    have := hB1St.2
    have hBig : 1273 + 40 + 2296 + 24 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have sub {p sz off w : UInt64} (v : SpanValid p sz) (fit : off.toNat + w.toNat ≤ sz.toNat) {x : Ptr}
      (h : inSpan (p + off) w x) : inSpan p sz x := by
    have e := (v.field_noWrap fit).1
    unfold inSpan at h ⊢
    omega
  have hB1Fr' : MemStackOr aligned uB1 (fun x => inSpan (b.dataPtr 0 + PvOff.totalShares) 8 x ∨
      inSpan (b.dataPtr 1 + PvRecOff.cumShareSlots) 16 x) := evD ▸ erD ▸ hB1Fr
  have hPendB1 : uB1.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) :=
    (AbstractVaultDustSettleGeom.keepWord hB1Fr' hR1Span (by decide) fun x lo up w => by
      have dj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size := evD ▸ erD ▸ pb.disjVR
      have e1 := (hV0Span.field_noWrap
        (by decide : PvOff.totalShares.toNat + (8 : UInt64).toNat ≤ PvOff.size.toNat)).1
      have e2 := (hR1Span.field_noWrap
        (by decide : PvRecOff.cumShareSlots.toNat + (16 : UInt64).toNat ≤ PvRecOff.size.toNat)).1
      have c1 : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
      have c2 : PvRecOff.cumShareSlots.toNat = 136 := rfl
      have c3 : PvRecOff.pendingWithdrawShares.toNat = 88 := rfl
      have c4 : PvOff.size.toNat = 304 := rfl
      have c5 : PvRecOff.size.toNat = 152 := rfl
      have c6 : (8 : UInt64).toNat = 8 := rfl
      have c7 : (16 : UInt64).toNat = 16 := rfl
      unfold spansDisjoint at dj
      unfold inSpan at w
      rw [e1, e2] at w
      omega).trans (hR1Al PvRecOff.pendingWithdrawShares (by decide))
  have hFr : MemStackOr b.sPre uB1
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
    (hAlFr0.weaken fun _ h => Or.inl (sub hV0Span (by decide) h)).trans_same
      (hB1Fr'.weaken fun _ h => Or.imp (sub hV0Span (by decide)) (sub hR1Span (by decide)) h)
  have hPrivAll : PrivCfg s0 uB1 :=
    ⟨hB1Priv.1.trans (hAlPriv.1.trans hClkP.1), hB1Priv.2.1.trans (hAlPriv.2.1.trans hClkP.2.1),
     hB1Priv.2.2.trans (hAlPriv.2.2.trans hClkP.2.2)⟩
  rw [hBurnAl, erD, hR1Al PvRecOff.shares (by decide)] at hB2Run hBurnCur
  exact ⟨b, a, payout, mkt, nm, uB1, pb.nd, pb.poolWr, pb.recWr, hBind, pb.poolOwn, pb.recOwn, pb.poolSz,
    pb.recSz, hR1Span, pb.oldMag, hPendB1, hFr, hPrivAll, (hClkT.trans hAlTx).trans hB1Tx, hB1Sp.1, hB1Sp.2,
    hCnt0 ▸ hFitN,
    UInt64.le_iff_toNat_le.mpr hBurnCur, hB2Run⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawPre."
end Percolator.Verify.AbstractVaultLinkedWithdrawPre
