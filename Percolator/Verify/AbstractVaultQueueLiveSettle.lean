import Percolator.Verify.AbstractVaultQueueLiveWithdraw
import Percolator.Verify.AbstractVaultSettleBook
import LeanSVM.Verify.Hygiene

/-!
# Authentic-CPI theorems for compiled vault Op 9 `SettleMaturedWithdrawVault` (Issue #198)

While LP A waits in the withdraw queue, any keeper may settle ANOTHER LP's matured request with Op 9. These
theorems run Op 9 under the linked Core callee (`calleeLinkedProgramCpiHandler`, no assumed CPI contract):

* `settle_dispatch_to_pre_cpi`: the pre-CPI cut with pinned keys (vault, vault portfolio, Core program), the
  burn equal to the receipt's queued request, and the payout bounded by the live pro-rata value.
* `vault_settle_dispatch_authentic_core`: a successful Op 9 keeps `VaultLiveBound`, burns exactly the queued
  request from `totalShares`, and never lowers NAV per share.
* `vault_settle_dispatch_authentic`: the same on the executed chain, with any read-only receipt `rKey`
  byte-for-byte unchanged and the slot kept.
-/

namespace Percolator.Verify.AbstractVaultQueueLiveSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.Core Percolator.PercolatorVault
open AbstractShareLedgerTrace AbstractShareLedgerVault AbstractShareLedgerVaultWithdraw
open AbstractShareLedgerVaultWithdrawCommit
open AbstractShareLedgerVaultTrace AbstractShareLedgerVaultTakeoverCommit AbstractVaultLpDelta AbstractVaultDeposit
open AbstractOpenOwnerBase AbstractVaultQueueNiSteps TypedQueueNiMath AbstractVaultQueueNiReadback
open AbstractVaultQueueNiWithdrawAux AbstractVaultQueueLiveMath
open AbstractVaultQueueCpiDepKeys AbstractVaultQueueCpiDepFrame
open AbstractVaultQueueCpiCommitAux AbstractVaultQueueCpiPriv AbstractSameSlotPoolVaultWdPre
open AbstractVaultQueueLiveWdKeys AbstractVaultQueueLiveWdAuth
open AbstractVaultSettleStage AbstractVaultSettleBurn AbstractVaultSettleBook
open Percolator.Verify.AbstractVaultWithdrawExists (Accs hwCpi)

/-- **Op 9 pre-CPI cut under the linked Core callee (Issue #198)**: see the module comment. -/
theorem settle_dispatch_to_pre_cpi {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 9)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hLive : VaultLiveBound cfg c)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix cfg.vaultProgId 11) (a : Accs) (payout mk nm : UInt64) (uB2 : SvmState),
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧
      [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
        [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
         b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧
      b.key 0 = cfg.vaultKey ∧ b.key 5 = cfg.lpPflKey ∧ b.key 10 = cfg.w.progId ∧
      0 < (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ≤ vaultTotalShares c cfg.vaultKey ∧
      DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey -
        (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ∧
      payout.toNat ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat *
        vaultCapNav c cfg.lpPflKey / vaultTotalShares c cfg.vaultKey ∧
      MemStackOr b.sPre uB2 (withdrawFootprint b) ∧
      PrivCfg (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) uB2 ∧
      1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      11 + nm.toNat ≤ metas.length ∧ (0 < nm → mk = b.slotPtr 11) ∧
      AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 240 ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) = b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) -
        b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ∧
      hwCpi a payout mk nm uB2 = .ok () post := by
  have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := cfg.vaultProgId) bounds
  have hRd := ChainLiveness.serializeTx_ix_readU8 c metas sg ix cfg.vaultProgId bounds 0 hIx
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hRd
  obtain ⟨a, entry0, slot, uClk, hRecOwn0, hPercKeyEq, hClk, hNavRun⟩ :=
    settle_entry (vault_dispatch_settle_run hVL.parseIxOnly_valid hRd run)
  let sCpi := serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix cfg.vaultProgId hCpi bounds
  have hP0 := (SvmStep.ok.inj (hVL.parseIxOnly_valid.symm.trans entry0.parsed)).1
  let entry : WithdrawEntry ACC_MEM_LO sCpi a 1 :=
    wdEntry_of_mem (linked_mem_eq c metas sg ix cfg.vaultProgId hCpi linked) entry0 (by
      rw [← hP0]
      exact hV.parseIxOnly_valid)
  have hRecOwnCpi : readPubkey sCpi (a.receipt.dataPtr + PvRecOff.owner) = accKey sCpi a.owner := by
    simpa only [accKey, linked_readPubkey_eq] using hRecOwn0
  obtain ⟨b, pb⟩ := wd_pre_bundle_min bounds entry hRecOwnCpi
  have pb0 : WdPreBundle a entry0.count entry0.slice b 1 := pb
  have hMem0 : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).mem = b.sPre.mem :=
    serializeTxWithCpi_mem c metas sg ix cfg.vaultProgId hCpi
  have hSp0 : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).stackSp = STACK_MEM_HI := rfl
  have hSl0 : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).slot = c.slot := rfl
  obtain ⟨cap, payout, mk, nm, u, st⟩ := settle_staged (hCpi := hCpi) bounds pb0 hMem0 hSp0 hSl0 hClk hNavRun
  have hK0 : b.key 0 = cfg.vaultKey := head_key_eq (Nat.lt_of_lt_of_le (by decide) b.hLen) hVaultMeta
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have hPreTot : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat = vaultTotalShares c cfg.vaultKey := by
    have h := bundle_pre_vaultTotalShares_linked (hCpi := hCpi) (linked := linked) b 0 (pb.nd 0) hK0 hLive.1.1
    rw [linked_readU64_eq] at h
    exact h
  have hPrePerc : readPubkey b.sPre (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSz PvOff.percProg (by decide)).trans hLive.2.2.1
  have hPreVPfl : readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSz PvOff.vaultPortfolio (by decide)).trans hLive.2.2.2
  have hK5 : b.key 5 = cfg.lpPflKey := st.pflPin.trans hPreVPfl
  have hK10 : b.key 10 = cfg.w.progId := by
    have hEq : accKey b.sPre (b.slotPtr 10) = readPubkey b.sPre (b.dataPtr 0 + PvOff.percProg) := by
      have h := hPercKeyEq
      rw [pb.epr, pb.ev] at h
      simp only [accKey, linked_readPubkey_eq, serializeTxWithCpi_readPubkey] at h
      exact h
    exact (b.slot_info (pb.nd 10)).2.2.2.1.symm.trans (hEq.trans hPrePerc)
  have hNavPre : vaultNavNat b.sPre (b.slotPtr 5) = vaultCapNav c cfg.lpPflKey := by
    have h := bundle_pre_vaultCapNav_linked (hCpi := hCpi) (linked := linked) b 5 (pb.nd 5) hK5 hLive.1.2.1
    unfold vaultNavNat at h ⊢
    rw [linked_readU64_eq, linked_readU64_eq] at h
    exact h
  have burnLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans st.covered st.sharesLe)
  refine ⟨b, a, payout, mk, nm, u, pb.nd, pb.poolWr, hBind, pb.poolSz, hK0, hK5, hK10, st.pendPos,
    hPreTot ▸ burnLe, ?_, ?_,
    st.frame, st.cfg, st.room, st.hi, st.fitCount, st.trailEq, st.slot0, st.total, st.cpiRun⟩
  · have dead := UInt64.le_iff_toNat_le.mp st.dead
    rw [u64_sub_toNat_noWrap burnLe, hPreTot] at dead
    exact dead
  · have pay := stPay_le cap (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)) (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout))
    rw [← st.payEq, st.capEq, hNavPre, hPreTot] at pay
    exact pay

/-- **Op 9 under the authentic Core CPI (Issue #198)**: a successful settle keeps `VaultLiveBound`, burns
    exactly the receipt's queued request from `totalShares`, and is non-dilutive. Both payout branches are
    covered, with ZERO `VaultWithdrawCpiContract` assumption. -/
theorem vault_settle_dispatch_authentic_core {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {linked : List (List UInt8)}
    {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 9)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hLive : VaultLiveBound cfg c)
    (hRun : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) linked) =
      .ok () post) :
    VaultLiveBound cfg (commitTx c metas sg post) ∧
    vaultTotalShares (commitTx c metas sg post) cfg.vaultKey < vaultTotalShares c cfg.vaultKey ∧
    vaultCapNav c cfg.lpPflKey * vaultTotalShares (commitTx c metas sg post) cfg.vaultKey ≤
      vaultCapNav (commitTx c metas sg post) cfg.lpPflKey * vaultTotalShares c cfg.vaultKey := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  obtain ⟨b, a, payout, mk, nm, uB2, hNd, hWr0, hBind, hSz0, hK0, hK5, hK10, hBurnPos, hBurnLe, hDead, hPayLe, hFr,
      hPriv, hRoom, hHi, hFit, hMk11, hS0240, hTot2, hCpiRun⟩ :=
    settle_dispatch_to_pre_cpi bounds hIx hOp hVaultMeta hLive hRun
  have hTotPos : 0 < vaultTotalShares c cfg.vaultKey := hLive.1.2.2
  have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
  by_cases hPos : payout > 0
  · have hU2Cpi : uB2.cpiHandler = hCpi :=
      hPriv.1.trans (linked_cpi_handler_eq c metas sg ix cfg.vaultProgId hCpi linked)
    have hU2Priv : uB2.callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
      hPriv.2.1.trans (linked_caller_priv_eq c metas sg ix cfg.vaultProgId hCpi linked)
    obtain ⟨hWr5, hCapDelta, hPflRest, hPflOwn, hPflLen, hSlot0Post⟩ :=
      withdraw_cpi_authentic_trail b hNd hBind hFr hU2Cpi hU2Priv hK10 hFit hMk11 hRoom hHi hPos hCpiRun
    have hOrig0 : (txSlotLayout c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) b.hB).origLen
        ⟨⟨0, by
          rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le (by decide) b.hLen⟩, b.hNonDup 0 (hNd 0)⟩ = PvOff.size.toNat :=
      (slot_origLen_eq_acct_size b 0 (hNd 0)).trans hSz0
    obtain ⟨hVLive', hPin', hTot', hTotPos'⟩ :=
      wd_slot0_commit b hNd hWr0 hSz0 hK0 hLive hBurnLe hDead hS0240 hTot2
        (fun x hLo hHi0 => hSlot0Post x hLo (Nat.lt_of_lt_of_eq hHi0 (by
          congr 1
          congr 1
          exact hOrig0.symm)))
    have hSuf := withdraw_suffix_frame b hNd hFr
    have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
    have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 := (b.slot_info (hNd 5)).2.1
    have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
    have hU5Mem (off : Nat) (hOff : off < PflOff.size.toNat) :
        uB2.mem (b.dataPtr 5 + UInt64.ofNat off) = b.sPre.mem (b.dataPtr 5 + UInt64.ofNat off) := by
      have hPflSz : PflOff.size.toNat = 976 := rfl
      have hAdd : (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact hSuf _ (by omega)
    have hPflPost := openPortfolio_of_slot_cap_delta b 5 hWr5 hK5 hLive.2.1 hPflOwn hPflLen
      (fun off hOff hDisj => (hPflRest off hOff hDisj).trans (hU5Mem off hOff))
    have hCapPre : uB2.readU64 (b.dataPtr 5 + PflOff.capital) =
        b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) := by
      have hCapOff : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
      have hPflSz : PflOff.size.toNat = 976 := rfl
      have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := PflOff.capital) (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [hAdd] at hx
        exact hSuf x (by omega))
    have hNavPre : vaultCapNav c cfg.lpPflKey = (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
          (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat := by
      have h := (bundle_pre_vaultCapNav_linked (hCpi := hCpi) (linked := linked) b 5 (hNd 5) hK5 hLive.1.2.1).symm
      unfold vaultNavNat at h
      rw [linked_readU64_eq, linked_readU64_eq] at h
      exact h
    have hPayCap : payout.toNat ≤ (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat :=
      hCapPre ▸ hCapDelta.1
    have hNavPost : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey =
        vaultCapNav c cfg.lpPflKey - payout.toNat := by
      have hEqPost : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey =
          (post.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
            (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat := hPflPost.2.2
      rw [hEqPost, hCapDelta.2, hCapPre, u64_sub_toNat_noWrap hPayCap, hNavPre]
      omega
    refine ⟨⟨⟨hVLive', hPflPost.1, hTotPos'⟩, hPflPost.2.1, hPin'⟩, ?_, ?_⟩
    · rw [hTot']
      exact Nat.sub_lt hTotPos hBurnPos
    · rw [hTot', hNavPost]
      exact (withdraw_ratio_mono (F := 0) hTotPos hBurnLe hPayLe).1
  · have hP0 : payout = 0 := UInt64.toNat_inj.mp (by
      have hLe : payout.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
      change payout.toNat = 0
      omega)
    subst hP0
    have hEqU : post = uB2 := vault_withdraw_zero_cpi_state hCpiRun
    subst hEqU
    obtain ⟨hVLive', hPin', hTot', hTotPos'⟩ :=
      wd_slot0_commit b hNd hWr0 hSz0 hK0 hLive hBurnLe hDead hS0240 hTot2 (fun _ _ _ => rfl)
    have hPflEq := wd_zero_pfl_unchanged b hNd hK5 hLive.1.2.1 hFr
    have hPflLive' : isLiveVaultPfl cfg.w.progId (commitTx c metas sg post) cfg.lpPflKey := by
      obtain ⟨ap, hap, ho, hs, hm⟩ := hLive.1.2.1
      exact ⟨ap, hPflEq.trans hap, ho, hs, hm⟩
    have hOpen' : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda
        (commitTx c metas sg post) cfg.lpPflKey := by
      obtain ⟨ap, hap, hL, hOwn⟩ := hLive.2.1
      exact ⟨ap, hPflEq.trans hap, hL, hOwn⟩
    have hNavEq : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey = vaultCapNav c cfg.lpPflKey := by
      unfold vaultCapNav Chain.acctOrEmpty
      rw [hPflEq]
    refine ⟨⟨⟨hVLive', hPflLive', hTotPos'⟩, hOpen', hPin'⟩, ?_, ?_⟩
    · rw [hTot']
      exact Nat.sub_lt hTotPos hBurnPos
    · rw [hTot', hNavEq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- **Keeper Op 9 during LP A's queue window (Issue #198)**: compiled `PercolatorVault.dispatch` Op 9 under
    the authentic Core CPI (arbitrary `linked`) preserves `VaultLiveBound cfg`, leaves any read-only receipt
    `rKey` unchanged, keeps the slot, and is non-dilutive. -/
theorem vault_settle_dispatch_authentic {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {linked : List (List UInt8)} {rKey : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 9)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false)
    (hLive : VaultLiveBound cfg c) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let c' := executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi linked
    VaultLiveBound cfg c' ∧ c'.accts rKey = c.accts rKey ∧ c'.slot = c.slot ∧
    vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  have hRO := executeChainTxnWithLinkedCpi_readOnly_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked (rKey := rKey) (fun m hm hWr hEq =>
      Bool.false_ne_true ((hRecRO m hm hEq).symm.trans hWr))
  have hSlot := executeChainTxnWithLinkedCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi linked
  unfold executeChainTxnWithLinkedCpi at hRO hSlot ⊢
  dsimp only at hRO hSlot ⊢
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) with
  | err _ _ => exact ⟨hLive, rfl, rfl, Nat.le_refl _⟩
  | ok _ post =>
      simp only [hRun] at hRO hSlot
      obtain ⟨hLive', _, hRatio⟩ := vault_settle_dispatch_authentic_core bounds hIx hOp hVaultMeta hLive hRun
      exact ⟨hLive', hRO, hSlot, hRatio⟩

end Percolator.Verify.AbstractVaultQueueLiveSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveSettle."
