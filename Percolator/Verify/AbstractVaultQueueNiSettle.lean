import Percolator.Verify.AbstractVaultQueueNiCommit
import Percolator.Verify.AbstractVaultSettleBook
import LeanSVM.Verify.Hygiene

/-!
# Vault Op 9 in the withdraw-queue non-interference trace (Issue #198)

Op 9 (`SettleMaturedWithdrawVault`) lets any keeper settle ANOTHER LP's matured request while LP A waits in
the queue. It burns that LP's whole queued request and pays at most the live pro-rata value, so like Op 3 it
never lowers the vault NAV per share.

* `vault_settle_dispatch_ratio_mono`: a successful Op 9 on a serialized transaction, cut at the pre-CPI state:
  canonical eleven-slot bundle, burn equal to the queued request, payout bounded by the live pro-rata value.
* `vault_settle_commit_preserves`: commit-level `VaultLive` and ratio monotonicity for Op 9, under the same
  Core CPI contract `VaultWithdrawCpiContract` as Op 3 (the payment run `hwCpi` is shared).
-/

namespace Percolator.Verify.AbstractVaultQueueNiSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractVaultDeposit Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractVaultQueueNiSteps Percolator.Verify.AbstractVaultQueueNiReadback
open Percolator.Verify.AbstractVaultQueueNiWithdrawAux Percolator.Verify.AbstractVaultQueueNiCommit
open Percolator.Verify.AbstractSameSlotPoolVaultWdPre Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper
open Percolator.Verify.AbstractVaultWithdrawExists (Accs hwCpi)
open Percolator.Verify.AbstractVaultSettleStage Percolator.Verify.AbstractVaultSettleBurn
open Percolator.Verify.AbstractVaultSettleBook Percolator.Verify.AbstractVaultSettleFrame

/-- **Op 9 pre-CPI cut for the queue trace (Issue #198)**: see the module comment. The burn is the receipt's
    queued request read from the serialized pre-state. -/
theorem vault_settle_dispatch_ratio_mono {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 9)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix vaultProgId 11) (a : Accs) (payout mk nm : UInt64) (uB2 : SvmState),
      (∀ i, b.nonDup i = true) ∧ WritableSlot b 0 ∧
      a.vault = b.slotPtr 0 ∧ a.vaultPfl = b.slotPtr 5 ∧
      0 < (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ≤
        (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      DEAD_PV_SHARES.toNat ≤ (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat -
        (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ∧
      payout.toNat ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat *
        vaultNavNat b.sPre (b.slotPtr 5) / (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat ∧
      hwCpi a payout mk nm uB2 = .ok () post ∧
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) -
          b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ∧
      vaultNavNat uB2 (b.slotPtr 5) = vaultNavNat b.sPre (b.slotPtr 5) ∧
      MemStackOr b.sPre uB2 (BelowSlot3 b) ∧
      AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 ∧
      uB2.cpiHandler = hCpi := by
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix vaultProgId hCpi bounds
  have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix vaultProgId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  obtain ⟨a, entry, slot, clocked, hRecOwn, _, hClk, hNav⟩ :=
    settle_entry (vault_dispatch_settle_run hV.parseIxOnly_valid read run)
  obtain ⟨b, pb⟩ := wd_pre_bundle_min bounds entry hRecOwn
  obtain ⟨hsp0, hslot0, hhand0, _⟩ := stc_fields c metas sg ix vaultProgId hCpi
  obtain ⟨cap, payout, mk, nm, u, st⟩ := settle_staged (hCpi := hCpi) bounds pb
    (serializeTxWithCpi_mem c metas sg ix vaultProgId hCpi) hsp0 hslot0 hClk hNav
  have burnLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans st.covered st.sharesLe)
  refine ⟨b, a, payout, mk, nm, u, pb.nd, pb.poolWr, pb.ev, pb.epfl, st.pendPos, burnLe, ?_, ?_, st.cpiRun,
    st.total, ?_, footprint_below_slot3 pb.nd st.frame, fun x hx => ?_, st.cfg.1.trans hhand0⟩
  · have dead := UInt64.le_iff_toNat_le.mp st.dead
    rw [u64_sub_toNat_noWrap burnLe] at dead
    exact dead
  · have pay := stPay_le cap (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)) (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout))
    rw [← st.payEq, st.capEq] at pay
    exact pay
  · unfold vaultNavNat
    rw [pfl_word pb.nd st.frame st.pflLen (off := PflOff.capital) (by decide),
      pfl_word pb.nd st.frame st.pflLen (off := PflOff.totalLockedMm) (by decide)]
  · refine st.slot0 x ?_
    unfold inSpan at hx ⊢
    change _ ≤ _ ∧ _ < _ + 92 at hx
    change _ ≤ _ ∧ _ < _ + 240
    omega

/-- **Op 9 commit-level liveness and ratio monotonicity (Issue #198)**: a keeper settling another LP's
    matured request keeps `VaultLive` and never lowers NAV per share. -/
theorem vault_settle_commit_preserves {vaultProgId percProgId vault vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (bounds : AgaveTxBounds c metas sg ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 9)
    (hK0 : (metas[0]?).map TxAccMeta.key = some vault)
    (hK5 : (metas[5]?).map TxAccMeta.key = some vaultPfl)
    (hCpiOk : VaultWithdrawCpiContract vaultProgId percProgId vault vaultPfl c metas sg ix hCpi) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
  | err _ _ => exact ⟨live, Nat.le_refl _⟩
  | ok res post =>
    cases res
    obtain ⟨b, a, payout, mk, nm, uB2, hNd, hw0, ev, epfl, _, hBurnLe, hDead,
      hPayLe, hCpiRun, hSh2, hNav2, hB2B3, hHdr0, hU2Cpi⟩ :=
      vault_settle_dispatch_ratio_mono bounds nonempty opcode run
    have key0 : b.key 0 = vault := bundle_key_of_getElem? b 0 hK0
    have key5 : b.key 5 = vaultPfl := bundle_key_of_getElem? b 5 hK5
    have hPreS : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat = vaultTotalShares c vault := by
      have h := bundle_pre_vaultTotalShares (hCpi := hCpi) b 0 (hNd 0) key0 live.1
      rw [serializeTxWithCpi_readU64] at h
      exact h
    have hPreN : vaultNavNat b.sPre (b.slotPtr 5) = vaultCapNav c vaultPfl := by
      have h := bundle_pre_vaultCapNav (hCpi := hCpi) b 5 (hNd 5) key5 live.2.1
      unfold vaultNavNat at h ⊢
      rw [serializeTxWithCpi_readU64, serializeTxWithCpi_readU64] at h
      exact h
    have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
    have hTotPos : 0 < (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := by omega
    by_cases hp : payout = 0
    · subst hp
      have hEqU : post = uB2 := vault_withdraw_zero_cpi_state hCpiRun
      subst hEqU
      obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hw0 key0 live.1 hHdr0
      have hV := slotReadback_isLiveVault hRb0 key0 live.1 hMag0
      have hV2 : vaultTotalShares (commitTx c metas sg post) vault =
          (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hV.2
      have hPflEq := zero_payout_pfl_unchanged b hNd key5 live.2.1 hB2B3
      have hPflLive' : isLiveVaultPfl percProgId (commitTx c metas sg post) vaultPfl := by
        obtain ⟨ap, hap, ho, hs, hm⟩ := live.2.1
        exact ⟨ap, hPflEq.trans hap, ho, hs, hm⟩
      have hCapEq' : vaultCapNav (commitTx c metas sg post) vaultPfl = vaultCapNav c vaultPfl := by
        unfold vaultCapNav Chain.acctOrEmpty
        rw [hPflEq]
      have hShNat : (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
          (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat -
            (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat := by
        rw [hSh2, u64_sub_toNat_noWrap hBurnLe]
      have hShPos' : 0 < vaultTotalShares (commitTx c metas sg post) vault := by
        rw [hV2, hShNat]
        omega
      refine ⟨⟨hV.1, hPflLive', hShPos'⟩, ?_⟩
      rw [hV2, hCapEq', ← hPreS, hShNat]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · obtain ⟨hHdr0P, hShP, hw5, hOwn5P, hLen5P, hMag5P, hNav5P⟩ :=
        hCpiOk b a payout mk nm uB2 post hNd key0 key5 hw0 ev epfl hU2Cpi hB2B3 hHdr0 hp hCpiRun
      obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hw0 key0 live.1
        (hHdr0.trans hHdr0P)
      obtain ⟨ap, hap, hOwnP, hSzP, _⟩ := live.2.1
      have hAcct5 : b.acct 5 = ap := by
        simp only [TxSlotBundle.acct, key5, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
      have hRb5 : SlotReadback b post 5 := readback_of_fields hw5
        (by
          rw [hAcct5, hOwnP]
          exact hOwn5P)
        (by
          rw [hAcct5, hSzP]
          exact congrArg UInt64.toNat hLen5P)
      have hV := slotReadback_isLiveVault hRb0 key0 live.1 hMag0
      have hP := slotReadback_isLiveVaultPfl hRb5 key5 live.2.1 hMag5P
      have hV2 : vaultTotalShares (commitTx c metas sg post) vault =
          (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hV.2
      have hP2 : vaultCapNav (commitTx c metas sg post) vaultPfl =
          vaultNavNat post (b.slotPtr 5) := hP.2
      have hShNat : (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
          (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat -
            (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat := by
        rw [hShP, hSh2, u64_sub_toNat_noWrap hBurnLe]
      have hShPos' : 0 < vaultTotalShares (commitTx c metas sg post) vault := by
        rw [hV2, hShNat]
        omega
      refine ⟨⟨hV.1, hP.1, hShPos'⟩, ?_⟩
      rw [hV2, hP2, ← hPreS, ← hPreN, hShNat, hNav5P, hNav2]
      exact (withdraw_ratio_mono (F := 0) hTotPos hBurnLe hPayLe).1

end Percolator.Verify.AbstractVaultQueueNiSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueNiSettle."
