import Percolator.Verify.TypedVaultQueueCpiWdPre
import Percolator.Verify.TypedVaultQueueCpiWdAuth
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Deliverable 1B: Authentic-CPI theorems for compiled `PercolatorVault.dispatch` Op 3
(`WithdrawVault`) under `executeChainTxnWithLinkedCpi` (BOTH `.direct` and `.committed` modes,
ZERO `VaultWithdrawCpiContract` assumption):
1. `vault_withdraw_dispatch_authentic`: LP B's withdrawal preserves `VaultLiveBound cfg`,
   preserves any read-only receipt `rKey`, keeps `c'.slot = c.slot`, and is non-dilutive.
2. `vault_withdraw_lp_a_claim_authentic`: LP A's delayed withdrawal under `AuthenticCpi`
   realizes the exact `proratedClaimPayout` debit from `vaultCapNav`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueCpiDepKeys
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiCommitAux
open Percolator.Verify.TypedVaultQueueCpiWdKeys Percolator.Verify.TypedVaultQueueCpiWdPre
open Percolator.Verify.TypedVaultQueueCpiWdAuth

private theorem wd_ratio_mono {nav tot burn payout : Nat}
    (hPayLe : payout ≤ burn * nav / tot) :
    nav * (tot - burn) ≤ (nav - payout) * tot := by
  have hMul : payout * tot ≤ burn * nav := by
    calc payout * tot ≤ (burn * nav / tot) * tot := Nat.mul_le_mul_right tot hPayLe
      _ ≤ burn * nav := Nat.div_mul_le_self (burn * nav) tot
  rw [Nat.mul_comm burn nav] at hMul
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

/-- Core authentic-CPI theorem for compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`)
on a successful run (`.ok () post`), covering BOTH `.direct` and `.committed` modes and
BOTH `payout = 0` and `payout > 0`, ZERO `VaultWithdrawCpiContract` assumption. -/
theorem vault_withdraw_dispatch_authentic_core {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {linked : List (List UInt8)}
    {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hLive : VaultLiveBound cfg c)
    (hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) linked) =
      .ok () post) :
    let c' := commitTx c metas sg post
    VaultLiveBound cfg c' ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - (byteArrayReadU64 ix 1).toNat ∧
    vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey ∧
    ∃ payout : UInt64,
      vaultCapNav c cfg.lpPflKey - vaultCapNav c' cfg.lpPflKey = payout.toNat ∧
      (0 < (byteArrayReadU64 (c.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat →
        ∀ m1, metas[1]? = some m1 →
          payout.toNat = proratedClaimPayout (byteArrayReadU64 ix 1).toNat
            (vaultCapNav c cfg.lpPflKey) (vaultTotalShares c cfg.vaultKey)
            (byteArrayReadU64 (c.acctOrEmpty m1.key).data PvRecOff.exitCapPayout.toNat).toNat
            (byteArrayReadU64 (c.acctOrEmpty m1.key).data PvRecOff.pendingWithdrawShares.toNat).toNat) := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  obtain ⟨b, a, burn, payout, mk, nm, uB2, hNd, hWr0, hBind, hSz0, hK0, hK5, hK10,
      hBurnEq, _, hBurnLe, hDead, hPayLe, hQExact, hFr, hPriv, hRoom, hHi,
      hFit, hMk11, hS0240, hTot2, hCpiRun⟩ :=
    wd_dispatch_to_pre_cpi bounds hIx hOp hVaultMeta hLive hRun
  have hM1 : ∀ m1, metas[1]? = some m1 → m1.key = b.key 1 := fun m1 hm1 => by
    have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
    rw [List.getElem?_eq_getElem h1] at hm1
    exact congrArg TxAccMeta.key (Option.some.inj hm1).symm
  have hQOut : 0 < (byteArrayReadU64 (c.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat →
      ∀ m1, metas[1]? = some m1 →
        payout.toNat = proratedClaimPayout (byteArrayReadU64 ix 1).toNat
          (vaultCapNav c cfg.lpPflKey) (vaultTotalShares c cfg.vaultKey)
          (byteArrayReadU64 (c.acctOrEmpty m1.key).data PvRecOff.exitCapPayout.toNat).toNat
          (byteArrayReadU64 (c.acctOrEmpty m1.key).data PvRecOff.pendingWithdrawShares.toNat).toNat := by
    intro hDel m1 hm1
    rw [hM1 m1 hm1, ← hBurnEq]
    exact hQExact hDel
  by_cases hPos : payout > 0
  · have hU2Cpi : uB2.cpiHandler = hCpi :=
      hPriv.1.trans (linked_cpi_handler_eq c metas sg ix cfg.vaultProgId hCpi linked)
    have hU2Priv : uB2.callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
      hPriv.2.1.trans (linked_caller_priv_eq c metas sg ix cfg.vaultProgId hCpi linked)
    obtain ⟨hWr5, hCapDelta, hPflRest, hPflOwn, hPflLen, hSlot0Post⟩ :=
      withdraw_cpi_authentic_trail b hNd hBind hFr hU2Cpi hU2Priv hK10 hFit hMk11 hRoom hHi hPos hCpiRun
    have hOrig0 : (txSlotLayout c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) b.hB).origLen
        ⟨⟨0, by rw [txAccSpecs_length]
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
    have hNavPre : vaultCapNav c cfg.lpPflKey =
        (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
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
    refine ⟨⟨⟨hVLive', hPflPost.1, hTotPos'⟩, hPflPost.2.1, hPin'⟩, hBurnEq ▸ hTot', ?_,
      payout, by omega, hQOut⟩
    rw [hTot', hNavPost]
    exact wd_ratio_mono hPayLe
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
    refine ⟨⟨⟨hVLive', hPflLive', hTotPos'⟩, hOpen', hPin'⟩, hBurnEq ▸ hTot', ?_,
      0, by rw [hNavEq]
            exact Nat.sub_self _, hQOut⟩
    rw [hTot', hNavEq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Deliverable 1B (LP B withdrawal): Compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`)
under `AuthenticCpi` (arbitrary `linked`, BOTH `.direct` and `.committed` modes, ZERO
`VaultWithdrawCpiContract`) preserves `VaultLiveBound cfg`, preserves any read-only receipt `rKey`,
keeps `c'.slot = c.slot`, and is non-dilutive. -/
theorem vault_withdraw_dispatch_authentic {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {linked : List (List UInt8)} {rKey : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false)
    (hLive : VaultLiveBound cfg c) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let c' := executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch
      metas sg ix hCpi linked
    VaultLiveBound cfg c' ∧ c'.accts rKey = c.accts rKey ∧ c'.slot = c.slot ∧
    vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  have hRO := executeChainTxnWithLinkedCpi_readOnly_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked (rKey := rKey) (fun m hm hWr hEq =>
      Bool.false_ne_true ((hRecRO m hm hEq).symm.trans hWr))
  have hSlot := executeChainTxnWithLinkedCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked
  unfold executeChainTxnWithLinkedCpi at hRO hSlot ⊢
  dsimp only at hRO hSlot ⊢
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) with
  | err _ _ => exact ⟨hLive, rfl, rfl, Nat.le_refl _⟩
  | ok _ post =>
      simp only [hRun] at hRO hSlot
      obtain ⟨hLive', _, hRatio, _⟩ :=
        vault_withdraw_dispatch_authentic_core bounds hIx hOp hVaultMeta hLive hRun
      exact ⟨hLive', hRO, hSlot, hRatio⟩

/-- Deliverable 1B (LP A queued claim): Compiled `PercolatorVault.dispatch` Op 3 (`WithdrawVault`)
by LP A in delayed mode (`delay > 0`) under `AuthenticCpi` debits `vaultCapNav` by LP A's exact
`proratedClaimPayout`. -/
theorem vault_withdraw_lp_a_claim_authentic {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {linked : List (List UInt8)} {rKey : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hRecMeta : ∃ m1, metas[1]? = some m1 ∧ m1.key = rKey)
    (hDelay : 0 < (byteArrayReadU64 (c.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat)
    (hLive : VaultLiveBound cfg c)
    (hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) linked) =
      .ok () post) :
    let c' := commitTx c metas sg post
    VaultLiveBound cfg c' ∧
    vaultCapNav c cfg.lpPflKey - vaultCapNav c' cfg.lpPflKey =
      proratedClaimPayout (byteArrayReadU64 ix 1).toNat
        (vaultCapNav c cfg.lpPflKey) (vaultTotalShares c cfg.vaultKey)
        (byteArrayReadU64 (c.acctOrEmpty rKey).data PvRecOff.exitCapPayout.toNat).toNat
        (byteArrayReadU64 (c.acctOrEmpty rKey).data PvRecOff.pendingWithdrawShares.toNat).toNat := by
  obtain ⟨hLive', _, _, payout, hDebit, hQ⟩ :=
    vault_withdraw_dispatch_authentic_core bounds hIx hOp hVaultMeta hLive hRun
  obtain ⟨m1, hm1, hK1⟩ := hRecMeta
  refine ⟨hLive', hDebit.trans (hK1 ▸ hQ hDelay m1 hm1)⟩

#print axioms vault_withdraw_dispatch_authentic
#print axioms vault_withdraw_lp_a_claim_authentic

end Percolator.Verify.TypedVaultQueueCpiWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWithdraw."
