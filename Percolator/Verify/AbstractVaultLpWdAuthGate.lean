import Percolator.Verify.AbstractVaultLpWdAuthCpi
import Percolator.Verify.AbstractVaultLpWdNegDelta
import LeanSVM.Verify.Hygiene

/-!
Authentic linked-CPI post-debit exit-gate refinement for compiled `PercolatorVault.handleWithdrawVault`
under `serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`)
(Issue #150, Astra 6.3 P0 & P1 #1): derives the committed post-debit IM exit cap
`((pflOf postPfl).totalIm = 0 ∨ (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5)`,
exact `NegativeCollateralDelta`, exact share burn, `NavPerShareNonDecreasing`, and `VaultLiveAt`
directly from compiled `pvRequireExitGate` after genuine linked Core Op 7 execution, with ZERO
`deferredCoreCpiHandler` and ZERO assumed `hPostExit` premise.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWdAuthGate

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.ByteArrayReadbackTactic
open Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractVaultLpNavMath Percolator.Verify.AbstractVaultLpReceiptNi
open Percolator.Verify.AbstractVaultLpCoreFrame Percolator.Verify.AbstractVaultLpDelta
open Percolator.Verify.AbstractVaultLpWithdrawPre Percolator.Verify.AbstractVaultLpWithdrawPreProof
open Percolator.Verify.AbstractVaultLpVaultLink Percolator.Verify.AbstractVaultQueueNiSteps
open Percolator.Verify.AbstractVaultLpWdAuthAux Percolator.Verify.AbstractVaultLpWdAuthCpi
open Percolator.Verify.AbstractVaultLpWdNegDelta

/-- Authentic linked-CPI refinement for compiled `handleWithdrawVault` (`pvWithdrawPreCpi` +
`hwCpi`) under `serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`):
derives the committed post-debit exit gate `(pflOf postPfl).totalIm = 0 ∨ totalIm ≤ eq / 5`,
exact `NegativeCollateralDelta` (or zero-payout stutter), exact realized-equity debit, exact share
burn, `NavPerShareNonDecreasing`, and `VaultLiveAt` with ZERO `deferredCoreCpiHandler` and ZERO
assumed `hPostExit`. -/
theorem withdraw_authentic_pos_post_gate {cfg : VaultLpConfig} {c : Chain} {prePfl : ChainAcct}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hK0 : (metas[0]?).map TxAccMeta.key = some cfg.vaultKey)
    (hK5 : (metas[5]?).map TxAccMeta.key = some cfg.lpPflKey)
    (hK10 : (metas[10]?).map TxAccMeta.key = some cfg.w.progId)
    (hWr5 : ∀ m5, metas[5]? = some m5 → m5.isWritable = true)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hPflOwn : prePfl.owner = cfg.w.progId)
    (hPflSz : prePfl.data.size = PflOff.size.toNat)
    (hPflMag : byteArrayReadU32 prePfl.data 0 = MAGIC_PORTFOLIO)
    (hRoom : 1265 ≤ uB2.stackSp.toNat)
    (hFit : 11 + nm.toNat ≤ metas.length) (hNmLe : nm.toNat ≤ 8)
    (hTrailNd : ∀ j : Fin metas.length, 11 ≤ j.val → j.val < 11 + nm.toNat →
      ((txAccSpecs c metas sg)[j.val]'(by rw [txAccSpecs_length]
                                          exact j.isLt)).isDup = false)
    (hTrailMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler)
        [pubkeyToBytes cfg.w.progId]) =
      .ok (a, payout, mk, nm) uB2)
    (hCpiRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post) :
    let c' := commitTx c metas sg post
    let burn := byteArrayReadU64 ix 1
    ∃ postPfl,
      c'.accts cfg.lpPflKey = some postPfl ∧
      ((payout = 0 ∧ postPfl.owner = prePfl.owner ∧ postPfl.data = prePfl.data) ∨
        (0 < payout.toNat ∧ NegativeCollateralDelta prePfl postPfl payout)) ∧
      VaultRealizedEquity postPfl = VaultRealizedEquity prePfl - payout.toNat ∧
      0 < burn.toNat ∧ burn.toNat ≤ vaultTotalShares c cfg.vaultKey ∧
      DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burn.toNat ∧
      payout.toNat ≤ VaultRealizedEquity prePfl ∧
      payout.toNat * vaultTotalShares c cfg.vaultKey ≤ burn.toNat * VaultRealizedEquity prePfl ∧
      vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - burn.toNat ∧
      (0 < payout.toNat →
        ((pflOf postPfl).totalIm = 0 ∨
          (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5)) ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey c' := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  obtain ⟨b, burn, hNd, hWr0, ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc,
      hBurnEq, hBurnPos, hBurnLeS0, hDeadS0, hPayLeS0, hSh2, hFr, hHdr0, _, hHi, hU2Cpi⟩ :=
    pvWithdrawPreCpi_bounds_linked bounds hPre
  have h5Lt : 5 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have hKeyOf {k : Pubkey} (i : Fin 11) (h : (metas[i.val]?).map TxAccMeta.key = some k) : b.key i = k := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.hLen)] at h
    exact Option.some.inj h
  have hKey0 : b.key 0 = cfg.vaultKey := hKeyOf 0 hK0
  have hKey5 : b.key 5 = cfg.lpPflKey := hKeyOf 5 hK5
  have hKey10 : b.key 10 = cfg.w.progId := hKeyOf 10 hK10
  have hWr5 : WritableSlot b 5 := ⟨hNd 5, ChainLiveness.metaIsWritable_of_getElem metas h5Lt
    (hWr5 _ (List.getElem?_eq_getElem h5Lt))⟩
  have hTotPre : ((serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]).readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey :=
    AbstractVaultQueueNiReadback.bundle_pre_vaultTotalShares_linked b 0 (hNd 0) hKey0 hLive.1
  have hNavPre : vaultNavNat (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]) (b.slotPtr 5) = VaultRealizedEquity prePfl := by
    refine (AbstractVaultQueueNiReadback.bundle_pre_vaultCapNav_linked b 5 (hNd 5) hKey5
      ⟨prePfl, hPflLk, hPflOwn, hPflSz, hPflMag⟩).trans ?_
    unfold vaultCapNav VaultRealizedEquity Chain.acctOrEmpty
    rw [hPflLk]
    rfl
  have hBurnLe : burn.toNat ≤ vaultTotalShares c cfg.vaultKey := hTotPre ▸ hBurnLeS0
  have hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burn.toNat := hTotPre ▸ hDeadS0
  have hSh2Pre : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn := by
    simpa only [TxSlotBundle.sPre, SvmState.readU64, SvmState.readU32, serializeTxWithLinkedCpi_mem] using hSh2
  have hProRataE : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
      burn.toNat * VaultRealizedEquity prePfl :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by rw [← hNavPre, ← hTotPre]
                                             exact hPayLeS0)) (Nat.div_mul_le_self _ _)
  have hPayLeEq : payout.toNat ≤ VaultRealizedEquity prePfl :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hProRataE (by
      rw [Nat.mul_comm (VaultRealizedEquity prePfl)]
      exact Nat.mul_le_mul_right _ hBurnLe)) hLive.2
  by_cases hPos : payout > 0
  · obtain ⟨hPayCap, hCapPost, hRestPost, hPflLen, hPflOwnPost, hSlot0Post, hGate⟩ :=
      withdraw_authentic_cpi_pos_effects b hNd
        (by simp only [ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc]) hKey10 hFr hHdr0 hU2Cpi
        hRoom hHi hFit hNmLe hTrailNd hTrailMk hPos hCpiRun
    obtain ⟨hLive', hTot'⟩ := commit_slot0_live b (hNd 0) hWr0 hKey0 hLive hBurnLe hDead
      hHdr0 hSh2Pre hSlot0Post
    have hGateP := (exit_gate_compiled_spec hGate).2.2.resolve_left
      (fun h0 => absurd (h0 ▸ hPos) (by decide))
    have hA5 : b.acct 5 = prePfl := by
      simp only [TxSlotBundle.acct, hKey5, AgaveAuto.acctOrEmpty_eq_of_lookup hPflLk]
    have hRb5 : SlotReadback b post 5 := readback_of_fields hWr5
      (by rw [hA5, hPflOwn]
          exact hPflOwnPost)
      (by rw [hA5, hPflSz]
          exact congrArg UInt64.toNat hPflLen)
    let postPfl := (commitTx c metas sg post).acctOrEmpty (b.key 5)
    have hLkPost : (commitTx c metas sg post).accts cfg.lpPflKey = some postPfl := hKey5 ▸ hRb5.lookup
    have hSzPost : postPfl.data.size = PflOff.size.toNat := hRb5.data_size_eq.trans (hA5.symm ▸ hPflSz)
    have hData : postPfl.data = readByteArray post (b.dataPtr 5) PflOff.size.toNat :=
      hRb5.data_eq.trans (by rw [hA5, hPflSz]
                             rfl)
    have hSpan : (b.dataPtr 5).toNat + (b.acct 5).data.size < 2 ^ 64 := hRb5.span_valid.2
    rw [hA5, hPflSz] at hSpan
    have hByteEq : ∀ k, k < PflOff.size.toNat →
        (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
        byteArrayRead postPfl.data k = byteArrayRead prePfl.data k := by
      intro k hk hOut
      have hM := (b.slot_info (hNd 5)).2.2.2.2.2.2.2.2.2 k (hA5.symm ▸ hPflSz.symm ▸ hk)
      rw [hA5] at hM
      exact (byteArrayRead_of_readByteArray hData hk).trans ((hRestPost k hk hOut).trans hM)
    have hRd (off : UInt64) (hFitOff : off.toNat + 8 ≤ PflOff.size.toNat) :
        byteArrayReadU64 postPfl.data off.toNat = post.readU64 (b.dataPtr 5 + off) :=
      (byteArrayReadU64_of_readByteArray hData hFitOff (by omega)).trans (by rw [UInt64.ofNat_toNat])
    have hCapPre : (pflOf prePfl).capital = b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) :=
      (ChainLiveness.serializeTx_slot_readU64_at c metas sg ix cfg.vaultProgId b.hB h5Lt (b.hNonDup 5 (hNd 5))
        (show c.accts (b.key 5) = some prePfl from hKey5 ▸ hPflLk) PflOff.capital
        (by rw [hPflSz]
            decide)).symm
    have hCapRd : (pflOf postPfl).capital = (pflOf prePfl).capital - payout :=
      (hRd PflOff.capital (by decide)).trans (hCapPost.trans (congrArg (· - payout) hCapPre.symm))
    have hLockRd : (pflOf postPfl).totalLockedMm = (pflOf prePfl).totalLockedMm :=
      u64_eq_of_off hSzPost hPflSz hByteEq (by decide)
    have hGatePost : (pflOf postPfl).totalIm = 0 ∨
        (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 := by
      rw [← hRd PflOff.capital (by decide), ← hRd PflOff.totalLockedMm (by decide),
        ← hRd PflOff.totalIm (by decide)] at hGateP
      exact hGateP
    have hCapLe : payout.toNat ≤ (pflOf prePfl).capital.toNat := hCapPre.symm ▸ hPayCap
    have hRealEq : VaultRealizedEquity postPfl = VaultRealizedEquity prePfl - payout.toNat := by
      unfold VaultRealizedEquity
      rw [hCapRd, hLockRd, u64_sub_toNat_noWrap hCapLe]
      omega
    have hNeg : NegativeCollateralDelta prePfl postPfl payout :=
      negativeCollateralDelta_of_bytes (UInt64.lt_iff_toNat_lt.mp hPos) hCapLe
        (hRb5.owner_eq.trans (by rw [hA5])) hPflSz hSzPost hCapRd hByteEq (hGatePost.elim
          (fun h0 => Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat h0)) (Nat.zero_le _))
          (fun h5 => Nat.le_trans h5 (Nat.div_le_self _ _)))
    have hNav : NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c cfg.vaultKey) (vaultTotalShares (commitTx c metas sg post) cfg.vaultKey) := by
      rw [hRealEq, hTot']
      exact navPerShare_nonDecreasing_of_withdraw hBurnLe hPayLeEq hProRataE
    exact ⟨postPfl, hLkPost, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hPos, hNeg⟩, hRealEq,
      hBurnEq ▸ hBurnPos, hBurnEq ▸ hBurnLe, hBurnEq ▸ hDead, hPayLeEq, hBurnEq ▸ hProRataE,
      hBurnEq ▸ hTot', fun _ => hGatePost, hNav, hLive'⟩
  · obtain rfl : payout = 0 := UInt64.toNat_inj.mp
      (Nat.eq_zero_of_not_pos (fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)))
    obtain rfl : post = uB2 := vault_withdraw_zero_cpi_state hCpiRun
    obtain ⟨hLive', hTot'⟩ := commit_slot0_live b (hNd 0) hWr0 hKey0 hLive hBurnLe hDead
      hHdr0 hSh2Pre (fun _ _ _ => rfl)
    have hPflEq : (commitTx c metas sg post).accts cfg.lpPflKey = c.accts cfg.lpPflKey :=
      commitTx_acct_unchanged_of_memStackOr bounds hPflLk hFr (fun j hj hKJ hNdJ x hx hW => by
        obtain rfl : j = 5 := txAccSpecs_nonDup_unique c metas sg hj h5Lt hNdJ
          (b.hNonDup 5 (hNd 5)) (hKJ.trans hKey5.symm)
        have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat :=
          AbstractVaultQueueNiWithdrawAux.slot_ge_three b (j := 5) (by decide)
        have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
          (b.slot_info (hNd 5)).2.1
        have h1 : (b.slotPtr 5 + 40).toNat ≤ x.toNat := hx.1
        have h40 : (b.slotPtr 5 + 40).toNat = (b.slotPtr 5).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        exact Nat.not_lt_of_ge (Nat.le_trans hGe35 (by omega)) hW)
    refine ⟨prePfl, hPflEq.trans hPflLk, Or.inl ⟨rfl, rfl, rfl⟩, (Nat.sub_zero _).symm,
      hBurnEq ▸ hBurnPos, hBurnEq ▸ hBurnLe, hBurnEq ▸ hDead, Nat.zero_le _, by simp,
      hBurnEq ▸ hTot', fun h => False.elim (Nat.lt_irrefl 0 h), ?_, hLive'⟩
    rw [hTot']
    exact navPerShare_nonDecreasing_of_withdraw hBurnLe (Nat.zero_le _) (by simp)

#print axioms withdraw_authentic_pos_post_gate

end Percolator.Verify.AbstractVaultLpWdAuthGate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWdAuthGate."
