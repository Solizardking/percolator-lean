import Percolator.Verify.TypedVaultLpWdAuthCpi
import Percolator.Verify.TypedVaultLpWdNegDelta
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

namespace Percolator.Verify.TypedVaultLpWdAuthGate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawPreProof
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultLpWdAuthAux Percolator.Verify.TypedVaultLpWdAuthCpi
open Percolator.Verify.TypedVaultLpWdNegDelta

/-- Authentic linked-CPI refinement for compiled `handleWithdrawVault` (`pvWithdrawPreCpi` +
`hwCpi`) under `serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`):
derives the committed post-debit exit gate `(pflOf postPfl).totalIm = 0 ∨ totalIm ≤ eq / 5`,
exact `NegativeCollateralDelta` (or zero-payout stutter), exact realized-equity debit, exact share
burn, `NavPerShareNonDecreasing`, and `VaultLiveAt` with ZERO `deferredCoreCpiHandler` and ZERO
assumed `hPostExit`. -/
theorem withdraw_authentic_pos_post_gate {cfg : VaultLpConfig} {c : Chain} {prePfl : ChainAcct}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 post : SvmState}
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
    (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post) :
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
  have h0Lt : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have h5Lt : 5 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have h10Lt : 10 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have hKey0 : b.key 0 = cfg.vaultKey := by
    rw [List.getElem?_eq_getElem h0Lt] at hK0
    exact Option.some.inj hK0
  have hKey5 : b.key 5 = cfg.lpPflKey := by
    rw [List.getElem?_eq_getElem h5Lt] at hK5
    exact Option.some.inj hK5
  have hKey10 : b.key 10 = cfg.w.progId := by
    rw [List.getElem?_eq_getElem h10Lt] at hK10
    exact Option.some.inj hK10
  have hWr5M : metaIsWritable metas cfg.lpPflKey = true := by
    have hW := hWr5 (metas[5]'h5Lt) (List.getElem?_eq_getElem h5Lt)
    unfold metaIsWritable
    apply List.any_eq_true.mpr
    exact ⟨metas[5]'h5Lt, List.getElem_mem h5Lt, by simp [show (metas[5]'h5Lt).key = cfg.lpPflKey from hKey5, hW]⟩
  have hRdS0 (p : Ptr) : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]).readU64 p = b.sPre.readU64 p := by
    simp only [TxSlotBundle.sPre, SvmState.readU64, SvmState.readU32, serializeTxWithLinkedCpi_mem]
  have hTotPre : ((serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]).readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey := by
    rw [hRdS0]
    exact TypedVaultQueueNiReadback.bundle_pre_vaultTotalShares b 0 (hNd 0) hKey0 hLive.1
  have hNavPre : vaultNavNat (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]) (b.slotPtr 5) = VaultRealizedEquity prePfl := by
    have hCapNav := TypedVaultQueueNiReadback.bundle_pre_vaultCapNav (hCpi := hCpi) b 5 (hNd 5) hKey5
      ⟨prePfl, hPflLk, hPflOwn, hPflSz, hPflMag⟩
    have hEqV : vaultCapNav c cfg.lpPflKey = VaultRealizedEquity prePfl := by
      unfold vaultCapNav VaultRealizedEquity Chain.acctOrEmpty
      rw [hPflLk]
      rfl
    have hNavEq : vaultNavNat (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi
        [pubkeyToBytes cfg.w.progId]) (b.slotPtr 5) = vaultNavNat (b.sPreCpi hCpi) (b.slotPtr 5) := by
      simp only [vaultNavNat, TxSlotBundle.sPreCpi, SvmState.readU64, SvmState.readU32,
        serializeTxWithLinkedCpi_mem, serializeTxWithCpi_mem]
    exact hNavEq.trans (hCapNav.trans hEqV)
  have hBurnLe : burn.toNat ≤ vaultTotalShares c cfg.vaultKey := hTotPre ▸ hBurnLeS0
  have hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burn.toNat := hTotPre ▸ hDeadS0
  have hSh2Pre : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn :=
    hSh2.trans (congrArg (fun v => v - burn) (hRdS0 _))
  have hProRataE : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
      burn.toNat * VaultRealizedEquity prePfl :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by rw [← hNavPre, ← hTotPre]
                                             exact hPayLeS0)) (Nat.div_mul_le_self _ _)
  have hPayLeEq : payout.toNat ≤ VaultRealizedEquity prePfl :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hProRataE (by
      rw [Nat.mul_comm (VaultRealizedEquity prePfl)]
      exact Nat.mul_le_mul_right _ hBurnLe)) hLive.2
  by_cases hPos : payout > 0
  · have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
        [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
         b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
      simp only [ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc]
    obtain ⟨hPayCap, hCapPost, hRestPost, hPflLen, hPflOwnPost, hSlot0Post, hGate⟩ :=
      withdraw_authentic_cpi_pos_effects b hNd hBind hKey10 hFr hHdr0 hU2Cpi hRoom hHi
        hFit hNmLe hTrailNd hTrailMk hPos hCpiRun
    obtain ⟨hLive', hTot'⟩ := commit_slot0_live b (hNd 0) hWr0 hKey0 hLive hBurnLe hDead
      hHdr0 hSh2Pre hSlot0Post
    have hGateP := pvRequireExitGate_pos_spec hPos hGate
    have hA5 : b.acct 5 = prePfl := by
      simp only [TxSlotBundle.acct, hKey5, AgaveAuto.acctOrEmpty_eq_of_lookup hPflLk]
    have hRb5 : SlotReadback b post 5 := readback_of_fields ⟨hNd 5, hKey5.symm ▸ hWr5M⟩
      (by rw [hA5, hPflOwn]
          exact hPflOwnPost)
      (by rw [hA5, hPflSz]
          exact congrArg UInt64.toNat hPflLen)
    let postPfl := (commitTx c metas sg post).acctOrEmpty (b.key 5)
    have hLkPost : (commitTx c metas sg post).accts cfg.lpPflKey = some postPfl := hKey5 ▸ hRb5.lookup
    have hSzPost : postPfl.data.size = PflOff.size.toNat := hRb5.data_size_eq.trans (hA5.symm ▸ hPflSz)
    have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (hNd 5)).2.1
    have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
    have hByteEq : ∀ k, k < PflOff.size.toNat →
        (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
        byteArrayRead postPfl.data k = byteArrayRead prePfl.data k := by
      intro k hk hOut
      have hKPre : k < prePfl.data.size := hPflSz ▸ hk
      have hKPost : k < postPfl.data.size := hSzPost ▸ hk
      have hP1 : byteArrayRead postPfl.data k = post.mem (b.dataPtr 5 + UInt64.ofNat k) := by
        rw [hRb5.data_eq]
        unfold byteArrayRead readByteArray
        have hSz : (ByteArray.mk (Array.ofFn (n := (b.acct 5).data.size) fun i =>
            post.mem (b.dataPtr (5 : Fin 11).val + UInt64.ofNat i.val))).size = prePfl.data.size := by
          simp only [ByteArray.size, Array.size_ofFn, hA5]
        rw [dite_eq_left_of_eq_true (eq_true (hSz.symm ▸ hKPre))]
        exact Array.getElem_ofFn _
      have hP0 : b.sPre.mem (b.dataPtr 5 + UInt64.ofNat k) = byteArrayRead prePfl.data k := by
        have hM := (b.slot_info (hNd 5)).2.2.2.2.2.2.2.2.2 k (hA5.symm ▸ hKPre)
        simpa only [hA5, show AccountView.dataPtr (b.slotPtr (5 : Fin 11).val) = b.dataPtr 5 from rfl] using hM
      exact hP1.trans ((hRestPost k hk hOut).trans hP0)
    have hRd (off : UInt64) (hFitOff : off.toNat + 8 ≤ PflOff.size.toNat) :
        byteArrayReadU64 postPfl.data off.toNat = post.readU64 (b.dataPtr 5 + off) := by
      have hOffEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) +
          UInt64.ofNat off.toNat = b.dataPtr 5 + off := by
        rw [UInt64.ofNat_toNat]
        rfl
      rw [← hOffEq]
      exact commitTx_slot_readU64 c metas sg post (j := 5) h5Lt hKey5 (b.hNonDup 5 (hNd 5)) hWr5M
        hLkPost off.toNat (hSzPost ▸ hFitOff) (by
          change (b.dataPtr 5).toNat + off.toNat + 8 ≤ 2 ^ 64
          have : PflOff.size.toNat ≤ 10240 := by decide
          omega)
    have hCapPre : (pflOf prePfl).capital = b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) := by
      have hRdPre := (b.slot_info (hNd 5)).2.2.2.2.2.2.2.2.2
      have hB : ∀ k, k < 8 → b.sPre.mem (b.dataPtr 5 + PflOff.capital + UInt64.ofNat k) =
          byteArrayRead prePfl.data (PflOff.capital.toNat + k) := fun k hk => by
        have hK : PflOff.capital.toNat + k < prePfl.data.size := by
          rw [hPflSz]
          have : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
          omega
        rw [u64_add_assoc, show PflOff.capital + UInt64.ofNat k = UInt64.ofNat (PflOff.capital.toNat + k) from by
          rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
        simpa only [hA5, show AccountView.dataPtr (b.slotPtr (5 : Fin 11).val) = b.dataPtr 5 from rfl]
          using hRdPre (PflOff.capital.toNat + k) (hA5.symm ▸ hK)
      have h0 : b.sPre.mem (b.dataPtr 5 + PflOff.capital) =
          byteArrayRead prePfl.data PflOff.capital.toNat := by
        simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using hB 0 (by decide)
      unfold pflOf PortfolioHeader.readBytes byteArrayReadU64 byteArrayReadU32
      simp only [SvmState.readU64, SvmState.readU32, u64_add_assoc]
      change ((byteArrayRead prePfl.data PflOff.capital.toNat).toUInt32 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 1)).toUInt32 <<< 8 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 2)).toUInt32 <<< 16 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 3)).toUInt32 <<< 24).toUInt64 |||
        ((byteArrayRead prePfl.data (PflOff.capital.toNat + 4)).toUInt32 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 5)).toUInt32 <<< 8 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 6)).toUInt32 <<< 16 |||
          (byteArrayRead prePfl.data (PflOff.capital.toNat + 7)).toUInt32 <<< 24).toUInt64 <<< 32 = _
      rw [← h0, ← hB 1 (by decide), ← hB 2 (by decide), ← hB 3 (by decide),
        ← hB 4 (by decide), ← hB 5 (by decide), ← hB 6 (by decide), ← hB 7 (by decide)]
      simp only [u64_add_assoc]
      rfl
    have hCapRd : (pflOf postPfl).capital = (pflOf prePfl).capital - payout :=
      (hRd PflOff.capital (by decide)).trans (hCapPost.trans (congrArg (· - payout) hCapPre.symm))
    have hLockRd : (pflOf postPfl).totalLockedMm = (pflOf prePfl).totalLockedMm :=
      u64_eq_of_off hSzPost hPflSz hByteEq (by decide)
    have hImRd : (pflOf postPfl).totalIm = post.readU64 (b.dataPtr 5 + PflOff.totalIm) :=
      hRd PflOff.totalIm (by decide)
    have hGatePost : (pflOf postPfl).totalIm = 0 ∨
        (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 := by
      unfold VaultRealizedEquity
      rw [show (pflOf postPfl).capital = post.readU64 (b.dataPtr 5 + PflOff.capital) from
            hRd PflOff.capital (by decide),
          show (pflOf postPfl).totalLockedMm = post.readU64 (b.dataPtr 5 + PflOff.totalLockedMm) from
            hRd PflOff.totalLockedMm (by decide), hImRd]
      exact hGateP.2
    have hCapLe : payout.toNat ≤ (pflOf prePfl).capital.toNat := hCapPre.symm ▸ hPayCap
    have hRealEq : VaultRealizedEquity postPfl = VaultRealizedEquity prePfl - payout.toNat := by
      unfold VaultRealizedEquity
      rw [hCapRd, hLockRd, u64_sub_toNat_noWrap hCapLe]
      omega
    have hNeg : NegativeCollateralDelta prePfl postPfl payout :=
      negativeCollateralDelta_of_bytes (UInt64.lt_iff_toNat_lt.mp hPos) hCapLe
        (hRb5.owner_eq.trans (by rw [hA5])) hPflSz hSzPost hCapRd hByteEq (by
          rcases hGatePost with h0 | h5
          · rw [h0]
            exact Nat.zero_le _
          · exact Nat.le_trans h5 (Nat.div_le_self _ _))
    have hNav : NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c cfg.vaultKey) (vaultTotalShares (commitTx c metas sg post) cfg.vaultKey) := by
      rw [hRealEq, hTot']
      exact navPerShare_nonDecreasing_of_withdraw hBurnLe hPayLeEq hProRataE
    exact ⟨postPfl, hLkPost, Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hPos, hNeg⟩, hRealEq,
      hBurnEq ▸ hBurnPos, hBurnEq ▸ hBurnLe, hBurnEq ▸ hDead, hPayLeEq, hBurnEq ▸ hProRataE,
      hBurnEq ▸ hTot', fun _ => hGatePost, hNav, hLive'⟩
  · have hP0 : payout = 0 := UInt64.toNat_inj.mp (by
      have hLe : payout.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
      change payout.toNat = 0
      omega)
    subst hP0
    have hEqU : post = uB2 := vault_withdraw_zero_cpi_state hCpiRun
    subst hEqU
    obtain ⟨hLive', hTot'⟩ := commit_slot0_live b (hNd 0) hWr0 hKey0 hLive hBurnLe hDead
      hHdr0 hSh2Pre (fun _ _ _ => rfl)
    have hPflEq : (commitTx c metas sg post).accts cfg.lpPflKey = c.accts cfg.lpPflKey :=
      commitTx_acct_unchanged_of_memStackOr bounds hPflLk hFr (fun j hj hKJ hNdJ x hx hW => by
        have hGe3 : 3 ≤ j := Classical.byContradiction (fun hLt3 => by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact b.key_ne (i := 0) (j := 5) (by decide) (hNd 0) (hNd 5) (hKJ.trans hKey5.symm)
          · exact b.key_ne (i := 1) (j := 5) (by decide) (hNd 1) (hNd 5) (hKJ.trans hKey5.symm)
          · exact b.key_ne (i := 2) (j := 5) (by decide) (hNd 2) (hNd 5) (hKJ.trans hKey5.symm))
        have hOrd : (b.slotPtr 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat :=
          accPtr_le_of_le b.validInput hGe3 (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                                exact hj)
        have hInfo := serializeTx_slot_info c metas sg ix cfg.vaultProgId bounds hj hNdJ
        have hEqA : c.acctOrEmpty (metas[j]'hj).key = prePfl :=
          hKJ ▸ AgaveAuto.acctOrEmpty_eq_of_lookup hPflLk
        have hNW : (accPtr ACC_MEM_LO b.specs j).toNat + 88 + prePfl.data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
          simpa only [TxSlotBundle.specs, hEqA] using hInfo.2.1
        have h40 : (accPtr ACC_MEM_LO b.specs j + 40).toNat = (accPtr ACC_MEM_LO b.specs j).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have h1 : (accPtr ACC_MEM_LO b.specs j + 40).toNat ≤ x.toNat := hx.1
        exact Nat.not_lt_of_ge (Nat.le_trans hOrd (by omega)) hW)
    refine ⟨prePfl, hPflEq.trans hPflLk, Or.inl ⟨rfl, rfl, rfl⟩, (Nat.sub_zero _).symm,
      hBurnEq ▸ hBurnPos, hBurnEq ▸ hBurnLe, hBurnEq ▸ hDead, Nat.zero_le _, by simp,
      hBurnEq ▸ hTot', fun h => False.elim (Nat.lt_irrefl 0 h), ?_, hLive'⟩
    rw [hTot']
    exact navPerShare_nonDecreasing_of_withdraw hBurnLe (Nat.zero_le _) (by simp)

#print axioms withdraw_authentic_pos_post_gate

end Percolator.Verify.TypedVaultLpWdAuthGate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdAuthGate."
