import Percolator.Verify.AbstractVaultLpVaultLink

/-!
Commit-level outer-Vault withdrawal linkage under `deferredCoreCpiHandler`, fixing Astra 6.3
Findings #2 and #3 (Issue #131).

Binds `(a, payout, mk, nm, uB2)` deterministically to `pvWithdrawPreCpi` + `hwCpi`, deriving:
- `VaultLiveAt` and exact `vaultTotalShares cPv = vaultTotalShares c - burn`,
- pro-rata cap on THAT EXACT `payout` and `NavPerShareNonDecreasing`,
- `cPv.accts lpPflKey = c.accts lpPflKey` EVEN WHEN `lpPflKey` IS WRITABLE in `pvMetas`,
- exact preservation of every account outside slots `{0, 1, 2}`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWithdrawLink

open LeanSVM LeanSVM.Verify Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractVaultQueueNiWithdrawAux
open Percolator.Verify.AbstractVaultLpNavMath Percolator.Verify.AbstractVaultLpReceiptNi
open Percolator.Verify.AbstractVaultLpDeferredCpi Percolator.Verify.AbstractVaultLpDeferredFrames
open Percolator.Verify.AbstractVaultLpWithdrawPre Percolator.Verify.AbstractVaultLpWithdrawPreProof
open Percolator.Verify.AbstractVaultLpVaultLink
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Deterministic compiled `handleWithdrawVault` (`pvWithdrawPreCpi >>= hwCpi`) under
`deferredCoreCpiHandler` commits exact `vaultTotalShares = totSh - burn`, exact pro-rata cap on
THAT EXACT `payout`, `NavPerShareNonDecreasing`, and preserves `lpPflKey` (even when WRITABLE!)
plus every account outside slots `{0, 1, 2}`. -/
theorem pv_withdraw_commit_supply_and_nav {vaultProgId vaultKey lpPflKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 tPv : SvmState}
    {prePfl : ChainAcct}
    (bounds : AgaveTxBounds c pvMetas pvSigners pvIx)
    (hKey0 : (pvMetas[0]?).map TxAccMeta.key = some vaultKey)
    (hKey5 : (pvMetas[5]?).map TxAccMeta.key = some lpPflKey)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hPfl : c.accts lpPflKey = some prePfl) (hPflSz : prePfl.data.size = PflOff.size.toNat)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok (a, payout, mk, nm) uB2)
    (hCpiRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv) :
    let cPv := commitTx c pvMetas pvSigners tPv
    let burn := byteArrayReadU64 pvIx 1
    0 < burn.toNat ∧ burn.toNat ≤ vaultTotalShares c vaultKey ∧
    DEAD_PV_SHARES.toNat ≤ vaultTotalShares c vaultKey - burn.toNat ∧
    VaultLiveAt vaultProgId vaultKey cPv ∧
    vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey - burn.toNat ∧
    payout.toNat * vaultTotalShares c vaultKey ≤ burn.toNat * VaultRealizedEquity prePfl ∧
    payout.toNat ≤ VaultRealizedEquity prePfl ∧
    NavPerShareNonDecreasing (VaultRealizedEquity prePfl)
      (VaultRealizedEquity prePfl - payout.toNat)
      (vaultTotalShares c vaultKey) (vaultTotalShares cPv vaultKey) ∧
    cPv.accts lpPflKey = c.accts lpPflKey ∧
    (∀ k acct, c.accts k = some acct →
      k ≠ vaultKey → (pvMetas[1]?).map TxAccMeta.key ≠ some k →
      (pvMetas[2]?).map TxAccMeta.key ≠ some k → cPv.accts k = c.accts k) := by
  obtain ⟨b, burn, hNd, hw0, _, _, _, _, _, _, _, _, _, _, _, hBurnEq, hBurnPos, hBurnLe,
      hDead, hPayDiv, hSh2, hB2B3, hHdr0, hSpLo, hSpHi, hCpiEq⟩ :=
    pvWithdrawPreCpi_bounds bounds hPre
  have hCpiFr : MemStackOr uB2 tPv (fun _ => False) :=
    hwCpi_deferred_frame hSpLo hSpHi hCpiEq hCpiRun
  have hTotFr : MemStackOr b.sPre tPv (BelowSlot3 b) :=
    (hB2B3.trans_union hCpiFr).weaken (fun _ h => h.elim id False.elim)
  have h5Lt : 5 < pvMetas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have key0 : b.key 0 = vaultKey := AbstractVaultQueueNiCommit.bundle_key_of_getElem? b 0 hKey0
  have key5 : b.key 5 = lpPflKey := AbstractVaultQueueNiCommit.bundle_key_of_getElem? b 5 hKey5
  have hPreTot : ((serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId
      deferredCoreCpiHandler).readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey :=
    AbstractVaultQueueNiReadback.bundle_pre_vaultTotalShares b 0 (hNd 0) key0 hLive.1
  have hPreNav : vaultNavNat (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId
      deferredCoreCpiHandler) (b.slotPtr 5) = VaultRealizedEquity prePfl := by
    unfold vaultNavNat VaultRealizedEquity pflOf
    rw [serializeTxWithCpi_readU64, serializeTxWithCpi_readU64]
    change (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
        (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat = _
    have rd (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :
        b.sPre.readU64 (b.dataPtr 5 + off) = byteArrayReadU64 prePfl.data off.toNat :=
      ChainLiveness.serializeTx_slot_readU64_at c pvMetas pvSigners pvIx vaultProgId bounds h5Lt
        (b.hNonDup 5 (hNd 5)) (show c.accts (b.key 5) = some prePfl from key5.symm ▸ hPfl) off (hPflSz ▸ fit)
    rw [rd PflOff.capital (by decide), rd PflOff.totalLockedMm (by decide)]
    unfold PortfolioHeader.readBytes
    rfl
  have ⟨⟨va, hva, _, vSz, _⟩, hTotPos⟩ := hLive
  have hAcct0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, key0, acctOrEmpty_eq_of_lookup hva]
  have hHdr0T : AccMemUnchanged b.sPre tPv (b.slotPtr 0) 92 :=
    hHdr0.trans (hCpiFr.accMemUnchanged (FrameAuto.slot_spanValid (FrameAuto.slot_base_span (i := 0)
      (Nat.le_trans (by decide : (92 : UInt64).toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat)
        (Nat.add_le_add_right (Nat.le_add_right 88 _) _))) (hNd 0)) (fun _ _ h => h))
  have hVSp : SpanValid (b.dataPtr 0) PvOff.size :=
    slot_data_spanValid b hNd 0 (by rw [hAcct0, vSz]
                                    exact Nat.le_refl _)
  have hShT : tPv.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler).readU64
        (b.dataPtr 0 + PvOff.totalShares) - burn :=
    (hCpiFr.readU64_outside hVSp (off := PvOff.totalShares) (by decide) (fun _ _ h => h)).trans hSh2
  obtain ⟨hRb0, hMag0⟩ :=
    AbstractVaultQueueNiReadback.slot_readback_and_magic_of_unchanged92 hw0 key0 hLive.1 hHdr0T
  have hV := AbstractVaultQueueNiReadback.slotReadback_isLiveVault hRb0 key0 hLive.1 hMag0
  have hSubNat : (tPv.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey - burn.toNat := by
    rw [hShT, u64_sub_toNat_noWrap hBurnLe, hPreTot]
  have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
  have hTotEq : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey - burn.toNat := hV.2.trans hSubNat
  have hLive' : VaultLiveAt vaultProgId vaultKey (commitTx c pvMetas pvSigners tPv) :=
    ⟨hV.1, by rw [hTotEq]
              omega⟩
  have hProRata : payout.toNat * vaultTotalShares c vaultKey ≤
      burn.toNat * VaultRealizedEquity prePfl := by
    rw [hPreTot, hPreNav] at hPayDiv
    exact Nat.le_trans (Nat.mul_le_mul_right _ hPayDiv) (Nat.div_mul_le_self _ _)
  have hPayLe : payout.toNat ≤ VaultRealizedEquity prePfl := by
    have hM := Nat.le_trans hProRata (Nat.mul_le_mul_right _ (hPreTot ▸ hBurnLe))
    rw [Nat.mul_comm (vaultTotalShares c vaultKey)] at hM
    exact Nat.le_of_mul_le_mul_right hM hTotPos
  have hGe3Out (j : Nat) (hj : j < pvMetas.length) (hGe3 : 3 ≤ j) (x : Ptr) {sz : Nat}
      (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j + 40) sz x) :
      ¬ BelowSlot3 b x := fun hB3 => by
    have hjS : j ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.le_of_lt hj
    have hB := b.hB.2.2
    have hOff : accOffsetNat b.specs j ≤ totalAccsBytes (txAccSpecs c pvMetas pvSigners) :=
      accOffsetNat_le_total hjS
    have hMono := accOffsetNat_mono (accs := b.specs) hGe3 hjS
    have hPj := b.validInput.accPtr_toNat hjS
    have hP3 := b.validInput.accPtr_toNat (Nat.le_trans hGe3 hjS)
    change (accPtr ACC_MEM_LO b.specs j + 40).toNat ≤ x.toNat ∧ _ at hx
    rw [u64_add_toNat_noWrap (by change _ + 40 < 2 ^ 64
                                 omega)] at hx
    change x.toNat < (accPtr ACC_MEM_LO b.specs 3).toNat at hB3
    omega
  have hOutGe3 (k : Pubkey) (acct : ChainAcct) (ha : c.accts k = some acct)
      (hNe0 : k ≠ vaultKey) (hNe1 : (pvMetas[1]?).map TxAccMeta.key ≠ some k)
      (hNe2 : (pvMetas[2]?).map TxAccMeta.key ≠ some k) :
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k :=
    commitTx_acct_unchanged_of_memStackOr bounds ha hTotFr (fun j hj hKJ _ x hx =>
      hGe3Out j hj (Nat.le_of_not_lt fun hLt => by
        have hKJ' : (pvMetas[j]?).map TxAccMeta.key = some k := by
          rw [List.getElem?_eq_getElem hj]
          exact congrArg some hKJ
        have hCas : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hCas with rfl | rfl | rfl
        · exact hNe0 (hKJ.symm.trans key0)
        · exact hNe1 hKJ'
        · exact hNe2 hKJ') x hx)
  have hPflEq : (commitTx c pvMetas pvSigners tPv).accts lpPflKey = c.accts lpPflKey :=
    commitTx_acct_unchanged_of_memStackOr bounds hPfl hTotFr (fun j hj hKJ hNdJ x hx =>
      hGe3Out j hj ((txAccSpecs_nonDup_unique c pvMetas pvSigners hj h5Lt hNdJ (b.hNonDup 5 (hNd 5))
        (hKJ.trans key5.symm)).symm ▸ (by decide : 3 ≤ 5)) x hx)
  subst hBurnEq
  rw [hPreTot] at hBurnLe hDead
  refine ⟨hBurnPos, hBurnLe, hDead, hLive', hTotEq, hProRata, hPayLe, ?_, hPflEq, hOutGe3⟩
  rw [hTotEq]
  exact navPerShare_nonDecreasing_of_withdraw_le (Nat.le_refl _) hBurnLe hPayLe hProRata

#print axioms pv_withdraw_commit_supply_and_nav

end Percolator.Verify.AbstractVaultLpWithdrawLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWithdrawLink."
