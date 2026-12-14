import Percolator.Verify.TypedVaultQueueReqAux
import Percolator.Verify.TypedVaultQueueCpiWdKeys
import LeanSVM.Verify.Hygiene

/-!
NAV readback (`totCap.toNat = vaultCapNav c0 cfg.lpPflKey`) for Phase 1 `RequestWithdrawVault`
(Issue #152, Deliverable 3A).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueReqNav

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiWdKeys Percolator.Verify.TypedVaultQueueReqAux

/-- Derives `totCap.toNat = vaultCapNav c0 cfg.lpPflKey` from `loadFreshPvNav` in Phase 1
`RequestWithdrawVault`. -/
theorem req_totCap_eq {cfg : VaultLpConfig} {c0 : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pre navOut : SvmState} {mCtx totCap navDep : UInt64}
    (b : TxSlotBundle c0 metas sg ix cfg.vaultProgId 5)
    (nd0 : b.nonDup 0 = true) (nd3 : b.nonDup 3 = true)
    (hBK0 : b.key 0 = cfg.vaultKey) (hLive0 : VaultLiveBound cfg c0)
    (hPreRoom : 192 ≤ pre.stackSp.toNat ∧ pre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAccEq : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      pre.mem x = (serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi).mem x)
    (hNav : loadFreshPvNav (b.dataPtr 0) (b.slotPtr 3) (b.slotPtr 4) mCtx c0.slot 2 pre =
      .ok (totCap, navDep) navOut) :
    totCap.toNat = vaultCapNav c0 cfg.lpPflKey := by
  let s0 := serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi
  obtain ⟨va, hva, _, hVSz, _⟩ := hLive0.1.1
  have hI0 := b.slot_info nd0
  have hI3 := b.slot_info nd3
  simp only [Fin.val_zero] at hI0
  have hI3' : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat ∧
      (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    ⟨hI3.1, hI3.2.1⟩
  have hA0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, hBK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hLt0 : 0 < metas.length := Nat.lt_of_lt_of_le (by decide : 0 < 5) b.hLen
  have hLt3 : 3 < metas.length := Nat.lt_of_lt_of_le (by decide : 3 < 5) b.hLen
  have hva0 : c0.accts (metas[0]'hLt0).key = some va := by
    have hEq : (metas[0]'hLt0).key = cfg.vaultKey := hBK0
    rwa [hEq]
  obtain ⟨hPflKeyPre, _⟩ := loadFreshPvNav_pfl_key hNav
  have hBK3 : b.key 3 = cfg.lpPflKey := by
    have hKeyOff : ABI.accKeyOffset.toNat = 8 := by decide
    have hVPOff : PvOff.vaultPortfolio.toNat = 72 := by decide
    have hVSz304 : PvOff.size.toNat = 304 := by decide
    have hKPAdd := u64_add_toNat_noWrap (a := b.slotPtr 3) (b := ABI.accKeyOffset) (by omega)
    have hKP := readPubkey_eq_of_accMem (p := AccountView.keyPtr (b.slotPtr 3))
      (by change ACC_MEM_LO.toNat ≤ (b.slotPtr 3 + ABI.accKeyOffset).toNat
          omega)
      (by change (b.slotPtr 3 + ABI.accKeyOffset).toNat + 32 ≤ UInt64.size
          omega) hAccEq
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hVPAdd := u64_add_toNat_noWrap (a := b.dataPtr 0) (b := PvOff.vaultPortfolio) (by
      rw [hA0, hVSz] at hI0
      omega)
    have hVP := readPubkey_eq_of_accMem (p := b.dataPtr 0 + PvOff.vaultPortfolio)
      (by omega) (by rw [hA0, hVSz] at hI0
                     omega) hAccEq
    have hK3S0 : readPubkey s0 (AccountView.keyPtr (b.slotPtr 3)) = b.key 3 := by
      have hPre := b.lift_read_keyPtr nd3
      change readPubkey (serializeTx c0 metas sg ix cfg.vaultProgId)
        (AccountView.keyPtr (b.slotPtr 3)) = b.key 3 at hPre
      exact (serializeTxWithCpi_readPubkey c0 metas sg ix cfg.vaultProgId hCpi
        (AccountView.keyPtr (b.slotPtr 3))).trans hPre
    have hVPFit : PvOff.vaultPortfolio.toNat + 32 ≤ va.data.size := by
      rw [hVSz]
      decide
    have hPinS0 : readPubkey s0 (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey := by
      have hRd : readPubkey s0 (b.dataPtr 0 + PvOff.vaultPortfolio) =
          byteArrayReadPubkey va.data PvOff.vaultPortfolio.toNat := by
        rw [serializeTxWithCpi_readPubkey c0 metas sg ix cfg.vaultProgId hCpi
          (b.dataPtr 0 + PvOff.vaultPortfolio)]
        exact ChainLiveness.serializeTx_slot_readPubkey_at c0 metas sg ix cfg.vaultProgId b.hB
          hLt0 (b.hNonDup 0 nd0) hva0 PvOff.vaultPortfolio hVPFit
      rw [hRd, ← AgaveAuto.acctOrEmpty_eq_of_lookup hva]
      exact hLive0.2.2.2
    exact hK3S0.symm.trans (hKP.symm.trans (hPflKeyPre.trans (hVP.trans hPinS0)))
  obtain ⟨pa, hpa, _, hPSz, _⟩ := hLive0.1.2.1
  have hpa3 : c0.accts (metas[3]'hLt3).key = some pa := by
    have hEq : (metas[3]'hLt3).key = cfg.lpPflKey := hBK3
    rwa [hEq]
  have hA3 : b.acct 3 = pa := by
    simp only [TxSlotBundle.acct, hBK3, AgaveAuto.acctOrEmpty_eq_of_lookup hpa]
  have hDP3 : (b.dataPtr 3).toNat = (b.slotPtr 3).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have hPflSpan : SpanValid (b.dataPtr 3) PflOff.size := by
    have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine ⟨by omega, ?_⟩
    rw [hA3, hPSz] at hI3'
    omega
  have hTC := loadFreshPvNav_totCap hPreRoom.1 hPreRoom.2 hPflSpan hNav
  unfold vaultNavNat at hTC
  change totCap.toNat = (pre.readU64 (b.dataPtr 3 + PflOff.capital)).toNat +
    (pre.readU64 (b.dataPtr 3 + PflOff.totalLockedMm)).toNat at hTC
  have hCapFit : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
  have hLockFit : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.size.toNat := by decide
  have hCapAdd := u64_add_toNat_noWrap (a := b.dataPtr 3) (b := PflOff.capital) (by
    rw [hA3, hPSz] at hI3'
    omega)
  have hLockAdd := u64_add_toNat_noWrap (a := b.dataPtr 3) (b := PflOff.totalLockedMm) (by
    rw [hA3, hPSz] at hI3'
    omega)
  have hCapPre := readU64_eq_of_accMem (p := b.dataPtr 3 + PflOff.capital)
    (by omega) (by rw [hA3, hPSz] at hI3'
                   omega) hAccEq
  have hLockPre := readU64_eq_of_accMem (p := b.dataPtr 3 + PflOff.totalLockedMm)
    (by omega) (by rw [hA3, hPSz] at hI3'
                   omega) hAccEq
  rw [hTC, hCapPre, hLockPre]
  have hC : b.sPre.readU64 (b.dataPtr 3 + PflOff.capital) =
      byteArrayReadU64 pa.data PflOff.capital.toNat :=
    ChainLiveness.serializeTx_slot_readU64_at c0 metas sg ix cfg.vaultProgId b.hB
      hLt3 (b.hNonDup 3 nd3) hpa3 PflOff.capital (hPSz ▸ hCapFit)
  have hL : b.sPre.readU64 (b.dataPtr 3 + PflOff.totalLockedMm) =
      byteArrayReadU64 pa.data PflOff.totalLockedMm.toNat :=
    ChainLiveness.serializeTx_slot_readU64_at c0 metas sg ix cfg.vaultProgId b.hB
      hLt3 (b.hNonDup 3 nd3) hpa3 PflOff.totalLockedMm (hPSz ▸ hLockFit)
  unfold vaultCapNav
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa,
    serializeTxWithCpi_readU64 c0 metas sg ix cfg.vaultProgId hCpi (b.dataPtr 3 + PflOff.capital),
    serializeTxWithCpi_readU64 c0 metas sg ix cfg.vaultProgId hCpi (b.dataPtr 3 + PflOff.totalLockedMm)]
  change (b.sPre.readU64 (b.dataPtr 3 + PflOff.capital)).toNat +
    (b.sPre.readU64 (b.dataPtr 3 + PflOff.totalLockedMm)).toNat = _
  rw [hC, hL]

#print axioms req_totCap_eq

end Percolator.Verify.TypedVaultQueueReqNav

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueReqNav."
