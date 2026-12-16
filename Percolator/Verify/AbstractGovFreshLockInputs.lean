import Percolator.Verify.AbstractGovFreshLockRun

/-!
# SPL Token `TransferInputs` Construction After Fresh `lockPrefix`

Assembles `ConstructiveAuto.TransferInputs` on the post-`lockPrefix` state `mid` for the
authentic `defaultCpiHandler` SPL Token v1 voter-signed `TransferChecked` CPI.
-/

namespace Percolator.Verify.AbstractGovFreshLockInputs

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockMidReads
open Percolator.Verify.AbstractGovFreshLockPrefix Percolator.Verify.AbstractGovFreshLockRun

private abbrev i1 : Fin 7 := ⟨1, by decide⟩
private abbrev i2 : Fin 7 := ⟨2, by decide⟩
private abbrev i3 : Fin 7 := ⟨3, by decide⟩
private abbrev i4 : Fin 7 := ⟨4, by decide⟩
private abbrev i5 : Fin 7 := ⟨5, by decide⟩
private abbrev i6 : Fin 7 := ⟨6, by decide⟩

private theorem canonical_four {s : SvmState} {a0 a1 a2 a3 : AccountView} {k0 k1 k2 k3 : Pubkey}
    (hk0 : accKey s a0 = k0) (hk1 : accKey s a1 = k1)
    (hk2 : accKey s a2 = k2) (hk3 : accKey s a3 = k3)
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h03 : k0 ≠ k3)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) :
    ∀ a ∈ [a0, a1, a2, a3], ∀ b ∈ [a0, a1, a2, a3], accKey s a = accKey s b → a = b := by
  subst hk0 hk1 hk2 hk3
  intro a ha b hb hEq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl
  all_goals rcases hb with rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd hEq ‹_› | exact absurd hEq.symm ‹_›

/-- Build `TransferInputs` on `mid` for voter-signed SPL `TransferChecked` (`ownerTok → vault`). -/
theorem lockTransferInputs_of_bundle {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {amount : UInt64}
    (b : TxSlotBundle c metas sg ix cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hk1 : b.key i1 = escrowKey) (hk2 : b.key i2 = ownerKey) (hk3 : b.key i3 = ownerTokKey)
    (hk4 : b.key i4 = cfg.mintKey) (hk5 : b.key i5 = cfg.vaultKey) (hk6 : b.key i6 = splTokenProgId)
    (hWrt3 : metaIsWritable metas (b.key i3) = true) (hWrt5 : metaIsWritable metas (b.key i5) = true)
    (hKeyNe : ∀ i j : Fin 7, i ≠ j → b.key i ≠ b.key j)
    (hR : GovRealmLive cfg c) (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hSrcBal : amount.toNat ≤ (splTokenAmount c ownerTokKey).toNat)
    (hVaultFit : (splTokenAmount c cfg.vaultKey).toNat + amount.toNat < 2 ^ 64)
    {mid : SvmState} (hMeta : LockMidMeta b.sPre mid)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + 0) VoteEscrow.size)) :
    TransferInputs mid (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amount cfg.decimals := by
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAcct1 : b.acct i1 = c.acctOrEmpty escrowKey := congrArg c.acctOrEmpty hk1
  have hAcct3 : b.acct i3 = c.acctOrEmpty ownerTokKey := congrArg c.acctOrEmpty hk3
  have hAcct4 : b.acct i4 = c.acctOrEmpty cfg.mintKey := congrArg c.acctOrEmpty hk4
  have hAcct5 : b.acct i5 = c.acctOrEmpty cfg.vaultKey := congrArg c.acctOrEmpty hk5
  have hSz3 : (b.acct i3).data.size = 165 := hAcct3.symm ▸ hSrc.destLive.size
  have hSz4 : (b.acct i4).data.size = 82 := hAcct4.symm ▸ hR.mintSize
  have hSz5 : (b.acct i5).data.size = 165 := hAcct5.symm ▸ hR.vaultSize
  have hFit1 : (0 : UInt64).toNat + VoteEscrow.size.toNat ≤ (b.acct i1).data.size := by
    rw [hAcct1, hESz]
    decide
  have hm2 := mid_accKey_eq (i := i2) (nd i2) (nd i1) (by decide) hFit1 hFr
  have hm3 := mid_accKey_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hm4 := mid_accKey_eq (i := i4) (nd i4) (nd i1) (by decide) hFit1 hFr
  have hm5 := mid_accKey_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hPriv := hMeta.callerSlotPrivileges
  exact {
    handler := hMeta.cpiHandler
    budget := hMeta.txDataAllocated ▸ Nat.zero_le _
    tokenSpan := bundle_inAccMem b (i := i6) (nd i6) (sz := 0) (Nat.zero_le _)
    sourceSpan := bundle_inAccMem b (i := i3) (nd i3) (sz := 165) (by omega)
    mintSpan := bundle_inAccMem b (i := i4) (nd i4) (sz := 82) (by omega)
    destSpan := bundle_inAccMem b (i := i5) (nd i5) (sz := 165) (by omega)
    authoritySpan := bundle_inAccMem b (i := i2) (nd i2) (sz := 0) (Nat.zero_le _)
    tokenKey := (mid_accKey_eq (i := i6) (nd i6) (nd i1) (by decide) hFit1 hFr).trans hk6
    sourceOwner := (mid_accOwner_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 hFr).trans
      (hAcct3.symm ▸ hSrc.destLive.ownerProg)
    mintOwner := (mid_accOwner_eq (i := i4) (nd i4) (nd i1) (by decide) hFit1 hFr).trans (hAcct4.symm ▸ hR.mintOwner)
    destOwner := (mid_accOwner_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 hFr).trans (hAcct5.symm ▸ hR.vaultOwner)
    sourceSize := (mid_dataLen_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 hFr).trans (congrArg UInt64.ofNat hSz3)
    mintSize := (mid_dataLen_eq (i := i4) (nd i4) (nd i1) (by decide) hFit1 hFr).trans (congrArg UInt64.ofNat hSz4)
    destSize := (mid_dataLen_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 hFr).trans (congrArg UInt64.ofNat hSz5)
    sourceWritable := mid_callerWritable_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 hPriv hWrt3 hFr
    destWritable := mid_callerWritable_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 hPriv hWrt5 hFr
    mintInitialized := (mid_dataByte_eq (i := i4) (nd i4) (nd i1) (by decide) hFit1 (wi := 170) (by omega) 45
      (by decide) hFr).trans (hAcct4.symm ▸ hR.mintInit)
    mintDecimals := (mid_dataByte_eq (i := i4) (nd i4) (nd i1) (by decide) hFit1 (wi := 170) (by omega) 44
      (by decide) hFr).trans (hAcct4.symm ▸ hR.mintDecimals)
    sourceInitialized := (mid_dataByte_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 108
      (by decide) hFr).trans (hAcct3.symm ▸ hSrc.destLive.initialized)
    destInitialized := (mid_dataByte_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 108
      (by decide) hFr).trans (hAcct5.symm ▸ hR.vaultInit)
    sourceMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using (mid_dataPubkey_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 0
        (by decide) hFr).trans (hAcct3.symm ▸ hSrc.destLive.mint)
    destMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using (mid_dataPubkey_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 0
        (by decide) hFr).trans (hAcct5.symm ▸ hR.vaultMint)
    sourceNonNative := (mid_dataU32_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 109
      (by decide) hFr).trans (hAcct3.symm ▸ hSrc.destLive.nonNative)
    destNonNative := (mid_dataU32_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 109
      (by decide) hFr).trans (hAcct5.symm ▸ hR.vaultNonNative)
    sourceAuthority := by
      rw [hm2, hk2]
      exact (mid_dataPubkey_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 32
        (by decide) hFr).trans (hAcct3.symm ▸ hSrc.ownerAuth)
    noMatchingDelegate := Or.inl (by
      change mid.readU32 (AccountView.dataPtr (b.slotPtr i3.val) + UInt64.ofNat 72) ≠ 1
      rw [(mid_dataU32_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (wi := 253) (by omega) 72
        (by decide) hFr).trans (hAcct3.symm ▸ hSrc.noDelegate)]
      decide)
    distinct := by
      rw [hm3, hm5, hk3, hk5]
      exact hSrc.destLive.neVault
    canonical := canonical_four hm3 hm4 hm5 hm2 (hKeyNe i3 i4 (by decide)) (hKeyNe i3 i5 (by decide))
      (hKeyNe i3 i2 (by decide)) (hKeyNe i4 i5 (by decide)) (hKeyNe i4 i2 (by decide)) (hKeyNe i5 i2 (by decide))
    balanceDisjoint := slots_disjoint (slot_data_subspan (b := b) (i := i3) (nd i3) (off := 64) (w := 8) (by omega))
      (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by omega)) (by decide) (nd i3) (nd i5)
    srcDstDisjoint := bundle_slot_disj_span b (i := i3) (j := i5) (nd i3) (nd i5) (by decide)
      (wi := 253) (wj := 253) (by omega) (by omega)
    debit := by
      rw [mid_splBalance_eq (i := i3) (nd i3) (nd i1) (by decide) hFit1 (by omega) hFr, hk3]
      exact hSrcBal
    credit := by
      rw [mid_splBalance_eq (i := i5) (nd i5) (nd i1) (by decide) hFit1 (by omega) hFr, hk5]
      exact hVaultFit
    baseline := fun h => by
      rw [hMeta.cpiBaselineMem] at h
      cases h
    directMode := by simp [hMeta.linkedCalleeProgs]
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact mid_callerAccount (i := i3) (nd i3) hPriv
      · exact mid_callerAccount (i := i4) (nd i4) hPriv
      · exact mid_callerAccount (i := i5) (nd i5) hPriv
      · exact mid_callerAccount (i := i2) (nd i2) hPriv
  }

end Percolator.Verify.AbstractGovFreshLockInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovFreshLockInputs."
