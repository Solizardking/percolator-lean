import Percolator.Verify.TypedGovFreshLockRun

/-!
# SPL Token `TransferInputs` Construction After Fresh `lockPrefix`

Assembles `ConstructiveAuto.TransferInputs` on the post-`lockPrefix` state `mid` for the
authentic `defaultCpiHandler` SPL Token v1 voter-signed `TransferChecked` CPI.
-/

namespace Percolator.Verify.TypedGovFreshLockInputs

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockMidReads
open Percolator.Verify.TypedGovFreshLockPrefix Percolator.Verify.TypedGovFreshLockRun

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
  intro a ha b hb hEq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (hk0.symm.trans (hEq.trans hk1)) h01
    · exact absurd (hk0.symm.trans (hEq.trans hk2)) h02
    · exact absurd (hk0.symm.trans (hEq.trans hk3)) h03
  · rcases hb with rfl | rfl | rfl | rfl
    · exact absurd (hk1.symm.trans (hEq.trans hk0)) (Ne.symm h01)
    · rfl
    · exact absurd (hk1.symm.trans (hEq.trans hk2)) h12
    · exact absurd (hk1.symm.trans (hEq.trans hk3)) h13
  · rcases hb with rfl | rfl | rfl | rfl
    · exact absurd (hk2.symm.trans (hEq.trans hk0)) (Ne.symm h02)
    · exact absurd (hk2.symm.trans (hEq.trans hk1)) (Ne.symm h12)
    · rfl
    · exact absurd (hk2.symm.trans (hEq.trans hk3)) h23
  · rcases hb with rfl | rfl | rfl | rfl
    · exact absurd (hk3.symm.trans (hEq.trans hk0)) (Ne.symm h03)
    · exact absurd (hk3.symm.trans (hEq.trans hk1)) (Ne.symm h13)
    · exact absurd (hk3.symm.trans (hEq.trans hk2)) (Ne.symm h23)
    · rfl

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
  have hSz1 : (b.acct i1).data.size = VoteEscrow.size.toNat := hAcct1.symm ▸ hESz
  have hSz3 : (b.acct i3).data.size = 165 := hAcct3.symm ▸ hSrc.destLive.size
  have hSz4 : (b.acct i4).data.size = 82 := hAcct4.symm ▸ hR.mintSize
  have hSz5 : (b.acct i5).data.size = 165 := hAcct5.symm ▸ hR.vaultSize
  have hFit1 : (0 : UInt64).toNat + VoteEscrow.size.toNat ≤ (b.acct i1).data.size := by
    rw [hSz1]
    decide
  have hm2 := mid_accKey_eq (b := b) (i := i2) (j := i1) (nd i2) (nd i1) (by decide) hFit1 hFr
  have hm3 := mid_accKey_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hm4 := mid_accKey_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have hm5 := mid_accKey_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hm6 := mid_accKey_eq (b := b) (i := i6) (j := i1) (nd i6) (nd i1) (by decide) hFit1 hFr
  have ho3 := mid_accOwner_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have ho4 := mid_accOwner_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have ho5 := mid_accOwner_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hl3 := mid_dataLen_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hl4 := mid_dataLen_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have hl5 := mid_dataLen_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hw3 := mid_callerWritable_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    hMeta.callerSlotPrivileges hWrt3 hFr
  have hw5 := mid_callerWritable_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    hMeta.callerSlotPrivileges hWrt5 hFr
  have hb4_45 := mid_dataByte_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1
    (wi := 170) (by omega) 45 (by decide) hFr
  have hb4_44 := mid_dataByte_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1
    (wi := 170) (by omega) 44 (by decide) hFr
  have hb3_108 := mid_dataByte_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 108 (by decide) hFr
  have hb5_108 := mid_dataByte_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 108 (by decide) hFr
  have hp3_0 := mid_dataPubkey_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 0 (by decide) hFr
  have hp5_0 := mid_dataPubkey_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 0 (by decide) hFr
  have hu3_109 := mid_dataU32_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 109 (by decide) hFr
  have hu5_109 := mid_dataU32_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 109 (by decide) hFr
  have hp3_32 := mid_dataPubkey_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 32 (by decide) hFr
  have hu3_72 := mid_dataU32_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 72 (by decide) hFr
  have hBal3 := mid_splBalance_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 (by omega) hFr
  have hBal5 := mid_splBalance_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 (by omega) hFr
  refine {
    handler := hMeta.cpiHandler
    budget := by
      rw [hMeta.txDataAllocated]
      exact Nat.zero_le _
    tokenSpan := bundle_inAccMem b (i := i6) (nd i6) (sz := 0) (Nat.zero_le _)
    sourceSpan := bundle_inAccMem b (i := i3) (nd i3) (sz := 165) (by omega)
    mintSpan := bundle_inAccMem b (i := i4) (nd i4) (sz := 82) (by omega)
    destSpan := bundle_inAccMem b (i := i5) (nd i5) (sz := 165) (by omega)
    authoritySpan := bundle_inAccMem b (i := i2) (nd i2) (sz := 0) (Nat.zero_le _)
    tokenKey := hm6.trans hk6
    sourceOwner := ho3.trans (hAcct3.symm ▸ hSrc.destLive.ownerProg)
    mintOwner := ho4.trans (hAcct4.symm ▸ hR.mintOwner)
    destOwner := ho5.trans (hAcct5.symm ▸ hR.vaultOwner)
    sourceSize := hl3.trans (by
      rw [hSz3]
      rfl)
    mintSize := hl4.trans (by
      rw [hSz4]
      rfl)
    destSize := hl5.trans (by
      rw [hSz5]
      rfl)
    sourceWritable := hw3
    destWritable := hw5
    mintInitialized := hb4_45.trans (hAcct4.symm ▸ hR.mintInit)
    mintDecimals := hb4_44.trans (hAcct4.symm ▸ hR.mintDecimals)
    sourceInitialized := hb3_108.trans (hAcct3.symm ▸ hSrc.destLive.initialized)
    destInitialized := hb5_108.trans (hAcct5.symm ▸ hR.vaultInit)
    sourceMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using hp3_0.trans (hAcct3.symm ▸ hSrc.destLive.mint)
    destMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using hp5_0.trans (hAcct5.symm ▸ hR.vaultMint)
    sourceNonNative := hu3_109.trans (hAcct3.symm ▸ hSrc.destLive.nonNative)
    destNonNative := hu5_109.trans (hAcct5.symm ▸ hR.vaultNonNative)
    sourceAuthority := by
      rw [hm2, hk2]
      exact hp3_32.trans (hAcct3.symm ▸ hSrc.ownerAuth)
    noMatchingDelegate := Or.inl (by
      change mid.readU32 (AccountView.dataPtr (b.slotPtr i3.val) + UInt64.ofNat 72) ≠ 1
      rw [hu3_72.trans (hAcct3.symm ▸ hSrc.noDelegate)]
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
      rw [hBal3, hk3]
      exact hSrcBal
    credit := by
      rw [hBal5, hk5]
      exact hVaultFit
    baseline := fun h => by
      rw [hMeta.cpiBaselineMem] at h
      cases h
    directMode := by simp [hMeta.linkedCalleeProgs]
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact mid_callerAccount (b := b) (i := i3) (nd i3) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i4) (nd i4) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i5) (nd i5) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i2) (nd i2) hMeta.callerSlotPrivileges
  }

end Percolator.Verify.TypedGovFreshLockInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFreshLockInputs."
