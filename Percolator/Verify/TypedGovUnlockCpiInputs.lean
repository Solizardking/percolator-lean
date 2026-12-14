import Percolator.Verify.TypedGovUnlockMidReads

/-!
# SPL Token `TransferInputs` Construction After `unlockPrefix`

Assembles `ConstructiveAuto.TransferInputs` on the post-`unlockPrefix` state `mid` for the
authentic `defaultCpiHandler` SPL Token v1 PDA-signed `TransferChecked` CPI.
-/

namespace Percolator.Verify.TypedGovUnlockCpiInputs

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrefix
open Percolator.Verify.TypedGovUnlockMidReads

private theorem nodup_getElem_ne {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i]'hi ≠ l[j]'hj := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hp i j hi hj hlt
  · exact Ne.symm (hp j i hj hi hgt)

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

private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i3 : Fin 8 := ⟨3, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩
private abbrev i7 : Fin 8 := ⟨7, by decide⟩

private theorem unlockTransferInputs_abstract {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {amount : UInt64}
    (b : TxSlotBundle c metas sg ix pid 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hk1 : b.key i1 = escrowKey) (hk3 : b.key i3 = ownerTokKey) (hk4 : b.key i4 = cfg.mintKey)
    (hk5 : b.key i5 = cfg.vaultKey) (hk6 : b.key i6 = cfg.escAuthKey) (hk7 : b.key i7 = splTokenProgId)
    (hWrt5 : metaIsWritable metas (b.key i5) = true) (hWrt3 : metaIsWritable metas (b.key i3) = true)
    (hKeyNe : ∀ i j : Fin 8, i ≠ j → b.key i ≠ b.key j)
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64)
    {mid : SvmState} (hMeta : UnlockMidMeta b.sPre mid)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8)) :
    TransferInputs mid (b.slotPtr 7) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 6)
      amount cfg.decimals := by
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAcct1 : b.acct i1 = c.acctOrEmpty escrowKey := congrArg c.acctOrEmpty hk1
  have hAcct3 : b.acct i3 = c.acctOrEmpty ownerTokKey := congrArg c.acctOrEmpty hk3
  have hAcct4 : b.acct i4 = c.acctOrEmpty cfg.mintKey := congrArg c.acctOrEmpty hk4
  have hAcct5 : b.acct i5 = c.acctOrEmpty cfg.vaultKey := congrArg c.acctOrEmpty hk5
  have hSz1 : (b.acct i1).data.size = VoteEscrow.size.toNat := hAcct1.symm ▸ hE.size
  have hSz3 : (b.acct i3).data.size = 165 := hAcct3.symm ▸ hD.size
  have hSz4 : (b.acct i4).data.size = 82 := hAcct4.symm ▸ hR.mintSize
  have hSz5 : (b.acct i5).data.size = 165 := hAcct5.symm ▸ hR.vaultSize
  have hFit1 : VoteEscrow.amountOff.toNat + (8 : UInt64).toNat ≤ (b.acct i1).data.size := by
    rw [hSz1]
    decide
  have hm5 := mid_accKey_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hm4 := mid_accKey_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have hm3 := mid_accKey_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hm6 := mid_accKey_eq (b := b) (i := i6) (j := i1) (nd i6) (nd i1) (by decide) hFit1 hFr
  have hm7 := mid_accKey_eq (b := b) (i := i7) (j := i1) (nd i7) (nd i1) (by decide) hFit1 hFr
  have ho5 := mid_accOwner_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have ho4 := mid_accOwner_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have ho3 := mid_accOwner_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hl5 := mid_dataLen_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 hFr
  have hl4 := mid_dataLen_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1 hFr
  have hl3 := mid_dataLen_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 hFr
  have hw5 := mid_callerWritable_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    hMeta.callerSlotPrivileges hWrt5 hFr
  have hw3 := mid_callerWritable_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    hMeta.callerSlotPrivileges hWrt3 hFr
  have hb4_45 := mid_dataByte_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1
    (wi := 170) (by omega) 45 (by decide) hFr
  have hb4_44 := mid_dataByte_eq (b := b) (i := i4) (j := i1) (nd i4) (nd i1) (by decide) hFit1
    (wi := 170) (by omega) 44 (by decide) hFr
  have hb5_108 := mid_dataByte_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 108 (by decide) hFr
  have hb3_108 := mid_dataByte_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 108 (by decide) hFr
  have hp5_0 := mid_dataPubkey_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 0 (by decide) hFr
  have hp3_0 := mid_dataPubkey_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 0 (by decide) hFr
  have hu5_109 := mid_dataU32_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 109 (by decide) hFr
  have hu3_109 := mid_dataU32_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 109 (by decide) hFr
  have hp5_32 := mid_dataPubkey_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 32 (by decide) hFr
  have hu5_72 := mid_dataU32_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1
    (wi := 253) (by omega) 72 (by decide) hFr
  have hBal5 := mid_splBalance_eq (b := b) (i := i5) (j := i1) (nd i5) (nd i1) (by decide) hFit1 (by omega) hFr
  have hBal3 := mid_splBalance_eq (b := b) (i := i3) (j := i1) (nd i3) (nd i1) (by decide) hFit1 (by omega) hFr
  refine {
    handler := hMeta.cpiHandler
    budget := by
      rw [hMeta.txDataAllocated]
      exact Nat.zero_le _
    tokenSpan := bundle_inAccMem b (i := i7) (nd i7) (sz := 0) (Nat.zero_le _)
    sourceSpan := bundle_inAccMem b (i := i5) (nd i5) (sz := 165) (by omega)
    mintSpan := bundle_inAccMem b (i := i4) (nd i4) (sz := 82) (by omega)
    destSpan := bundle_inAccMem b (i := i3) (nd i3) (sz := 165) (by omega)
    authoritySpan := bundle_inAccMem b (i := i6) (nd i6) (sz := 0) (Nat.zero_le _)
    tokenKey := hm7.trans hk7
    sourceOwner := ho5.trans (hAcct5.symm ▸ hR.vaultOwner)
    mintOwner := ho4.trans (hAcct4.symm ▸ hR.mintOwner)
    destOwner := ho3.trans (hAcct3.symm ▸ hD.ownerProg)
    sourceSize := hl5.trans (by
      rw [hSz5]
      rfl)
    mintSize := hl4.trans (by
      rw [hSz4]
      rfl)
    destSize := hl3.trans (by
      rw [hSz3]
      rfl)
    sourceWritable := hw5
    destWritable := hw3
    mintInitialized := hb4_45.trans (hAcct4.symm ▸ hR.mintInit)
    mintDecimals := hb4_44.trans (hAcct4.symm ▸ hR.mintDecimals)
    sourceInitialized := hb5_108.trans (hAcct5.symm ▸ hR.vaultInit)
    destInitialized := hb3_108.trans (hAcct3.symm ▸ hD.initialized)
    sourceMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using hp5_0.trans (hAcct5.symm ▸ hR.vaultMint)
    destMint := by
      rw [hm4, hk4]
      simpa [u64_add_0] using hp3_0.trans (hAcct3.symm ▸ hD.mint)
    sourceNonNative := hu5_109.trans (hAcct5.symm ▸ hR.vaultNonNative)
    destNonNative := hu3_109.trans (hAcct3.symm ▸ hD.nonNative)
    sourceAuthority := by
      rw [hm6, hk6]
      exact hp5_32.trans (hAcct5.symm ▸ hR.vaultAuth)
    noMatchingDelegate := Or.inl (by
      change mid.readU32 (AccountView.dataPtr (b.slotPtr i5.val) + UInt64.ofNat 72) ≠ 1
      rw [hu5_72.trans (hAcct5.symm ▸ hR.vaultNoDelegate)]
      decide)
    distinct := by
      rw [hm5, hm3, hk5, hk3]
      exact Ne.symm hD.neVault
    canonical := canonical_four hm5 hm4 hm3 hm6 (hKeyNe i5 i4 (by decide)) (hKeyNe i5 i3 (by decide))
      (hKeyNe i5 i6 (by decide)) (hKeyNe i4 i3 (by decide)) (hKeyNe i4 i6 (by decide)) (hKeyNe i3 i6 (by decide))
    balanceDisjoint := slots_disjoint (slot_data_subspan (b := b) (i := i5) (nd i5) (off := 64) (w := 8) (by omega))
      (slot_data_subspan (b := b) (i := i3) (nd i3) (off := 64) (w := 8) (by omega)) (by decide) (nd i5) (nd i3)
    srcDstDisjoint := bundle_slot_disj_span b (i := i5) (j := i3) (nd i5) (nd i3) (by decide)
      (wi := 253) (wj := 253) (by omega) (by omega)
    debit := by
      rw [hBal5, hk5]
      exact hVaultBal
    credit := by
      rw [hBal3, hk3]
      exact hDestFit
    baseline := fun h => by
      rw [hMeta.cpiBaselineMem] at h
      cases h
    directMode := by simp [hMeta.linkedCalleeProgs]
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact mid_callerAccount (b := b) (i := i5) (nd i5) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i4) (nd i4) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i3) (nd i3) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i6) (nd i6) hMeta.callerSlotPrivileges
  }

/-- Build `ConstructiveAuto.TransferInputs` on `mid` after `unlockPrefix`. -/
theorem unlockTransferInputs {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} {amount : UInt64}
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64)
    {mid : SvmState}
    (hMeta : UnlockMidMeta (unlockBundle hR hE hD hDist hSz amount).sPre mid)
    (hFr : MemStackOr (unlockBundle hR hE hD hDist hSz amount).sPre mid
      (inSpan ((unlockBundle hR hE hD hDist hSz amount).dataPtr 1 + VoteEscrow.amountOff) 8)) :
    let b := unlockBundle hR hE hD hDist hSz amount
    TransferInputs mid (b.slotPtr 7) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 6)
      amount cfg.decimals :=
  unlockTransferInputs_abstract (unlockBundle hR hE hD hDist hSz amount)
    (unlockBundle_nonDup hR hE hD hDist hSz amount) rfl rfl rfl rfl rfl rfl
    (by
      change metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) cfg.vaultKey = true
      unfold metaIsWritable unlockMetas mkMetas
      simp)
    (by
      change metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) ownerTokKey = true
      unfold metaIsWritable unlockMetas mkMetas
      simp)
    (fun i j hne => by
      have h := nodup_getElem_ne hDist (i := i.val) (j := j.val)
        (by simp [unlockMetas_length]) (by simp [unlockMetas_length]) (Fin.val_ne_of_ne hne)
      simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using h)
    hR hE hD hVaultBal hDestFit hMeta hFr

end Percolator.Verify.TypedGovUnlockCpiInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockCpiInputs."
