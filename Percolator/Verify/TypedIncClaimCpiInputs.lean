import Percolator.Verify.TypedIncClaimMidReads

/-!
# SPL Token `MintToInputs` Construction After `claimPrefix`

Assembles `MintToInputs` on the post-`claimPrefix` state `mid` for authentic `defaultCpiHandler`
SPL Token v1 PDA-signed `MintTo` CPI.
-/

namespace Percolator.Verify.TypedIncClaimCpiInputs

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedGovUnlockMidReads
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimMintStage
open Percolator.Verify.TypedIncClaimPrefixAux Percolator.Verify.TypedIncClaimPrefix
open Percolator.Verify.TypedIncClaimMidReads

private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩
private abbrev i7 : Fin 8 := ⟨7, by decide⟩

private theorem nodup_getElem_ne {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i]'hi ≠ l[j]'hj := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hp i j hi hj hlt
  · exact Ne.symm (hp j i hj hi hgt)

/-- Build `MintToInputs` on the post-`claimPrefix` state `mid`. -/
theorem claimMintInputs {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    {payout : UInt64}
    (hC : IncCfgLive cfg c) (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey)
    (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSupFit : (splMintSupply c cfg.mintKey).toNat + payout.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat + payout.toNat < 2 ^ 64)
    {mid : SvmState}
    (hMeta : ClaimMidMeta (claimBundle hC hP hK hM hD hDist hSz).sPre mid)
    (hFr : MemStackOr (claimBundle hC hP hK hM hD hDist hSz).sPre mid
      (claimPrefixWrites ((claimBundle hC hP hK hM hD hDist hSz).slotPtr 1)
        ((claimBundle hC hP hK hM hD hDist hSz).slotPtr 2))) :
    let b := claimBundle hC hP hK hM hD hDist hSz
    MintToInputs mid (b.slotPtr 7) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) payout := by
  let b := claimBundle hC hP hK hM hD hDist hSz
  have nd := claimBundle_nonDup hC hP hK hM hD hDist hSz
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hSz1 : (b.acct i1).data.size = 104 := hP.size
  have hSz2 : (b.acct i2).data.size = 160 := hK.size
  have hSz4 : (b.acct i4).data.size = 82 := hM.size
  have hSz5 : (b.acct i5).data.size = 165 := hD.size
  have hm4 := mid2_accKey_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hm5 := mid2_accKey_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hm6 := mid2_accKey_eq (b := b) (i := i6) (nd i6) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hm7 := mid2_accKey_eq (b := b) (i := i7) (nd i7) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have ho4 := mid2_accOwner_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have ho5 := mid2_accOwner_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hl4 := mid2_dataLen_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hl5 := mid2_dataLen_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2) (by decide) (by decide) hSz1 hSz2 hFr
  have hWrt4 : metaIsWritable (claimMetas cfg chkKey ownerKey destTokKey) cfg.mintKey = true := by
    unfold metaIsWritable claimMetas mkMetas
    simp
  have hWrt5 : metaIsWritable (claimMetas cfg chkKey ownerKey destTokKey) destTokKey = true := by
    unfold metaIsWritable claimMetas mkMetas
    simp
  have hKeyNe : ∀ i j : Fin 8, i ≠ j → b.key i ≠ b.key j := fun i j hne => by
    have h := nodup_getElem_ne hDist (i := i.val) (j := j.val)
      (by simp [claimMetas_length]) (by simp [claimMetas_length]) (Fin.val_ne_of_ne hne)
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using h
  refine {
    handler := hMeta.cpiHandler
    budget := by
      rw [hMeta.txDataAllocated]
      exact Nat.zero_le _
    tokenSpan := bundle_inAccMem b (i := i7) (nd i7) (sz := 0) (Nat.zero_le _)
    mintSpan := bundle_inAccMem b (i := i4) (nd i4) (sz := 82) (by omega)
    destSpan := bundle_inAccMem b (i := i5) (nd i5) (sz := 165) (by omega)
    authoritySpan := bundle_inAccMem b (i := i6) (nd i6) (sz := 0) (Nat.zero_le _)
    tokenKey := hm7
    mintOwner := ho4.trans hM.ownerProg
    destOwner := ho5.trans hD.ownerProg
    mintSize := hl4.trans (by rw [hSz4]
                              rfl)
    destSize := hl5.trans (by rw [hSz5]
                              rfl)
    mintWritable := mid2_callerWritable_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2)
      (by decide) (by decide) hSz1 hSz2 hMeta.callerSlotPrivileges hWrt4 hFr
    destWritable := mid2_callerWritable_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2)
      (by decide) (by decide) hSz1 hSz2 hMeta.callerSlotPrivileges hWrt5 hFr
    mintInitialized := (mid2_dataU8_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2)
      (by decide) (by decide) hSz1 hSz2 (wi := 170) (by omega) 45 (by decide) hFr).trans hM.initialized
    mintAuthOpt := by
      simpa [u64_add_0] using (mid2_dataU32_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2)
        (by decide) (by decide) hSz1 hSz2 (wi := 170) (by omega) 0 (by decide) hFr).trans hM.mintAuthOpt
    mintAuth := by
      rw [hm6]
      exact (mid2_dataPubkey_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2)
        (by decide) (by decide) hSz1 hSz2 (wi := 170) (by omega) 4 (by decide) hFr).trans hM.mintAuth
    destInitialized := (mid2_dataU8_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2)
      (by decide) (by decide) hSz1 hSz2 (wi := 253) (by omega) 108 (by decide) hFr).trans hD.initialized
    destMint := by
      rw [hm4, show b.key i4 = cfg.mintKey from rfl]
      simpa [u64_add_0] using (mid2_dataPubkey_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2)
        (by decide) (by decide) hSz1 hSz2 (wi := 253) (by omega) 0 (by decide) hFr).trans hD.mint
    keysDistinct := ⟨by rw [hm4, hm5]
                        exact hKeyNe i4 i5 (by decide),
      by rw [hm4, hm6]
         exact hKeyNe i4 i6 (by decide),
      by rw [hm5, hm6]
         exact hKeyNe i5 i6 (by decide)⟩
    mintDstDisjoint := bundle_slot_disj_span b (i := i4) (j := i5) (nd i4) (nd i5) (by decide)
      (wi := 170) (wj := 253) (by omega) (by omega)
    supplyFit := by
      have hSup := mid2_dataU64_eq (b := b) (i := i4) (nd i4) (nd i1) (nd i2)
        (by decide) (by decide) hSz1 hSz2 (wi := 170) (by omega) 36 (by decide) hFr
      change (mid.readU64 (AccountView.dataPtr (b.slotPtr 4) + UInt64.ofNat 36)).toNat + payout.toNat < 2 ^ 64
      rw [hSup]
      exact hSupFit
    destFit := by
      have hBal := mid2_dataU64_eq (b := b) (i := i5) (nd i5) (nd i1) (nd i2)
        (by decide) (by decide) hSz1 hSz2 (wi := 253) (by omega) 64 (by decide) hFr
      change (mid.readU64 (AccountView.dataPtr (b.slotPtr 5) + UInt64.ofNat 64)).toNat + payout.toNat < 2 ^ 64
      rw [hBal]
      exact hDstFit
    baseline := hMeta.cpiBaselineMem
    directMode := hMeta.linkedCalleeProgs
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact mid_callerAccount (b := b) (i := i4) (nd i4) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i5) (nd i5) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i6) (nd i6) hMeta.callerSlotPrivileges
  }

end Percolator.Verify.TypedIncClaimCpiInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimCpiInputs."
