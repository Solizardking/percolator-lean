import Percolator.Verify.AbstractIncClaimMidReads

/-!
# SPL Token `MintToInputs` Construction After `claimPrefix`

Assembles `MintToInputs` on the post-`claimPrefix` state `mid` for authentic `defaultCpiHandler`
SPL Token v1 PDA-signed `MintTo` CPI.
-/

namespace Percolator.Verify.AbstractIncClaimCpiInputs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto Percolator.Verify.AbstractGovUnlockLayout
open Percolator.Verify.AbstractGovUnlockMidReads Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimMintStage Percolator.Verify.AbstractIncClaimPrefixAux
open Percolator.Verify.AbstractIncClaimMidReads

private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩
private abbrev i6 : Fin 8 := ⟨6, by decide⟩
private abbrev i7 : Fin 8 := ⟨7, by decide⟩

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
  have hSz4 : (b.acct i4).data.size = 82 := hM.size
  have hSz5 : (b.acct i5).data.size = 165 := hD.size
  have hFrD := claimPrefix_dirty (dirty := [1, 2]) (by decide) (by decide) (nd i1) (nd i2) hP.size hK.size hFr
  obtain ⟨hm4, ho4, hl4, hw4, hB4, hU4, hQ4, hK4⟩ := mid2_reads (b := b) hFrD (nd i4) (by decide) (by decide)
  obtain ⟨hm5, ho5, hl5, hw5, hB5, -, hQ5, hK5⟩ := mid2_reads (b := b) hFrD (nd i5) (by decide) (by decide)
  have hm6 := (mid2_reads (b := b) hFrD (nd i6) (by decide) (by decide)).1
  have hm7 := (mid2_reads (b := b) hFrD (nd i7) (by decide) (by decide)).1
  have hKeyNe : ∀ i j : Fin 8, i ≠ j → b.key i ≠ b.key j := fun i j hne => by
    have h := mt (List.Nodup.eq_of_getElem_eq hDist (by simp [claimMetas_length])
      (by simp [claimMetas_length])) (Fin.val_ne_of_ne hne)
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
    mintSize := hl4.trans (congrArg UInt64.ofNat hSz4)
    destSize := hl5.trans (congrArg UInt64.ofNat hSz5)
    mintWritable := hw4 hMeta.callerSlotPrivileges
      (show metaIsWritable _ cfg.mintKey = true by simp [metaIsWritable, claimMetas, mkMetas])
    destWritable := hw5 hMeta.callerSlotPrivileges
      (show metaIsWritable _ destTokKey = true by simp [metaIsWritable, claimMetas, mkMetas])
    mintInitialized := (hB4 45 (by omega)).trans hM.initialized
    mintAuthOpt := (congrArg mid.readU32 (u64_add_0 _).symm).trans ((hU4 0 (by omega)).trans hM.mintAuthOpt)
    mintAuth := by
      rw [hm6]
      exact (hK4 4 (by omega)).trans hM.mintAuth
    destInitialized := (hB5 108 (by omega)).trans hD.initialized
    destMint := by
      rw [hm4, show b.key i4 = cfg.mintKey from rfl]
      exact (congrArg (readPubkey mid) (u64_add_0 _).symm).trans ((hK5 0 (by omega)).trans hD.mint)
    keysDistinct := ⟨fun h => hKeyNe i4 i5 (by decide) (hm4.symm.trans (h.trans hm5)),
      fun h => hKeyNe i4 i6 (by decide) (hm4.symm.trans (h.trans hm6)),
      fun h => hKeyNe i5 i6 (by decide) (hm5.symm.trans (h.trans hm6))⟩
    mintDstDisjoint := bundle_slot_disj_span b (i := i4) (j := i5) (nd i4) (nd i5) (by decide)
      (wi := 170) (wj := 253) (by omega) (by omega)
    supplyFit := Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (·.toNat + payout.toNat) (hQ4 36 (by omega)))) hSupFit
    destFit := Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (·.toNat + payout.toNat) (hQ5 64 (by omega)))) hDstFit
    baseline := hMeta.cpiBaselineMem
    directMode := hMeta.linkedCalleeProgs
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact mid_callerAccount (b := b) (i := i4) (nd i4) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i5) (nd i5) hMeta.callerSlotPrivileges
      · exact mid_callerAccount (b := b) (i := i6) (nd i6) hMeta.callerSlotPrivileges
  }

end Percolator.Verify.AbstractIncClaimCpiInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimCpiInputs."
