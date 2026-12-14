import Percolator.Verify.TypedRewardLinkedCoreHelpers

/-!
Compiled VM postcondition for `Core.VaultOps.handleClaimReward` (Op 12) on any
`ValidSerializedInput cs ACC_MEM_LO specs 9` with `cs.stackSp = STACK_MEM_HI` and
`cs.cpiHandler = defaultCpiHandler`. Proves owner/length preservation on all 4 writable slots
(`dex`, `mkt`, `vaultPda`, `destTok`) and tight byte preservation outside `[64, 72)`.
-/
namespace Percolator.Verify.TypedRewardLinkedCoreVm

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedRewardDbCpiInv
open Percolator.Verify.TypedRewardLinkedCoreHelpers

/-- Compiled VM postcondition for `Core.VaultOps.handleClaimReward` (Op 12). -/
theorem handleClaimReward_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hSp : cs.stackSp = STACK_MEM_HI) (hCpi : cs.cpiHandler = defaultCpiHandler)
    (hRun : handleClaimReward ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length),
      (∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false) ∧
      let p (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
      let pid := afterAccsPtr ACC_MEM_LO specs + 8 + 9
      accOwner cs (p 0) = readPubkey cs pid ∧
      accOwner cs (p 1) = readPubkey cs pid ∧
      accOwner cs (p 4) = splTokenProgId ∧
      accOwner cs (p 5) = splTokenProgId ∧
      accKey cs (p 5) ≠ accKey cs (p 4) ∧
      (specs[4]'(by omega)).dataLen = 165 ∧
      (specs[5]'(by omega)).dataLen = 165 ∧
      (∀ k ∈ [0, 1, 4, 5],
        (∀ i < 32, cs'.mem (p k + 40 + UInt64.ofNat i) = cs.mem (p k + 40 + UInt64.ofNat i)) ∧
        (∀ i < 8, cs'.mem (p k + 80 + UInt64.ofNat i) = cs.mem (p k + 80 + UInt64.ofNat i))) ∧
      (∀ i < 165, (i < 64 ∨ 72 ≤ i) →
        cs'.mem ((p 5).dataPtr + UInt64.ofNat i) = cs.mem ((p 5).dataPtr + UInt64.ofNat i)) ∧
      (cs.readU32 ((p 4).dataPtr + 72) = 0 → ∀ i < 165, (i < 64 ∨ 72 ≤ i) →
        cs'.mem ((p 4).dataPtr + UInt64.ofNat i) = cs.mem ((p 4).dataPtr + UInt64.ofNat i)) := by
  unfold handleClaimReward at hRun
  obtain ⟨r0, s0, hU, hBody⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hS0, hLen, hEq, hNd⟩ := unpack_rewardTransfer hv hU
  cases hS0
  subst hEq
  unfold checkOwnedMagic Kernels.checkDexVaultAndMint Kernels.checkTokenProg
    Kernels.pubkeyIsZero Market.get_rewardAccrued Market.sub_rewardAccrued Dex.sub_totalRewards
    Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hBody
  simp only [bind_assoc] at hBody
  svm_symexec hBody 35
  have hTokEither := ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff _ _ _ _).mp
    hcheckTokenOr2022ProgWithErr).2
  have hD0 := slot_in_bounds hv (k := 0) (by omega) (hNd ⟨0, by decide⟩)
  have hD1 := slot_in_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hD3 := slot_in_bounds hv (k := 3) (by omega) (hNd ⟨3, by decide⟩)
  have hD4 := slot_in_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  have hD5 := slot_in_bounds hv (k := 5) (by omega) (hNd ⟨5, by decide⟩)
  have hD6 := slot_in_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
  dsimp only at hD0 hD1 hD3 hD4 hD5 hD6
  let p (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
  have hpDef (k : Nat) : p k = accPtr ACC_MEM_LO specs k := rfl
  have hSz0 : (specs[0]'(by omega)).dataLen = Dex.size := hD0.2.2.1.symm.trans howned_1
  have hSz1 : (specs[1]'(by omega)).dataLen = Market.size := hD1.2.2.1.symm.trans howned_1_1
  have hS3Mem : ∀ x : UInt64,
      ¬ ((p 1).toNat + 88 ≤ x.toNat ∧ x.toNat < (p 1).toNat + 88 + Market.size.toNat) →
      ¬ ((p 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (p 0).toNat + 88 + Dex.size.toNat) →
      cs₃.mem x = cs.mem x := by
    intro x hNo1 hNo0
    have h0D : (p 0).dataPtr.toNat = (p 0).toNat + 88 := add_nat 88 rfl (by
      rw [hpDef]
      omega)
    have h1D : (p 1).dataPtr.toNat = (p 1).toNat + 88 := add_nat 88 rfl (by
      rw [hpDef]
      omega)
    have hB1 : Market.rewardAccruedOff.toNat + 8 ≤ Market.size.toNat := by decide
    have hB2 : Dex.totalRewardsOff.toNat + 8 ≤ Dex.size.toNat := by decide
    have hB3 : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
    rw [hSz0, ← hpDef 0] at hD0
    rw [hSz1, ← hpDef 1] at hD1
    have h1 : ((p 1).dataPtr + Market.rewardAccruedOff).toNat =
        (p 1).toNat + 88 + Market.rewardAccruedOff.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h1D]
    have h2 : ((p 0).dataPtr + Dex.totalRewardsOff).toNat =
        (p 0).toNat + 88 + Dex.totalRewardsOff.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h0D]
    have h3 : ((p 0).dataPtr + Dex.vaultBalanceOff).toNat =
        (p 0).toNat + 88 + Dex.vaultBalanceOff.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h0D]
    rw [hcs₃, hcs₂, hcs₁, ← hpDef 0, ← hpDef 1,
      w64_out (by omega) (by omega), w64_out (by omega) (by omega),
      w64_out (by omega) (by omega)]
  have hS3F : cs₃.stackSp = STACK_MEM_HI ∧ cs₃.cpiHandler = defaultCpiHandler := by
    rw [hcs₃, hcs₂, hcs₁]
    exact ⟨hSp, hCpi⟩
  have hS3Slot (k : Nat) (hk : k < 7) (x : UInt64)
      (hx : (p k).toNat ≤ x.toNat ∧ x.toNat < (p k).toNat + 88 ∨
        (k ≠ 0 ∧ k ≠ 1 ∧ (p k).toNat + 88 ≤ x.toNat ∧
          x.toNat < (p k).toNat + 88 + (specs[k]'(by omega)).dataLen.toNat)) :
      cs₃.mem x = cs.mem x := by
    apply hS3Mem x
    · intro hIn
      by_cases h1 : k = 1
      · subst h1
        omega
      · have hd := slot_disj_nat hv (by omega : k < specs.length) (by omega : 1 < specs.length)
          h1 (hNd ⟨k, hk⟩) (hNd ⟨1, by decide⟩)
        rw [hSz1, ← hpDef k, ← hpDef 1] at hd
        omega
    · intro hIn
      by_cases h0 : k = 0
      · subst h0
        omega
      · have hd := slot_disj_nat hv (by omega : k < specs.length) (by omega : 0 < specs.length)
          h0 (hNd ⟨k, hk⟩) (hNd ⟨0, by decide⟩)
        rw [hSz0, ← hpDef k, ← hpDef 0] at hd
        omega
  have hKeyS3 (k : Nat) (hk : k < 7) : accKey cs₃ (p k) = accKey cs (p k) := by
    have hDk := slot_in_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    dsimp only at hDk
    rw [← hpDef k] at hDk
    have hK : (p k).keyPtr.toNat = (p k).toNat + 8 := add_nat 8 rfl (by omega)
    refine readPubkey_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact hS3Slot k hk x (Or.inl ⟨by omega, by omega⟩)
  have hLenS3 (k : Nat) (hk : k < 7) : cs₃.readU64 (p k + 80) = cs.readU64 (p k + 80) := by
    have hDk := slot_in_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    dsimp only at hDk
    rw [← hpDef k] at hDk
    have h80 : (p k + 80).toNat = (p k).toNat + 80 := add_nat 80 rfl (by omega)
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact hS3Slot k hk x (Or.inl ⟨by omega, by omega⟩)
  rw [← hpDef 0] at hD0
  rw [← hpDef 1] at hD1
  rw [← hpDef 3] at hD3
  rw [← hpDef 4] at hD4
  rw [← hpDef 5] at hD5
  rw [← hpDef 6] at hD6
  have hTokSpl : accKey cs (p 6) = splTokenProgId := by
    rcases hTokEither with h1 | h22
    · exact h1
    · exfalso
      have hRm : MathSpecs.StackRoom cs₃ 449 :=
        ⟨by rw [hS3F.1]
            decide, by rw [hS3F.1]
                       exact Nat.le_refl _⟩
      exact tokenTransferCheckedSigned_not_2022 hRm hD6.1 (by omega)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro v (rfl | rfl | rfl | rfl)
          · exact hD4.2.2.2
          · exact hD3.2.2.2
          · exact hD5.2.2.2
          · exact hD4.2.2.2)
        hS3F.2 ((hKeyS3 6 (by decide)).trans h22) hBody
  have hNe45 : accKey cs (p 4) ≠ accKey cs (p 5) := fun h => hkeyNe (h.symm.trans hkey_2)
  have hDisj45 := slot_disj_nat hv (by omega : 4 < specs.length) (by omega : 5 < specs.length)
    (by decide) (hNd ⟨4, by decide⟩) (hNd ⟨5, by decide⟩)
  rw [← hpDef 4, ← hpDef 5] at hDisj45
  have hK0 : (p 0).keyPtr.toNat = (p 0).toNat + 8 := add_nat 8 rfl (by omega)
  have hSpl := SplTokenSpecs.tokenTransferCheckedSigned_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave (readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9)))
    hS3F.2 (by rw [hS3F.1]
               decide) (by rw [hS3F.1]
                           exact Nat.le_refl _)
    hD6.1 (by omega) ((hKeyS3 6 (by decide)).trans hTokSpl)
    hD4.1 (by rw [hLenS3 4 (by decide), hD4.2.2.1]
              exact hD4.2.1)
    hD5.1 (by rw [hLenS3 5 (by decide), hD5.2.2.1]
              exact hD5.2.1)
    hD3.1 (by omega) hD4.1 (by omega)
    (by rw [← hpDef 0]
        omega)
    (by rw [← hpDef 0]
        omega)
    (by rw [hKeyS3 4 (by decide), hKeyS3 5 (by decide)]
        exact hNe45)
    (by unfold spansDisjoint
        have : (253 : UInt64).toNat = 253 := rfl
        omega) hBody
  obtain ⟨_, _, _, _, _, _, _, _, _, hOwn5Post, hLen4Post, hLen5Post, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hGen, hTight, _⟩ := hSpl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hPost45 (k : Nat) (hk : k = 4 ∨ k = 5) : cs'.readU64 (p k + 80) = cs.readU64 (p k + 80) := by
    have hLt : k < 7 := by omega
    have hDk := slot_in_bounds hv (k := k) (by omega) (hNd ⟨k, hLt⟩)
    dsimp only at hDk
    rw [← hpDef k] at hDk
    have h80 : (p k + 80).toNat = (p k).toNat + 80 := add_nat 80 rfl (by omega)
    rw [← hLenS3 k hLt]
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    rcases hk with rfl | rfl
    · exact hGen x (by omega)
        (not_spl_gen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact hGen x (by omega)
        (not_spl_gen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hLen4 : (specs[4]'(by omega)).dataLen = 165 :=
    hD4.2.2.1.symm.trans ((hPost45 4 (Or.inl rfl)).symm.trans hLen4Post)
  have hLen5 : (specs[5]'(by omega)).dataLen = 165 :=
    hD5.2.2.1.symm.trans ((hPost45 5 (Or.inr rfl)).symm.trans hLen5Post)
  have hHdrPres (k : Nat) (hk : k < 7) (off w : Nat) (hR : off + w ≤ 72 ∨ (80 ≤ off ∧ off + w ≤ 88))
      (i : Nat) (hi : i < w) :
      cs'.mem (p k + UInt64.ofNat off + UInt64.ofNat i) =
        cs.mem (p k + UInt64.ofNat off + UInt64.ofNat i) := by
    have hDk := slot_in_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    dsimp only at hDk
    rw [← hpDef k] at hDk
    have hA : (p k + UInt64.ofNat off + UInt64.ofNat i).toNat = (p k).toNat + off + i := by
      have h1 : (p k + UInt64.ofNat off).toNat = (p k).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
      rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
    rw [← hS3Slot k hk _ (Or.inl ⟨by omega, by omega⟩)]
    have hOut4 : ¬ ((p 4).toNat + 72 ≤ (p k).toNat + off + i ∧ (p k).toNat + off + i < (p 4).toNat + 80) ∧
        ¬ ((p 4).toNat + 152 ≤ (p k).toNat + off + i ∧ (p k).toNat + off + i < (p 4).toNat + 217) := by
      by_cases h4 : k = 4
      · subst h4
        omega
      · have hd := slot_disj_nat hv (by omega : k < specs.length) (by omega : 4 < specs.length)
          h4 (hNd ⟨k, hk⟩) (hNd ⟨4, by decide⟩)
        rw [hLen4, ← hpDef k, ← hpDef 4] at hd
        omega
    have hOut5 : ¬ ((p 5).toNat + 72 ≤ (p k).toNat + off + i ∧ (p k).toNat + off + i < (p 5).toNat + 80) ∧
        ¬ ((p 5).toNat + 152 ≤ (p k).toNat + off + i ∧ (p k).toNat + off + i < (p 5).toNat + 160) := by
      by_cases h5 : k = 5
      · subst h5
        omega
      · have hd := slot_disj_nat hv (by omega : k < specs.length) (by omega : 5 < specs.length)
          h5 (hNd ⟨k, hk⟩) (hNd ⟨5, by decide⟩)
        rw [hLen5, ← hpDef k, ← hpDef 5] at hd
        omega
    exact hGen _ (by omega)
      (not_spl_gen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hOwn5 : accOwner cs (p 5) = splTokenProgId := by
    have h40 : (p 5 + 40).toNat = (p 5).toNat + 40 := add_nat 40 rfl (by omega)
    have hEq : accOwner cs' (p 5) = accOwner cs (p 5) :=
      readPubkey_eq_of_mem_agree (by
        change (p 5 + 40).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => by
        unfold inSpanNat at hx
        change (p 5 + 40).toNat ≤ x.toNat ∧ x.toNat < (p 5 + 40).toNat + 32 at hx
        have hX : x = p 5 + UInt64.ofNat 40 + UInt64.ofNat (x.toNat - (p 5 + 40).toNat) := by
          apply UInt64.toNat_inj.mp
          have h1 : (p 5 + UInt64.ofNat 40).toNat = (p 5).toNat + 40 := h40
          rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
          omega
        rw [hX]
        exact hHdrPres 5 (by decide) 40 32 (Or.inl (by decide)) _ (by omega)
    exact hEq.symm.trans hOwn5Post
  refine ⟨hLen, hNd, howned, howned_2, hkey_4.trans hTokSpl, hOwn5,
    hNe45.symm, hLen4, hLen5, ?_, ?_, ?_⟩
  · intro k hk
    have hLt : k < 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    exact ⟨fun i hi => hHdrPres k hLt 40 32 (Or.inl (by decide)) i hi,
      fun i hi => hHdrPres k hLt 80 8 (Or.inr ⟨by decide, by decide⟩) i hi⟩
  · intro i hi hOut
    change cs'.mem ((p 5).dataPtr + UInt64.ofNat i) = cs.mem ((p 5).dataPtr + UInt64.ofNat i)
    have hD5W : (p 5).dataPtr.toNat = (p 5).toNat + 88 := add_nat 88 rfl (by omega)
    have hA : ((p 5).dataPtr + UInt64.ofNat i).toNat = (p 5).toNat + 88 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD5W]
    have hIn5 : (p 5).toNat + 88 ≤ ((p 5).dataPtr + UInt64.ofNat i).toNat ∧
        ((p 5).dataPtr + UInt64.ofNat i).toNat < (p 5).toNat + 88 + (specs[5]'(by omega)).dataLen.toNat := by
      rw [hLen5]
      omega
    rw [← hS3Slot 5 (by decide) _ (Or.inr ⟨by decide, by decide, hIn5.1, hIn5.2⟩)]
    rw [hLen4, hLen5] at hDisj45
    exact hGen _ (by omega)
      (not_spl_gen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro hDel i hi hOut
    change cs'.mem ((p 4).dataPtr + UInt64.ofNat i) = cs.mem ((p 4).dataPtr + UInt64.ofNat i)
    have hD4W : (p 4).dataPtr.toNat = (p 4).toNat + 88 := add_nat 88 rfl (by omega)
    have hA : ((p 4).dataPtr + UInt64.ofNat i).toNat = (p 4).toNat + 88 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD4W]
    have hDelS3 : cs₃.readU32 ((p 4).dataPtr + 72) = 0 := by
      have h72 : ((p 4).dataPtr + 72).toNat = (p 4).toNat + 88 + 72 := by
        rw [add_nat 72 rfl (by omega), hD4W]
      refine (readU32_eq_of_mem_agree (by omega) fun x hx => ?_).trans hDel
      unfold inSpanNat at hx
      have hIn4 : (p 4).toNat + 88 ≤ x.toNat ∧
          x.toNat < (p 4).toNat + 88 + (specs[4]'(by omega)).dataLen.toNat := by
        rw [hLen4]
        omega
      exact hS3Slot 4 (by decide) x (Or.inr ⟨by decide, by decide, hIn4.1, hIn4.2⟩)
    have hIn4i : (p 4).toNat + 88 ≤ ((p 4).dataPtr + UInt64.ofNat i).toNat ∧
        ((p 4).dataPtr + UInt64.ofNat i).toNat < (p 4).toNat + 88 + (specs[4]'(by omega)).dataLen.toNat := by
      rw [hLen4]
      omega
    rw [← hS3Slot 4 (by decide) _ (Or.inr ⟨by decide, by decide, hIn4i.1, hIn4i.2⟩)]
    rw [hLen4, hLen5] at hDisj45
    exact hTight hDelS3 _ (by omega)
      (not_spl_tight (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

end Percolator.Verify.TypedRewardLinkedCoreVm

#print axioms Percolator.Verify.TypedRewardLinkedCoreVm.handleClaimReward_vm_post
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCoreVm."
