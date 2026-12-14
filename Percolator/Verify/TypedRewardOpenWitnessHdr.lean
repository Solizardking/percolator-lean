import Percolator.Verify.TypedRewardOpenWitnessBase

/-!
Callee header preservation (`lamports`, `dataLen`, `owner`) across compiled Core
`handleClaimReward` execution.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessHdr

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardOpenWitnessSpl

theorem claim_hdr_keep {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hLen : specs.length = 7)
    (hStr88 : ∀ k (hk : k < 7), 88 ≤ (specs[k]'(hLen.symm ▸ hk)).stride.toNat)
    (hSpan : ∀ k (hk : k < 7) (sz : UInt64),
      sz.toNat ≤ (specs[k]'(hLen.symm ▸ hk)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO specs k) sz.toNat)
    (hDj : ∀ i j (hi : i < 7) (hj : j < 7), i ≠ j → ∀ (si sj : UInt64),
      si.toNat ≤ (specs[i]'(hLen.symm ▸ hi)).stride.toNat →
      sj.toNat ≤ (specs[j]'(hLen.symm ▸ hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO specs i) si (accPtr ACC_MEM_LO specs j) sj)
    (hS0 : 224 ≤ (specs[0]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS1 : 552 ≤ (specs[1]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS4 : 253 ≤ (specs[4]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS5 : 253 ≤ (specs[5]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hFr : MemStackOr cs cs' (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) x)) :
    ∀ k, k < 7 →
      let sl := accPtr ACC_MEM_LO specs k
      cs'.readU64 (sl + ABI.accLamportsOffset) = cs.readU64 (sl + ABI.accLamportsOffset) ∧
      cs'.readU64 (sl + ABI.accDataLenOffset) = cs.readU64 (sl + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  intro k hk sl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hR304 : MktOff.rewardAccrued.toNat = 304 := rfl
  have hT120 : DexOff.totalRewards.toNat = 120 := rfl
  have hV88 : DexOff.vaultBalance.toNat = 88 := rfl
  have hSlSp : inAccMem sl 88 := hSpan k hk 88 (by
    have := hStr88 k hk
    omega)
  have hSl1 := hSlSp.1
  have hSl2 := hSlSp.2
  have hSp0 := hSpan 0 (by decide) 224 (by omega)
  have hSp1 := hSpan 1 (by decide) (88 + MktOff.size) (by omega)
  have hSp4 := hSpan 4 (by decide) 253 (by omega)
  have hSp5 := hSpan 5 (by decide) 253 (by omega)
  have hD0a := dp_add (a := accPtr ACC_MEM_LO specs 0) (off := DexOff.totalRewards) (by
    have := hSp0.2
    omega)
  have hD0b := dp_add (a := accPtr ACC_MEM_LO specs 0) (off := DexOff.vaultBalance) (by
    have := hSp0.2
    omega)
  have hD1 := dp_add (a := accPtr ACC_MEM_LO specs 1) (off := MktOff.rewardAccrued) (by
    have := hSp1.2
    omega)
  have hD4 := dp_add (a := accPtr ACC_MEM_LO specs 4) (off := 64) (by
    have := hSp4.2
    omega)
  have hD5 := dp_add (a := accPtr ACC_MEM_LO specs 5) (off := 64) (by
    have := hSp5.2
    omega)
  have hByte : ∀ x : Ptr, sl.toNat ≤ x.toNat → x.toNat < sl.toNat + 88 → cs'.mem x = cs.mem x := by
    intro x hx1 hx2
    dsimp only [sl] at hx1 hx2 hSl1 hSl2
    refine hFr x ?_
    rintro (hLo | hW)
    · have : x.toNat < STACK_MEM_HI.toNat := hLo
      omega
    · unfold transferBalanceWrites inSpan at hW
      rcases hW with h1 | h2 | h3 | h4 | h5
      · by_cases hk1 : k = 1
        · subst hk1
          omega
        · have hd := hDj k 1 hk (by decide) hk1 88 (88 + MktOff.size) (by
            have := hStr88 k hk
            omega) (by omega)
          unfold spansDisjoint at hd
          rcases hd with d | d
          all_goals omega
      · by_cases hk0 : k = 0
        · subst hk0
          omega
        · have hd := hDj k 0 hk (by decide) hk0 88 224 (by
            have := hStr88 k hk
            omega) (by omega)
          unfold spansDisjoint at hd
          rcases hd with d | d
          all_goals omega
      · by_cases hk0 : k = 0
        · subst hk0
          omega
        · have hd := hDj k 0 hk (by decide) hk0 88 224 (by
            have := hStr88 k hk
            omega) (by omega)
          unfold spansDisjoint at hd
          rcases hd with d | d
          all_goals omega
      · by_cases hk4 : k = 4
        · subst hk4
          omega
        · have hd := hDj k 4 hk (by decide) hk4 88 253 (by
            have := hStr88 k hk
            omega) (by omega)
          unfold spansDisjoint at hd
          rcases hd with d | d
          all_goals omega
      · by_cases hk5 : k = 5
        · subst hk5
          omega
        · have hd := hDj k 5 hk (by decide) hk5 88 253 (by
            have := hStr88 k hk
            omega) (by omega)
          unfold spansDisjoint at hd
          rcases hd with d | d
          all_goals omega
  have hP72 : (sl + ABI.accLamportsOffset).toNat = sl.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hP80 : (sl + ABI.accDataLenOffset).toNat = sl.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hP40 : (sl + ABI.accOwnerOffset).toNat = sl.toNat + 40 := u64_add_toNat_noWrap (by omega)
  refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hByte x (by
      have := hx.1
      omega) (by
      have := hx.2
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => hByte x (by
      have := hx.1
      omega) (by
      have := hx.2
      omega),
    fun m hm => hByte _ (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)⟩

end Percolator.Verify.TypedRewardOpenWitnessHdr

#print axioms Percolator.Verify.TypedRewardOpenWitnessHdr.claim_hdr_keep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessHdr."
