import Percolator.Verify.TypedInsDelayedExitStepBExec
import Percolator.Verify.TypedInsDelayedExitStepsBBytes
import LeanSVM.Verify.Hygiene

/-!
# Concrete LP B Post-Execution Slot Readback (Issue #148)

Converts `lpB_exec_readback` into exact `readChainAcctFromSlot` equalities for all 4 core/pool
writable slots (`fInsPool`, `fDexKey`, `fMktKey`, `fVaultKey`) plus `moduleInsState` post-state.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitStepsBCommit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedCorePoolNavComplete
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitCommonWd1
  Percolator.Verify.TypedInsDelayedExitStepBExec
  Percolator.Verify.TypedInsDelayedExitStepsBBytes

private theorem bLam (k : Nat) (hk : k < 10) (a : ChainAcct)
    (hA : (fChain1 0).accts (fMetasB[k]'hk).key = some a) (hL : a.lamports = 10000000) :
    fStateB.readU64 (bV k + ABI.accLamportsOffset) = 10000000 := by
  have hInfo := serializeTx_slot_info (fChain1 0) fMetasB fSgB fIxB fModProg boundsB0 hk
    (wd_ndAll bInputs k hk)
  dsimp only at hInfo
  dsimp only [bV, fSpecsB]
  change (serializeTx (fChain1 0) fMetasB fSgB fIxB fModProg).readU64 _ = _
  rw [hInfo.2.2.2.2.2.1, wd_acctOrEmpty hA, hL]

theorem lpB_slots_readback :
    ∃ postB,
      InsuranceModule.dispatch ACC_MEM_LO fStateB = .ok () postB ∧
      handleWithdraw ACC_MEM_LO fStateB = .ok () postB ∧
      readChainAcctFromSlot postB fInsPool (bV 0) false =
        wAcct fInsPool fModProg (fPoolData 0 1 1900) ∧
      readChainAcctFromSlot postB fDexKey (bV 3) false =
        wAcct fDexKey fCoreProg (fDexData 5800 3800) ∧
      readChainAcctFromSlot postB fMktKey (bV 4) false =
        wAcct fMktKey fCoreProg (fMktData 3800) ∧
      readChainAcctFromSlot postB fVaultKey (bV 7) false =
        wAcct fVaultKey splTokenProgId (fTokData fVaultKey 9800) ∧
      readChainAcctFromSlot postB fSrcB (bV 5) false =
        wAcct fSrcB splTokenProgId (fTokData fOwnerB 5200) := by
  obtain ⟨postB, hDispB, hWdB, hPool, hDex, hMkt, hVault, hSrcB⟩ := lpB_exec_readback
  have h1 := common_wd_part1 bInputs (s := fStateB) rfl rfl rfl
  dsimp only at h1
  have hDF := fDexData_fields (Or.inl rfl) (Or.inl rfl)
  have hMF0 := fMktData_fields (Or.inl rfl)
  have hVF0 := fTokData_fields (Or.inl rfl) (Or.inl rfl)
  have hSF0 := fTokData_fields (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hInsB : fStateB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insurance) = 4000 :=
    h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hTotB : fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) = 2000 :=
    h1.2.2.1.2.2.2.2.2.2.1
  have hBurnB : fStateB.readU64 (bIx.ptr + 1) = 100 := h1.2.2.1.2.1
  have hPoolOwn : accOwner postB (bV 0) = fModProg := by
    rw [hPool.1]
    dsimp only [bV, fSpecsB]
    rw [wd_slotOwner (s := fStateB) bInputs rfl 0 (by decide)]
    change ((fChain1 0).acctOrEmpty fInsPool).owner = fModProg
    rw [wd_acctOrEmpty bInputs.a0]
    rfl
  have hDexOwn : accOwner postB (bV 3) = fCoreProg := by
    rw [hDex.1]
    dsimp only [bV, fSpecsB]
    rw [wd_slotOwner (s := fStateB) bInputs rfl 3 (by decide)]
    change ((fChain1 0).acctOrEmpty fDexKey).owner = fCoreProg
    rw [wd_acctOrEmpty bInputs.a3]
    rfl
  have hMktOwn : accOwner postB (bV 4) = fCoreProg := by
    rw [hMkt.1]
    dsimp only [bV, fSpecsB]
    rw [wd_slotOwner (s := fStateB) bInputs rfl 4 (by decide)]
    change ((fChain1 0).acctOrEmpty fMktKey).owner = fCoreProg
    rw [wd_acctOrEmpty bInputs.a4]
    rfl
  have hVltOwn : accOwner postB (bV 7) = splTokenProgId := by
    rw [hVault.1]
    dsimp only [bV, fSpecsB]
    rw [wd_slotOwner (s := fStateB) bInputs rfl 7 (by decide)]
    change ((fChain1 0).acctOrEmpty fVaultKey).owner = splTokenProgId
    rw [wd_acctOrEmpty bInputs.a7]
    rfl
  have hSrcOwn : accOwner postB (bV 5) = splTokenProgId := by
    rw [hSrcB.1]
    dsimp only [bV, fSpecsB]
    rw [wd_slotOwner (s := fStateB) bInputs rfl 5 (by decide)]
    change ((fChain1 0).acctOrEmpty fSrcB).owner = splTokenProgId
    rw [wd_acctOrEmpty bInputs.a5]
    rfl
  have hSlot0 : readChainAcctFromSlot postB fInsPool (bV 0) false =
      wAcct fInsPool fModProg (fPoolData 0 1 1900) := by
    have hSz : (fPoolData 0 1 1900).size = 168 := (fPoolData_fields (Or.inr rfl)).1
    have hDL : postB.readU64 (bV 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (fPoolData 0 1 1900).size := by
      rw [hPool.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hPoolOwn
      (hPool.2.1.trans (bLam 0 (by decide) _ bInputs.a0 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj168 : j < 168 := hSz ▸ hj
    by_cases hW : 16 ≤ j ∧ j < 24
    · have hNew : postB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) = 1900 := by
        rw [hPool.2.2.2.1, hTotB, hBurnB]
        rfl
      have hB := mem_word_byte_eq hNew (j := j) hW.1 hW.2 (by decide)
      have hD := fPool_diff_lpB.2 ⟨j - 16, by omega⟩
      have h16 : (16 : Nat) + (j - 16) = j := by omega
      rw [h16] at hD
      exact hB.trans hD
    · rw [hPool.2.2.2.2 j hj168 hW]
      have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
      have hPre : fStateB.mem (AccountView.dataPtr (bV 0) + UInt64.ofNat j) =
          byteArrayRead (fPoolData 0 1 2000) (UInt64.ofNat j).toNat :=
        wd_slotRead8 (s := fStateB) bInputs rfl 0 (by decide) bInputs.a0 (UInt64.ofNat j) (by
          change (UInt64.ofNat j).toNat < (fPoolData 0 1 2000).size
          have := (fPoolData_fields (Or.inl rfl)).1
          omega)
      rw [hJN] at hPre
      exact hPre.trans (fPool_diff_lpB.1 ⟨j, hj168⟩ hW)
  have hSlot3 : readChainAcctFromSlot postB fDexKey (bV 3) false =
      wAcct fDexKey fCoreProg (fDexData 5800 3800) := by
    have hSz : (fDexData 5800 3800).size = 136 := (fDexData_fields (Or.inr rfl) (Or.inr rfl)).1
    have hDL : postB.readU64 (bV 3 + ABI.accDataLenOffset) =
        UInt64.ofNat (fDexData 5800 3800).size := by
      rw [hDex.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hDexOwn
      (hDex.2.1.trans (bLam 3 (by decide) _ bInputs.a3 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj136 : j < 136 := hSz ▸ hj
    by_cases hT : DexOff.totalInsurance.toNat ≤ j ∧ j < DexOff.totalInsurance.toNat + 8
    · have hT' : 104 ≤ j ∧ j < 112 := hT
      have hNew : postB.readU64 (AccountView.dataPtr (bV 3) + DexOff.totalInsurance) = 3800 := by
        have hRd : fStateB.readU64 (AccountView.dataPtr (bV 3) + DexOff.totalInsurance) = 4000 :=
          (wd_slotRead64 (s := fStateB) bInputs rfl 3 (by decide) bInputs.a3 DexOff.totalInsurance
            (by
              change 104 + 8 ≤ (fDexData 6000 4000).size
              omega)).trans hDF.2.2.2.2.2.2.2
        rw [hDex.2.2.2.1, hRd]
        rfl
      have hB := mem_word_byte_eq hNew (j := j) hT.1 hT.2 (by decide)
      have hD := fDex_diff_lpB.2.1 ⟨j - 104, by omega⟩
      have hE : (104 : Nat) + (j - 104) = j := by omega
      rw [hE] at hD
      exact hB.trans hD
    · by_cases hV : DexOff.vaultBalance.toNat ≤ j ∧ j < DexOff.vaultBalance.toNat + 8
      · have hV' : 88 ≤ j ∧ j < 96 := hV
        have hNew : postB.readU64 (AccountView.dataPtr (bV 3) + DexOff.vaultBalance) = 5800 := by
          have hRd : fStateB.readU64 (AccountView.dataPtr (bV 3) + DexOff.vaultBalance) = 6000 :=
            (wd_slotRead64 (s := fStateB) bInputs rfl 3 (by decide) bInputs.a3 DexOff.vaultBalance
              (by
                change 88 + 8 ≤ (fDexData 6000 4000).size
                omega)).trans hDF.2.2.2.2.2.2.1
          rw [hDex.2.2.2.2.1, hRd]
          rfl
        have hB := mem_word_byte_eq hNew (j := j) hV.1 hV.2 (by decide)
        have hD := fDex_diff_lpB.2.2 ⟨j - 88, by omega⟩
        have hE : (88 : Nat) + (j - 88) = j := by omega
        rw [hE] at hD
        exact hB.trans hD
      · rw [hDex.2.2.2.2.2 j hj136 hT hV]
        have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
        have hPre : fStateB.mem (AccountView.dataPtr (bV 3) + UInt64.ofNat j) =
            byteArrayRead (fDexData 6000 4000) (UInt64.ofNat j).toNat :=
          wd_slotRead8 (s := fStateB) bInputs rfl 3 (by decide) bInputs.a3 (UInt64.ofNat j) (by
            change (UInt64.ofNat j).toNat < (fDexData 6000 4000).size
            omega)
        rw [hJN] at hPre
        exact hPre.trans (fDex_diff_lpB.1 ⟨j, hj136⟩ hT hV)
  have hSlot4 : readChainAcctFromSlot postB fMktKey (bV 4) false =
      wAcct fMktKey fCoreProg (fMktData 3800) := by
    have hSz : (fMktData 3800).size = 464 := (fMktData_fields (Or.inr rfl)).1
    have hDL : postB.readU64 (bV 4 + ABI.accDataLenOffset) = UInt64.ofNat (fMktData 3800).size := by
      rw [hMkt.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hMktOwn
      (hMkt.2.1.trans (bLam 4 (by decide) _ bInputs.a4 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj464 : j < 464 := hSz ▸ hj
    by_cases hM : MktOff.insurance.toNat ≤ j ∧ j < MktOff.insurance.toNat + 8
    · have hM' : 184 ≤ j ∧ j < 192 := hM
      have hNew : postB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insurance) = 3800 := by
        rw [hMkt.2.2.2.1, hInsB]
        rfl
      have hB := mem_word_byte_eq hNew (j := j) hM.1 hM.2 (by decide)
      have hD := fMkt_diff_lpB.2.1 ⟨j - 184, by omega⟩
      have hE : (184 : Nat) + (j - 184) = j := by omega
      rw [hE] at hD
      exact hB.trans hD
    · rw [hMkt.2.2.2.2 j hj464 hM]
      have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
      have hPre : fStateB.mem (AccountView.dataPtr (bV 4) + UInt64.ofNat j) =
          byteArrayRead (fMktData 4000) (UInt64.ofNat j).toNat :=
        wd_slotRead8 (s := fStateB) bInputs rfl 4 (by decide) bInputs.a4 (UInt64.ofNat j) (by
          change (UInt64.ofNat j).toNat < (fMktData 4000).size
          omega)
      rw [hJN] at hPre
      exact hPre.trans (fMkt_diff_lpB.1 ⟨j, hj464⟩ hM)
  have hSlot7 : readChainAcctFromSlot postB fVaultKey (bV 7) false =
      wAcct fVaultKey splTokenProgId (fTokData fVaultKey 9800) := by
    have hSz : (fTokData fVaultKey 9800).size = 165 :=
      (fTokData_fields (Or.inl rfl) (Or.inr (Or.inl rfl))).1
    have hDL : postB.readU64 (bV 7 + ABI.accDataLenOffset) =
        UInt64.ofNat (fTokData fVaultKey 9800).size := by
      rw [hVault.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hVltOwn
      (hVault.2.1.trans (bLam 7 (by decide) _ bInputs.a7 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj165 : j < 165 := hSz ▸ hj
    by_cases hW : 64 ≤ j ∧ j < 72
    · have hPreBal : splBalance fStateB (bV 7) = 10000 :=
        (wd_slotRead64 (s := fStateB) bInputs rfl 7 (by decide) bInputs.a7 64 (by
          change 64 + 8 ≤ (fTokData fVaultKey 10000).size
          omega)).trans hVF0.2.2.2.1
      have hNew : postB.readU64 (AccountView.dataPtr (bV 7) + 64) = 9800 := by
        change splBalance postB (bV 7) = 9800
        rw [hVault.2.2.2.1, hPreBal]
        rfl
      have hB := mem_word_byte_eq hNew (j := j) hW.1 hW.2 (by decide)
      have hD := fVault_diff_lpB.2 ⟨j - 64, by omega⟩
      have h64 : (64 : Nat) + (j - 64) = j := by omega
      rw [h64] at hD
      exact hB.trans hD
    · rw [hVault.2.2.2.2 j hj165 hW]
      have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
      have hPre : fStateB.mem (AccountView.dataPtr (bV 7) + UInt64.ofNat j) =
          byteArrayRead (fTokData fVaultKey 10000) (UInt64.ofNat j).toNat :=
        wd_slotRead8 (s := fStateB) bInputs rfl 7 (by decide) bInputs.a7 (UInt64.ofNat j) (by
          change (UInt64.ofNat j).toNat < (fTokData fVaultKey 10000).size
          omega)
      rw [hJN] at hPre
      exact hPre.trans (fVault_diff_lpB.1 ⟨j, hj165⟩ hW)
  have hSlot5 : readChainAcctFromSlot postB fSrcB (bV 5) false =
      wAcct fSrcB splTokenProgId (fTokData fOwnerB 5200) := by
    have hSz : (fTokData fOwnerB 5200).size = 165 :=
      (fTokData_fields (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1
    have hDL : postB.readU64 (bV 5 + ABI.accDataLenOffset) =
        UInt64.ofNat (fTokData fOwnerB 5200).size := by
      rw [hSrcB.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hSrcOwn
      (hSrcB.2.1.trans (bLam 5 (by decide) _ bInputs.a5 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj165 : j < 165 := hSz ▸ hj
    by_cases hW : 64 ≤ j ∧ j < 72
    · have hPreBal : splBalance fStateB (bV 5) = 5000 :=
        (wd_slotRead64 (s := fStateB) bInputs rfl 5 (by decide) bInputs.a5 64 (by
          change 64 + 8 ≤ (fTokData fOwnerB 5000).size
          omega)).trans hSF0.2.2.2.1
      have hNew : postB.readU64 (AccountView.dataPtr (bV 5) + 64) = 5200 := by
        change splBalance postB (bV 5) = 5200
        rw [hSrcB.2.2.2.1, hPreBal]
        rfl
      have hB := mem_word_byte_eq hNew (j := j) hW.1 hW.2 (by decide)
      have hD := fSrcB_diff_lpB.2 ⟨j - 64, by omega⟩
      have h64 : (64 : Nat) + (j - 64) = j := by omega
      rw [h64] at hD
      exact hB.trans hD
    · rw [hSrcB.2.2.2.2 j hj165 hW]
      have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
      have hPre : fStateB.mem (AccountView.dataPtr (bV 5) + UInt64.ofNat j) =
          byteArrayRead (fTokData fOwnerB 5000) (UInt64.ofNat j).toNat :=
        wd_slotRead8 (s := fStateB) bInputs rfl 5 (by decide) bInputs.a5 (UInt64.ofNat j) (by
          change (UInt64.ofNat j).toNat < (fTokData fOwnerB 5000).size
          omega)
      rw [hJN] at hPre
      exact hPre.trans (fSrcB_diff_lpB.1 ⟨j, hj165⟩ hW)
  exact ⟨postB, hDispB, hWdB, hSlot0, hSlot3, hSlot4, hSlot7, hSlot5⟩

#print axioms lpB_slots_readback

end Percolator.Verify.TypedInsDelayedExitStepsBCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsBCommit."
