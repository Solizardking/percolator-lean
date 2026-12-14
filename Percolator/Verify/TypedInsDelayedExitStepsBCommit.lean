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
      readChainAcctFromSlot postB fInsPool (bV 0) false =
        wAcct fInsPool fModProg (fPoolData 0 1 1900) ∧
      readChainAcctFromSlot postB fDexKey (bV 3) false =
        wAcct fDexKey fCoreProg (fDexData 5800 3800) ∧
      readChainAcctFromSlot postB fMktKey (bV 4) false =
        wAcct fMktKey fCoreProg (fMktData 3800) ∧
      readChainAcctFromSlot postB fVaultKey (bV 7) false =
        wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000) ∧
      moduleInsState fStateB (bV 4) (bV 0) = fNav0.insurance ∧
      moduleInsState postB (bV 4) (bV 0) = fNav1.insurance := by
  obtain ⟨postB, hDispB, hPool, hDex, hMkt, hVault⟩ := lpB_exec_readback
  have h1 := common_wd_part1 bInputs (s := fStateB) rfl rfl rfl
  dsimp only at h1
  have hDF := fDexData_fields (Or.inl rfl) (Or.inl rfl)
  have hMF0 := fMktData_fields (Or.inl rfl)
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
      wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000) := by
    have hSz : (fTokData fVaultKey 10000).size = 165 :=
      (fTokData_fields (Or.inl rfl) (Or.inl rfl)).1
    have hDL : postB.readU64 (bV 7 + ABI.accDataLenOffset) =
        UInt64.ofNat (fTokData fVaultKey 10000).size := by
      rw [hVault.2.2.1, hSz]
      rfl
    refine readChainAcctFromSlot_eq_wAcct hVltOwn
      (hVault.2.1.trans (bLam 7 (by decide) _ bInputs.a7 rfl)) hDL (by omega) (fun j hj => ?_)
    have hj165 : j < 165 := hSz ▸ hj
    rw [hVault.2.2.2 j hj165]
    have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
    have hPre : fStateB.mem (AccountView.dataPtr (bV 7) + UInt64.ofNat j) =
        byteArrayRead (fTokData fVaultKey 10000) (UInt64.ofNat j).toNat :=
      wd_slotRead8 (s := fStateB) bInputs rfl 7 (by decide) bInputs.a7 (UInt64.ofNat j) (by
        change (UInt64.ofNat j).toNat < (fTokData fVaultKey 10000).size
        omega)
    rw [hJN] at hPre
    exact hPre
  have hPreF : fStateB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insFronted) = 0 :=
    (wd_slotRead64 (s := fStateB) bInputs rfl 4 (by decide) bInputs.a4 MktOff.insFronted (by
      change 360 + 8 ≤ (fMktData 4000).size
      omega)).trans fMkt_diff_lpB.2.2.1
  have hPreSt : fStateB.readU8 (AccountView.dataPtr (bV 4) + MktOff.status) = 0 :=
    (wd_slotRead8 (s := fStateB) bInputs rfl 4 (by decide) bInputs.a4 MktOff.status (by
      change 4 < (fMktData 4000).size
      omega)).trans fMkt_diff_lpB.2.2.2
  have hPreMod : moduleInsState fStateB (bV 4) (bV 0) = fNav0.insurance := by
    unfold moduleInsState PoolNavState.insurance
    rw [hInsB, hPreF, hTotB, hPreSt]
    decide +kernel
  have hPostF : postB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insFronted) = 0 := by
    have hB : ∀ d < 8, postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted +
        UInt64.ofNat d) = fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted +
        UInt64.ofNat d) := fun d hd => by
      have h := hMkt.2.2.2.2 (360 + d) (by omega) (by
        have : MktOff.insurance.toNat = 184 := rfl
        omega)
      have hA : MktOff.insFronted + UInt64.ofNat d = UInt64.ofNat (360 + d) := by
        have : MktOff.insFronted = UInt64.ofNat 360 := rfl
        rw [this, ← UInt64.ofNat_add]
      rw [UInt64.add_assoc, hA]
      exact h
    have hEq : postB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insFronted) =
        fStateB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insFronted) := by
      have h0 : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted) := by
        have := hB 0 (by decide)
        rwa [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at this
      have h1' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 1) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 1) := hB 1 (by decide)
      have h2' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 2) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 2) := hB 2 (by decide)
      have h3' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 3) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 3) := hB 3 (by decide)
      have h4' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 4) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 4) := hB 4 (by decide)
      have h5' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 5) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 5) := hB 5 (by decide)
      have h6' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 6) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 6) := hB 6 (by decide)
      have h7' : postB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 7) =
          fStateB.mem (AccountView.dataPtr (bV 4) + MktOff.insFronted + 7) := hB 7 (by decide)
      unfold SvmState.readU64 SvmState.readU32
      simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
        show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl]
        at h1' h2' h3' h4' h5' h6' h7' ⊢
      rw [h0, h1', h2', h3', h4', h5', h6', h7']
    exact hEq.trans hPreF
  have hPostSt : postB.readU8 (AccountView.dataPtr (bV 4) + MktOff.status) = 0 :=
    (hMkt.2.2.2.2 4 (by decide) (by decide)).trans hPreSt
  have hPostMod : moduleInsState postB (bV 4) (bV 0) = fNav1.insurance := by
    unfold moduleInsState PoolNavState.insurance
    rw [hMkt.2.2.2.1, hInsB, hPostF, hPool.2.2.2.1, hTotB, hBurnB, hPostSt]
    decide +kernel
  exact ⟨postB, hDispB, hSlot0, hSlot3, hSlot4, hSlot7, hPreMod, hPostMod⟩

#print axioms lpB_slots_readback

end Percolator.Verify.TypedInsDelayedExitStepsBCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsBCommit."
