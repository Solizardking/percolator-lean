import Percolator.Verify.TypedInsDelayedExitBridge
import Percolator.Verify.TypedInsDelayedExitCommonWd1
import Percolator.Verify.TypedInsDelayedExitCommonWd2
import Percolator.Verify.TypedInsDelayedExitCommonWd3
import Percolator.Verify.TypedInsDelayedExitDirectWd
import LeanSVM.Verify.Hygiene

/-!
# Concrete LP B Op 2 (`Withdraw(100)`) Symbolic Execution & Readback (Issue #148)

Instantiates `DirectWdFlatHyps` on `fStateB` via `common_wd_part1`/`part2`/`part3` (zero kernel
evaluation of `serializeMem`) and applies `direct_withdraw_exec_and_readback` to obtain compiled
`InsuranceModule.dispatch ACC_MEM_LO fStateB = .ok () postB` plus exact 5-account readback.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitStepBExec

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonWd1
  Percolator.Verify.TypedInsDelayedExitCommonWd2
  Percolator.Verify.TypedInsDelayedExitCommonWd3
  Percolator.Verify.TypedInsDelayedExitDirectHyps
  Percolator.Verify.TypedInsDelayedExitDirectWd

def fSpecsB : List SerializedAccSpec := txAccSpecs (fChain1 0) fMetasB fSgB
def fStateB : SvmState := serializeLinkedInsTx (fChain1 0) fMetasB fSgB fIxB fModProg fCoreProg
def bV (k : Nat) : AccountView := accPtr ACC_MEM_LO fSpecsB k
def bIx : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO fSpecsB + 8, 9⟩
def bProgId : Ptr := afterAccsPtr ACC_MEM_LO fSpecsB + 8 + 9

private theorem zero_gt_elim {x : UInt64} {P : Prop} (hz : x = 0) (h : x > 0) : P := by
  rw [hz] at h
  exact (UInt64.not_lt_zero h).elim

theorem fChain1_accts_b :
    (fChain1 0).accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 2000)) ∧
    (fChain1 0).accts fRecB = some (wAcct fRecB fModProg fRecB0Data) ∧
    (fChain1 0).accts fOwnerB = some (wAcct fOwnerB systemProgId .empty) ∧
    (fChain1 0).accts fDexKey = some (wAcct fDexKey fCoreProg (fDexData 6000 4000)) ∧
    (fChain1 0).accts fMktKey = some (wAcct fMktKey fCoreProg (fMktData 4000)) ∧
    (fChain1 0).accts fSrcB = some (wAcct fSrcB splTokenProgId (fTokData fOwnerB 5000)) ∧
    (fChain1 0).accts fMintKey = some (wAcct fMintKey splTokenProgId fMintData) ∧
    (fChain1 0).accts fVaultKey =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)) ∧
    (fChain1 0).accts splTokenProgId = some (wAcct splTokenProgId systemProgId .empty) ∧
    (fChain1 0).accts fCoreProg = some (wAcct fCoreProg systemProgId .empty) := by
  exact ⟨acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
    acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
    acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
    acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
    acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel)⟩

theorem bInputs : FixtureWdInputs (fChain1 0) fMetasB fSgB fIxB fRecB fOwnerB fSrcB fRecB0Data
    4000 2000 4000 6000 5000 10000 100 200 where
  bounds := boundsB0
  metasEq := rfl
  sgEq := rfl
  ixEq := rfl
  nd := fun k => by
    have hAll : (txAccSpecs (fChain1 0) fMetasB fSgB).all (fun x => !x.isDup) = true := by
      decide +kernel
    have hM := List.all_eq_true.mp hAll
      ((txAccSpecs (fChain1 0) fMetasB fSgB)[k.val]'(by
        rw [txAccSpecs_length]
        exact k.isLt)) (List.getElem_mem _)
    simpa only [Bool.not_eq_true'] using hM
  keysNodup := by decide +kernel
  a0 := fChain1_accts_b.1
  a1 := fChain1_accts_b.2.1
  a2 := fChain1_accts_b.2.2.1
  a3 := fChain1_accts_b.2.2.2.1
  a4 := fChain1_accts_b.2.2.2.2.1
  a5 := fChain1_accts_b.2.2.2.2.2.1
  a6 := fChain1_accts_b.2.2.2.2.2.2.1
  a7 := fChain1_accts_b.2.2.2.2.2.2.2.1
  a8 := fChain1_accts_b.2.2.2.2.2.2.2.2.1
  a9 := fChain1_accts_b.2.2.2.2.2.2.2.2.2
  recSz := by decide +kernel
  recMag := by decide +kernel
  recPool := by decide +kernel
  recOwner := by decide +kernel
  burnOk := Or.inl rfl
  ownerOk := Or.inr (Or.inr rfl)
  destBalOk := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  vltSplOk := Or.inl rfl
  insCashOk := Or.inl rfl
  totShOk := Or.inl rfl
  dexInsOk := Or.inl rfl
  dexVltOk := Or.inl rfl
  burnPos := by decide
  curLeTot := by decide +kernel
  burnLeCur := by decide +kernel
  totPos := by decide
  payoutPos := by decide
  payoutLeCash := by decide
  payoutLeDexIns := by decide
  payoutLeDexVlt := by decide
  payoutLeVault := by decide
  destNoWrap := by decide

theorem bRecB0_queue_fields :
    byteArrayReadU64 fRecB0Data InsRecOff.pendingWithdrawShares.toNat = 100 ∧
    byteArrayReadU64 fRecB0Data InsRecOff.withdrawUnlockSlot.toNat = 2900 ∧
    byteArrayReadU64 fRecB0Data InsRecOff.exitCapPayout.toNat = 200 := by
  decide +kernel

theorem bDirectHyps : DirectWdFlatHyps fStateB 10 (bV 0) (bV 1) (bV 2) (bV 3) (bV 4) (bV 5)
    (bV 6) (bV 7) (bV 8) (bV 9) bProgId bIx 4000 200 defaultCpiHandler := by
  have h1 := common_wd_part1 bInputs (s := fStateB) rfl rfl rfl
  have h2 := common_wd_part2 bInputs (s := fStateB) rfl rfl
  have h3 := common_wd_part3 bInputs (s := fStateB) rfl
  dsimp only at h1 h2 h3
  have hB0 := bRecB0_queue_fields
  have hBurn : fStateB.readU64 (bIx.ptr + 1) = 100 := h1.2.2.1.2.1
  have hTot : fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) = 2000 :=
    h1.2.2.1.2.2.2.2.2.2.1
  have hDl : fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.withdrawDelaySlots) = 2800 :=
    h1.2.2.1.2.2.2.2.2.1
  have hPend : fStateB.readU64 (AccountView.dataPtr (bV 1) + InsRecOff.pendingWithdrawShares) =
      100 := h1.2.2.1.2.2.2.2.2.2.2.1.trans hB0.1
  have hUnl : fStateB.readU64 (AccountView.dataPtr (bV 1) + InsRecOff.withdrawUnlockSlot) = 2900 :=
    h1.2.2.1.2.2.2.2.2.2.2.2.1.trans hB0.2.1
  have hCap : fStateB.readU64 (AccountView.dataPtr (bV 1) + InsRecOff.exitCapPayout) = 200 :=
    h1.2.2.1.2.2.2.2.2.2.2.2.2.1.trans hB0.2.2
  have hCoreK : accKey fStateB (bV 9) = fCoreProg := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPay : wdPayNat fStateB bIx (AccountView.dataPtr (bV 0)) (AccountView.dataPtr (bV 1)) 4000 =
      (200 : UInt64).toNat := by
    unfold wdPayNat
    rw [hBurn, hTot, hDl, hCap, hPend]
    decide
  exact
    { parsed := h1.1, ixOp := h1.2.2.1.1, kind0 := h1.2.2.1.2.2.1, guards := h1.2.1
      minOk := wdMinOk_legacy fStateB bIx _ _ 4000 (by decide)
      payEq := hPay, payPos := by decide
      room := by
        unfold StackRoom
        refine ⟨by decide, by decide⟩
      align := by decide
      receiptMem := h3.1.1, poolHdr := h3.1.2.1, poolMem := h3.1.2.2.1
      poolLen := h1.2.2.1.2.2.2.1
      cooled := fun h => zero_gt_elim h1.2.2.1.2.2.2.2.1 h
      delayed := fun _ => by
        rw [hPend, hBurn, hUnl]
        exact ⟨by decide, by decide, by decide⟩
      mktHdr := h3.1.2.2.2.1, mktMem := h3.1.2.2.2.2.1
      mktOwn := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktLen := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktMagic := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktId := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.1
      mktCash := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
      percMem := h3.1.2.2.2.2.2.2
      handler := by
        rw [hCoreK]
        rfl
      linked := by
        rw [hCoreK]
        change ([pubkeyToBytes fCoreProg]).contains (pubkeyToBytes fCoreProg) = true
        decide +kernel
      callerLen := by decide +kernel
      noBase := rfl
      callerSlots := h1.2.2.2.1
      wDex := h1.2.2.2.2.1, wMkt := h1.2.2.2.2.2.1, wDest := h1.2.2.2.2.2.2.1
      wVault := h1.2.2.2.2.2.2.2.1, wCallerDex := h1.2.2.2.2.2.2.2.2.1
      wCallerMkt := h1.2.2.2.2.2.2.2.2.2.1, wCallerDest := h1.2.2.2.2.2.2.2.2.2.2.1
      wCallerVault := h1.2.2.2.2.2.2.2.2.2.2.2.1
      poolPda := h1.2.2.2.2.2.2.2.2.2.2.2.2.1
      poolOffCurve := h1.2.2.2.2.2.2.2.2.2.2.2.2.2
      coreNeSpl := hCoreK.symm ▸ by decide +kernel
      vaultDel0 := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      recOut := h3.2.1, poolOut := h3.2.2.1, vaultOut := h3.2.2.2.1, percOut := h3.2.2.2.2
      coreCpi := h2 }

/-- Compiled LP B `Withdraw(100)` execution on `fStateB` (committed CPI mode) plus exact
    5-account readback (`pool`, `dex`, `mkt`, `vault` debited `200`, `fSrcB` credited `200`). -/
theorem lpB_exec_readback :
    ∃ sPost, InsuranceModule.dispatch ACC_MEM_LO fStateB = .ok () sPost ∧
      handleWithdraw ACC_MEM_LO fStateB = .ok () sPost ∧
    (accOwner sPost (bV 0) = accOwner fStateB (bV 0) ∧
      sPost.readU64 (bV 0 + ABI.accLamportsOffset) =
        fStateB.readU64 (bV 0 + ABI.accLamportsOffset) ∧
      sPost.readU64 (bV 0 + ABI.accDataLenOffset) = 168 ∧
      sPost.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) =
        fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) -
          fStateB.readU64 (bIx.ptr + 1) ∧
      ∀ off : Nat, off < 168 → ¬(16 ≤ off ∧ off < 24) →
        sPost.mem (AccountView.dataPtr (bV 0) + UInt64.ofNat off) =
          fStateB.mem (AccountView.dataPtr (bV 0) + UInt64.ofNat off)) ∧
    (accOwner sPost (bV 3) = accOwner fStateB (bV 3) ∧
      sPost.readU64 (bV 3 + ABI.accLamportsOffset) =
        fStateB.readU64 (bV 3 + ABI.accLamportsOffset) ∧
      sPost.readU64 (bV 3 + ABI.accDataLenOffset) = 136 ∧
      sPost.readU64 (AccountView.dataPtr (bV 3) + DexOff.totalInsurance) =
        fStateB.readU64 (AccountView.dataPtr (bV 3) + DexOff.totalInsurance) - 200 ∧
      sPost.readU64 (AccountView.dataPtr (bV 3) + DexOff.vaultBalance) =
        fStateB.readU64 (AccountView.dataPtr (bV 3) + DexOff.vaultBalance) - 200 ∧
      ∀ off : Nat, off < 136 →
        ¬(DexOff.totalInsurance.toNat ≤ off ∧ off < DexOff.totalInsurance.toNat + 8) →
        ¬(DexOff.vaultBalance.toNat ≤ off ∧ off < DexOff.vaultBalance.toNat + 8) →
        sPost.mem (AccountView.dataPtr (bV 3) + UInt64.ofNat off) =
          fStateB.mem (AccountView.dataPtr (bV 3) + UInt64.ofNat off)) ∧
    (accOwner sPost (bV 4) = accOwner fStateB (bV 4) ∧
      sPost.readU64 (bV 4 + ABI.accLamportsOffset) =
        fStateB.readU64 (bV 4 + ABI.accLamportsOffset) ∧
      sPost.readU64 (bV 4 + ABI.accDataLenOffset) = 464 ∧
      sPost.readU64 (AccountView.dataPtr (bV 4) + MktOff.insurance) =
        fStateB.readU64 (AccountView.dataPtr (bV 4) + MktOff.insurance) - 200 ∧
      ∀ off : Nat, off < 464 →
        ¬(MktOff.insurance.toNat ≤ off ∧ off < MktOff.insurance.toNat + 8) →
        sPost.mem (AccountView.dataPtr (bV 4) + UInt64.ofNat off) =
          fStateB.mem (AccountView.dataPtr (bV 4) + UInt64.ofNat off)) ∧
    (accOwner sPost (bV 7) = accOwner fStateB (bV 7) ∧
      sPost.readU64 (bV 7 + ABI.accLamportsOffset) =
        fStateB.readU64 (bV 7 + ABI.accLamportsOffset) ∧
      sPost.readU64 (bV 7 + ABI.accDataLenOffset) = 165 ∧
      splBalance sPost (bV 7) = splBalance fStateB (bV 7) - 200 ∧
      ∀ off : Nat, off < 165 → ¬(64 ≤ off ∧ off < 72) →
        sPost.mem (AccountView.dataPtr (bV 7) + UInt64.ofNat off) =
          fStateB.mem (AccountView.dataPtr (bV 7) + UInt64.ofNat off)) ∧
    (accOwner sPost (bV 5) = accOwner fStateB (bV 5) ∧
      sPost.readU64 (bV 5 + ABI.accLamportsOffset) =
        fStateB.readU64 (bV 5 + ABI.accLamportsOffset) ∧
      sPost.readU64 (bV 5 + ABI.accDataLenOffset) = 165 ∧
      splBalance sPost (bV 5) = splBalance fStateB (bV 5) + 200 ∧
      ∀ off : Nat, off < 165 → ¬(64 ≤ off ∧ off < 72) →
        sPost.mem (AccountView.dataPtr (bV 5) + UInt64.ofNat off) =
          fStateB.mem (AccountView.dataPtr (bV 5) + UInt64.ofNat off)) :=
  direct_withdraw_exec_and_readback bDirectHyps

#print axioms bDirectHyps
#print axioms lpB_exec_readback

end Percolator.Verify.TypedInsDelayedExitStepBExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepBExec."
