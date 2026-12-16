import Percolator.Verify.AbstractVaultLinkedTakeoverWitCpi1
import Percolator.Verify.AbstractLinkedCpiFullInvoke
import LeanSVM.Verify.Hygiene

/-!
The liquidation syscall and the handler tail of the linked `PercolatorVault` Op 4 witness (Issue #176).

`bundle1` is the kit's `CpiStepBundle` for the nine-account Core Op 12 CPI at `sP1` under the clock-carrying
callee `coreDispatchClock c0`, and `sys1_ok` the successful syscall with its whole post-state `sC1`.
`tail_facts` is one kernel declaration for everything after the CPI: the realized-fee check returns 0 (no
sweep), the counter writes and the entry-cap check succeed and end in `post`, and five words of `post` are
read back: the data lengths of the victim and vault portfolios, the victim's `totalIm` (now 0), and the
vault portfolio's `totalIm` (now 100000) and capital (now 9950000).
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFix Percolator.Verify.AbstractVaultLinkedTakeoverWitPre
open Percolator.Verify.AbstractVaultLinkedTakeoverWitCpi1 Percolator.Verify.AbstractLinkedCpiFullInvoke
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases

private theorem marshal1 : cpiMarshalChecks pkCore sN1 lBuf lInfos 9 lSeeds 1 cSpecs1 cDpairs1 cIx1 = true := by
  decide +kernel
private theorem writeback1 :
    cpiWritebackChecks sN1 cu1 (cpiInv sN1 lBuf lInfos 9 lSeeds 1) cSpecs1 = true := by
  decide +kernel

theorem bundle1 :
    CpiStepBundle pkCore (coreDispatchClock c0) defaultCpiHandler sP1 cu1 lBuf lInfos 9 lSeeds 1 cSpecs1 cDpairs1
      cIx1 where
  handler := p1_handler
  marshal := sN1_eq ▸ marshal1
  run := by
    rw [p1_alloc]
    exact core1_ok
  diff := by
    rw [p1_alloc]
    exact core1_diff
  writeback := sN1_eq ▸ writeback1

/-- Caller state after the liquidation CPI. -/
def sC1 : SvmState := cpiPost sN1 cu1 lBuf lInfos 9 lSeeds 1 cSpecs1
theorem sys1_ok : sysInvokeSignedC lBuf lInfos 9 lSeeds 1 sP1 = .ok 0 sC1 := by
  unfold sC1
  rw [sN1_eq]
  exact invoke_full bundle1

def sF : SvmState := stepPost (pvCheckTakeoverFee (acc 5) (AccountView.dataPtr (acc 4)) 7 0 0 1000000 sC1)
/-- Final state of the handler. -/
def post : SvmState := stepPost (finishBody (acc 0) (acc 9) 0 0 sF)
def tailChk : Bool :=
  stepOkVal (pvCheckTakeoverFee (acc 5) (AccountView.dataPtr (acc 4)) 7 0 0 1000000 sC1) 0 &&
  stepOkVal (finishBody (acc 0) (acc 9) 0 0 sF) () &&
  post.readU64 (acc 4 + ABI.accDataLenOffset) == 976 && post.readU64 (acc 9 + ABI.accDataLenOffset) == 976 &&
  post.readU64 (AccountView.dataPtr (acc 4) + UInt64.ofNat 104) == 0 &&
  post.readU64 (AccountView.dataPtr (acc 9) + UInt64.ofNat 104) == 100000 &&
  post.readU64 (AccountView.dataPtr (acc 9) + UInt64.ofNat 88) == 9950000
private theorem tail_ok : tailChk = true := by decide +kernel

theorem tail_facts :
    pvCheckTakeoverFee (acc 5) (AccountView.dataPtr (acc 4)) 7 0 0 1000000 sC1 = .ok 0 sF ∧
    finishBody (acc 0) (acc 9) 0 0 sF = .ok () post ∧
    post.readU64 (acc 4 + ABI.accDataLenOffset) = 976 ∧ post.readU64 (acc 9 + ABI.accDataLenOffset) = 976 ∧
    post.readU64 (AccountView.dataPtr (acc 4) + UInt64.ofNat 104) = 0 ∧
    post.readU64 (AccountView.dataPtr (acc 9) + UInt64.ofNat 104) = 100000 ∧
    post.readU64 (AccountView.dataPtr (acc 9) + UInt64.ofNat 88) = 9950000 := by
  have h := tail_ok
  unfold tailChk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨of_stepOkVal h1, of_stepOkVal h2, h3, h4, h5, h6, h7⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitStep."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitStep
