import Percolator.Verify.AbstractVaultLinkedTakeoverWitCut
import LeanSVM.Verify.Hygiene

/-!
Forward composition of the cut `PercolatorVault` Op 4 handler (Issue #176).

`takeover_forward`: closed runs of the handler prefix, the liquidation CPI builder, its syscall, the fee
check, the sweep account list, the sweep CPI builder, its syscall and the counter tail compose to a run of
`handleVaultTakeoverLiquidate` on the sweep branch. `takeover_forward_flat` is the branch without a sweep.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitFwd

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Math Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractOracleLinkedCut Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases Percolator.Verify.AbstractVaultLinkedTakeoverWitCut

theorem sweep_cut (dex pfl auth fee mint dv tok perc : AccountView) (gained : UInt64) (vk : Ptr) (bump : UInt8)
    (fin : SolanaM Unit) :
    Par (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  dex
        storeU64 accs7 8  pfl
        storeU64 accs7 16 auth
        storeU64 accs7 24 fee
        storeU64 accs7 32 mint
        storeU64 accs7 40 dv
        storeU64 accs7 48 tok
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral gained vk bump 1
        fin)
      (takeoverSweepAccounts dex pfl auth fee mint dv tok)
      (fun a => cpiVaultTransfer7 perc a IxOp.depositCollateral gained vk bump 1 >>= fun _ => fin) := by
  unfold takeoverSweepAccounts
  par_auto
  all_goals exact par_pure _ _

theorem takeover_forward {input : Ptr} {s sA sP1 sC1 sF sG sP2 sC2 post : SvmState} {t : TArgs}
    {q1 q2 : Ptr × Ptr × Ptr} {pf accs7 : UInt64}
    (hPre : takeoverPre input s = .ok t sA)
    (hSt1 : liqStage (t.v 10) (t.v 11) (t.v 12) (AccountView.keyPtr (t.v 0)) t.2 (t.v 13) (t.v 14) sA =
      .ok q1 sP1)
    (hSys1 : sysInvokeSignedC q1.1 q1.2.1 (9 + t.v 14) q1.2.2 1 sP1 = .ok 0 sC1)
    (hFee : pvCheckTakeoverFee (t.v 4) (AccountView.dataPtr (t.v 3)) (t.v 15) (t.v 16) (t.v 17) (t.v 18) sC1 =
      .ok pf sF)
    (hGt : pf > t.v 17)
    (hAccs : takeoverSweepAccounts (t.v 1) (t.v 8) (t.v 9) (t.v 4) (t.v 5) (t.v 6) (t.v 7) sF = .ok accs7 sG)
    (hSt2 : xferStage (t.v 10) accs7 IxOp.depositCollateral (pf - t.v 17) (AccountView.keyPtr (t.v 0)) t.2 0 0 sG =
      .ok q2 sP2)
    (hSys2 : sysInvokeSignedC q2.1 q2.2.1 (7 + 0) q2.2.2 1 sP2 = .ok 0 sC2)
    (hFin : finishBody (t.v 0) (t.v 8) (t.v 17) pf sC2 = .ok () post) :
    handleVaultTakeoverLiquidate input s = .ok () post := by
  rw [takeover_cut input s]
  refine (bind_ok_iff ..).mpr ⟨t, sA, hPre, (bind_ok_iff ..).mpr ⟨(), sC1, ?_, ?_⟩⟩
  · rw [liq_cut _ _ _ _ _ _ _ sA]
    exact (bind_ok_iff ..).mpr ⟨q1, sP1, hSt1, (bind_ok_iff ..).mpr ⟨0, sC1, hSys1, rfl⟩⟩
  · unfold afterLiq
    refine (bind_ok_iff ..).mpr ⟨pf, sF, hFee, ?_⟩
    simp only [hGt, ↓reduceIte]
    refine (sweep_cut _ _ _ _ _ _ _ _ _ _ _ _ sF).trans ((bind_ok_iff ..).mpr ⟨accs7, sG, hAccs, ?_⟩)
    refine (bind_ok_iff ..).mpr ⟨(), sC2, ?_, hFin⟩
    rw [xfer_cut _ _ _ _ _ _ _ _ sG]
    exact (bind_ok_iff ..).mpr ⟨q2, sP2, hSt2, (bind_ok_iff ..).mpr ⟨0, sC2, hSys2, rfl⟩⟩

/-- The no-sweep branch: the fee account did not gain, so the handler goes from the fee check to its tail. -/
theorem takeover_forward_flat {input : Ptr} {s sA sP1 sC1 sF post : SvmState} {t : TArgs}
    {q1 : Ptr × Ptr × Ptr} {pf : UInt64}
    (hPre : takeoverPre input s = .ok t sA)
    (hSt1 : liqStage (t.v 10) (t.v 11) (t.v 12) (AccountView.keyPtr (t.v 0)) t.2 (t.v 13) (t.v 14) sA =
      .ok q1 sP1)
    (hSys1 : sysInvokeSignedC q1.1 q1.2.1 (9 + t.v 14) q1.2.2 1 sP1 = .ok 0 sC1)
    (hFee : pvCheckTakeoverFee (t.v 4) (AccountView.dataPtr (t.v 3)) (t.v 15) (t.v 16) (t.v 17) (t.v 18) sC1 =
      .ok pf sF)
    (hLe : ¬ pf > t.v 17)
    (hFin : finishBody (t.v 0) (t.v 8) (t.v 17) pf sF = .ok () post) :
    handleVaultTakeoverLiquidate input s = .ok () post := by
  rw [takeover_cut input s]
  refine (bind_ok_iff ..).mpr ⟨t, sA, hPre, (bind_ok_iff ..).mpr ⟨(), sC1, ?_, ?_⟩⟩
  · rw [liq_cut _ _ _ _ _ _ _ sA]
    exact (bind_ok_iff ..).mpr ⟨q1, sP1, hSt1, (bind_ok_iff ..).mpr ⟨0, sC1, hSys1, rfl⟩⟩
  · unfold afterLiq
    refine (bind_ok_iff ..).mpr ⟨pf, sF, hFee, ?_⟩
    simp only [hLe, ↓reduceIte]
    exact hFin

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitFwd."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitFwd
