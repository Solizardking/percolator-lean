import Percolator.Verify.AbstractVaultLpDeferredFrames

/-!
Outer-Vault memory-frame theorem for `handleVaultTakeoverLiquidate` under `deferredCoreCpiHandler`:
only stack memory + `vault.{totalTakeoverFees, totalTakeoverCount}` are modified, even when
`vaultPfl` is writable in `pvMetas` (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLpDeferredCpi
open Percolator.Verify.AbstractVaultLpDeferredFrames

/-- Compiled `handleVaultTakeoverLiquidate` under `deferredCoreCpiHandler` writes ONLY stack plus
`vault.{totalTakeoverFees, totalTakeoverCount}` (never touching `vaultPfl`, `vault` header/magic/
`totalShares`, or any other LP's receipt, even when `vaultPfl` is writable in `pvMetas`). -/
theorem takeoverLiquidate_deferred_frame {input : Ptr} {s t : SvmState}
    (room : 2200 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHdl : s.cpiHandler = deferredCoreCpiHandler)
    (run : handleVaultTakeoverLiquidate input s = .ok () t)
    (hSpans : ∀ (n : UInt64) (vault ammCtx dex mkt victim fee : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s →
      vault.nextCursor s = .ok ammCtx s → ammCtx.nextCursor s = .ok dex s →
      dex.nextCursor s = .ok mkt s → mkt.nextCursor s = .ok victim s →
      victim.nextCursor s = .ok fee s →
      SpanValid vault.dataPtr PvOff.size ∧ SpanValid (AccountView.dataPtr fee) 72) :
    ∃ (vault : AccountView),
      (∃ n ix progId, Input.parseIxOnly input s = .ok (n, vault, ix, progId) s) ∧
      MemStackOr s t (inSpan (vault.dataPtr + PvOff.totalTakeoverFees) 16) := by
  haveI : ∀ d m i, SvmPeel.PureOp (pvLegRawByMid d m i) :=
    fun d m i => ⟨Percolator.Verify.AbstractVaultAmmRewards.pure_pvLegRawByMid d m i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg,
    pvPubkeyIsZero]
  obtain ⟨gap, g, hGap, run⟩ := (bind_ok_iff ..).mp run
  have hGapEff := takeover_spot_stack (by omega) hi hGap
  have hGapCpi : g.cpiHandler = deferredCoreCpiHandler := (takeover_spot_config_core (by omega) hi hGap).1.trans hHdl
  have hSp := hSpans n vault ammCtx dex mkt victimPfl vaultFeeTok _ progId
    hparse hcursor hcursor_1 hcursor_2 hcursor_3 hcursor_4
  have hGapFr : MemStackOr s g (fun _ => False) := hGapEff.1.to_memStackOr hi
  have hPreFeeEq : g.readU64 (AccountView.dataPtr vaultFeeTok + 64) =
      s.readU64 (AccountView.dataPtr vaultFeeTok + 64) :=
    hGapFr.readU64_outside hSp.2 (off := 64) (by decide) (fun _ _ h => h)
  svm_symexec +split run
  all_goals
    obtain ⟨_, s1, hCpi1, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, hFee, run⟩ := (bind_ok_iff ..).mp run
    have hCpiFr := cpiTakeoverLiquidateSigned_deferred_frame (by
        have := hGapEff.2.1
        have := hstack.1
        omega) (by
        have := hGapEff.2.2
        have := hstack.2
        omega) (by
        rw [hg₁₀, hg₉, hg₈, hg₇, hg₆, hg₅, hg₄, hg₃, hg₂, hg₁]
        simp only [writeU64_cpiHandler, SymExec.withStackSp]
        exact hGapCpi) hCpi1
    have h1928 : (1928 : UInt64).toNat = 1928 := rfl
    have hS1Rm : 8 ≤ s1.stackSp.toNat := by
      have := hGapEff.2.1
      have := hstack.1
      rw [hCpiFr.2.1, u64_sub_toNat_noWrap (by omega), h1928]
      omega
    have hF01 : MemStackOr s s1 (fun _ => False) :=
      MemStackOr.trans_same (by
        have := hGapEff.1
        svm_frame_close) hCpiFr.1
    have hFeeFr := (takeover_fee_check_stack hS1Rm (hCpiFr.2.1 ▸ hCpiFr.2.2.1) hFee).1
    have hPostFeeEq := (AbstractVaultAmmRewards.compiled_pvCheckTakeoverFee_spec hFee).1
    have hFeeSame : postFee = g.readU64 (AccountView.dataPtr vaultFeeTok + 64) := by
      rw [hPostFeeEq, hPreFeeEq]
      exact hF01.readU64_outside hSp.2 (off := 64) (by decide) (fun _ _ h => h)
    have hNoSweep : ¬ (postFee > g.readU64 (AccountView.dataPtr vaultFeeTok + 64)) := by
      rw [hFeeSame]
      exact UInt64.lt_irrefl _
    simp only [hNoSweep, ↓reduceIte] at run
    have hTailFr : MemStackOr s2 t (inSpan (vault.dataPtr + PvOff.totalTakeoverFees) 16) := by
      svm_symexec +split run
      all_goals svm_frame_close
    exact ⟨vault, ⟨n, _, progId, hparse⟩, ((hF01.trans_same hFeeFr).trans_union hTailFr).weaken
      (fun _ h => h.elim False.elim id)⟩

#print axioms takeoverLiquidate_deferred_frame

end Percolator.Verify.AbstractVaultLpTakeoverFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverFrame."
