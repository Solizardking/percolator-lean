import Percolator.Verify.AbstractVaultAmmRewards
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Dispatch
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractExactVaultSpecModel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault

/-! # Exact Vault Spec Keystone: Pricing-Prefix Frame Kit (Issue #171)

Stack-only frames for every kernel a vault handler runs before it prices shares: fresh NAV
(`nav_frame`), the live spot check (`spot_frame`), the clock, the market count and the NAV context.
Each is proved once here by symbolic execution and reused by every vault handler proof. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecFrame

theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

theorem frame_false_above {s t : SvmState} {x : Ptr}
    (frame : SymFrame (fun _ => False) s t) (above : s.stackSp.toNat ≤ x.toNat) : t.mem x = s.mem x :=
  frame.mem x (fun h => h.elim (fun low => False.elim (Nat.not_lt_of_ge above low)) False.elim)

theorem frame_false_u64 {s t : SvmState} {p : Ptr}
    (frame : SymFrame (fun _ => False) s t) (above : s.stackSp.toNat ≤ p.toNat)
    (nw : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  frame.readU64_preserved above nw (fun _ _ h => h.elim)

theorem u64_pred_sub {x : UInt64} (hx : x > 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hp := UInt64.lt_iff_toNat_lt.mp hx
  exact u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ x.toNat
    omega))

theorem margin_frame {eff oi raw mark bps floor result : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat)
    (h : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 := by
  unfold pvComputeMarginWithAdlFloor at h
  svm_symexec +split h
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first | exact hstack.mono (by omega) | exact hpost ▸ MathSpecs.StackStep.refl s 16

theorem verify_leg_frame {m lp key slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat)
    (h : verifyLegMarketEntryKLoop m lp key slot rem mode s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem m s t with
  | ind n ih =>
    rw [verifyLegMarketEntryKLoop] at h
    svm_symexec +split h using [PercolatorVault.requireNonDup, margin_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | unfold SolanaM.fail at h
        cases h
      | have := u64_pred_sub ‹rem > 0›
        have := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        exact ih (rem - 1).toNat (by omega) room h rfl

theorem scan_frame {fData mCtx slot idx acc result : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 * (8 - idx.toNat) ≤ s.stackSp.toNat)
    (h : scanPvPflPosPnlLoop fData mCtx slot idx acc mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (24 * (8 - idx.toNat)) := by
  generalize hn : 8 - idx.toNat = n at *
  induction n using Nat.strongRecOn generalizing idx acc s t with
  | ind n ih =>
    rw [scanPvPflPosPnlLoop] at h
    svm_symexec +split h using [verify_leg_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | exact ⟨by svm_frame_close, hpost ▸ MathSpecs.StackStep.refl s _⟩
      | have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ‹idx < MAX_LEGS›
        have hInc := u64_add_toNat_noWrap (a := idx) (b := 1) (by
          change idx.toNat + 1 < 2 ^ 64
          omega)
        change (idx + 1).toNat = idx.toNat + 1 at hInc
        obtain ⟨_, hRS⟩ := ih _ (by omega) h rfl (by
          first
          | have hs := hstack.1
            omega
          | omega)
        refine ⟨by svm_frame_close, ?_⟩
        first | exact (hstack.trans hRS).mono (by omega) | exact hRS.mono (by omega)

theorem nav_frame {vData mCtx slot : UInt64} {pfl perc : AccountView}
    {mode : UInt8} {result : UInt64 × UInt64} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat)
    (h : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 := by
  unfold loadFreshPvNav at h
  svm_symexec h using [scan_frame]
  exact ⟨by svm_frame_close, hstack⟩

open Percolator.OracleAdapter

theorem oracle_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
    PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  unfold parseOracleFeed scaleU128ToE6 divU128By64Ceil divU128By64 scaleU64ToE6Ceil scaleU64ToE6
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

theorem pair_frame {vData ammData : Ptr} {perc mkt feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (h : pvDepositPairAligned vData ammData perc mkt feed slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ f k o i t p st a sl ts,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed f k o i t p st a sl ts) :=
    fun f k o i t p st a sl ts => ⟨oracle_pure f k o i t p st a sl ts⟩
  haveI : ∀ d mid idx count,
      SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) :=
    fun d m i c => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c⟩
  unfold pvDepositPairAligned at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  exact ⟨by svm_frame_close, hstack⟩

theorem pairs_frame {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState}
    (room : 8 * rem.toNat ≤ s.stackSp.toNat)
    (h : pvDepositPairsLoop vData ammData perc mc fc rem slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (8 * rem.toNat) := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem mc fc s t with
  | ind n ih =>
    rw [pvDepositPairsLoop] at h
    svm_symexec +split h using [pair_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hpost ▸ MathSpecs.StackStep.refl s _⟩
      | have := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        have := u64_pred_sub ‹rem > 0›
        obtain ⟨_, hRS⟩ := ih _ (by omega) h rfl (by
          have hs := hstack.1
          omega)
        exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

theorem skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s result t h
  induction cur, rem using pvSkipAccounts.induct generalizing s result t with
  | case1 cur rem _ ih =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact ih nxt s result t h
  | case2 cur rem _ =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact hpost

theorem spot_frame {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 + 8 * (s.readU64 (mCtx + 16)).toNat ≤ s.stackSp.toNat)
    (h : pvCheckDepositSpotAligned vData pfl perc mCtx false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t (40 + 8 * (s.readU64 (mCtx + 16)).toNat) := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun c r => ⟨skip_pure c r⟩
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals first
    | exact ⟨by svm_frame_close, hpost ▸ MathSpecs.StackStep.refl s _⟩
    | obtain ⟨_, hRS⟩ := pairs_frame (by
        have hs := hstack.1
        omega) h
      exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

theorem clock_frame {s t : SvmState} {slot : UInt64} (room : 40 ≤ s.stackSp.toNat)
    (h : PercolatorVault.getClockSlot s = .ok slot t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 40 := by
  unfold PercolatorVault.getClockSlot at h
  svm_symexec h
  exact ⟨by svm_frame_close, hstack⟩

theorem count_pure (vData : Ptr) (pfl : AccountView) (n : UInt64) :
    PureM (pvDepositMktCount vData pfl n) := by
  unfold pvDepositMktCount
  exact SvmPeel.PureOp.pureM

theorem context_frame {s t : SvmState} {n ctx : UInt64} {perc : AccountView}
    (room : 24 ≤ s.stackSp.toNat)
    (h : Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx n perc s = .ok ctx t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 ∧
      ctx = s.stackSp - 24 ∧ t.stackSp = ctx ∧
      t.readU64 (ctx + 8) = keyPtr perc ∧ t.readU64 (ctx + 16) = n := by
  unfold Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx
    Percolator.Verify.AbstractVaultAmmRewards.withNavCtx at h
  svm_symexec +split h
  all_goals
    subst ctx
    refine ⟨by svm_frame_close, hstack, hctx_1, ?_, by svm_frame_close, by svm_frame_close⟩
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl

end Percolator.Verify.AbstractExactVaultSpecFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecFrame."
