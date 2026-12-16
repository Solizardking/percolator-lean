/-
  Percolator.Verify.PromiseCoreKernelFootprints
  Reusable write-footprint layer for the Core settlement kernels (`Percolator.Core.Kernels`).
  PROVED here, each from a successful kernel run and the stack room written in its statement:
  * every kernel listed below preserves all memory at or above the caller's stack pointer outside an explicit
    wall (`SymFrame W s t`), and lowers the stack pointer by at most the stated budget (`StackStep s t n`).
  * the market component of the wall is `SolventW`, `SweepW` (also `buffer`) or `BankruptW` (also
    `cumBadDebtPaid`). All three stay inside `AcctB` (the `status` byte and offsets 176 and up) and outside the
    four oracle fields, so no kernel here writes a `Market`'s magic, id, `dex` key, oracle authority or risk
    parameters, and `settleAndRefreshLeg ... false` provably cannot charge the bad-debt buffer. This
    market-preservation reading needs POINTER SEPARATION (no `Dex` or portfolio record overlapping the
    `Market`), which the serialized dispatch lift supplies. On a raw state with overlapping pointers the
    `Dex` or portfolio component (and the independent `lp` span in `settleFirewallLoss_foot`, or arbitrary
    offsets passed to `closeSingleLegSide_foot`) can alias those market bytes.
  * the `Dex` record (136 bytes) and a portfolio record (976 bytes) are bounded as whole records.
  The walls are UPPER BOUNDS on the written bytes (offset intervals relative to the record base), not the
  exact field list: inside `AcctB` they still allow fields such as `rewardRecipient` that no kernel writes.
  NOT proved here: anything about the values written, and no handler or `Core.dispatch` statement.
-/
import Percolator.Verify.AbstractKernelSpecs

namespace Percolator.Verify.PromiseCoreKernelFootprints

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel
open Percolator.Core.Kernels

/-! ### Walls -/

/-- `x` lies in the first `n` bytes of the record at `b` (wrap-aware offset `(x - b).toNat`). -/
@[irreducible] def Rec (b : Ptr) (n : Nat) (x : Ptr) : Prop := (x - b).toNat < n
/-- `x` is one of the four frozen oracle fields `markPrice`, `lastOracleSlot`, `kLong`, `kShort` of `m`. -/
@[irreducible] def OracleB (m x : Ptr) : Prop :=
  (80 ≤ (x - m).toNat ∧ (x - m).toNat < 96) ∨ (256 ≤ (x - m).toNat ∧ (x - m).toNat < 272)
/-- `x` is the `status` byte or lies at or after `realizedPool`: the mutable accounting region of `m`. The
    magic, market id, `dex` key, oracle authority and every risk parameter (offsets 5..176) lie outside. -/
@[irreducible] def AcctB (m x : Ptr) : Prop := (x - m).toNat = 4 ∨ 176 ≤ (x - m).toNat
/-- Market bytes a solvent kernel path may write: accounting bytes below `cumBadDebtPaid`, never an oracle
    field or `buffer`. -/
@[irreducible] def SolventW (m x : Ptr) : Prop :=
  AcctB m x ∧ (x - m).toNat < 456 ∧ ¬ OracleB m x ∧ ¬ (400 ≤ (x - m).toNat ∧ (x - m).toNat < 408)
/-- Solvent bytes plus `buffer` (the resolved orphan-dust sweep). -/
@[irreducible] def SweepW (m x : Ptr) : Prop := AcctB m x ∧ (x - m).toNat < 456 ∧ ¬ OracleB m x
/-- Sweep bytes plus `cumBadDebtPaid` (the bankruptcy write-off). -/
@[irreducible] def BankruptW (m x : Ptr) : Prop := AcctB m x ∧ (x - m).toNat < 464 ∧ ¬ OracleB m x
/-- Market bytes `handleUpdateOracle` may write: the four oracle fields and `premiumEwma`. -/
@[irreducible] def OracleUpdW (m x : Ptr) : Prop :=
  OracleB m x ∨ (352 ≤ (x - m).toNat ∧ (x - m).toNat < 360)
/-- Wall of a kernel on `(dex, market)`: the whole `Dex` record and the market bytes `M`. The wall is a union,
    so it bounds the market by `M` only where the `Dex` record at `d` does not overlap the record at `m`. -/
@[irreducible] def DMW (M : Ptr → Ptr → Prop) (d m x : Ptr) : Prop := Rec d 136 x ∨ M m x
/-- Wall of a kernel on `(dex, market, portfolio)`: `DMW` plus the whole 976-byte portfolio. -/
@[irreducible] def CoreW (M : Ptr → Ptr → Prop) (d m p x : Ptr) : Prop := Rec d 136 x ∨ M m x ∨ Rec p 976 x
/-- Wall of a bilateral kernel: `CoreW` on both portfolios. As for `DMW`, the market bound `M` is exact only
    under pointer separation of the four records, which the serialized dispatch lift guarantees. -/
@[irreducible] def TradeW (M : Ptr → Ptr → Prop) (d m p q x : Ptr) : Prop :=
  Rec d 136 x ∨ M m x ∨ Rec p 976 x ∨ Rec q 976 x

/-- A field write at `m + c` in offset form. -/
theorem wspan_off {m c x : Ptr} {k : Nat} (le : c.toNat + k ≤ 2 ^ 64) :
    WSpan (m + c) k x ↔ c.toNat ≤ (x - m).toNat ∧ (x - m).toNat < c.toNat + k := by
  have := m.toNat_lt
  simp only [WSpan, UInt64.toNat_add, UInt64.toNat_sub]
  omega
/-- A field write in leg slot `i < 8`, as an offset into the 976-byte portfolio record. -/
theorem wspan_leg {p i c x : Ptr} {k : Nat} (hi : i < MAX_LEGS) (le : c.toNat + k ≤ 104) :
    WSpan (legPtrAt p i + c) k x ↔ i.toNat < 8 ∧ 144 + 104 * i.toNat + c.toNat ≤ (x - p).toNat ∧
      (x - p).toNat < 144 + 104 * i.toNat + c.toNat + k := by
  have e : legPtrAt p i + c = p + (PortfolioHeader.size + i * Leg.size + c) := by
    simp only [legPtrAt, slotAddr, UInt64.add_assoc]
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have n : (PortfolioHeader.size + i * Leg.size + c).toNat = 144 + 104 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg]
    omega
  rw [e, wspan_off (by omega), n]
  omega
/-- A zero-offset write into a field span is a write at the field offset. -/
theorem add_add_zero (m c : UInt64) : m + c + 0 = m + c := UInt64.add_zero _

/-- Place a footprint inside a wall: goal `∀ x, W x → V x` (or `→ x.toNat < sp ∨ V x`). Every written span
    becomes an offset interval and `omega` places it. `extra` adds rewrite lemmas for stack buffers. -/
macro "foot_sub" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro x hx
  have := x.toNat_lt
  first
    | exact hx.elim
    | (set_option linter.unusedSimpArgs false in
       try simp (disch := first | assumption | decide) only [↓add_add_zero, ↓wspan_leg, wspan_off,
         UInt64.toNat_ofNat] at hx ⊢
       set_option linter.unusedSimpArgs false in
       simp only [TradeW, CoreW, DMW, BankruptW, SweepW, SolventW, OracleUpdW, OracleB, AcctB, Rec, Bool.cond_true,
         Bool.cond_false, $extra,*] at hx ⊢
       omega)))

/-- Close `SymFrame W s t ∧ StackStep s t n` from the engine's accumulated frame and stack step. -/
macro "foot_done" : tactic => `(tactic| first
  | exact ⟨SymFrame.weaken (by assumption) (by foot_sub []),
      Percolator.Verify.KernelSpecs.stackStep_mono (by assumption) (by decide)⟩
  | exact (show _ = _ from by assumption) ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩)

/-- Hide the `u64::MAX` literal of the saturating kernels from the engine's evaluator. -/
macro "hide_top " h:ident : tactic => `(tactic| (
  obtain ⟨top, e⟩ : ∃ top : UInt64, top = 0xFFFFFFFFFFFFFFFF := ⟨_, rfl⟩
  rw [← e] at $h:ident
  clear e))

open Lean in
/-- `core_priv% ns f`: the private constant `f` declared in module and namespace `ns`. -/
elab "core_priv% " ns:ident id:ident : term => pure (mkConst (mkPrivateNameCore ns.getId (ns.getId ++ id.getId)))

instance (p : Ptr) : PureOp (pubkeyIsZero p) := ⟨PeelFrameAuto.pureM_pubkeyIsZero p⟩
instance (p mid idx : UInt64) : PureOp (findLegLoop p mid idx) :=
  ⟨fun s r t h => (Specs.findLegLoop_spec p mid idx r s t h).1⟩
instance (p idx : UInt64) : PureOp (findEmptySlotLoop p idx) :=
  ⟨fun s r t h => (Specs.findEmptySlotLoop_spec p idx r s t h).1⟩
/-- Not used by a kernel footprint here: registered for the `CloseAccount` handler wall built on this kit. -/
instance (p idx : UInt64) : PureOp (checkAllLegsFlatLoop p idx) :=
  ⟨fun s _ t h => (Specs.checkAllLegsFlatLoop_spec p idx s t h).1⟩

/-! ### Read-only arithmetic kernels: no account byte written, bounded stack use -/
theorem mulDiv64Sat_foot {a b c r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Sat a b c s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold mulDiv64Sat at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done
theorem mulDiv64CeilSat_foot {a b c r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64CeilSat a b c s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold mulDiv64CeilSat at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done
theorem deriveAdlU64_foot {oi rb r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : deriveAdlU64 oi rb s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold deriveAdlU64 at h
  svm_symexec +split h
  all_goals foot_done
theorem computeMarginWithAdlFloor_foot {e oi rw mk bps fl r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor e oi rw mk bps fl s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  unfold computeMarginWithAdlFloor at h
  svm_symexec +split h using [computeMarginReq]
  all_goals foot_done

/-! ### Settlement kernels
  Each wall below is a union over the kernel's pointer arguments. It preserves a market field outside `M` only
  when the `Dex` and portfolio records do not overlap the `Market` (pointer separation). -/
theorem creditMarketFromLoser_foot {d m c : UInt64} {s t : SvmState}
    (h : creditMarketFromLoser d m c s = .ok () t) : SymFrame (DMW SolventW d m) s t ∧ StackStep s t 0 := by
  unfold creditMarketFromLoser at h
  svm_symexec +split h
  all_goals foot_done

theorem writeOffShortfall_foot {d m sf r : UInt64} {ab : Bool} {s t : SvmState}
    (h : writeOffShortfall d m sf ab s = .ok r t) :
    SymFrame (DMW (bif ab then BankruptW else SolventW) d m) s t ∧ StackStep s t 0 := by
  unfold writeOffShortfall at h
  cases ab
  all_goals svm_symexec +split h using [creditMarketFromLoser_foot]
  all_goals first | cases hfail | foot_done

theorem creditSatGain_foot {m pos g r : UInt64} {s t : SvmState} (h : creditSatGain m pos g s = .ok r t) :
    SymFrame (SolventW m) s t ∧ StackStep s t 0 := by
  unfold creditSatGain satAddGain at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done

theorem realizeFrontedPnl_foot {d m p pos rp tp av r : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pos rp tp av s = .ok r t) :
    SymFrame (CoreW SolventW d m p) s t ∧ StackStep s t 0 := by
  unfold realizeFrontedPnl at h
  svm_symexec +split h
  all_goals foot_done

theorem realizeWinnerPnl_foot {d m p pos r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : realizeWinnerPnl d m p pos s = .ok r t) : SymFrame (CoreW SolventW d m p) s t ∧ StackStep s t 8 := by
  unfold realizeWinnerPnl at h
  svm_symexec +split h using [realizeFrontedPnl_foot]
  all_goals foot_done

theorem effQty_foot {act : Bool} {rb oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : activeEffQty act rb oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold activeEffQty effQtyCeil at h
  svm_symexec +split h
  all_goals foot_done

theorem syncLegMargins_foot {m p i cur : UInt64} {s t : SvmState} (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat)
    (h : syncLegMargins m p i cur s = .ok () t) : SymFrame (Rec p 976) s t ∧ StackStep s t 64 := by
  unfold syncLegMargins at h
  svm_symexec +split h using [effQty_foot, computeMarginWithAdlFloor_foot]
  all_goals foot_done

theorem settleFirewallLoss_foot {d m p lp pos loss : UInt64} {ab : Bool} {r : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pos loss ab s = .ok r t) :
    SymFrame (fun x => CoreW (bif ab then BankruptW else SolventW) d m p x ∨ WSpan (lp + Leg.lockedMmOff) 8 x) s t ∧
      StackStep s t 0 := by
  unfold settleFirewallLoss at h
  cases ab
  all_goals svm_symexec +split h using [@writeOffShortfall_foot, creditMarketFromLoser_foot]
  all_goals foot_done

theorem settleAndRefreshLeg_foot {d m p i cur r : UInt64} {ab : Bool} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 96 ≤ s.stackSp.toNat) (h : settleAndRefreshLeg d m p i cur ab s = .ok r t) :
    SymFrame (CoreW (bif ab then BankruptW else SolventW) d m p) s t ∧ StackStep s t 96 := by
  unfold settleAndRefreshLeg at h
  cases ab
  all_goals svm_symexec +split h using [mulDiv64Sat_foot, mulDiv64CeilSat_foot, creditSatGain_foot,
    settleFirewallLoss_foot, realizeWinnerPnl_foot, syncLegMargins_foot]
  all_goals foot_done

theorem getClockSlot_foot {r : UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getClockSlot at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega

theorem findOrAllocLegSlot_foot {p key mid r : UInt64} {s t : SvmState}
    (h : findOrAllocLegSlot p key mid s = .ok r t) :
    r < MAX_LEGS ∧ SymFrame (Rec p 976) s t ∧ StackStep s t 0 := by
  unfold findOrAllocLegSlot at h
  svm_symexec +split h
  all_goals refine ⟨by first | exact hret ▸ hc | exact hret ▸ hreq, ?_⟩
  all_goals foot_done

theorem freeLegIfEmpty_foot {p i : UInt64} {s t : SvmState} (hi : i < MAX_LEGS)
    (h : freeLegIfEmpty p i s = .ok () t) : SymFrame (Rec p 976) s t ∧ StackStep s t 0 := by
  unfold freeLegIfEmpty at h
  rw [Specs.zeroWordsLoop_eq _ _ _ _ rfl, show Leg.size >>> 3 = 13 from rfl] at h
  svm_symexec +split h
  all_goals foot_done

theorem closeSingleLegSide_foot {m oi rw adl rb : UInt64} {wd : Bool} {s t : SvmState} (hr : 24 ≤ s.stackSp.toNat)
    (h : closeSingleLegSide m oi rw adl rb wd s = .ok () t) :
    SymFrame (fun x => WSpan (m + oi) 8 x ∨ WSpan (m + rw) 8 x ∨ WSpan (m + adl) 8 x) s t ∧ StackStep s t 24 := by
  unfold closeSingleLegSide at h
  svm_symexec +split h using [legCloseCap, deriveAdlU64_foot]
  all_goals exact ⟨hframe.weaken fun x hx => by grind, KernelSpecs.stackStep_mono hstack (by decide)⟩

theorem sweepResolvedDust_foot {d m : UInt64} {s t : SvmState} (h : sweepResolvedDust d m s = .ok () t) :
    SymFrame (DMW SweepW d m) s t ∧ StackStep s t 0 := by
  unfold sweepResolvedDust at h
  svm_symexec +split h
  all_goals foot_done

end Percolator.Verify.PromiseCoreKernelFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFootprints."
