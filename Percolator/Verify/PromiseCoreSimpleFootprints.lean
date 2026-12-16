/-
  Percolator.Verify.PromiseCoreSimpleFootprints
  Handler-level write walls for the CPI-free lifecycle handlers, in the `InputWall` form of
  `PromiseCoreHandlerFootprints`.
  PROVED here, on any valid serialized input (and, where stated, with the stack room in the statement):
  * `startWindDown_wall` (op 14): inside `InputWall SolventW`. `resolveMarket_wall` (op 16): inside
    `InputWall SweepW` (it may zero an orphan `buffer`, never `cumBadDebtPaid` or an oracle field).
  * `updateOracle_wall` (op 4): inside `InputWall OracleUpdW`, so it never writes `buffer` or `cumBadDebtPaid`.
  * `initPortfolio_wall` (op 5), `setPortfolioMatcher_wall` (op 22) and `createMarket_wall` (op 2): inside
    `InputWall M` for EVERY `M`, because they only write records that are `NotMkt` in the pre-state (a
    portfolio-sized record, a `Dex` record, or a fresh zero-magic account).
  NOT proved here: ops 0 (`InitDex`) and 19 (`CloseAccount`).
-/
import Percolator.Verify.PromiseCoreHandlerFootprints
import Percolator.Verify.AbstractSimpleSpecsA

namespace Percolator.Verify.PromiseCoreSimpleFootprints

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator.Core.SimpleOps Percolator.TypedAccounts
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreHandlerFootprints

/-- A market-only wall on one non-duplicate slot is inside the handler's `InputWall`. -/
theorem mktW_frame {M : Ptr → Ptr → Prop} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {j : Nat} {hj : j < specs.length} (ndj : (specs[j]).isDup = false)
    (h : SymFrame (M (AccountView.dataPtr (accPtr input specs j))) s t) :
    SymFrame (InputWall M s input specs) s t :=
  h.weaken fun _ hx => ⟨j, hj, ndj, .inl hx⟩

/-- Whole-record writes into (at most two) `NotMkt` slots are inside every handler `InputWall`. -/
theorem recW_frame {M : Ptr → Ptr → Prop} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {i k : Nat} {hi : i < specs.length} {hk : k < specs.length} (ndi : (specs[i]).isDup = false)
    (ndk : (specs[k]).isDup = false) (ni : NotMkt s (accPtr input specs i)) (nk : NotMkt s (accPtr input specs k))
    (h : SymFrame (fun x => Rec (AccountView.dataPtr (accPtr input specs i)) 976 x ∨
      Rec (AccountView.dataPtr (accPtr input specs k)) 976 x) s t) : SymFrame (InputWall M s input specs) s t :=
  h.weaken fun _ hx => hx.elim (fun hx => ⟨i, hi, ndi, .inr (.inr ⟨ni, .inl hx⟩)⟩)
    fun hx => ⟨k, hk, ndk, .inr (.inr ⟨nk, .inl hx⟩)⟩

theorem startWindDown_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleStartWindDown input s = .ok () post) : SymFrame (InputWall SolventW s input specs) s post := by
  unfold handleStartWindDown at run
  simp only [StartWindDownAccs.unpack, unpack1, bind_assoc, pure_bind] at run
  obtain ⟨⟨mkt, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h1, rfl, rfl, rfl, nd0⟩ := hv.parseStrict1_ok hParse
  svm_symexec +split run using [getClockSlot_foot]
  all_goals exact mktW_frame nd0 (by foot_done : _ ∧ StackStep _ _ 4096).1

theorem resolveMarket_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleResolveMarket input s = .ok () post) : SymFrame (InputWall SweepW s input specs) s post := by
  unfold handleResolveMarket at run
  simp only [Lifecycle.ResolveMarketAccs.unpack, unpack2, bind_assoc, pure_bind] at run
  obtain ⟨⟨dex, mkt, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, nd1⟩ := hv.parseStrict2_ok hParse
  svm_symexec +split run using [sweepResolvedDust_foot]
  all_goals
    exact tradeW_frame (i := 0) (j := 1) (k := 0) (l := 0) nd0 nd1 nd0 nd0 (.inl (howned_1 ▸ by decide))
      (.inl (howned_1 ▸ by decide)) (.inl (howned_1 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1

theorem applySidePay_foot {m delta : UInt64} {side : Bool} {s t : SvmState} (hr : 24 ≤ s.stackSp.toNat)
    (h : applySidePay m side delta s = .ok () t) : SymFrame (OracleUpdW m) s t ∧ StackStep s t 24 := by
  unfold applySidePay at h
  cases side
  all_goals svm_symexec +split h using [winnerGainK]
  all_goals foot_done

theorem updateOracle_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleUpdateOracle input s = .ok () post) : SymFrame (InputWall OracleUpdW s input specs) s post := by
  unfold handleUpdateOracle at run
  simp only [Lifecycle.UpdateOracleAccs.unpack, unpack2, bind_assoc, pure_bind] at run
  obtain ⟨⟨mkt, auth, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, -⟩ := hv.parseStrict2_ok hParse
  dsimp only at run
  svm_symexec +split run using [getClockSlot_foot, applySidePay_foot]
  all_goals exact mktW_frame nd0 (by foot_done : _ ∧ StackStep _ _ 4096).1

theorem initPortfolio_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {M : Ptr → Ptr → Prop} (hv : ValidSerializedInput s input specs ixLen)
    (run : handleInitPortfolio input s = .ok () post) : SymFrame (InputWall M s input specs) s post := by
  unfold handleInitPortfolio at run
  simp only [Lifecycle.InitPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  obtain ⟨⟨dex, pfl, owner, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, -, nd1, -⟩ := hv.parseStrict3_ok hParse
  dsimp only at run
  simp only [zeroWordsRun, show PflOff.size >>> 3 = 122 from rfl] at run
  svm_symexec +split run using [core_priv% Percolator.Core.SimpleOps checkFreshAccount]
  exact recW_frame nd1 nd1 (.inl (howned_1_1 ▸ by decide)) (.inl (howned_1_1 ▸ by decide))
    (by foot_done : _ ∧ StackStep _ _ 0).1

theorem setPortfolioMatcher_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {M : Ptr → Ptr → Prop} (hv : ValidSerializedInput s input specs ixLen)
    (run : handleSetPortfolioMatcher input s = .ok () post) : SymFrame (InputWall M s input specs) s post := by
  unfold handleSetPortfolioMatcher at run
  simp only [Lifecycle.SetPortfolioMatcherBaseAccs.unpack, unpack2, bind_assoc, pure_bind] at run
  obtain ⟨⟨pfl, owner, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, -⟩ := hv.parseStrict2_ok hParse
  dsimp only at run
  simp only [zeroWordsRun, PortfolioHeader.ptr_matcherCtx] at run
  svm_symexec +split run using [isNonDupAcc]
  all_goals
    exact recW_frame nd0 nd0 (.inl (howned_1 ▸ by decide)) (.inl (howned_1 ▸ by decide))
      (by foot_done : _ ∧ StackStep _ _ 0).1

theorem createMarket_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {M : Ptr → Ptr → Prop} (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleCreateMarket input s = .ok () post) : SymFrame (InputWall M s input specs) s post := by
  unfold handleCreateMarket at run
  simp only [Lifecycle.CreateMarketAccs.unpack, unpack4, bind_assoc, pure_bind] at run
  obtain ⟨⟨dex, mkt, mint, auth, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h4, rfl, rfl, rfl, rfl, rfl, rfl, nd0, nd1, -, -⟩ := hv.parseStrict4_ok hParse
  dsimp only at run
  simp only [zeroWordsRun, show Market.size >>> 3 = 58 from rfl] at run
  svm_symexec +split run using [core_priv% Percolator.Core.SimpleOps checkFreshAccount, getClockSlot_foot]
  all_goals
    exact recW_frame nd0 nd1 (.inl (howned_1 ▸ by decide)) (.inr (huninit ▸ by decide))
      (by foot_done : _ ∧ StackStep _ _ 4096).1

end Percolator.Verify.PromiseCoreSimpleFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreSimpleFootprints."
