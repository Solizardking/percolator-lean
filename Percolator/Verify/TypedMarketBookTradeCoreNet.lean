import Percolator.Verify.TypedMarketBookTradeCore0
import Percolator.Verify.TypedMarketBookTradeCore1C
import Percolator.Verify.TypedMarketBookTradeCore23
import Percolator.Verify.TypedMarketBookTradeFrame

/-! Unified `tradeCore` (modes 0-3) and `tradeNettedCore` (mode 4) preservation of `TwoPflBookRel`. -/

namespace Percolator.Verify.TypedMarketBookTradeCoreNet

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedPoolBucketTradeRules
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedMarketBookBase TypedMarketBookTwoPfl TypedMarketBookTradeRules TypedMarketBookTradeCore1
open TypedMarketBookTradeCore0 TypedMarketBookTradeCore1C TypedMarketBookTradeCore23
open TypedMarketBookTradeFrame

theorem core_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (hK : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel d m pL pS mk s s' ∧ MemBelowSpOr s s' (QuadWall d m pL pS) := by
  have hFr := core_frame qf room h
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · obtain ⟨st, rel⟩ := open_book qf room hK m0 h
    exact ⟨st, rel, hFr⟩
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · obtain ⟨st, rel⟩ := close_book qf room hK m1 h
    exact ⟨st, rel, hFr⟩
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · obtain ⟨st, rel⟩ := m23_book qf room hK (Or.inl m2) h
    exact ⟨st, rel, hFr⟩
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · obtain ⟨st, rel⟩ := m23_book qf room hK (Or.inr m3) h
    exact ⟨st, rel, hFr⟩
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h

private theorem core_book_b {Q : PBQuad} {args : Ptr} {mk : Pubkey} {b : Bool} {s s' : SvmState}
    (qf : Q.QF) (room : StackRoom s 1056)
    (hK : MktKeyOk Q.d Q.m (Q.p true) (Q.p false) (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s' ∧
    MemBelowSpOr s s' (QuadWall Q.d Q.m (Q.p true) (Q.p false)) := by
  cases b
  · obtain ⟨st, rel, mem⟩ := core_book qf.swap room hK.swap h
    exact ⟨st, rel.swap, mem.weaken (Nat.le_refl _) fun x hx => by
      rcases hx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))⟩
  · exact core_book qf room hK h

theorem legCap_rule {m p mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

private theorem readU64_of_quadWall {Q : PBQuad} {p : Ptr} {s s' : SvmState} (qf : Q.QF)
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (QuadWall Q.d Q.m (Q.p true) (Q.p false))) :
    s'.readU64 p = s.readU64 p := by
  refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hMem hLo
    (Nat.le_trans hHi (by decide : STACK_MEM_HI.toNat ≤ 2 ^ 64)) fun x hx hw => ?_
  have hlt : x.toNat < STACK_MEM_HI.toNat := by
    simp only [inSpan, UInt64.reduceToNat] at hx
    omega
  rcases hw with hd | hm | h1 | h2
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vd.1 hd.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vm.1 hm.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vp.1 h1.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfS.vp.1 h2.1))

private theorem sub_book {Q : PBQuad} {sub key : Ptr} {md : UInt8} {q : UInt64} {b : Bool} {mk : Pubkey}
    {α : Type} {k : Unit → SolanaM α} {r : α} {s0 s t : SvmState}
    (qf : Q.QF) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (hSubKey : s.readU64 (sub + TradeArgs.mktKeyOff) = key)
    (hK : MktKeyOk Q.d Q.m (Q.p true) (Q.p false) key mk s)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ StackStep s s' 1056 ∧ TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s' ∧
      s'.readU64 (sub + TradeArgs.mktKeyOff) = key ∧ MktKeyOk Q.d Q.m (Q.p true) (Q.p false) key mk s' := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have hSubKey2 : s₂.readU64 (sub + TradeArgs.mktKeyOff) = key := by
    have hEq : s₂.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) := by svm_frame_close
    exact hEq.trans hSubKey
  have hMem0 := mem.to_memStackOr h0
  have r0 : TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s₂ := (BookReadPres.of_stack qf hMem0).to_twoPfl
  have hK2 := hK.of_stack hMem0
  have st := hstack
  unfold StackStep at st
  have hHi2 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨stc, rc, memc⟩ := core_book_b (b := b) qf ⟨by omega, hHi2⟩ (hSubKey2.symm ▸ hK2) hc
  have hSubAdd : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
    simp only [TradeArgs.mktKeyOff, UInt64.add_zero]
  have hSubKey' : s'.readU64 (sub + TradeArgs.mktKeyOff) = key :=
    (readU64_of_quadWall qf (by omega) (by omega) memc).trans hSubKey2
  exact ⟨s', run, (hstack.trans stc).mono (by omega), r0.trans rc, hSubKey',
    hK2.of_quadWall (memc.to_memStackOr hHi2)⟩

private def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()

private def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1

private theorem jp_book {Q : PBQuad} {sub key : Ptr} {rem2 : UInt64} {mk : Pubkey} {s0 s s' : SvmState}
    (qf : Q.QF) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (hSubKey : s.readU64 (sub + TradeArgs.mktKeyOff) = key)
    (hK : MktKeyOk Q.d Q.m (Q.p true) (Q.p false) key mk s)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') :
    StackStep s s' 1056 ∧ TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s' := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, st, rel, _, _⟩ := sub_book (k := pure) (b := true) (s0 := s0) qf hSubLo hSub h0 hR hSubKey hK
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact ⟨st, rel⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, TwoPflBookRel.refl _ _ _ _ _ _⟩

private theorem tail_book {Q : PBQuad} {sub key : Ptr} {mid rem1 : UInt64} {mk : Pubkey} {s0 s s' : SvmState}
    (qf : Q.QF) (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (hSubKey : s.readU64 (sub + TradeArgs.mktKeyOff) = key)
    (hK : MktKeyOk Q.d Q.m (Q.p true) (Q.p false) key mk s)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    StackStep s s' 2128 ∧ TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s' := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have hMem0 := hframe.mem.to_memStackOr hR3.2
    have r3 : TwoPflBookRel Q.d Q.m (Q.p true) (Q.p false) mk s s₂ := (BookReadPres.of_stack qf hMem0).to_twoPfl
    have hK3 := hK.of_stack hMem0
    have hSubAdd : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
      simp only [TradeArgs.mktKeyOff, UInt64.add_zero]
    have hSubKey3 : s₂.readU64 (sub + TradeArgs.mktKeyOff) = key :=
      (readU64_of_quadWall qf (by omega) (by omega)
        (SymExec.MemBelowBoundOr.weaken hframe.mem fun _ => False.elim)).trans hSubKey
    have a4 := hstack
    unfold StackStep at a4
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, st4, r4, hk4, hK4⟩ :=
        sub_book (b := false) (s0 := s0) qf (by omega) hSub h0 (by omega) hSubKey3 hK3 h
      have a5 := st4
      unfold StackStep at a5
      obtain ⟨st5, r5⟩ := jp_book qf (by omega) hSub h0 (by omega) hk4 hK4 h
      exact ⟨((hstack.trans st4).trans st5).mono (by omega), (r3.trans r4).trans r5⟩
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, st4, r4, hk4, hK4⟩ :=
        sub_book (b := true) (s0 := s0) qf (by omega) hSub h0 (by omega) hSubKey3 hK3 h
      have a5 := st4
      unfold StackStep at a5
      obtain ⟨st5, r5⟩ := jp_book qf (by omega) hSub h0 (by omega) hk4 hK4 h
      exact ⟨((hstack.trans st4).trans st5).mono (by omega), (r3.trans r4).trans r5⟩
    · obtain ⟨st5, r5⟩ := jp_book qf (by omega) hSub h0 (by omega) hSubKey3 hK3 h
      exact ⟨(hstack.trans st5).mono (by omega), r3.trans r5⟩
  · obtain ⟨st5, r5⟩ := jp_book qf hSubLo hSub h0 (by omega) hSubKey hK h
    exact ⟨st5.mono (by omega), r5⟩

theorem netted_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 3368)
    (hK : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (h : tradeNettedCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ TwoPflBookRel d m pL pS mk s s' := by
  let Q : PBQuad := ⟨d, m, fun b => cond b pL pS⟩
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hSubLo6 : s₆.stackSp.toNat ≤ subArgs.toNat := by
    rw [hs₆, hs₅, hs₄, hs₃]
    exact Nat.le_refl _
  have hMem2 : SymExec.MemBelowSpOr s s₆ (fun _ => False) := by svm_frame_close
  have r2 : TwoPflBookRel d m pL pS mk s s₆ := (BookReadPres.of_stack (qf := qf) (hMem2.to_memStackOr hHi)).to_twoPfl
  have hK6 := hK.of_stack (hMem2.to_memStackOr hHi)
  have hKey6 : s₆.readU64 (subArgs + TradeArgs.mktKeyOff) = s.readU64 (args + TradeArgs.mktKeyOff) := by
    svm_frame_close
  obtain ⟨s3, st3, r3, hSubLo3, hk3, hK3, h⟩ : ∃ s3, StackStep s s3 1112 ∧ TwoPflBookRel d m pL pS mk s s3 ∧
      s3.stackSp.toNat ≤ subArgs.toNat ∧ s3.readU64 (subArgs + TradeArgs.mktKeyOff) =
        s.readU64 (args + TradeArgs.mktKeyOff) ∧
      MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s3 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have hSubLo9 : s₉.stackSp.toNat ≤ subArgs.toNat := by
        rw [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
        exact Nat.le_refl _
      have hMem2f : SymExec.MemBelowSpOr s s₉ (fun _ => False) := by svm_frame_close
      have r2f : TwoPflBookRel d m pL pS mk s s₉ :=
        (BookReadPres.of_stack (qf := qf) (hMem2f.to_memStackOr hHi)).to_twoPfl
      have hK9 := hK.of_stack (hMem2f.to_memStackOr hHi)
      have hKey9 : s₉.readU64 (subArgs + TradeArgs.mktKeyOff) = s.readU64 (args + TradeArgs.mktKeyOff) := by
        svm_frame_close
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have a2 := hstack
      have r1 := room.1
      unfold StackStep at a2
      have hHi9 : s₉.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
      obtain ⟨stP, rP, memP⟩ := core_book_b (Q := Q) (b := false) qf ⟨by omega, hHi9⟩ (hKey9.symm ▸ hK9) hPos
      have hSubAdd : (subArgs + TradeArgs.mktKeyOff).toNat = subArgs.toNat := by
        simp only [TradeArgs.mktKeyOff, UInt64.add_zero]
      have hKey3 : s3.readU64 (subArgs + TradeArgs.mktKeyOff) = s.readU64 (args + TradeArgs.mktKeyOff) :=
        (readU64_of_quadWall (Q := Q) qf (by omega) (by omega) memP).trans hKey9
      exact ⟨s3, (hstack.trans stP).mono (by omega), r2f.trans rP, Nat.le_trans stP.2 hSubLo9,
        hKey3, hK9.of_quadWall (memP.to_memStackOr hHi9), h⟩
    · exact ⟨s₆, hstack.mono (by omega), r2, hSubLo6, hKey6, hK6, h⟩
  have r1 := room.1
  have a3 := st3
  unfold StackStep at a3
  obtain ⟨st4, r4⟩ := tail_book (Q := Q) (sub := subArgs) (s0 := s) qf hSubLo3 hSub hHi (by omega) hk3 hK3 h
  exact ⟨(st3.trans st4).mono (by omega), r3.trans r4⟩


end Percolator.Verify.TypedMarketBookTradeCoreNet

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCoreNet."
