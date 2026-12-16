import Percolator.Verify.AbstractOpenStepNet

/-!
# Equity rule of the trade dispatch (`tradeCore` / `tradeNettedCore`)

The netted core chains at most three one-step fills, and `tradeDispatch_equity_both` states the bounded
`TradeFillEquityRule` for both portfolios in the caller's portfolio order.
-/

namespace Percolator.Verify.AbstractOpenStepDispatch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractOpenStepDefs Percolator.Verify.AbstractOpenStepFrames
open Percolator.Verify.AbstractOpenStepHandoff
open Percolator.Verify.AbstractOpenStepNet

private theorem min_le_left_toNat (a b : UInt64) : (if a < b then a else b).toNat ≤ a.toNat := by
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_lt fun hc => ‹¬ a < b› (UInt64.lt_iff_toNat_lt.mpr hc)

private abbrev Fill (m f : Ptr) (px : UInt64) (cl : Bool) (n q : Nat) (s s' : SvmState) : Prop :=
  InactiveLegsZeroPnl s f →
    TradeFillEquityRule (Market.read s m) px cl n q (PortfolioSnap.ofState s f) (PortfolioSnap.ofState s' f) ∧
    InactiveLegsZeroPnl s' f

/-- A run segment `s → s'` filling `q` in at most `n` one-step fills within `k` bytes of stack, in the shape
`netted_sub_eq` / `netted_sub_m1` return. -/
private abbrev Seg (d m fB fS sub : Ptr) (px : UInt64) (cl : Bool) (n q k : Nat) (s s' : SvmState) : Prop :=
  Fill m fB px cl n q s s' ∧ Fill m fS px cl n q s s' ∧
  MktPriceBpsKEq (Market.read s' m) (Market.read s m) ∧
  MemStackOr s s' (QuadWall d m fB fS) ∧ StackStep s s' k ∧
  (TradeArgs.read s' sub).execPrice = px

private theorem Seg.ofPure {d m fB fS sub : Ptr} (qf : QuadFrame d m fB fS) {px : UInt64} {cl : Bool} {k : Nat}
    {s s' : SvmState} (hM : MemStackOr s s' (fun _ => False)) (hStk : StackStep s s' k)
    (hPx : (TradeArgs.read s' sub).execPrice = px) : Seg d m fB fS sub px cl 0 0 k s s' := by
  obtain ⟨_, _, _, _, hMk, hLB, hLS, hSnB, hSnS⟩ := pure_step_quad qf hM
  exact ⟨fun hc => ⟨hSnB ▸ .nil 0 _, hc.of_legs_eq hLB⟩, fun hc => ⟨hSnS ▸ .nil 0 _, hc.of_legs_eq hLS⟩,
    hMk ▸ MktPriceBpsKEq.refl _, hM.weaken fun _ b => b.elim, hStk, hPx⟩

private theorem Seg.chain {d m fB fS sub : Ptr} {px : UInt64} {cl : Bool} {n n2 n' a b q k k2 k' : Nat}
    {s s1 s2 : SvmState} (h1 : Seg d m fB fS sub px cl n a k s s1) (h2 : Seg d m fB fS sub px cl n2 b k2 s1 s2)
    (hn : n + n2 ≤ n') (hq : a + b = q) (hk : k + k2 ≤ k') : Seg d m fB fS sub px cl n' q k' s s2 := by
  obtain ⟨hB1, hS1, hM1, hW1, hStk1, -⟩ := h1
  obtain ⟨hB2, hS2, hM2, hW2, hStk2, hPx⟩ := h2
  subst hq
  have app {f : Ptr} (g1 : Fill m f px cl n a s s1) (g2 : Fill m f px cl n2 b s1 s2) :
      Fill m f px cl n' (a + b) s s2 := fun hc =>
    have ⟨r1, c1⟩ := g1 hc
    have ⟨r2, c2⟩ := g2 c1
    ⟨(r1.append (r2.congr_mkt hM1)).mono_steps hn, c2⟩
  exact ⟨app hB1 hB2, app hS1 hS2, hM2.trans hM1, hW1.trans_same hW2, (hStk1.trans hStk2).mono hk, hPx⟩

theorem tradeNettedCore_equity_both {d m fB fS args : Ptr} (qf : QuadFrame d m fB fS)
    {s t : SvmState} (hSp : StackRoom s 5600)
    (h : tradeNettedCore d m fB fS args s = .ok () t) :
    (InactiveLegsZeroPnl s fB →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 3 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fB) (PortfolioSnap.ofState t fB) ∧ InactiveLegsZeroPnl t fB) ∧
    (InactiveLegsZeroPnl s fS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) 3 (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s fS) (PortfolioSnap.ofState t fS) ∧ InactiveLegsZeroPnl t fS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m fB fS) ∧ StackStep s t 3368 := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_frame]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSubLo : s₆.stackSp.toNat ≤ subArgs.toNat := by
    simp only [hs₆, hs₅, hs₄, hs₃, SymExec.withStackSp, SvmState.writeU64]
    exact Nat.le_refl _
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hRm6 : StackRoom s₆ 5544 := hstack.room_after (need := 5544) (hSp.mono (by omega))
  have hPx6 : (TradeArgs.read s₆ subArgs).execPrice = (TradeArgs.read s args).execPrice := by
    change s₆.readU64 (subArgs + TradeArgs.execPriceOff) = s.readU64 (args + TradeArgs.execPriceOff)
    svm_frame_close
  let qty := (TradeArgs.read s args).qty
  let px := (TradeArgs.read s args).execPrice
  let cl := ((TradeArgs.read s args).allowWideClose == 0)
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  have hCBothLe : cBoth.toNat ≤ qty.toNat := min_le_left_toNat qty minCS
  have P6 : Seg d m fB fS subArgs px cl 0 0 56 s s₆ := .ofPure qf
    ((show SymExec.MemBelowSpOr s s₆ (fun _ => False) by svm_frame_close).to_memStackOr hHi) hstack hPx6
  obtain ⟨s3, P3, hSubLo3, h⟩ : ∃ s3, Seg d m fB fS subArgs px cl 1 cBoth.toNat 1112 s s3 ∧
      s3.stackSp.toNat ≤ subArgs.toNat ∧ (_ : SolanaM Unit) s3 = .ok () t := by
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hNo, h⟩
    · obtain ⟨s3, hK, P⟩ := netted_sub_m1 qf (hRm6.mono (by omega)) hSubLo hSubHi hPx6 h
      exact ⟨s3, P6.chain P (by omega) (Nat.zero_add _) (by omega), Nat.le_trans P.2.2.2.2.1.2 hSubLo, hK⟩
    · have hZ : cBoth.toNat = 0 := Nat.eq_zero_of_not_pos fun hc => hNo (UInt64.lt_iff_toNat_lt.mpr hc)
      exact ⟨s₆, P6.chain (.ofPure qf (.refl _ _) (.refl _ 0) hPx6) (by omega) (by omega) (by omega), hSubLo, h⟩
  have hPx3 := P3.2.2.2.2.2
  have hRm3 : StackRoom s3 4488 := P3.2.2.2.2.1.room_after (need := 4488) (hSp.mono (by omega))
  let rem1 := qty - cBoth
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m fB fS subArgs
    else pure ()
  obtain ⟨s4, rem2, hRemEq, P4, hSubLo4, hTail⟩ : ∃ s4 rem2,
      (qty.toNat - rem2.toNat) + rem2.toNat = qty.toNat ∧
      Seg d m fB fS subArgs px cl 2 (qty.toNat - rem2.toNat) 2184 s s4 ∧
      s4.stackSp.toNat ≤ subArgs.toNat ∧ tailProg rem2 s4 = .ok () t := by
    have hRem1Nat : rem1.toNat = qty.toNat - cBoth.toNat := MathAuto.toNat_sub_eq hCBothLe
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hNo1, h⟩
    · svm_symexec h 2 using [legCloseCapU64_frame]
      have hRm3b : StackRoom s3₂ 4472 := hstack.room_after (need := 4472) (hRm3.mono (by omega))
      have hPx3b : (TradeArgs.read s3₂ subArgs).execPrice = px :=
        (readU64_eq_of_memBelowSpOr qf hSubLo3 hSubHi (hframe.mem.weaken fun _ b => b.elim)).trans hPx3
      have hSubLo3b : s3₂.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hstack.2 hSubLo3
      have P3b : Seg d m fB fS subArgs px cl 1 cBoth.toNat 1128 s s3₂ :=
        P3.chain (.ofPure qf (hframe.to_memStackOr hRm3.2) hstack hPx3b) (by omega) (by omega) (by omega)
      have stepHo {cHo : UInt64} {s4 : SvmState}
          (hcLe : cHo.toNat ≤ rem1.toNat)
          (P : Seg d m fB fS subArgs px cl 1 cHo.toNat 1056 s3₂ s4)
          (hK : tailProg (rem1 - cHo) s4 = .ok () t) :
          ∃ s4 rem2, (qty.toNat - rem2.toNat) + rem2.toNat = qty.toNat ∧
            Seg d m fB fS subArgs px cl 2 (qty.toNat - rem2.toNat) 2184 s s4 ∧
            s4.stackSp.toNat ≤ subArgs.toNat ∧ tailProg rem2 s4 = .ok () t := by
        have hSub := MathAuto.toNat_sub_eq hcLe
        exact ⟨s4, rem1 - cHo, by omega, P3b.chain P (by omega) (by omega) (by omega),
          Nat.le_trans P.2.2.2.2.1.2 hSubLo3b, hK⟩
      rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, hK, hFS', hFB', hMc, hWcs, P⟩ :=
          netted_sub_eq qf.swap (Or.inr (Or.inl rfl)) (hRm3b.mono (by omega)) hSubLo3b hSubHi hPx3b h
        exact stepHo (min_le_left_toNat rem1 remS) ⟨hFB', hFS', hMc, quadWall_swap hWcs, P⟩ hK
      rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, hK, P⟩ :=
          netted_sub_eq qf (Or.inr (Or.inr rfl)) (hRm3b.mono (by omega)) hSubLo3b hSubHi hPx3b h
        exact stepHo (min_le_left_toNat rem1 remB) P hK
      · exact ⟨s3₂, rem1, by omega,
          P3b.chain (.ofPure qf (.refl _ _) (.refl _ 0) hPx3b) (by omega) (by omega) (by omega), hSubLo3b, h⟩
    · have hZ : rem1.toNat = 0 := Nat.eq_zero_of_not_pos fun hc => hNo1 (UInt64.lt_iff_toNat_lt.mpr hc)
      exact ⟨s3, rem1, by omega,
        P3.chain (.ofPure qf (.refl _ _) (.refl _ 0) hPx3) (by omega) (by omega) (by omega), hSubLo3, h⟩
  have hPx4 := P4.2.2.2.2.2
  have hRm4 : StackRoom s4 3416 := P4.2.2.2.2.1.room_after (need := 3416) (hSp.mono (by omega))
  obtain ⟨hB, hS, hM, hW, hStk, -⟩ : Seg d m fB fS subArgs px cl 3 qty.toNat 3368 s t := by
    rcases AbstractTradeAndLiqSpecs.ifRun hTail with ⟨_, hT⟩ | ⟨hNo2, hT⟩
    · obtain ⟨s5, hP, P⟩ :=
        netted_sub_eq (k := pure) qf (Or.inl rfl) (hRm4.mono (by omega)) hSubLo4 hSubHi hPx4
          (by simpa only [bind_pure] using hT)
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
      exact P4.chain P (by omega) hRemEq (by omega)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hT
      have hZ : rem2.toNat = 0 := Nat.eq_zero_of_not_pos fun hc => hNo2 (UInt64.lt_iff_toNat_lt.mpr hc)
      exact P4.chain (.ofPure qf (.refl _ _) (.refl _ 0) hPx4) (by omega) (by omega) (by omega)
  exact ⟨hB, hS, hM, hW, hStk⟩

theorem tradeDispatch_equity_both {d m pL pS args : Ptr} {mode : UInt8} (takerLong : Bool)
    (qf : QuadFrame d m pL pS) {s t : SvmState} (hSp : StackRoom s 5600)
    (h : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
      else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () t) :
    (InactiveLegsZeroPnl s pL →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (if mode == 4 then 3 else 1)
        (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s pL) (PortfolioSnap.ofState t pL) ∧ InactiveLegsZeroPnl t pL) ∧
    (InactiveLegsZeroPnl s pS →
      TradeFillEquityRule (Market.read s m) (TradeArgs.read s args).execPrice
        ((TradeArgs.read s args).allowWideClose == 0) (if mode == 4 then 3 else 1)
        (TradeArgs.read s args).qty.toNat
        (PortfolioSnap.ofState s pS) (PortfolioSnap.ofState t pS) ∧ InactiveLegsZeroPnl t pS) ∧
    MktPriceBpsKEq (Market.read t m) (Market.read s m) ∧
    MemStackOr s t (QuadWall d m pL pS) ∧ StackStep s t 3368 := by
  cases takerLong
  · rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hm4, hN⟩ | ⟨hm4, hC⟩
    · rw [ite_eq_left hm4]
      obtain ⟨hS, hL, hM, hWs, hStk⟩ := tradeNettedCore_equity_both qf.swap hSp hN
      exact ⟨hL, hS, hM, quadWall_swap hWs, hStk⟩
    · rw [ite_eq_right hm4]
      obtain ⟨hS, hL, hM, hWs, hStk⟩ := tradeCore_equity_both qf.swap (hSp.mono (by decide)) hC
      exact ⟨hL, hS, hM, quadWall_swap hWs, hStk.mono (by decide)⟩
  · rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hm4, hN⟩ | ⟨hm4, hC⟩
    · rw [ite_eq_left hm4]
      exact tradeNettedCore_equity_both qf hSp hN
    · rw [ite_eq_right hm4]
      obtain ⟨hL, hS, hM, hW, hStk⟩ := tradeCore_equity_both qf (hSp.mono (by decide)) hC
      exact ⟨hL, hS, hM, hW, hStk.mono (by decide)⟩

end Percolator.Verify.AbstractOpenStepDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepDispatch."
