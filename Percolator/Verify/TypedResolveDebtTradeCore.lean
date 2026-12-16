import Percolator.Verify.TypedResolveDebtTradeCore0
import Percolator.Verify.TypedResolveDebtTradeCoreD
/-! Main module `TypedResolveDebtTradeCore` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCore
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open TypedResolveDebtTradeRulesE TypedResolveDebtTradeRulesF
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB
open TypedResolveDebtTradeCoreC TypedResolveDebtTradeCoreD
open Percolator.Verify.TypedResolveDebtTradeCore0
export Percolator.Verify.TypedResolveDebtTradeCore0 (tradeCore_debt readU64_mktKey_of_mem mktKey_disj_ge8
  legCap_rule netted_sub_debt tailJp nettedTail jp_debt tail_debt)
private theorem netted_sub1_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS sub mktKey : Ptr}
    {aw : UInt8} {q : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pB pS) (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (room : StackRoom s 3368)
    (hKeyPtr : s.readU64 (sub + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (run : (TradeArgs.set_mode sub 1 >>= fun _ => TradeArgs.set_allowWideClose sub aw >>= fun _ =>
      TradeArgs.set_qty sub q >>= fun _ => tradeCore d m pS pB sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧ StackStep s s' 1056 ∧ TradeDebtStep pid c mk m pB pS s s' ∧
      s'.readU64 (sub + TradeArgs.mktKeyOff) = mktKey ∧ readPubkey s' mktKey = mk := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec run 3
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have hSp3 : s₃.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have hFrPre : MemStackOr s s₃ (fun _ => False) := by
    have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₃ (fun _ => False) := by svm_frame_close
    exact hF.to_memStackOr (Nat.le_refl _)
  have dPre : TradeDebtStep pid c mk m pB pS s s₃ :=
    TradeDebtStep.of_pres
      (mkt_eq_of_memStackOr_avoid qf.pfL hFrPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _)
      (legs_eq_of_memStackOr_avoid qf.pfL hFrPre fun _ hf => hf.elim)
      (legs_eq_of_memStackOr_avoid qf.pfS hFrPre fun _ hf => hf.elim) hstack.2
  have hKey3 : readPubkey s₃ mktKey = mk :=
    (ctx.read_pres (hFrPre.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hKp3 : s₃.readU64 (sub + TradeArgs.mktKeyOff) = mktKey := by
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hOff : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
      have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
      rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have hD0 := mktKey_disj_ge8 (w := 1) hSubHi (by decide) (by decide) (off := TradeArgs.modeOff)
    have hD1 := mktKey_disj_ge8 (w := 1) hSubHi (by decide) (by decide) (off := TradeArgs.allowWideCloseOff)
    have hD2 := mktKey_disj_ge8 (w := 8) hSubHi (by decide) (by decide) (off := TradeArgs.qtyOff)
    have hMem : MemBelowBoundOr 0 s s₃
        (fun x => inSpan (sub + TradeArgs.modeOff) 1 x ∨
          inSpan (sub + TradeArgs.allowWideCloseOff) 1 x ∨ inSpan (sub + TradeArgs.qtyOff) 8 x) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    exact (readU64_eq_of_mem_agree (by omega) fun x hx =>
      hMem x (not_or.mpr ⟨by omega, fun hw => by
        rcases hw with h0 | h1 | h2
        · exact not_inSpan_of_spansDisjoint hD0 h0 hx
        · exact not_inSpan_of_spansDisjoint hD1 h1 hx
        · exact not_inSpan_of_spansDisjoint hD2 h2 hx⟩)).trans hKeyPtr
  have hRoom3 : StackRoom s₃ 3368 := ⟨hSp3 ▸ hLo, hSp3 ▸ hHi⟩
  obtain ⟨stC, dC'⟩ := tradeCore_debt qf.swap ctx.swap (hRoom3.mono (by decide)) hKp3 hKey3 hc
  have hDisp : (if (0 : UInt8) == 4 then tradeNettedCore d m (cond true pS pB) (cond true pB pS) sub
      else tradeCore d m (cond true pS pB) (cond true pB pS) sub) s₃ = .ok () s' := by
    simpa only [show ((0 : UInt8) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.cond_true] using hc
  have hMemC := (tradeDispatch_spec true qf.swap hRoom3 hDisp).1.frame.mem
  exact ⟨s', run, KernelSpecs.stackStep_mono (hstack.trans stC) (by decide), dPre.trans dC'.swap,
    (readU64_mktKey_of_mem qf.swap (hSp3 ▸ hSubLo) hSubHi hMemC).trans hKp3,
    (ctx.swap.read_pres (hMemC.to_memStackOr hRoom3.2)).trans hKey3⟩

theorem tradeNettedCore_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pB pS) (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeNettedCore d m pB pS args s = .ok () t) :
    StackStep s t 3368 ∧ TradeDebtStep pid c mk m pB pS s t := by
  have hHi := room.2
  have hLo := room.1
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSubLo : s₆.stackSp.toNat ≤ subArgs.toNat := by
    rw [hs₆, hs₅, hs₄, hs₃]
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SymExec.withStackSp]
    exact Nat.le_refl _
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hFr6 : MemStackOr s s₆ (fun _ => False) := by
    have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₆ (fun _ => False) := by
      svm_frame_close
    exact hF.to_memStackOr (Nat.le_refl _)
  have dPre6 : TradeDebtStep pid c mk m pB pS s s₆ :=
    TradeDebtStep.of_pres
      (mkt_eq_of_memStackOr_avoid qf.pfL hFr6 (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _)
      (legs_eq_of_memStackOr_avoid qf.pfL hFr6 fun _ hf => hf.elim)
      (legs_eq_of_memStackOr_avoid qf.pfS hFr6 fun _ hf => hf.elim) hstack.2
  have hKey6 : readPubkey s₆ mktKey = mk :=
    (ctx.read_pres (hFr6.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hKeyPtr6 : s₆.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey := by
    rw [← hKeyPtr]
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hOff : (subArgs + TradeArgs.mktKeyOff).toNat = subArgs.toNat := by
      have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
      rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have hD1 := mktKey_disj_ge8 (w := 8) hSubHi (by decide) (by decide) (off := TradeArgs.execPriceOff)
    have hD2 := mktKey_disj_ge8 (w := 8) hSubHi (by decide) (by decide) (off := TradeArgs.freshCtxOff)
    have hMem46 : MemBelowBoundOr 0 s₄ s₆
        (fun x => inSpan (subArgs + TradeArgs.execPriceOff) 8 x ∨ inSpan (subArgs + TradeArgs.freshCtxOff) 8 x) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    have h46 : s₆.readU64 (subArgs + TradeArgs.mktKeyOff) = s₄.readU64 (subArgs + TradeArgs.mktKeyOff) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        hMem46 x (not_or.mpr ⟨by omega, fun hw => hw.elim
          (fun h1 => not_inSpan_of_spansDisjoint hD1 h1 hx)
          (fun h2 => not_inSpan_of_spansDisjoint hD2 h2 hx)⟩)
    rw [h46, hs₄]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSt6 := hstack
  have hHi6 : s₆.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt6.2 hHi
  clear hF₁ hF₂ hframe hstack
  obtain ⟨s3, st3, hSubLo3, d3, hKp3, hK3, h⟩ :
      ∃ s3, StackStep s s3 1112 ∧ s3.stackSp.toNat ≤ subArgs.toNat ∧ TradeDebtStep pid c mk m pB pS s s3 ∧
        s3.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧ readPubkey s3 mktKey = mk ∧
        nettedTail d m pB pS subArgs _ _ s3 = .ok () t := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s3, h, stC, dC, hKp3, hK3⟩ := netted_sub1_debt qf ctx hSubLo hSubHi
        ⟨by
          have := hSt6.1
          omega, hHi6⟩ hKeyPtr6 hKey6 h
      exact ⟨s3, KernelSpecs.stackStep_mono (hSt6.trans stC) (by decide),
        Nat.le_trans stC.2 hSubLo, dPre6.trans dC, hKp3, hK3, h⟩
    · exact ⟨s₆, KernelSpecs.stackStep_mono hSt6 (by decide), hSubLo, dPre6, hKeyPtr6, hKey6, h⟩
  obtain ⟨stT, dT⟩ := tail_debt qf ctx hSubLo3 hSubHi
    ⟨by
      have := st3.1
      omega, Nat.le_trans st3.2 hHi⟩ hKp3 hK3 h
  exact ⟨KernelSpecs.stackStep_mono (st3.trans stT) (by decide), d3.trans dT⟩

theorem trade_dispatch_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (ctx : MktKeyCtx pid c mk d m pL pS mktKey) (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () t) :
    TradeDebtStep pid c mk m pL pS s t := by
  cases tl
  · rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
    · exact (tradeNettedCore_debt qf.swap ctx.swap room hKeyPtr hKeyRd run).2.swap
    · exact (tradeCore_debt qf.swap ctx.swap ⟨by
        have := room.1
        omega, room.2⟩ hKeyPtr hKeyRd run).2.swap
  · rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
    · exact (tradeNettedCore_debt qf ctx room hKeyPtr hKeyRd run).2
    · exact (tradeCore_debt qf ctx ⟨by
        have := room.1
        omega, room.2⟩ hKeyPtr hKeyRd run).2

#print axioms tradeCore_debt
#print axioms tradeNettedCore_debt
#print axioms trade_dispatch_debt

end Percolator.Verify.TypedResolveDebtTradeCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCore."
