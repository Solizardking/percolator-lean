import Percolator.Verify.TypedResolveDebtTradeCoreD
/-! Split helper for `TypedResolveDebtTradeCore` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCore0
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
theorem readU64_mktKey_of_mem {d m pL pS sub : Ptr} (qf : QuadFrame d m pL pS)
    {s t : SvmState} (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m pL pS)) :
    t.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) := by
  have hOff : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
    have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine readU64_eq_of_mem_agree (by omega) fun x hx => hMem x ?_
  rintro (hlt | hq)
  · unfold inSpanNat at hx
    omega
  · have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hHd := qf.pfL.vd.1
    have hHm := qf.pfL.vm.1
    have hHl := qf.pfL.vp.1
    have hHs := qf.pfS.vp.1
    unfold inSpanNat at hx
    rcases hq with hd | hm | hl | hs
    · exact absurd hd.1 (by omega)
    · exact absurd hm.1 (by omega)
    · exact absurd hl.1 (by omega)
    · exact absurd hs.1 (by omega)

theorem mktKey_disj_ge8 {sub off w : Ptr} (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hOff : 8 ≤ off.toNat) (hEnd : off.toNat + w.toNat ≤ 40) :
    spansDisjoint (sub + TradeArgs.mktKeyOff) 8 (sub + off) w := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
  have hA0 : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
    rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hAo : (sub + off).toNat = sub.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact Or.inl (by
    change (sub + TradeArgs.mktKeyOff).toNat + 8 ≤ (sub + off).toNat
    omega)

theorem tradeCore_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact mode0_debt qf ctx room m0 hKeyPtr hKeyRd h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact mode1_debt qf ctx room m1 hKeyPtr hKeyRd h
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact mode23_debt qf ctx room (Or.inl m2) hKeyPtr hKeyRd h
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact mode23_debt qf ctx room (Or.inr m3) hKeyPtr hKeyRd h
  have hHi := room.2
  have hLo := room.1
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h

theorem legCap_rule {m p mid : Ptr} {side : UInt8} {r : UInt64} {s t : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 m p mid side s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem netted_sub_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS sub mktKey : Ptr}
    {md : UInt8} {q : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (room : StackRoom s 3368)
    (hKeyPtr : s.readU64 (sub + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pL pS sub >>= k) s = .ok () t) :
    ∃ s', k () s' = .ok () t ∧ StackStep s s' 1056 ∧ TradeDebtStep pid c mk m pL pS s s' ∧
      s'.readU64 (sub + TradeArgs.mktKeyOff) = mktKey ∧ readPubkey s' mktKey = mk := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have hSp2 : s₂.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have hSubOff : (sub + TradeArgs.mktKeyOff).toNat = sub.toNat := by
    have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hFrPre : MemStackOr s s₂ (fun _ => False) := by
    have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₂ (fun _ => False) := by
      svm_frame_close
    exact hF.to_memStackOr (Nat.le_refl _)
  have dPre : TradeDebtStep pid c mk m pL pS s s₂ :=
    TradeDebtStep.of_pres
      (mkt_eq_of_memStackOr_avoid qf.pfL hFrPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _)
      (legs_eq_of_memStackOr_avoid qf.pfL hFrPre fun _ hf => hf.elim)
      (legs_eq_of_memStackOr_avoid qf.pfS hFrPre fun _ hf => hf.elim) hstack.2
  have hKey2 : readPubkey s₂ mktKey = mk :=
    (ctx.read_pres (hFrPre.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hKeyPtr2 : s₂.readU64 (sub + TradeArgs.mktKeyOff) = mktKey := by
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hDisj1 := mktKey_disj_ge8 (w := 1) hSubHi (by decide) (by decide) (off := TradeArgs.modeOff)
    have hDisj2 := mktKey_disj_ge8 (w := 8) hSubHi (by decide) (by decide) (off := TradeArgs.qtyOff)
    have hMem12 : MemBelowBoundOr 0 s s₂
        (fun x => inSpan (sub + TradeArgs.modeOff) 1 x ∨ inSpan (sub + TradeArgs.qtyOff) 8 x) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    refine (readU64_eq_of_mem_agree (by omega) fun x hx =>
      hMem12 x (not_or.mpr ⟨by omega, fun hw => hw.elim
        (fun h1 => not_inSpan_of_spansDisjoint hDisj1 h1 hx)
        (fun h2 => not_inSpan_of_spansDisjoint hDisj2 h2 hx)⟩)).trans hKeyPtr
  have hRoom2 : StackRoom s₂ 3368 := ⟨hSp2 ▸ hLo, hSp2 ▸ hHi⟩
  obtain ⟨stC, dC⟩ := tradeCore_debt qf ctx (hRoom2.mono (by decide)) hKeyPtr2 hKey2 hc
  have hDisp : (if (0 : UInt8) == 4 then tradeNettedCore d m (cond true pL pS) (cond true pS pL) sub
      else tradeCore d m (cond true pL pS) (cond true pS pL) sub) s₂ = .ok () s' := by
    simpa only [show ((0 : UInt8) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.cond_true] using hc
  have hMemC := (tradeDispatch_spec true qf hRoom2 hDisp).1.frame.mem
  exact ⟨s', run, KernelSpecs.stackStep_mono (hstack.trans stC) (by decide), dPre.trans dC,
    (readU64_mktKey_of_mem qf (hSp2 ▸ hSubLo) hSubHi hMemC).trans hKeyPtr2,
    (ctx.read_pres (hMemC.to_memStackOr hRoom2.2)).trans hKey2⟩

def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()

def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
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

theorem jp_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS sub mktKey : Ptr}
    {rem2 : UInt64} {s t : SvmState} (qf : QuadFrame d m pB pS)
    (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (room : StackRoom s 3368)
    (hKeyPtr : s.readU64 (sub + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tailJp d m pB pS sub rem2 s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pB pS s t := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, st, dStep, _, _⟩ := netted_sub_debt (k := pure) qf ctx hSubLo hSubHi room hKeyPtr hKeyRd
      (by simpa only [bind_pure] using h)
    cases hp
    exact ⟨st, dStep⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨KernelSpecs.stackStep_mono (StackStep.refl t 0) (by decide), TradeDebtStep.refl _ _ _ _ _ _ _⟩

theorem tail_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS sub mktKey : Ptr}
    {mid rem1 : UInt64} {s t : SvmState} (qf : QuadFrame d m pB pS)
    (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (room : StackRoom s 4440)
    (hKeyPtr : s.readU64 (sub + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : nettedTail d m pB pS sub mid rem1 s = .ok () t) :
    StackStep s t 2128 ∧ TradeDebtStep pid c mk m pB pS s t := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hHi := room.2
    have hLo := room.1
    have hR3 : StackRoom s 16 := ⟨by omega, hHi⟩
    svm_symexec h 2 using [legCap_rule]
    have d3 := stack_debt_step (pid := pid) (c := c) (mk := mk) qf hHi hframe
    have st3 := hstack
    have hKey3 : readPubkey s₂ mktKey = mk :=
      (ctx.read_pres ((hframe.to_memStackOr hHi).weaken fun _ hf => hf.elim)).trans hKeyRd
    have hKeyPtr3 : s₂.readU64 (sub + TradeArgs.mktKeyOff) = mktKey :=
      (readU64_mktKey_of_mem qf hSubLo hSubHi (hframe.mem.weaken fun _ hf => hf.elim)).trans hKeyPtr
    have hSubLo3 : s₂.stackSp.toNat ≤ sub.toNat := Nat.le_trans st3.2 hSubLo
    have hHi3 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans st3.2 hHi
    have hLo3 : 4424 ≤ s₂.stackSp.toNat := by
      have := st3.1
      omega
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, st4, d4', hKp4, hK4⟩ :=
        netted_sub_debt qf.swap ctx.swap hSubLo3 hSubHi ⟨by omega, hHi3⟩ hKeyPtr3 hKey3 h
      obtain ⟨st5, d5⟩ := jp_debt qf ctx (Nat.le_trans st4.2 hSubLo3) hSubHi
        ⟨by
          have := st4.1
          omega, Nat.le_trans st4.2 hHi3⟩ hKp4 hK4 h
      exact ⟨KernelSpecs.stackStep_mono ((st3.trans st4).trans st5) (by decide), (d3.trans d4'.swap).trans d5⟩
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, st4, d4, hKp4, hK4⟩ :=
        netted_sub_debt qf ctx hSubLo3 hSubHi ⟨by omega, hHi3⟩ hKeyPtr3 hKey3 h
      obtain ⟨st5, d5⟩ := jp_debt qf ctx (Nat.le_trans st4.2 hSubLo3) hSubHi
        ⟨by
          have := st4.1
          omega, Nat.le_trans st4.2 hHi3⟩ hKp4 hK4 h
      exact ⟨KernelSpecs.stackStep_mono ((st3.trans st4).trans st5) (by decide), (d3.trans d4).trans d5⟩
    · obtain ⟨st5, d5⟩ := jp_debt qf ctx hSubLo3 hSubHi ⟨by omega, hHi3⟩ hKeyPtr3 hKey3 h
      exact ⟨KernelSpecs.stackStep_mono (st3.trans st5) (by decide), d3.trans d5⟩
  · obtain ⟨st5, d5⟩ := jp_debt qf ctx hSubLo hSubHi ⟨by
        have := room.1
        omega, room.2⟩ hKeyPtr hKeyRd h
    exact ⟨KernelSpecs.stackStep_mono st5 (by decide), d5⟩

#print axioms tradeCore_debt
#print axioms tail_debt
end Percolator.Verify.TypedResolveDebtTradeCore0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCore0."
