import Percolator.Verify.TypedOp23SettledBatchHyps

/-!
Inductive loop invariant (`BatchLoopInv`) and step-0-to-step-`n` preservation lemmas for
derived-readiness multi-offer (`1 ≤ k ≤ 8`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchInv

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchTypes Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledSpMeta
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchMktFrame
open Percolator.Verify.TypedOp23SettledBatchHyps

/-- Inductive invariant holding at the start of iteration `n ≤ f.k.toNat` of `settleMatcherOffersLoop`. -/
structure BatchLoopInv {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) (n : Nat) (hn : n ≤ f.k.toNat) (sN : SvmState) : Prop where
  hSp : sN.stackSp.toNat ≤ sLoop.stackSp.toNat
  hRoom : StackRoom sN (752 * (f.k.toNat - n))
  hMeta : SpMeta sLoop sN
  hMem : MemBelowBoundOr f.ctxBuf.toNat sLoop sN
    (BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt))
  hFresh : ∀ i : Fin f.k.toNat,
    sN.readU64 ((B.off i).o.argsBuf + TradeArgs.freshCtxOff) = (B.off i).freshCtx
  hFreshMem : ∀ i : Fin f.k.toNat, ∀ c : UInt64, c.toNat + 8 ≤ 40 →
    sN.readU64 ((B.off i).freshCtx + c) = sLoop.readU64 ((B.off i).freshCtx + c)
  hDex : Dex.read sN f.dData =
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n hn).1
  hHt : PortfolioHeader.read sN f.takerData =
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n hn).2.1
  hHlp : PortfolioHeader.read sN f.lpData =
    (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n hn).2.2
  hMkt : ∀ i : Fin f.k.toNat, n ≤ i.val →
    Market.read sN (AccountView.dataPtr (B.off i).o.mkt) = (B.off i).M0
  hMktDone : ∀ r : Fin f.k.toNat, r.val < n →
    Market.read sN (AccountView.dataPtr (B.off r).o.mkt) =
      batchPostMkt sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
  hLegL : ∀ i : Fin f.k.toNat, n ≤ i.val →
    Leg.read sN (legPtrAt (offerLongPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong)
      (B.off i).slotL) = (B.off i).LL0
  hLegS : ∀ i : Fin f.k.toNat, n ≤ i.val →
    Leg.read sN (legPtrAt (offerShortPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong)
      (B.off i).slotS) = (B.off i).LS0
  hFindL : ∀ i : Fin f.k.toNat, n ≤ i.val →
    findLegLoop (offerLongPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong)
      (B.off i).M0.marketId 0 sN = .ok (B.off i).slotL sN
  hFindS : ∀ i : Fin f.k.toNat, n ≤ i.val →
    findLegLoop (offerShortPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong)
      (B.off i).M0.marketId 0 sN = .ok (B.off i).slotS sN
  hDoneTaker : ∀ r : Fin f.k.toNat, r.val < n →
    Leg.read sN (legPtrAt f.takerData (B.off r).takerSlot) =
      batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
  hDoneLp : ∀ r : Fin f.k.toNat, r.val < n →
    Leg.read sN (legPtrAt f.lpData (B.off r).lpSlot) =
      batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
  hUntTaker : ∀ j : UInt64, j.toNat < 8 →
    (∀ r : Fin f.k.toNat, r.val < n → (B.off r).takerSlot ≠ j) →
    Leg.read sN (legPtrAt f.takerData j) = Leg.read sLoop (legPtrAt f.takerData j)
  hUntLp : ∀ j : UInt64, j.toNat < 8 →
    (∀ r : Fin f.k.toNat, r.val < n → (B.off r).lpSlot ≠ j) →
    Leg.read sN (legPtrAt f.lpData j) = Leg.read sLoop (legPtrAt f.lpData j)

/-- Base case: `BatchStep0Hyps` directly establishes `BatchLoopInv` at iteration `0`. -/
theorem batchLoopInv_zero {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop) :
    BatchLoopInv B 0 (Nat.zero_le _) sLoop :=
  ⟨Nat.le_refl _, by simpa only [Nat.sub_zero] using B.room0, .refl _, fun _ _ => rfl,
   fun i => (B.off i).freshRd0, fun _ _ _ => rfl, B.dRd0, B.htRd0, B.hlpRd0,
   fun i _ => (B.off i).mRd0, fun _ h => absurd h (Nat.not_lt_zero _),
   fun i _ => (B.off i).lRd0, fun i _ => (B.off i).sRd0,
   fun i _ => (B.off i).findL0, fun i _ => (B.off i).findS0,
   fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem batch_argsBuf_eq {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop)
    (i j : Fin f.k.toNat) : (B.off i).o.argsBuf = (B.off j).o.argsBuf := by
  have hi := (B.off i).read0
  have hj := (B.off j).read0
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at hi hj
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, and_true] at hi hj
  have h1 : sLoop.readU64 (f.ctxBuf + 32) = (B.off i).o.argsBuf := congrArg MatcherOffer.argsBuf hi
  have h2 : sLoop.readU64 (f.ctxBuf + 32) = (B.off j).o.argsBuf := congrArg MatcherOffer.argsBuf hj
  exact h1.symm.trans h2

theorem batchWall_above_stack {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {x : Ptr}
    (h : BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt) x) :
    STACK_MEM_HI.toNat ≤ x.toNat := by
  have q0 := (B.off ⟨0, B.hkPos⟩).quad
  rcases h with hd | ht | hl | ⟨i, hm⟩
  · exact Nat.le_trans q0.pfL.vd.1 hd.1
  · by_cases hb : offerTakerBuys (B.off ⟨0, B.hkPos⟩).o.mode (B.off ⟨0, B.hkPos⟩).o.takerIsLong = true
    · have hp := q0.pfS.vp
      simp only [offerShortPfl, hb, ↓reduceIte] at hp
      exact Nat.le_trans hp.1 ht.1
    · have hp := q0.pfL.vp
      simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hp
      exact Nat.le_trans hp.1 ht.1
  · by_cases hb : offerTakerBuys (B.off ⟨0, B.hkPos⟩).o.mode (B.off ⟨0, B.hkPos⟩).o.takerIsLong = true
    · have hp := q0.pfL.vp
      simp only [offerLongPfl, hb, ↓reduceIte] at hp
      exact Nat.le_trans hp.1 hl.1
    · have hp := q0.pfS.vp
      simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hp
      exact Nat.le_trans hp.1 hl.1
  · exact Nat.le_trans (B.off i).quad.pfL.vm.1 hm.1

theorem batch_ctx_not_wall {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {x : Ptr} (hx : x.toNat < STACK_MEM_HI.toNat) :
    ¬ BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt) x :=
  fun hW => Nat.not_le_of_lt hx (batchWall_above_stack B hW)

theorem batch_read_preserved {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) (idx : Fin f.k.toNat) :
    matcherOfferRead f.ctxBuf (UInt64.ofNat idx.val) sN = .ok (B.off idx).o sN ∧
    sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16) = (B.off idx).px0 ∧
    sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16 + 8) = (B.off idx).fq0 ∧
    readPubkey sN (AccountView.keyPtr (B.off idx).o.mkt) =
      readPubkey sLoop (AccountView.keyPtr (B.off idx).o.mkt) := by
  let O := B.off idx
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hCtxHi := B.ctxHi
  have hCtxLe : f.ctxBuf.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans (Nat.le_add_right _ 40) hCtxHi
  have hCtxEq (off : UInt64) (ho : off.toNat + 8 ≤ 40) :
      sN.readU64 (f.ctxBuf + off) = sLoop.readU64 (f.ctxBuf + off) := by
    have hA := u64_add_toNat_noWrap (a := f.ctxBuf) (b := off) (by omega)
    exact I.hMem.readU64_eq_of_disj (by omega) (by omega)
      (fun x hx => batch_ctx_not_wall B (by
        have := hx.2
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega))
  have hMktEq : sN.readU64 (O.o.mktArr + UInt64.ofNat idx.val * 8) =
      sLoop.readU64 (O.o.mktArr + UInt64.ofNat idx.val * 8) := by
    rw [O.mktArr0]
    have hI : (UInt64.ofNat idx.val).toNat = idx.val := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have := idx.isLt
        have := B.hkMax
        omega)]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMul : (UInt64.ofNat idx.val * 8).toNat = idx.val * 8 := by
      rw [UInt64.toNat_mul, hI, h8, Nat.mod_eq_of_lt (by
        have := idx.isLt
        have := B.hkMax
        omega)]
    have hA : (f.mktArr + UInt64.ofNat idx.val * 8).toNat = f.mktArr.toNat + idx.val * 8 := by
      have h1 := u64_add_toNat_noWrap (a := f.mktArr) (b := UInt64.ofNat idx.val * 8) (by
        rw [hMul]
        have := idx.isLt
        have := B.mktArrHi
        omega)
      rw [hMul] at h1
      exact h1
    exact I.hMem.readU64_eq_of_disj (by
        have := B.mktArrAbove
        omega) (by
        have := idx.isLt
        have := B.mktArrHi
        omega)
      (fun x hx => batch_ctx_not_wall B (by
        have := hx.2
        have := idx.isLt
        have := B.mktArrHi
        omega))
  have hIxBase : ∀ off : UInt64, off.toNat < 18 →
      sN.readU8 (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18) + off) =
        sLoop.readU8 (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18) + off) := by
    intro off ho
    have hIn : inSpan (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18)) 18
        (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18) + off) := by
      have hV := O.ixValid.2
      have h18 : (18 : UInt64).toNat = 18 := rfl
      have hAdd := u64_add_toNat_noWrap (a := O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18)) (b := off) (by omega)
      exact ⟨by omega, by omega⟩
    exact I.hMem _ (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hCtxLe (O.ixNotStack _ hIn)), B.ixNotWall idx _ hIn⟩)
  have hIxU64 : ∀ off : UInt64, off.toNat + 8 ≤ 18 →
      sN.readU64 (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18 + off)) =
        sLoop.readU64 (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18 + off)) := by
    intro off ho
    rw [← UInt64.add_assoc]
    have hV := O.ixValid.2
    have h18 : (18 : UInt64).toNat = 18 := rfl
    have hAdd := u64_add_toNat_noWrap (a := O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18)) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have hIn : inSpan (O.o.ixPtr + (2 + UInt64.ofNat idx.val * 18)) 18 x :=
        ⟨by
          have := hx.1
          omega, by
          have := hx.2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega⟩
      exact I.hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hCtxLe (O.ixNotStack x hIn)), B.ixNotWall idx x hIn⟩)
  have hReadN : matcherOfferRead f.ctxBuf (UInt64.ofNat idx.val) sN = .ok O.o sN :=
    matcherOfferRead_of_agree O.read0 hCtxEq hMktEq
      (by simpa only [u64_add_0] using hIxBase 0 (by decide))
      (by
        rw [← UInt64.add_assoc]
        exact hIxBase 1 (by decide))
      (hIxU64 2 (by decide)) (hIxU64 10 (by decide))
  have hMcPx : sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16) = O.px0 := by
    have hV := O.mcValid.2
    have h16 : (16 : UInt64).toNat = 16 := rfl
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have hIn : inSpan (f.mcData + 16 + UInt64.ofNat idx.val * 16) 16 x :=
        ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)⟩
      exact I.hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hCtxLe (O.mcNotStack x hIn)), B.mcNotWall idx x hIn⟩)
  have hMcFq : sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16 + 8) = O.fq0 := by
    have hV := O.mcValid.2
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd := u64_add_toNat_noWrap (a := f.mcData + 16 + UInt64.ofNat idx.val * 16) (b := 8) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have hIn : inSpan (f.mcData + 16 + UInt64.ofNat idx.val * 16) 16 x :=
        ⟨by
          have := hx.1
          omega, by
          have := hx.2
          omega⟩
      exact I.hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hCtxLe (O.mcNotStack x hIn)), B.mcNotWall idx x hIn⟩)
  have hKey : readPubkey sN (AccountView.keyPtr O.o.mkt) = readPubkey sLoop (AccountView.keyPtr O.o.mkt) := by
    have hMemStack : MemStackOr sLoop sN
        (BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt)) :=
      fun x hx => I.hMem x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt hCtxLe)) Or.inr)
    simpa only [u64_add_0] using hMemStack.readPubkey_outside O.mktKeyValid (off := 0) (by decide)
      fun x hx hW => B.mktKeyNotWall idx x (by simpa only [u64_add_0] using hx) hW
  exact ⟨hReadN, hMcPx, hMcFq, hKey⟩

theorem batch_k_preserved {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) : sN.readU64 (f.ctxBuf + 24) = f.k := by
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hA := u64_add_toNat_noWrap (a := f.ctxBuf) (b := 24) (by
    have := B.ctxHi
    omega)
  have hEq : sN.readU64 (f.ctxBuf + 24) = sLoop.readU64 (f.ctxBuf + 24) :=
    I.hMem.readU64_eq_of_disj (by omega) (by
      have := B.ctxHi
      omega) (fun x hx => batch_ctx_not_wall B (by
        have := hx.2
        have := B.ctxHi
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega))
  exact hEq.trans B.kInit

theorem mkt_not_in_other_quad {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {idx i : Fin f.k.toNat} (hNe : idx ≠ i) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (B.off i).o.mkt) MktOff.size x) :
    ¬ QuadWall f.dData (AccountView.dataPtr (B.off idx).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off idx).o.mode (B.off idx).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off idx).o.mode (B.off idx).o.takerIsLong) x := by
  have hDisjP : ∀ p, (p = f.takerData ∨ p = f.lpData) → ¬ inSpan p PflOff.size x := by
    intro p hp hpx
    by_cases hbi : offerTakerBuys (B.off i).o.mode (B.off i).o.takerIsLong = true
    · rcases hp with rfl | rfl
      · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfS.mp
          (by simpa only [offerShortPfl, hbi, ↓reduceIte] using hpx) hx
      · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfL.mp
          (by simpa only [offerLongPfl, hbi, ↓reduceIte] using hpx) hx
    · rcases hp with rfl | rfl
      · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfL.mp
          (by simpa only [offerLongPfl, hbi, Bool.false_eq_true, ↓reduceIte] using hpx) hx
      · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfS.mp
          (by simpa only [offerShortPfl, hbi, Bool.false_eq_true, ↓reduceIte] using hpx) hx
  intro hw
  rcases hw with hd | hm | hpl | hps
  · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfL.dm hx hd
  · exact not_inSpan_of_spansDisjoint (B.mktDisj idx i hNe) hx hm
  · exact hDisjP _ (by unfold offerLongPfl
                       split
                       · exact Or.inr rfl
                       · exact Or.inl rfl) hpl
  · exact hDisjP _ (by unfold offerShortPfl
                       split
                       · exact Or.inl rfl
                       · exact Or.inr rfl) hps

end Percolator.Verify.TypedOp23SettledBatchInv

#print axioms Percolator.Verify.TypedOp23SettledBatchInv.batch_read_preserved
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchInv."
