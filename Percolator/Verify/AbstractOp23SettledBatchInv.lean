import Percolator.Verify.AbstractOp23SettledBatchHyps

/-!
Inductive loop invariant (`BatchLoopInv`) and step-0-to-step-`n` preservation lemmas for
derived-readiness multi-offer (`1 ≤ k ≤ 8`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchInv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23SettledSpMeta
open Percolator.Verify.AbstractOp23SettledBatchModel Percolator.Verify.AbstractOp23SettledBatchMktFrame
open Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)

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
  have key (j : Fin f.k.toNat) : sLoop.readU64 (f.ctxBuf + 32) = (B.off j).o.argsBuf := by
    have hj := (B.off j).read0
    unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at hj
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, and_true] at hj
    exact congrArg MatcherOffer.argsBuf hj
  exact (key i).symm.trans (key j)

/-- Both batch portfolios are valid spans disjoint from offer `i`'s market span. -/
private theorem batch_pfl_frames {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop)
    (i : Fin f.k.toNat) :
    (SpanValid f.takerData PflOff.size ∧
      spansDisjoint (AccountView.dataPtr (B.off i).o.mkt) Market.size f.takerData PflOff.size) ∧
    SpanValid f.lpData PflOff.size ∧
      spansDisjoint (AccountView.dataPtr (B.off i).o.mkt) Market.size f.lpData PflOff.size := by
  have q := (B.off i).quad
  unfold offerLongPfl offerShortPfl at q
  split at q
  · exact ⟨⟨q.pfS.vp, q.pfS.mp⟩, q.pfL.vp, q.pfL.mp⟩
  · exact ⟨⟨q.pfL.vp, q.pfL.mp⟩, q.pfS.vp, q.pfS.mp⟩

theorem batchWall_above_stack {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {x : Ptr}
    (h : BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt) x) :
    STACK_MEM_HI.toNat ≤ x.toNat := by
  obtain ⟨⟨vT, _⟩, vL, _⟩ := batch_pfl_frames B ⟨0, B.hkPos⟩
  rcases h with hd | ht | hl | ⟨i, hm⟩
  · exact Nat.le_trans (B.off ⟨0, B.hkPos⟩).quad.pfL.vd.1 hd.1
  · exact Nat.le_trans vT.1 ht.1
  · exact Nat.le_trans vL.1 hl.1
  · exact Nat.le_trans (B.off i).quad.pfL.vm.1 hm.1

theorem batch_ctx_not_wall {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {x : Ptr} (hx : x.toNat < STACK_MEM_HI.toNat) :
    ¬ BatchWall f.dData f.takerData f.lpData (fun r => AccountView.dataPtr (B.off r).o.mkt) x :=
  fun hW => Nat.not_le_of_lt hx (batchWall_above_stack B hW)

/-- Every 8-byte word of the 40-byte matcher context is untouched by the batch so far. -/
private theorem batch_ctx_read {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) (off : UInt64) (ho : off.toNat + 8 ≤ 40) :
    sN.readU64 (f.ctxBuf + off) = sLoop.readU64 (f.ctxBuf + off) := by
  have hCtxHi := B.ctxHi
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hA := u64_add_toNat_noWrap (a := f.ctxBuf) (b := off) (by omega)
  exact I.hMem.readU64_eq_of_disj (by omega) (by omega) fun x hx => batch_ctx_not_wall B (by
    have := hx.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)

/-- Byte and word reads inside a valid span disjoint from the write set `W` survive `MemStackOr`. -/
private theorem span_agree {s t : SvmState} {W : Ptr → Prop} {base sz : Ptr} (hMem : MemStackOr s t W)
    (hv : SpanValid base sz) (hW : ∀ x, inSpan base sz x → ¬ W x) :
    (∀ off : UInt64, off.toNat + 1 ≤ sz.toNat → t.readU8 (base + off) = s.readU8 (base + off)) ∧
    ∀ off : UInt64, off.toNat + 8 ≤ sz.toNat → t.readU64 (base + off) = s.readU64 (base + off) :=
  ⟨fun _ h => hMem.readU8_outside hv h (hW _ (hv.inSpan_sub (w := 1) h ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)),
   fun _ h => hMem.readU64_outside hv h fun x hx => hW x (hv.inSpan_sub h hx)⟩

theorem batch_read_preserved {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) (idx : Fin f.k.toNat) :
    matcherOfferRead f.ctxBuf (UInt64.ofNat idx.val) sN = .ok (B.off idx).o sN ∧
    sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16) = (B.off idx).px0 ∧
    sN.readU64 (f.mcData + 16 + UInt64.ofNat idx.val * 16 + 8) = (B.off idx).fq0 ∧
    readPubkey sN (AccountView.keyPtr (B.off idx).o.mkt) =
      readPubkey sLoop (AccountView.keyPtr (B.off idx).o.mkt) := by
  let O := B.off idx
  have hMS := AbstractTradeWire3.MemBelowBoundOr.to_memStackOr (Nat.le_trans (Nat.le_add_right _ 40) B.ctxHi) I.hMem
  have hMktEq : sN.readU64 (O.o.mktArr + UInt64.ofNat idx.val * 8) =
      sLoop.readU64 (O.o.mktArr + UInt64.ofNat idx.val * 8) := by
    have hi := idx.isLt
    have hk := B.hkMax
    have hArr := B.mktArrHi
    have hAbove := B.mktArrAbove
    have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMul : (UInt64.ofNat idx.val * 8).toNat = idx.val * 8 := by
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := idx.val) (by omega), h8]
      exact Nat.mod_eq_of_lt (by omega)
    have hA := u64_add_toNat_noWrap (a := f.mktArr) (b := UInt64.ofNat idx.val * 8) (by omega)
    rw [O.mktArr0]
    exact I.hMem.readU64_eq_of_disj (by omega) (by omega) fun x hx => batch_ctx_not_wall B (by
      have := hx.2
      omega)
  obtain ⟨hIx8, hIx64⟩ := span_agree hMS O.ixValid (B.ixNotWall idx)
  obtain ⟨_, hMc64⟩ := span_agree hMS O.mcValid (B.mcNotWall idx)
  refine ⟨matcherOfferRead_of_agree O.read0 (batch_ctx_read B I) hMktEq
      (by simpa only [u64_add_0] using hIx8 0 (by decide))
      (by simpa only [UInt64.add_assoc] using hIx8 1 (by decide))
      (by simpa only [UInt64.add_assoc] using hIx64 2 (by decide))
      (by simpa only [UInt64.add_assoc] using hIx64 10 (by decide)),
    by simpa only [u64_add_0, BatchStep0Offer.px0] using hMc64 0 (by decide), hMc64 8 (by decide), ?_⟩
  simpa only [u64_add_0] using hMS.readPubkey_outside O.mktKeyValid (off := 0) (by decide)
    fun x hx hW => B.mktKeyNotWall idx x (by simpa only [u64_add_0] using hx) hW

theorem batch_k_preserved {f : MatcherFront} {sLoop sN : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) : sN.readU64 (f.ctxBuf + 24) = f.k :=
  (batch_ctx_read B I 24 (by decide)).trans B.kInit

theorem mkt_not_in_other_quad {f : MatcherFront} {sLoop : SvmState}
    (B : BatchStep0Hyps f sLoop) {idx i : Fin f.k.toNat} (hNe : idx ≠ i) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (B.off i).o.mkt) MktOff.size x) :
    ¬ QuadWall f.dData (AccountView.dataPtr (B.off idx).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off idx).o.mode (B.off idx).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off idx).o.mode (B.off idx).o.takerIsLong) x := by
  obtain ⟨⟨_, dT⟩, _, dL⟩ := batch_pfl_frames B i
  unfold offerLongPfl offerShortPfl
  rintro (hd | hm | hpl | hps)
  · exact not_inSpan_of_spansDisjoint (B.off i).quad.pfL.dm hx hd
  · exact not_inSpan_of_spansDisjoint (B.mktDisj idx i hNe) hx hm
  · split at hpl
    · exact not_inSpan_of_spansDisjoint dL hpl hx
    · exact not_inSpan_of_spansDisjoint dT hpl hx
  · split at hps
    · exact not_inSpan_of_spansDisjoint dT hps hx
    · exact not_inSpan_of_spansDisjoint dL hps hx

end Percolator.Verify.AbstractOp23SettledBatchInv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchInv."
