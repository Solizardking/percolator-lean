import Percolator.Verify.AbstractOp23SettledDispatchOffer
import Percolator.Verify.TypedOp23BatchTypes

/-!
Pure deterministic multi-offer batch fold (`batchFold`) and per-step preservation lemmas
(`findLegLoop_preserved_other_slot`, `matcherOfferRead_preserved_step`, `postCloseLeg_active_or_mid`)
used to **derive** every intermediate step's readiness in a `k`-offer (`1 ≤ k ≤ 8`) Op 23 batch
strictly from step-0 invariants + previous step outcomes (eliminating assumed `BatchStepReady`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchModel

open LeanSVM LeanSVM.Verify Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)

/-- Long-holding portfolio header selected from `(Htaker, Hlp)` for `(mode, takerIsLong)`. -/
def batchHdrL (Ht Hlp : PortfolioHeader) (mode takerIsLong : UInt8) : PortfolioHeader :=
  if offerTakerBuys mode takerIsLong then Hlp else Ht

/-- Short-holding portfolio header selected from `(Htaker, Hlp)` for `(mode, takerIsLong)`. -/
def batchHdrS (Ht Hlp : PortfolioHeader) (mode takerIsLong : UInt8) : PortfolioHeader :=
  if offerTakerBuys mode takerIsLong then Ht else Hlp

/-- Single-offer deterministic `(Dex, Htaker, Hlp)` state transition for an arbitrary unsettled
    reducing close (`mode ∈ {1, 4}`, either taker direction). -/
def batchStepState (D : Dex) (Ht Hlp : PortfolioHeader) (M : Market) (LL LS : Leg)
    (mode takerIsLong : UInt8) (qty px curSlot : UInt64) :
    Dex × PortfolioHeader × PortfolioHeader :=
  let HL := batchHdrL Ht Hlp mode takerIsLong
  let HS := batchHdrS Ht Hlp mode takerIsLong
  let D' := postTradeDex D M HL HS LL LS
  let HL' := postTradeHdrL M HL HS LL LS qty px curSlot
  let HS' := postTradeHdrS M HL HS LL LS qty px curSlot
  let Ht' := if offerTakerBuys mode takerIsLong then HS' else HL'
  let Hlp' := if offerTakerBuys mode takerIsLong then HL' else HS'
  (D', Ht', Hlp')

/-- Static per-offer data extracted at step 0 for the deterministic batch fold. -/
structure BatchFoldOffer where
  M : Market
  LL : Leg
  LS : Leg
  mode : UInt8
  takerIsLong : UInt8
  qty : UInt64
  px : UInt64

/-- Deterministic `(Dex, Htaker, Hlp)` after executing the first `n ≤ k` offers from step 0. -/
def batchFold {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) : (n : Nat) → n ≤ k → Dex × PortfolioHeader × PortfolioHeader
  | 0, _ => (D0, Ht0, Hlp0)
  | n + 1, hn =>
    let st := batchFold curSlot D0 Ht0 Hlp0 off n (Nat.le_of_succ_le hn)
    let f := off ⟨n, hn⟩
    batchStepState st.1 st.2.1 st.2.2 f.M f.LL f.LS f.mode f.takerIsLong f.qty f.px curSlot

theorem batchFold_zero {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) :
    batchFold curSlot D0 Ht0 Hlp0 off 0 (Nat.zero_le k) = (D0, Ht0, Hlp0) := rfl

theorem batchFold_succ {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) (n : Nat) (hn : n + 1 ≤ k) :
    let st := batchFold curSlot D0 Ht0 Hlp0 off n (Nat.le_of_succ_le hn)
    let f := off ⟨n, hn⟩
    batchFold curSlot D0 Ht0 Hlp0 off (n + 1) hn =
      batchStepState st.1 st.2.1 st.2.2 f.M f.LL f.LS f.mode f.takerIsLong f.qty f.px curSlot := rfl

def batchPostTakerLeg {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) (r : Fin k) : Leg :=
  let st := batchFold curSlot D0 Ht0 Hlp0 off r.val (Nat.le_of_lt r.isLt)
  let f := off r
  if offerTakerBuys f.mode f.takerIsLong then
    postTradeLegS f.M (batchHdrL st.2.1 st.2.2 f.mode f.takerIsLong)
      (batchHdrS st.2.1 st.2.2 f.mode f.takerIsLong) f.LL f.LS f.qty curSlot
  else
    postTradeLegL f.M (batchHdrL st.2.1 st.2.2 f.mode f.takerIsLong)
      (batchHdrS st.2.1 st.2.2 f.mode f.takerIsLong) f.LL f.LS f.qty curSlot

def batchPostLpLeg {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) (r : Fin k) : Leg :=
  let st := batchFold curSlot D0 Ht0 Hlp0 off r.val (Nat.le_of_lt r.isLt)
  let f := off r
  if offerTakerBuys f.mode f.takerIsLong then
    postTradeLegL f.M (batchHdrL st.2.1 st.2.2 f.mode f.takerIsLong)
      (batchHdrS st.2.1 st.2.2 f.mode f.takerIsLong) f.LL f.LS f.qty curSlot
  else
    postTradeLegS f.M (batchHdrL st.2.1 st.2.2 f.mode f.takerIsLong)
      (batchHdrS st.2.1 st.2.2 f.mode f.takerIsLong) f.LL f.LS f.qty curSlot

/-- Union of all account memory spans written by any offer `i : Fin k` in the batch. -/
def BatchWall {k : Nat} (d taker lp : Ptr) (mktData : Fin k → Ptr) (x : Ptr) : Prop :=
  inSpan d DexOff.size x ∨ inSpan taker PflOff.size x ∨ inSpan lp PflOff.size x ∨
    ∃ i : Fin k, inSpan (mktData i) MktOff.size x

theorem quadWall_sub_batchWall {k : Nat} {d taker lp : Ptr} {mktData : Fin k → Ptr}
    (i : Fin k) (mode takerIsLong : UInt8) {x : Ptr}
    (h : QuadWall d (mktData i) (offerLongPfl taker lp mode takerIsLong)
      (offerShortPfl taker lp mode takerIsLong) x) :
    BatchWall d taker lp mktData x := by
  unfold QuadWall offerLongPfl offerShortPfl at h
  rcases h with hd | hm | h1 | h2
  · exact .inl hd
  · exact .inr (.inr (.inr ⟨i, hm⟩))
  · split at h1
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inl h1)
  · split at h2
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl h2))

/-- `postCloseLeg` either zeroes the leg (`active = 0`) or preserves its `marketId`. -/
theorem postCloseLeg_active_or_mid (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market)
    (red curSlot : UInt64) :
    (postCloseLeg H1 L1 M3 red curSlot).active = 0 ∨
    (postCloseLeg H1 L1 M3 red curSlot).marketId = L1.marketId := by
  unfold postCloseLeg
  split
  · exact Or.inl rfl
  · right
    unfold reducedLegAdl debitedLeg
    split
    all_goals rfl

/-- Updating a single leg slot `r ≠ slot` to a leg that is either inactive (`active = 0`) or has
    `marketId ≠ mid` preserves `findLegLoop p mid 0` returning `slot`. -/
theorem findLegLoop_preserved_other_slot {p : Ptr} {mid slot r : UInt64} {s t : SvmState}
    (hFind : findLegLoop p mid 0 s = .ok slot s)
    (hSlot : slot.toNat < 8) (hNe : r ≠ slot)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ r → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hMod : (Leg.read t (legPtrAt p r)).active = 0 ∨ (Leg.read t (legPtrAt p r)).marketId ≠ mid) :
    findLegLoop p mid 0 t = .ok slot t := by
  obtain ⟨hS, hNo⟩ : LegMatch s p mid slot ∧ ∀ j : UInt64, j.toNat < slot.toNat → ¬ LegMatch s p mid j := by
    rcases (findLegLoop_spec p mid 0 slot s s hFind).2 with ⟨_, _, hM, hP⟩ | ⟨hMax, _⟩
    · exact ⟨hM, fun j hj => hP j (Nat.zero_le _) hj⟩
    · exact absurd (hMax ▸ hSlot) (by decide)
  refine find_leg hSlot (Nat.zero_le _) (by rwa [LegMatch, hOther slot hSlot hNe.symm]) fun j _ hj hM => ?_
  by_cases hjr : j = r
  · exact hMod.elim (hjr ▸ hM.1) fun h => h (hjr ▸ hM.2)
  · exact hNo j hj (by rwa [LegMatch, ← hOther j (by omega) hjr])

/-- `matcherOfferRead ctx i` is preserved between any two states that agree on `ctx + [0..40)`,
    `o.mktArr + i * 8 .. + 8`, and `o.ixPtr + (2 + i * 18) .. + 18`. -/
theorem matcherOfferRead_of_agree {ctx i : Ptr} {o : MatcherOffer} {s t : SvmState}
    (hRead : matcherOfferRead ctx i s = .ok o s)
    (hCtx : ∀ off : UInt64, off.toNat + 8 ≤ 40 → t.readU64 (ctx + off) = s.readU64 (ctx + off))
    (hMkt : t.readU64 (o.mktArr + i * 8) = s.readU64 (o.mktArr + i * 8))
    (hMode : t.readU8 (o.ixPtr + (2 + i * 18)) = s.readU8 (o.ixPtr + (2 + i * 18)))
    (hSide : t.readU8 (o.ixPtr + (2 + i * 18 + 1)) = s.readU8 (o.ixPtr + (2 + i * 18 + 1)))
    (hMax : t.readU64 (o.ixPtr + (2 + i * 18 + 2)) = s.readU64 (o.ixPtr + (2 + i * 18 + 2)))
    (hLim : t.readU64 (o.ixPtr + (2 + i * 18 + 10)) = s.readU64 (o.ixPtr + (2 + i * 18 + 10))) :
    matcherOfferRead ctx i t = .ok o t := by
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at hRead ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, and_true] at hRead ⊢
  have hIxEq : s.readU64 (ctx + 0) = o.ixPtr := congrArg MatcherOffer.ixPtr hRead
  have hMaEq : s.readU64 (ctx + 8) = o.mktArr := congrArg MatcherOffer.mktArr hRead
  rw [hCtx 24 (by decide), hCtx 0 (by decide), hCtx 8 (by decide), hCtx 16 (by decide),
    hCtx 32 (by decide), hMaEq, hIxEq, hMkt, hMode, hSide, hMax, hLim, ← hMaEq, ← hIxEq]
  exact hRead

/-- Helper to extract `Below s t W` for an 8-byte word above `s.stackSp` and outside `W`. -/
theorem readU64_of_below_above {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (hB : Below s t W) (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 8 x → ¬ W x) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hHi fun x hx =>
    hB.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hLo hx.1), hDisj x hx⟩)

/-- Helper to extract `Below s t W` for a 1-byte cell above `s.stackSp` and outside `W`. -/
theorem readU8_of_below_above {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (hB : Below s t W) (hLo : s.stackSp.toNat ≤ p.toNat) (hDisj : ¬ W p) :
    t.readU8 p = s.readU8 p :=
  hB.1 p (not_or.mpr ⟨Nat.not_lt.mpr hLo, hDisj⟩)

/-- Helper to extract `Below s t W` for a 32-byte pubkey `≥ STACK_MEM_HI` outside `W`. -/
theorem readPubkey_of_below_outside {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (hB : Below s t W) (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVal : SpanValid p 32) (hDisj : ∀ x, inSpan p 32 x → ¬ W x) :
    readPubkey t p = readPubkey s p := by
  have hMem : MemStackOr s t W := hB.1.to_memStackOr hSp
  simpa only [u64_add_0] using
    hMem.readPubkey_outside hVal (off := 0) (by decide) fun x hx hW => hDisj x (u64_add_0 p ▸ hx) hW

end Percolator.Verify.AbstractOp23SettledBatchModel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchModel."
