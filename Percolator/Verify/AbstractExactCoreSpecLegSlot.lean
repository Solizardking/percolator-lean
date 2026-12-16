import Percolator.Verify.AbstractKernelInvPfl
import LeanSVM.Verify.Hygiene
/-!
# Exact functional specs of `findOrAllocLegSlot` and `freeLegIfEmpty` (Issue #171, keystone)

The two leg-slot kernels as pure record updates on one `Leg` slot. `findOrAllocLegSlot` either
finds the first matching slot and leaves the state alone, or stamps `allocLeg` into the first
empty slot. `freeLegIfEmpty` rewrites its slot to `freeLeg`. Both frame every other typed read.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLegSlot
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- Exact record a fresh allocation leaves in a slot whose old bytes read as `L`: eleven fields are
    written, while `bankruptMark` and `postOracle` keep their old bytes. -/
def allocLeg (L : Leg) (mid : UInt64) (key : Pubkey) : Leg :=
  { L with active := 1, side := SIDE_FLAT, marketId := mid, market := key, rawBasis := 0,
           entryK := K_ZERO, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0,
           lockedMm := 0 }

/-- Bytes of a 32-byte key disjoint from a leg slot survive a one-byte store into that slot. -/
theorem key_after_storeU8 {lp key off : Ptr} {v : UInt8} {s t : SvmState} (vl : SpanValid lp Leg.size)
    (dj : spansDisjoint lp Leg.size key 32) (hKnw : key.toNat + 32 ≤ 2 ^ 64)
    (hOff : off.toNat + 1 ≤ Leg.size.toNat) (h : storeU8 lp off v s = .ok () t) :
    readPubkey t key = readPubkey s key := by
  have hEq : t = s.writeU8 (lp + off) v := (storeU8_ok_iff ..).mp h
  subst hEq
  refine readPubkey_eq_of_mem_agree hKnw fun x hx => mem_writeU8_outside s _ x v fun hIn => ?_
  have hL := vl.inSpan_sub (off := off) (w := 1) hOff hIn
  unfold inSpanNat at hx
  unfold inSpan at hL
  unfold spansDisjoint at dj
  have h32 : (32 : UInt64).toNat = 32 := rfl
  omega

/-- Bytes of a 32-byte key disjoint from a leg slot survive an eight-byte store into that slot. -/
theorem key_after_storeU64 {lp key off v : Ptr} {s t : SvmState} (vl : SpanValid lp Leg.size)
    (dj : spansDisjoint lp Leg.size key 32) (hKnw : key.toNat + 32 ≤ 2 ^ 64)
    (hOff : off.toNat + 8 ≤ Leg.size.toNat) (h : storeU64 lp off v s = .ok () t) :
    readPubkey t key = readPubkey s key := by
  have hEq : t = s.writeU64 (lp + off) v := (storeU64_ok_iff ..).mp h
  subst hEq
  refine readPubkey_eq_of_mem_agree hKnw fun x hx => mem_writeU64_outside_span s _ x v
    (vl.field_noWrap (off := off) (w := 8) hOff).2.1 fun hIn => ?_
  have hL := vl.inSpan_sub (off := off) (w := 8) hOff hIn
  unfold inSpanNat at hx
  unfold inSpan at hL
  unfold spansDisjoint at dj
  have h32 : (32 : UInt64).toNat = 32 := rfl
  omega

/-- `findOrAllocLegSlot` exactly: the returned slot is either the first active match for `mid`
    (state untouched, market key checked) or the first empty slot, rewritten to `allocLeg`. Every
    other typed read, memory outside the portfolio, the stack pointer, the slot and the key are
    framed. -/
theorem findOrAllocLegSlot_exact {d m p mktKey : Ptr} (pf : PFrame d m p)
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid idx : UInt64} {s t : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok idx t) :
    idx.toNat < 8 ∧
    ((t = s ∧ FirstRes (LegMatch s p mid) 0 idx ∧
        (Leg.read s (legPtrAt p idx)).market = readPubkey s mktKey) ∨
      ((∀ j : UInt64, j.toNat < 8 → ¬ LegMatch s p mid j) ∧
        FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) 0 idx ∧
        Leg.read t (legPtrAt p idx) =
          allocLeg (Leg.read s (legPtrAt p idx)) mid (readPubkey s mktKey))) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    memEqOutside t.mem s.mem (inSpan p PflOff.size) ∧ t.stackSp = s.stackSp ∧ t.slot = s.slot ∧
    readPubkey t mktKey = readPubkey s mktKey := by
  obtain ⟨a, hKey⟩ := AbstractKernelInvPfl.allocation_key_effect pf hK hKnw h
  refine ⟨a.bound, ?_, a.others, a.header, a.dex, a.market, a.memory, a.stack, a.slot, hKey⟩
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hFirst⟩ := findLegLoop_spec p mid 0 found s scanned scan
  subst scanned
  split at rest
  · obtain ⟨_, sRm, hRm, hPure⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hMk, hEqRm⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hRm
    subst sRm
    obtain ⟨hIdx, hT⟩ := (pure_ok_iff ..).mp hPure
    subst idx t
    exact Or.inl ⟨rfl, hFirst, hMk⟩
  · rename_i hNlt
    have hMiss : ∀ j : UInt64, j.toNat < 8 → ¬ LegMatch s p mid j := by
      rcases hFirst with ⟨hLt, _⟩ | ⟨_, hMiss⟩
      · exact absurd (UInt64.lt_iff_toNat_lt.mpr hLt) hNlt
      · exact fun j hj => hMiss j (Nat.zero_le _) hj
    obtain ⟨empty, scanned, emptyScan, h⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hs, hEmpty⟩ := findEmptySlotLoop_spec p 0 empty s scanned emptyScan
    subst scanned
    obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (by simpa using hreq)
    have f := pf.leg hi
    have c : Ctx s s d m p (legPtrAt p empty) (Dex.read s d) (Market.read s m)
        (PortfolioHeader.read s p) (Leg.read s (legPtrAt p empty)) := Ctx.init
    have djl : spansDisjoint (legPtrAt p empty) Leg.size mktKey 32 := by
      rw [← legLayout_ptr]
      have hExt : (legLayout.totalSpan p).Disjoint (mktKey, 32) := spansDisjoint_symm hK
      exact (legLayout.elemSpan_within_totalSpan pf.vp hi).disjoint hExt
    obtain ⟨_, s1, hSet1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r1, w1⟩ := Leg.read_after_set_active (legPtrAt p empty) 1 s s1 f.vl hSet1
    have c := c.wL f (by decide) (by decide) r1 w1
    obtain ⟨_, s2, hSet2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r2, w2⟩ := Leg.read_after_set_side (legPtrAt p empty) SIDE_FLAT s1 s2 f.vl hSet2
    rw [c.rl] at r2
    have c := c.wL f (by decide) (by decide) r2 w2
    obtain ⟨_, s3, hSet3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r3, w3⟩ := Leg.read_after_set_marketId (legPtrAt p empty) mid s2 s3 f.vl hSet3
    rw [c.rl] at r3
    have c := c.wL f (by decide) (by decide) r3 w3
    have hKeyEq : readPubkey s3 mktKey = readPubkey s mktKey :=
      (key_after_storeU64 f.vl djl hKnw (by decide) hSet3).trans
        ((key_after_storeU8 f.vl djl hKnw (by decide) hSet2).trans
          (key_after_storeU8 f.vl djl hKnw (by decide) hSet1))
    obtain ⟨_, s4, hCopy, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rCopy, wCopy⟩ := Leg.read_after_copy_market (legPtrAt p empty) mktKey s3 s4 f.vl
      (AbstractKernelInvPfl.legMarket_disj pf hi hK) hKnw hCopy
    rw [c.rl, hKeyEq] at rCopy
    have c := c.wL f (by decide) (by decide) rCopy wCopy
    ctx_peel h
    obtain ⟨hIdx, hT⟩ := (pure_ok_iff ..).mp h
    subst idx t
    exact Or.inr ⟨hMiss, hEmpty, c.rl⟩

/-- `releasable` is a conjunction of decidable byte tests. -/
instance releasableDec (L : Leg) : Decidable (releasable L) :=
  inferInstanceAs (Decidable (L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧
    L.lockedMm = 0))

/-- Exact record `freeLegIfEmpty` leaves in its slot: zeroed exactly when releasable. -/
def freeLeg (L : Leg) : Leg := if releasable L then zeroLeg else L

/-- `freeLegIfEmpty` exactly: its slot becomes `freeLeg` of the old record, a non-releasable slot
    leaves the whole state untouched, and every other typed read, memory outside the slot, the
    stack pointer and the slot are framed. -/
theorem freeLegIfEmpty_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) :
    Leg.read t (legPtrAt p i) = freeLeg (Leg.read s (legPtrAt p i)) ∧
    (¬ releasable (Leg.read s (legPtrAt p i)) → t = s) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    memEqOutside t.mem s.mem (inSpan (legPtrAt p i) Leg.size) ∧ t.stackSp = s.stackSp ∧
    t.slot = s.slot := by
  obtain ⟨_, hClr, hKeep, hOth, hHdr, hDex, hMkt⟩ := freeLegIfEmpty_spec pf i hi s t h
  have release := release_effect (pf.leg hi).vl h
  refine ⟨?_, hKeep, hOth, hHdr, hDex, hMkt, release.memory, release.stack, release.slot⟩
  unfold freeLeg
  by_cases hC : releasable (Leg.read s (legPtrAt p i))
  · rw [ite_eq_left hC]
    exact hClr hC
  · rw [ite_eq_right hC, hKeep hC]

end Percolator.Verify.AbstractExactCoreSpecLegSlot

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLegSlot."
