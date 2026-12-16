import Percolator.Verify.TypedAdlBilateralReduce
import Percolator.Verify.AbstractWindDownLosingLeg
import LeanSVM.Verify.Hygiene

/-!
# Exact record-level specs for the `Trade` leg kernels (`syncLegMargins`, `debitLegRaw`, `creditLegRaw`)

Pure functional post-state models over `Market`, `PortfolioHeader` and `Leg`, each with ONE exact
refinement theorem against the compiled Core kernel. Every theorem takes only the frame, stack room and
the successful run, and pins every mutated record field (no forward-existence side conditions).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeLeg
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.AbstractLiqMode1HelpersA (creditedLeg)
open Percolator.Verify.AbstractKernelInvPfl (subU64At_sp StackStep.of_eq)

/-- Exact maintenance margin word written by `syncLegMargins` for leg `L` on market `M`. -/
def syncMm (M : Market) (L : Leg) : UInt64 := UInt64.ofNat (newMarginNat L M M.mmBps)

/-- Exact initial margin word written by `syncLegMargins` for leg `L` on market `M`. -/
def syncIm (M : Market) (L : Leg) : UInt64 := UInt64.ofNat (newMarginNat L M M.imBps)

/-- Portfolio header after `syncLegMargins` on `(M, H, L)`. -/
def syncHdr (M : Market) (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  syncH H L (syncMm M L) (syncIm M L)

/-- Leg after `syncLegMargins` on `(M, H, L)` at `cur`. -/
def syncLeg (M : Market) (H : PortfolioHeader) (L : Leg) (cur : UInt64) : Leg :=
  syncL L M.lastOracleSlot H cur (syncMm M L) (syncIm M L)

/-- The capital / locked-margin conservation facts a successful margin sync establishes. -/
def SyncLock (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  LockFacts L.lockedMm (syncMm M L) H.capital H.totalLockedMm

/-- Market after `creditLegRaw` on leg `L` (`activeLegs` increments iff the leg was flat). -/
def creditedMkt (M : Market) (L : Leg) : Market :=
  if L.side = SIDE_FLAT then { M with activeLegs := M.activeLegs + 1 } else M

/-- Leg after the raw-basis credit of `creditLegRaw` (before the margin sync). -/
def creditedRaw (M : Market) (L : Leg) (side : UInt8) (rawAdd : UInt64) : Leg :=
  if L.side = SIDE_FLAT then creditedLeg L M side rawAdd else { L with rawBasis := L.rawBasis + rawAdd }

/-- What a successful `debitLegRaw` establishes: the sync conservation facts, and a live `activeLegs`
    counter whenever the debit flattens the leg. -/
structure DebitOk (M : Market) (H : PortfolioHeader) (L : Leg) (raw : UInt64) : Prop where
  lock : SyncLock (debitedMkt M L raw) H (debitedLeg L raw)
  legs : L.rawBasis = raw → 1 ≤ M.activeLegs.toNat

/-- What a successful `creditLegRaw` establishes: the sync conservation facts and the two checked adds. -/
structure CreditOk (M : Market) (H : PortfolioHeader) (L : Leg) (side : UInt8) (raw : UInt64) : Prop where
  lock : SyncLock (creditedMkt M L) H (creditedRaw M L side raw)
  raw : L.rawBasis.toNat + raw.toNat < 2 ^ 64
  legs : L.side = SIDE_FLAT → M.activeLegs.toNat + 1 < 2 ^ 64

theorem word_eq_ofNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  rw [← h]
  exact UInt64.ofNat_toNat.symm

theorem sub_zero_iff {a b : UInt64} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (· + b) h
    simpa using e
  · intro h
    rw [h, UInt64.sub_self]

/-- Exact refinement of `syncLegMargins`: the post-state records are `syncHdr` / `syncLeg`. -/
theorem syncLegMargins_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cur : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (h : syncLegMargins m p i cur s = .ok () t) :
    Ctx s0 t d m p (legPtrAt p i) D M (syncHdr M H L) (syncLeg M H L cur) ∧ StackStep s t 40 ∧
      SyncLock M H L := by
  obtain ⟨nM, nI, hM, hI, cs, lf, -⟩ := syncLegMargins_spec pf hi cur s t c.rd c.rm c.rh c.rl room h
  have eM : nM = syncMm M L := word_eq_ofNat hM
  have eI : nI = syncIm M L := word_eq_ofNat hI
  subst eM
  subst eI
  exact ⟨c.trans cs, AbstractKernelInvPfl.syncLegMargins_stack pf hi cur s t room h, lf⟩

/-- Exact refinement of `debitLegRaw`: market, header and leg are the `debitedMkt` / `debitedLeg`
    records followed by the margin sync. -/
theorem debitLegRaw_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {raw cur : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (h : debitLegRaw m p i raw cur s = .ok () t) :
    Ctx s0 t d m p (legPtrAt p i) D (debitedMkt M L raw)
      (syncHdr (debitedMkt M L raw) H (debitedLeg L raw))
      (syncLeg (debitedMkt M L raw) H (debitedLeg L raw) cur) ∧ StackStep s t 40 ∧
      DebitOk M H L raw := by
  have f := pf.leg hi
  unfold debitLegRaw at h
  ctx_peel h
  split at h
  next hz =>
    ctx_peel h
    have cnt : 1 ≤ M.activeLegs.toNat := ro
    have full : L.rawBasis = raw := sub_zero_iff.mp (beq_iff_eq.mp hz)
    rw [sub_zero_iff.mpr full] at c
    have eL : debitedLeg L raw = { L with rawBasis := 0, side := SIDE_FLAT } := by
      simp only [debitedLeg, full, ↓reduceIte]
    have eM : debitedMkt M L raw = { M with activeLegs := M.activeLegs - 1 } := by
      simp only [debitedMkt, full, ↓reduceIte]
    refine (fun ⟨a, b, lk⟩ => ⟨a, b, ⟨lk, fun _ => cnt⟩⟩ : _ ∧ _ ∧ SyncLock _ _ _ → _) ?_
    rw [eL, eM]
    obtain ⟨cs, st, lf⟩ := syncLegMargins_exact pf hi c (StackRoom.of_sp_eq room (by
      simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
      grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp])) h
    exact ⟨cs, StackStep.of_eq (by
      simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
      grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp]) st, lf⟩
  next hz =>
    ctx_peel h
    have part : ¬ L.rawBasis = raw := fun e => hz (beq_iff_eq.mpr (sub_zero_iff.mpr e))
    have eL : debitedLeg L raw = { L with rawBasis := L.rawBasis - raw } := by
      simp only [debitedLeg, part, ↓reduceIte]
    have eM : debitedMkt M L raw = M := by
      simp only [debitedMkt, part, ↓reduceIte]
    refine (fun ⟨a, b, lk⟩ => ⟨a, b, ⟨lk, fun e => absurd e part⟩⟩ : _ ∧ _ ∧ SyncLock _ _ _ → _) ?_
    rw [eL, eM]
    obtain ⟨cs, st, lf⟩ := syncLegMargins_exact pf hi c (StackRoom.of_sp_eq room (by
      simp only [Leg.set_rawBasis] at *
      grind only [→ storeU64_sp])) h
    exact ⟨cs, StackStep.of_eq (by
      simp only [Leg.set_rawBasis] at *
      grind only [→ storeU64_sp]) st, lf⟩

/-- Exact refinement of `creditLegRaw`: market, header and leg are the `creditedMkt` / `creditedRaw`
    records followed by the margin sync. -/
theorem creditLegRaw_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {side : UInt8} {raw cur : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (h : creditLegRaw m p i side raw cur s = .ok () t) :
    Ctx s0 t d m p (legPtrAt p i) D (creditedMkt M L)
      (syncHdr (creditedMkt M L) H (creditedRaw M L side raw))
      (syncLeg (creditedMkt M L) H (creditedRaw M L side raw) cur) ∧ StackStep s t 40 ∧
      CreditOk M H L side raw := by
  have f := pf.leg hi
  unfold creditLegRaw at h
  ctx_peel h
  split at h
  next hz =>
    have flat : L.side = SIDE_FLAT := beq_iff_eq.mp hz
    bdn _ s1 hk1
    obtain ⟨r, w⟩ := Leg.read_after_set_side _ _ _ _ f.vl hk1
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have ek : s1.readU64 (m + if (side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
        (if side = SIDE_LONG then M.kLong else M.kShort) := by
      rw [← c.rm]
      by_cases e : side = SIDE_LONG
      · simp only [e, beq_self_eq_true, ↓reduceIte]
        rfl
      · simp only [e, beq_iff_eq, ↓reduceIte]
        rfl
    ctx_peel_step h
    ctx_peel_step h
    ctx_peel_step h
    have cnt : M.activeLegs.toNat + 1 < 2 ^ 64 := ro
    ctx_peel h
    rw [ek] at c
    have eL : creditedRaw M L side raw = creditedLeg L M side raw := by
      simp only [creditedRaw, flat, ↓reduceIte]
    have eM : creditedMkt M L = { M with activeLegs := M.activeLegs + 1 } := by
      simp only [creditedMkt, flat, ↓reduceIte]
    refine (fun ⟨a, b, lk, ov⟩ => ⟨a, b, ⟨lk, ov, fun _ => cnt⟩⟩ :
      _ ∧ _ ∧ SyncLock _ _ _ ∧ L.rawBasis.toNat + raw.toNat < 2 ^ 64 → _) ?_
    rw [eL, eM]
    obtain ⟨cs, st, lf⟩ := syncLegMargins_exact pf hi c (StackRoom.of_sp_eq room (by
      simp only [Leg.set_side, Leg.set_entryK, Market.add_activeLegs, Leg.add_rawBasis] at *
      grind only [→ storeU8_sp, → storeU64_sp, → kAddU64AtErr_sp])) h
    exact ⟨cs, StackStep.of_eq (by
      simp only [Leg.set_side, Leg.set_entryK, Market.add_activeLegs, Leg.add_rawBasis] at *
      grind only [→ storeU8_sp, → storeU64_sp, → kAddU64AtErr_sp]) st, lf, ro⟩
  next hz =>
    have open' : ¬ L.side = SIDE_FLAT := fun e => hz (beq_iff_eq.mpr e)
    ctx_peel h
    have eL : creditedRaw M L side raw = { L with rawBasis := L.rawBasis + raw } := by
      simp only [creditedRaw, open', ↓reduceIte]
    have eM : creditedMkt M L = M := by
      simp only [creditedMkt, open', ↓reduceIte]
    refine (fun ⟨a, b, lk, ov⟩ => ⟨a, b, ⟨lk, ov, fun e => absurd e open'⟩⟩ :
      _ ∧ _ ∧ SyncLock _ _ _ ∧ L.rawBasis.toNat + raw.toNat < 2 ^ 64 → _) ?_
    rw [eL, eM]
    obtain ⟨cs, st, lf⟩ := syncLegMargins_exact pf hi c (StackRoom.of_sp_eq room (by
      simp only [Leg.add_rawBasis] at *
      grind only [→ kAddU64AtErr_sp])) h
    exact ⟨cs, StackStep.of_eq (by
      simp only [Leg.add_rawBasis] at *
      grind only [→ kAddU64AtErr_sp]) st, lf, ro⟩

end Percolator.Verify.AbstractExactCoreSpecTradeLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeLeg."
