import Percolator.Verify.AbstractExactCoreSpecClearDeadLeg
import LeanSVM.Verify.Hygiene
/-!
# Typed effect of the closing tail of `handleClearDeadLeg` (Op 13) (Issue #171, keystone)

Splits `o13Rest` (the tail exported by `ClearRun`) into its kernel calls and gives each one a typed
record-level effect, stepped once here:

* `closeSide_exact`: `closeSingleLegSide` rewrites the market to `InvMkt.closedSide` of the pre-state,
  with the checked-subtraction guard and the "active markets keep their open interest" fact.
* `clear_tail_exact`: the flatten writes, `Market.sub_activeLegs`, and `syncLegMargins` as one `Ctx`
  from the tail's entry state, handing the final `freeLegIfEmpty` call through unchanged.
-/
namespace Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1

/-- `o13Rest` is `closeSingleLegSide` on the leg's side followed by the flatten / sync / free tail. -/
theorem o13Rest_split {m p i slot raw : UInt64} {side : UInt8} {wd : Bool} {s t : SvmState}
    (h : o13Rest m p i slot raw side wd s = .ok () t) :
    ∃ sCl, (if (side == SIDE_LONG) = true then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
        .ok () sCl ∧
      (do
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i slot
        freeLegIfEmpty p i : SolanaM Unit) sCl = .ok () t := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨hLong, h⟩ | ⟨hLong, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    exact ⟨mid, by simpa only [hLong, Bool.false_eq_true, ↓reduceIte] using close, tail⟩

/-- Stack-only `legCloseCap` step in the shape `svm_symexec` consumes. -/
theorem cap_step {rawB oi raw a : UInt64} {u v : SvmState}
    (hLo : 8 ≤ u.stackSp.toNat) (hHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hC : legCloseCap rawB oi raw u = .ok a v) :
    SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 ∧
      ∀ m', SpanValid m' Market.size → Market.read v m' = Market.read u m' := by
  have room : StackRoom u 8 := ⟨hLo, hHi⟩
  have hFr : SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 := by
    svm_symexec +split hC using [legCloseCap]
    all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
  exact ⟨hFr.1, hFr.2, fun m' vm' => Market.read_eq_of_memStackOr vm' (hFr.1.to_memStackOr hHi) fun _ _ => id⟩

/-- Stack-only `deriveAdlU64` step in the shape `svm_symexec` consumes. -/
theorem adl_step {oi r a : UInt64} {u v : SvmState} (hLo : 8 ≤ u.stackSp.toNat)
    (hHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hD : deriveAdlU64 oi r u = .ok a v) :
    SymExec.SymFrame (fun _ => False) u v ∧ StackStep u v 8 ∧ a ≤ ADL_ONE ∧
      ∀ m', SpanValid m' Market.size → Market.read v m' = Market.read u m' := by
  obtain ⟨f, st, bnd⟩ := deriveAdl_frame hLo hHi hD
  exact ⟨f, st, bnd, fun m' vm' => Market.read_eq_of_memStackOr vm' (f.to_memStackOr hHi) fun _ _ => id⟩

/-- On an active market (`isWindDown = false`) `closeSingleLegSide` leaves both open interests alone. -/
theorem closeSide_active_oi {m raw : Ptr} (vm : SpanValid m Market.size) (long : Bool) {s t : SvmState}
    (room : StackRoom s 16)
    (h : (if long = true then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw false
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw false) s =
      .ok () t) :
    (Market.read t m).oiLong = (Market.read s m).oiLong ∧ (Market.read t m).oiShort = (Market.read s m).oiShort := by
  have lo := room.1
  have hi := room.2
  cases long
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    svm_symexec +split h using [closeSingleLegSide, cap_step, adl_step]
    all_goals
      try have capRead := hlegCloseCap_2 m vm
      try have adlRead := hderiveAdlU64_2 m vm
      simp only [*, Market.set_adlShort_read m _ vm rfl, Market.set_rawBasisShort_read m _ vm rfl,
        Market.set_adlLong_read m _ vm rfl, Market.set_rawBasisLong_read m _ vm rfl]
      try dsimp only [Market.read]
      first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩

/-- Typed effect of `closeSingleLegSide`: the market becomes `closedSide` of the pre-state (new side
    open interest `oi`, new ADL factor `adl`), the subtraction did not wrap, an active market keeps
    its open interest, and nothing else is written. -/
theorem closeSide_exact {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (raw : UInt64) (wd : Bool)
    {s t : SvmState} (room : StackRoom s 16)
    (h : (if long = true then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () t) :
    ∃ oi adl : UInt64, adl ≤ ADL_ONE ∧
      Market.read t m = InvMkt.closedSide long (Market.read s m) raw oi adl ∧
      raw.toNat ≤ (if long = true then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort).toNat ∧
      (wd = false → (Market.read t m).oiLong = (Market.read s m).oiLong ∧
        (Market.read t m).oiShort = (Market.read s m).oiShort) ∧
      StackStep s t 16 ∧ Dex.read t d = Dex.read s d ∧
      PortfolioHeader.read t p = PortfolioHeader.read s p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw wd s = .ok () t := by
    cases long
    all_goals exact h
  have hSubLe : raw.toNat ≤ (s.readU64 (m + InvMkt.sRaw long)).toNat := by
    have h0 := run
    obtain ⟨_, _, hl1, h0⟩ := (bind_ok_iff ..).mp h0
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hl1
    obtain ⟨_, _, hl2, h0⟩ := (bind_ok_iff ..).mp h0
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hl2
    cases wd
    · simp only [Bool.not_false, ↓reduceIte] at h0
      obtain ⟨_, _, _, h0⟩ := (bind_ok_iff ..).mp h0
      obtain ⟨_, h0⟩ := SvmPeel.bind_require_ok h0
      obtain ⟨_, _, hsub, _⟩ := (bind_ok_iff ..).mp h0
      exact ((checkedSub64_ok_iff ..).mp hsub).1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨_, _, hsub, _⟩ := (bind_ok_iff ..).mp h0
      exact ((checkedSub64_ok_iff ..).mp hsub).1
  obtain ⟨oi, adl, bound, read, writes, step⟩ := InvMkt.closeSide_effect long pf.vm room run
  have f0 := pf.leg (i := 0) (by decide)
  refine ⟨oi, adl, bound, read, ?_, fun hw => ?_, step,
    Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes,
    PortfolioHeader.read_eq_of_structMemWrites f0.vp pf.vm Market.fieldSpans_fit
      (spansDisjoint_symm f0.mp) writes,
    fun j hj => Leg.read_eq_of_structMemWrites (pf.leg hj).vl pf.vm Market.fieldSpans_fit
      (spansDisjoint_symm (pf.leg hj).ml) writes⟩
  · cases long
    all_goals exact hSubLe
  · subst hw
    exact closeSide_active_oi pf.vm long room h

/-- Frame of `closedSide`: only the closed side's `oi` / `rawBasis` / `adl` move, and the closed
    side's raw basis drops by exactly `raw` when the subtraction did not wrap. -/
theorem closedSide_frame (long : Bool) (M : Market) (raw oi adl : UInt64)
    (hSub : raw.toNat ≤ (if long = true then M.rawBasisLong else M.rawBasisShort).toNat) :
    (InvMkt.closedSide long M raw oi adl).kLong = M.kLong ∧
    (InvMkt.closedSide long M raw oi adl).kShort = M.kShort ∧
    (InvMkt.closedSide long M raw oi adl).realizedPool = M.realizedPool ∧
    (InvMkt.closedSide long M raw oi adl).totalPosPnl = M.totalPosPnl ∧
    (InvMkt.closedSide long M raw oi adl).insFronted = M.insFronted ∧
    (InvMkt.closedSide long M raw oi adl).status = M.status ∧
    (InvMkt.closedSide long M raw oi adl).resolvedNum = M.resolvedNum ∧
    (InvMkt.closedSide long M raw oi adl).resolvedDen = M.resolvedDen ∧
    (InvMkt.closedSide long M raw oi adl).rawBasisLong.toNat =
      (if long = true then M.rawBasisLong.toNat - raw.toNat else M.rawBasisLong.toNat) ∧
    (InvMkt.closedSide long M raw oi adl).rawBasisShort.toNat =
      (if long = true then M.rawBasisShort.toNat else M.rawBasisShort.toNat - raw.toNat) := by
  cases long
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, u64_sub_toNat hSub⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, u64_sub_toNat hSub, rfl⟩

/-- Typed effect of the Op 13 tail up to (not including) `freeLegIfEmpty`: the slot is flattened,
    `activeLegs` drops by one (it was positive), and `syncLegMargins` re-caches margins for the flat
    leg. `mid` is the state the final `freeLegIfEmpty` call runs from. -/
theorem clear_tail_exact {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) :
    let M1 : Market := { Market.read s m with activeLegs := (Market.read s m).activeLegs - 1 }
    let L1 : Leg := { Leg.read s (legPtrAt p i) with side := SIDE_FLAT, rawBasis := 0 }
    let H := PortfolioHeader.read s p
    ∃ (newMm newIm : UInt64) (mid : SvmState),
      newMm.toNat = newMarginNat L1 M1 M1.mmBps ∧ newIm.toNat = newMarginNat L1 M1 M1.imBps ∧
      1 ≤ (Market.read s m).activeLegs.toNat ∧
      Ctx s mid d m p (legPtrAt p i) (Dex.read s d) M1
        { H with totalMm := (if H.totalMm ≥ L1.cachedMm then H.totalMm - L1.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L1.cachedIm then H.totalIm - L1.cachedIm else 0) + newIm,
                 capital := (lockRebal L1.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L1.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L1 with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := slot, bankruptMark := 0,
                  postOracle := (if (M1.lastOracleSlot == slot) = true then 1 else 0),
                  lockedMm := (lockRebal L1.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      freeLegIfEmpty p i mid = .ok () t := by
  intro M1 L1 H
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, mid, hs, h⟩ := (bind_ok_iff ..).mp h
  have sr : StackRoom s3 40 := by
    rwa [StackRoom, sp3, sp2, sp1]
  obtain ⟨newMm, newIm, hMm, hIm, cSync, -⟩ := syncLegMargins_spec pf hi slot s3 mid c.rd c.rm c.rh c.rl sr hs
  exact ⟨newMm, newIm, mid, hMm, hIm, ro, c.trans cSync, h⟩

end Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecClearDeadLegPost."
