import Percolator.Verify.AbstractVaultOpenTrailHelpers
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Freshness Transport (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailFresh
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailGeom Percolator.Verify.AbstractVaultOpenTrailCodec
open Percolator.Verify.AbstractVaultOpenTrailAccess Percolator.Verify.AbstractVaultOpenTrailReloc
open Percolator.Verify.AbstractVaultOpenTrailHelpers

private theorem callee_trailCursors {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {t : SvmState}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (hmem : t.mem = raw.mem) (n k : Nat) (fit : k + n ≤ inv.infos.length) :
    TrailCursors (calleeView u inv k) ((List.range n).map (fun i => calleeView u inv (k + i))) t := by
  have valid := validSerializedInput_of_mem_eq (s1 := raw) (s2 := t) (by rw [hmem])
    (marshalCpiCalleeState_valid_input marshal)
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def]
      have run := valid.nextCursor_at (k := k) (by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        omega)
      rw [nextCursor_ok_iff] at run
      refine ⟨rfl, (nextCursor_ok_iff ..).mpr ⟨rfl, run.2⟩, ?_⟩
      simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, Nat.add_zero, Nat.add_succ, Nat.succ_add] using ih (k + 1) (by omega)

/-- Caller freshness survives the vault prefix and positional callee serialization. -/
theorem callee_fresh_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {call : CpiCallArgs}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (wire : CpiInvokeSpec P u call a.percProg ix entries (WViews a mkts))
    (geom : TrailCpiTransport u (call.inv u) (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem (call.inv u) = some cs) :
    let inv := call.inv u
    OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) { cs with slot := P.slot }.slot
      (calleeMarkets u inv) { cs with slot := P.slot } := by
  let inv := call.inv u
  let t := { cs with slot := P.slot }
  have rel := calleeReloc_of_general h frame step wire geom marshal
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change CalleeReloc h geom marshal at rel
  change OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
    (UInt64.ofNat (inv.infos.length - 7)) t.slot (calleeMarkets u inv) t
  have len := rel.len
  have bounded : mkts.length < 2 ^ 64 := Nat.lt_of_le_of_lt h.eight (by decide)
  have slot : P.slot = s.slot := by
    obtain ⟨m, stk, rfl⟩ := plain
    rfl
  have atMkt (i : Nat) (hi : i < mkts.length) :
      (WViews a mkts)[7 + i]'(by
        simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
        omega) = mkts[i] := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
      Nat.add_comm 7 i, Nat.add_succ, Nat.add_zero, List.getElem_cons_succ]
  have pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size := by
    simpa only [h.portfolioLength] using rel.dataSpan a.vaultPfl (by simp [WViews, vtViewsTrail])
  have legOff (p j : Ptr) : Core.Kernels.legPtrAt p j = p + UInt64.ofNat (144 + j.toNat * 104) := by
    simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size,
      UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]
  have legFit (j : UInt64) (hj : j.toNat < 8) :
      (UInt64.ofNat (144 + j.toNat * 104)).toNat + Leg.size.toNat ≤ PflOff.size.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change 144 + j.toNat * 104 + 104 ≤ 976
    omega
  have cpSpan : SpanValid (calleeView u inv 1).dataPtr PflOff.size := by
    simpa only [rel.sizes.2.1] using rel.calleeSpan 1 (by omega)
  have legRead (j : UInt64) (hj : j.toNat < 8) :
      Leg.read t (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j) =
        Leg.read s (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) := by
    have cpLeg : SpanValid (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j) Leg.size := by
      rw [legOff]
      exact cpSpan.subspan (legFit j hj)
    have pflLeg : SpanValid (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) Leg.size := by
      rw [legOff]
      exact pflSpan.subspan (legFit j hj)
    refine reloc_struct (svm_codec Leg) cpLeg pflLeg fun k hk => ?_
    rw [legOff, legOff, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    simpa [WViews, vtViewsTrail] using rel.byte 1 (by omega) (144 + j.toNat * 104 + k) (by
      rw [rel.sizes.2.1]
      change 144 + j.toNat * 104 + k < 976
      change k < 104 at hk
      omega)
  have mktLen (i : Nat) (hi : i < mkts.length) : (inv.infos[7 + i]'(by omega)).dataLen = Market.size := by
    rw [rel.infoLen, atMkt i hi]
    exact h.marketLengths _ (List.getElem_mem hi)
  have marketRead (i : Nat) (hi : i < mkts.length) :
      Market.read t (calleeView u inv (7 + i)).dataPtr = Market.read s mkts[i].dataPtr := by
    have cmSpan : SpanValid (calleeView u inv (7 + i)).dataPtr Market.size := by
      simpa only [mktLen i hi] using rel.calleeSpan (7 + i) (by omega)
    have hm := List.getElem_mem hi
    have smSpan : SpanValid mkts[i].dataPtr Market.size := by
      simpa only [h.marketLengths _ hm] using rel.dataSpan mkts[i] (by simp [WViews, vtViewsTrail, hm])
    refine reloc_struct (svm_codec Market) cmSpan smSpan fun k hk => ?_
    simpa only [atMkt i hi] using rel.byte (7 + i) (by omega) k (by rwa [mktLen i hi])
  have members (m : AccountView) (hm : m ∈ calleeMarkets u inv) :
      ∃ i, ∃ hi : i < mkts.length, m = calleeView u inv (7 + i) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have bound := List.mem_range.mp hi
    exact ⟨i, by omega, rfl⟩
  refine ⟨?_, ?_, callee_trailCursors geom marshal (t := t) rfl (inv.infos.length - 7) 7 (by omega),
      ?_, ?_, ?_, rel.programSpan, ?_, ?_, ?_⟩
  · apply UInt64.lt_iff_toNat_lt.mpr
    change 0 < (UInt64.ofNat (inv.infos.length - 7)).toNat
    rw [len, Nat.add_sub_cancel_left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact h.nonempty
  · change (UInt64.ofNat (inv.infos.length - 7)).toNat = (calleeMarkets u inv).length
    simp only [calleeMarkets, List.length_map, List.length_range, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    exact ⟨(rel.bounds (7 + i) (by omega)).1, by
      have := (rel.bounds (7 + i) (by omega)).2
      omega⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    simpa only [mktLen i hi] using rel.calleeSpan (7 + i) (by omega)
  · intro j hj
    rw [legOff]
    exact cpSpan.subspan (legFit j hj)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    exact (callee_header_of_transport geom marshal (7 + i) (by omega)).1
  · intro x hx y hy eq
    obtain ⟨i, hi, rfl⟩ := members x hx
    obtain ⟨j, hj, rfl⟩ := members y hy
    rw [(rel.header (7 + i) (by omega)).1, atMkt i hi, (rel.header (7 + j) (by omega)).1, atMkt j hj] at eq
    have viewsLen := geom.lengthEq
    have same : 7 + i = 7 + j := h.serialized.unique.eq_of_getElem_eq
      (by
        simp only [List.length_map]
        omega)
      (by
        simp only [List.length_map]
        omega)
      (by simpa only [List.getElem_map, atMkt i hi, atMkt j hj] using eq)
    exact congrArg (calleeView u inv) same
  · intro j hj
    dsimp only [OpenLegFacts]
    rw [legRead j hj]
    rcases h.fresh j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
    · exact Or.inl inactive
    · exact Or.inr (Or.inl flat)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hhi := rel.header (7 + i) (by omega)
      refine Or.inr (Or.inr ⟨calleeView u inv (7 + i),
        List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, ?_,
        hhi.1.trans (by simpa only [atMkt i hi] using key), ?_,
        hhi.2.2.trans (by simpa only [atMkt i hi] using sz), ?_⟩)
      · intro zero
        have span := rel.bounds (7 + i) (by omega)
        rw [zero] at span
        exact (by decide : ¬ STACK_MEM_HI.toNat ≤ (0 : UInt64).toNat) span.1
      · rw [rel.programKey]
        exact hhi.2.1.trans (by simpa only [atMkt i hi, accKey, AccountView.keyPtr] using own)
      · simpa only [marketRead i hi, show t.slot = s.slot from slot] using And.intro mag rest

end Percolator.Verify.AbstractVaultOpenTrailFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailFresh."
