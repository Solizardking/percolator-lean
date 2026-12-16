import Percolator.Verify.AbstractVaultOpenTrailAccess
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Relocation Package (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailReloc
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailGeom Percolator.Verify.AbstractVaultOpenTrailCodec
open Percolator.Verify.AbstractVaultOpenTrailAccess

/-- Callee relocation package for a resolved `7 + k` CPI invocation. -/
structure CalleeReloc {s P u cs : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} {inv : CpiInvocation} (h : GeneralOp7TrailHyps s a mkts amount)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs) : Prop where
  len : inv.infos.length = 7 + mkts.length
  hdr : ∀ v ∈ a.percProg :: WViews a mkts, HdrEq s P v
  header : ∀ i (hi : i < inv.infos.length),
    accKey { cs with slot := P.slot } (calleeView u inv i) = accKey s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) ∧
    accOwner { cs with slot := P.slot } (calleeView u inv i) = accOwner s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) ∧
    ({ cs with slot := P.slot } : SvmState).readU64 (calleeView u inv i + ABI.accDataLenOffset) =
      s.readU64 ((WViews a mkts)[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset)
  infoLen : ∀ i (hi : i < inv.infos.length),
    (inv.infos[i]'hi).dataLen = s.readU64 ((WViews a mkts)[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset)
  sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧ (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
    (inv.infos[3]'(by omega)).dataLen = 165 ∧ (inv.infos[4]'(by omega)).dataLen = 82 ∧
    (inv.infos[5]'(by omega)).dataLen = 165
  byte : ∀ i (hi : i < inv.infos.length) (off : Nat), off < (inv.infos[i]'hi).dataLen.toNat →
    ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
      s.mem (((WViews a mkts)[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off)
  bounds : ∀ i (hi : i < inv.infos.length), inAccMem (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen.toNat)
  subDisjoint : ∀ i j (hi : i < inv.infos.length) (hj : j < inv.infos.length) (o n p q : Nat),
    o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat → p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat →
    (i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) →
    spansDisjoint (calleeView u inv i + UInt64.ofNat o) (UInt64.ofNat n)
      (calleeView u inv j + UInt64.ofNat p) (UInt64.ofNat q)
  programSpan : inAccMem (calleeProgram u inv) 32
  programKey : readPubkey { cs with slot := P.slot } (calleeProgram u inv) = accKey s a.percProg
  dataSpan : ∀ v ∈ WViews a mkts, SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset))
  calleeSpan : ∀ i (hi : i < inv.infos.length), SpanValid (calleeView u inv i).dataPtr (inv.infos[i]'hi).dataLen

theorem calleeReloc_of_general {s P u cs : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (step : StackStep s P 592)
    (wire : CpiInvokeSpec P u call a.percProg ix entries (WViews a mkts))
    (geom : TrailCpiTransport u (call.inv u) (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem (call.inv u) = some cs) :
    CalleeReloc h geom marshal := by
  let inv := call.inv u
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let vs := WViews a mkts
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: vs) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have mem (i : Nat) (hi : i < inv.infos.length) : vs[i]'(geom.lengthEq ▸ hi) ∈ vs := List.getElem_mem _
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (cv i) = accKey s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      accOwner t (cv i) = accOwner s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      t.readU64 (cv i + ABI.accDataLenOffset) = s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) := by
    obtain ⟨k, o, sz⟩ := callee_header_from_caller wire geom marshal h.serialized.headers stack i hi
    have hh := hdr _ (List.mem_cons_of_mem _ (mem i hi))
    exact ⟨k.trans hh.key, o.trans hh.owner, sz.trans hh.dataLen⟩
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) :=
    (callee_header_of_transport geom marshal i hi).2.2.2.symm.trans (header i hi).2.2
  have sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧ (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
      (inv.infos[3]'(by omega)).dataLen = 165 ∧ (inv.infos[4]'(by omega)).dataLen = 82 ∧
      (inv.infos[5]'(by omega)).dataLen = 165 := by
    simp only [infoLen, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨h.dexLength, h.portfolioLength, h.spl.destSz, h.spl.mintSz, h.spl.vaultSz⟩
  have dSpan (v : AccountView) (hv : v ∈ vs) : SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) := by
    have hd := h.serialized.headers v hv
    have bd := h.serialized.bounds v hv
    have dp := dataPtr_toNat_of_lt (a := v) (by
      have := hd.2
      omega)
    exact ⟨by
      have := hd.1
      omega, by omega⟩
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat) (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((cv i).dataPtr + UInt64.ofNat off) =
        s.mem ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := by
    have viSpan : SpanValid (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen :=
      infoLen i hi ▸ dSpan _ (mem i hi)
    have unch := frame.accMemUnchanged viSpan (by
      change Avoids (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen (Wall a)
      rw [infoLen]
      exact h.dataClear _ (mem i hi))
    have offNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (Nat.lt_trans fit (UInt64.toNat_lt _))
    have hsp := viSpan.2
    have nw : ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off).toNat =
        (vs[i]'(geom.lengthEq ▸ hi)).dataPtr.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
    have hIn : inSpan (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen
        ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := ⟨by omega, by omega⟩
    exact (initial_byte_from_caller wire stack geom marshal i hi off fit).trans (unch _ hIn).symm
  have bounds (i : Nat) (hi : i < inv.infos.length) : inAccMem (cv i) (88 + (inv.infos[i]'hi).dataLen.toNat) :=
    calleeView_inAccMem geom marshal i hi
  have fullNat (i : Nat) (hi : i < inv.infos.length) :
      (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
    have := (bounds i hi).2
    exact u64_add_toNat_noWrap (by
      change (88 : UInt64).toNat + _ < 2 ^ 64
      omega)
  have subDisjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
      (o n p q : Nat) (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
      (fj : p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat) (sep : i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) :
      spansDisjoint (cv i + UInt64.ofNat o) (UInt64.ofNat n) (cv j + UInt64.ofNat p) (UInt64.ofNat q) := by
    have bi := (bounds i hi).2
    have bj := (bounds j hj).2
    have addr (k : Nat) (hk : k < inv.infos.length) (off : Nat) (ft : off ≤ 88 + (inv.infos[k]'hk).dataLen.toNat) :
        (cv k + UInt64.ofNat off).toNat = (cv k).toNat + off := by
      have := (bounds k hk).2
      exact u64_add_ofNat_toNat_noWrap (by omega)
    have nn : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have qn : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold spansDisjoint
    rw [addr i hi o (by omega), addr j hj p (by omega), nn, qn]
    by_cases eq : i = j
    · subst j
      rcases sep with ne | left | right
      · exact False.elim (ne rfl)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have dj := callee_disjoint (inv := inv) geom marshal i j hi hj eq
      unfold spansDisjoint at dj
      rw [fullNat i hi, fullNat j hj] at dj
      dsimp only [cv]
      rcases dj with left | right
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have programSpan : inAccMem (calleeProgram u inv) 32 := by
    have valid : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) inv.dataLen :=
      marshalCpiCalleeState_valid_input marshal
    have after := valid.accPtr_toNat (Nat.le_refl _)
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) at after
    have nw := valid.noWrap
    have lt1 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      change _ + 8 < 2 ^ 64
      omega
    have add8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
      rw [u64_add_toNat_noWrap lt1, after]
      rfl
    have lt2 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat + inv.dataLen.toNat < 2 ^ 64 := by
      rw [add8]
      omega
    have ptr : (calleeProgram u inv).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen.toNat := by
      change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen).toNat = _
      rw [u64_add_toNat_noWrap lt2, add8]
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    change STACK_MEM_HI.toNat ≤ (calleeProgram u inv).toNat ∧ _
    exact ⟨by omega, by omega⟩
  have cSpan (i : Nat) (hi : i < inv.infos.length) : SpanValid (cv i).dataPtr (inv.infos[i]'hi).dataLen :=
    (inAccMem_sub (off := 88) (bounds i hi) (by
      change 88 + _ ≤ _
      omega)).spanValid (Nat.le_refl _)
  exact ⟨len, hdr, header, infoLen, sizes, byte, bounds, subDisjoint, programSpan,
    (marshalCpiCalleeState_progId (innerCpi := defaultCpiHandler) marshal).trans (hdr a.percProg (by simp)).key,
    dSpan, cSpan⟩

end Percolator.Verify.AbstractVaultOpenTrailReloc

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailReloc."
