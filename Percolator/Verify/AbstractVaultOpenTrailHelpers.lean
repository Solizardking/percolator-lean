import Percolator.Verify.AbstractVaultOpenTrailReloc
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Relocation Helpers (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailGeom Percolator.Verify.AbstractVaultOpenTrailAccess
open Percolator.Verify.AbstractVaultOpenTrailReloc

def minSlotLen : Nat → Nat
  | 0 => DexOff.size.toNat
  | 1 => PflOff.size.toNat
  | 3 => 165
  | 4 => 82
  | 5 => 165
  | _ => 0

section RelocHelpers
variable {s P u cs : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
  {h : GeneralOp7TrailHyps s a mkts amount} {geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg)}
  {marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs}

theorem reloc_slotSz (rel : CalleeReloc h geom marshal) {i : Nat} (hi : i < 7) :
    minSlotLen i ≤ (inv.infos[i]'(by
      have := rel.len
      omega)).dataLen.toNat := by
  have len := rel.len
  have sizes := rel.sizes
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.le_of_eq (congrArg UInt64.toNat sizes.1).symm
  · exact Nat.le_of_eq (congrArg UInt64.toNat sizes.2.1).symm
  · exact Nat.zero_le _
  · exact Nat.le_of_eq (congrArg UInt64.toNat sizes.2.2.1).symm
  · exact Nat.le_of_eq (congrArg UInt64.toNat sizes.2.2.2.1).symm
  · exact Nat.le_of_eq (congrArg UInt64.toNat sizes.2.2.2.2).symm
  · exact Nat.zero_le _

theorem reloc_bytes (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < inv.infos.length)
    (off : UInt64) (n : Nat) (fit : off.toNat + n ≤ (inv.infos[i]'hi).dataLen.toNat) :
    memReadBytes ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) n =
      memReadBytes s.mem (((WViews a mkts)[i]'(geom.lengthEq ▸ hi)).dataPtr + off) n := by
  refine bytes_eq_of_offsets fun j hj => ?_
  rw [add_ptr_nat, add_ptr_nat]
  exact rel.byte i hi (off.toNat + j) (by omega)

private theorem reloc_idx (rel : CalleeReloc h geom marshal) {i : Nat} (hi : i < 7) :
    i < (WViews a mkts).length := by
  rw [← geom.lengthEq]
  have := rel.len
  omega

theorem reloc_bFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat < minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) =
      s.mem (((WViews a mkts)[i]'(reloc_idx rel hi)).dataPtr + off) := by
  have len := rel.len
  simpa only [UInt64.ofNat_toNat] using rel.byte i (by omega) off.toNat (Nat.lt_of_lt_of_le f (reloc_slotSz rel hi))

theorem reloc_zFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 4 ≤ minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).readU32 ((calleeView u inv i).dataPtr + off) =
      s.readU32 (((WViews a mkts)[i]'(reloc_idx rel hi)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 4 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_4_eq_u32ToLeBytes] at eq
  exact u32ToLeBytes_injective eq

theorem reloc_wFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 8 ≤ minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).readU64 ((calleeView u inv i).dataPtr + off) =
      s.readU64 (((WViews a mkts)[i]'(reloc_idx rel hi)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 8 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_8_eq_u64ToLeBytes] at eq
  exact u64ToLeBytes_injective eq

theorem reloc_kFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 32 ≤ minSlotLen i := by decide) :
    readPubkey { cs with slot := P.slot } ((calleeView u inv i).dataPtr + off) =
      readPubkey s (((WViews a mkts)[i]'(reloc_idx rel hi)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 32 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_32_eq_pubkeyToBytes] at eq
  exact pubkeyToBytes_injective eq

theorem reloc_wD (rel : CalleeReloc h geom marshal) (i j : Nat) (n q : UInt64)
    (hi : i < 7 := by decide) (hj : j < 7 := by decide) (ne : i ≠ j := by decide)
    (fi : n.toNat ≤ 88 + minSlotLen i := by decide) (fj : q.toNat ≤ 88 + minSlotLen j := by decide) :
    spansDisjoint (calleeView u inv i) n (calleeView u inv j) q := by
  have len := rel.len
  have dj := rel.subDisjoint i j (by omega) (by omega) 0 n.toNat 0 q.toNat
    (by simpa using Nat.le_trans fi (Nat.add_le_add_left (reloc_slotSz rel hi) 88))
    (by simpa using Nat.le_trans fj (Nat.add_le_add_left (reloc_slotSz rel hj) 88)) (Or.inl ne)
  simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using dj

theorem reloc_dataAvoids (rel : CalleeReloc h geom marshal)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (o n p q : Nat)
    (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat) (fj : 88 + p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat)
    (sep : i ≠ j ∨ o + n ≤ 88 + p ∨ 88 + p + q ≤ o) :
    Avoids (calleeView u inv i + UInt64.ofNat o) (UInt64.ofNat n)
      (inSpan ((calleeView u inv j).dataPtr + UInt64.ofNat p) (UInt64.ofNat q)) := by
  refine Avoids.span ?_
  change spansDisjoint _ _ (calleeView u inv j + 88 + UInt64.ofNat p) _
  rw [UInt64.add_assoc, show (88 : Ptr) = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  exact rel.subDisjoint i j hi hj o n (88 + p) q fi fj sep

theorem reloc_fullDisj (rel : CalleeReloc h geom marshal) {i j : Nat}
    (hi : i < inv.infos.length) (hj : j < inv.infos.length) {sz : UInt64}
    (hsz : (inv.infos[j]'hj).dataLen = sz) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen) (calleeView u inv j) (88 + sz) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have fi : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := (rel.bounds i hi).2
      omega)
  have fj : (88 + sz).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat := by
    rw [← hsz]
    exact u64_add_toNat_noWrap (by
      have := (rel.bounds j hj).2
      omega)
  have dj := rel.subDisjoint i j hi hj 0 (88 + (inv.infos[i]'hi).dataLen).toNat 0 (88 + sz).toNat
    (by omega) (by omega) (Or.inl ne)
  simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using dj

theorem reloc_struct {α : Type} (c : TypedStructCodec α) {t : SvmState} {p q : Ptr}
    (hp : SpanValid p c.size) (hq : SpanValid q c.size)
    (eq : ∀ k, k < c.size.toNat → t.mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    c.read t p = c.read s q :=
  (c.readBytes_eq hp (ba := readByteArray s q c.size.toNat) fun k hk =>
    (byteArrayRead_readByteArray s q c.size.toNat k hk).trans (eq k hk).symm).symm.trans
    (c.readBytes_eq hq (ba := readByteArray s q c.size.toNat) fun k hk =>
      byteArrayRead_readByteArray s q c.size.toNat k hk)
end RelocHelpers

end Percolator.Verify.AbstractVaultOpenTrailHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailHelpers."
