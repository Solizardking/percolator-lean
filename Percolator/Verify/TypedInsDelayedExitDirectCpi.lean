import Percolator.Verify.TypedInsDelayedExitDirectReadback
import LeanSVM.Verify.Hygiene

/-!
# Committed-Mode Post-CPI Helpers & Byte Writeback (Issue #148)

Provides `u64Byte_memReadU64`, `readU64_kept_of_prop`, `owner_kept_of_prop`, and
`committed_view_u8` for `.committed`-mode post-CPI readback after
`InsuranceModule.handleWithdraw` forwards to compiled `Core.dispatch` Op 9.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectCpi

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectReadback

theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : UInt64) (j : Nat) (hj : j < 8) :
    u64Byte (memReadU64 m p) j = m (p + UInt64.ofNat j) := by
  have hB : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
      let w := ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)).toUInt64 |||
        ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) |||
        (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      u64Byte w 0 = b0 ∧ u64Byte w 1 = b1 ∧ u64Byte w 2 = b2 ∧ u64Byte w 3 = b3 ∧
      u64Byte w 4 = b4 ∧ u64Byte w 5 = b5 ∧ u64Byte w 6 = b6 ∧ u64Byte w 7 = b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    dsimp only [u64Byte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply UInt8.eq_of_toBitVec_eq
      ext i hi
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  have hEq := hB (m p) (m (p + 1)) (m (p + 2)) (m (p + 3))
    (m (p + 4)) (m (p + 4 + 1)) (m (p + 4 + 2)) (m (p + 4 + 3))
  have hA5 : p + 4 + 1 = p + UInt64.ofNat 5 := by
    rw [UInt64.add_assoc]
    rfl
  have hA6 : p + 4 + 2 = p + UInt64.ofNat 6 := by
    rw [UInt64.add_assoc]
    rfl
  have hA7 : p + 4 + 3 = p + UInt64.ofNat 7 := by
    rw [UInt64.add_assoc]
    rfl
  unfold memReadU64 memReadU32
  match j, hj with
  | 0, _ => simpa [UInt64.add_zero] using hEq.1
  | 1, _ => exact hEq.2.1
  | 2, _ => exact hEq.2.2.1
  | 3, _ => exact hEq.2.2.2.1
  | 4, _ => exact hEq.2.2.2.2.1
  | 5, _ =>
    rw [← hA5]
    exact hEq.2.2.2.2.2.1
  | 6, _ =>
    rw [← hA6]
    exact hEq.2.2.2.2.2.2.1
  | 7, _ =>
    rw [← hA7]
    exact hEq.2.2.2.2.2.2.2

theorem readU64_kept_of_prop {P u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    (spec : CpiForwardSpec P u t call program ix entries views reserve) {p : Ptr}
    (hAbove : P.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hProp : memReadU64 (proposal call u) p = memReadU64 u.mem p) :
    t.readU64 p = P.readU64 p := by
  refine readU64_eq_of_memEqRange hNW fun x hx => ?_
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  let j := x.toNat - p.toNat
  have hj : j < 8 := by omega
  have hxj : x = p + UInt64.ofNat j := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega)
  have hPx : proposal call u x = u.mem x := by
    rw [hxj, ← u64Byte_memReadU64 (proposal call u) p j hj,
      ← u64Byte_memReadU64 u.mem p j hj, hProp]
  rw [spec.ok.writeback x, hPx]
  simp only [ite_self]
  exact spec.wire.above x (by omega)

theorem owner_kept_of_prop {P u t : SvmState} {call : CpiCallArgs} {program v : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    (spec : CpiForwardSpec P u t call program ix entries views reserve)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMV : inAccMem v 88)
    (hProp : ∀ k : Nat, k < 32 → proposal call u (AccountView.ownerPtr v + UInt64.ofNat k) =
      u.mem (AccountView.ownerPtr v + UInt64.ofNat k)) :
    accOwner t v = accOwner P v := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hO : (AccountView.ownerPtr v).toNat = v.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by
      have := hMV.2
      omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine readPubkey_eq_of_memEqRange (by
    have := hMV.2
    omega) fun x hx => ?_
  unfold inSpan at hx
  let k := x.toNat - (AccountView.ownerPtr v).toNat
  have hk : k < 32 := by omega
  have hxk : x = AccountView.ownerPtr v + UInt64.ofNat k := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by
      have := hMV.2
      omega)]
    omega)
  rw [spec.ok.writeback x, hxk, hProp k hk]
  simp only [ite_self]
  rw [← hxk]
  exact spec.wire.above x (by
    have := hMV.1
    omega)

/-- Committed post-call byte on a resolved writable view (any owner) equals the callee's proposal. -/
theorem committed_view_u8 {s u t : SvmState} {call : CpiCallArgs} {program b : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat}
    {w sg : UInt8} {infoPtr : Ptr} {off : Nat}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (com : cpiModeOf u (call.inv u) = .committed)
    (lenMax : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : off < (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.mem (b.dataPtr + UInt64.ofNat off) = proposal call u (b.dataPtr + UInt64.ofNat off) := by
  have idxDec : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
      some (expectedCpiMeta b w sg) := by rw [spec.wire.metas, idx]
  obtain ⟨info, hFound, rights⟩ := resolveMeta spec.ok.privileges idxDec
  have lk := spec.wire.lookup_window hi wb windows idx
  rw [found, hFound] at lk
  obtain rfl := Option.some.inj lk
  rw [spec.ok.writeback (b.dataPtr + UInt64.ofNat off)]
  have hAdd : cpiAddrWritable u.mem (proposal call u) (call.inv u) (b.dataPtr + UInt64.ofNat off)
      (cpiModeOf u (call.inv u)) = true := by
    rw [com]
    have hl : (expectedCpiInfo s infoPtr b).dataLen = s.readU64 (b + ABI.accDataLenOffset) := rfl
    have hd : (expectedCpiInfo s infoPtr b).dataPtr = b.dataPtr := rfl
    refine CpiCommitted.committed_addr_writable rights.member
      (rights.writeAllowed (bne_iff_ne.mpr wnz)) (hl ▸ lenMax) ?_
    have hSub : b.dataPtr + UInt64.ofNat off - b.dataPtr = UInt64.ofNat off := by
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm b.dataPtr.toBitVec,
        BitVec.add_sub_cancel]
    have hNW : off < UInt64.size := Nat.lt_trans fit (UInt64.toNat_lt _)
    rw [hd, hSub, hl]
    exact UInt64.lt_iff_toNat_lt.mpr ((UInt64.toNat_ofNat_of_lt hNW).symm ▸ fit)
  simp only [hAdd, ite_true]

#print axioms u64Byte_memReadU64
#print axioms readU64_kept_of_prop
#print axioms owner_kept_of_prop
#print axioms committed_view_u8

end Percolator.Verify.TypedInsDelayedExitDirectCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectCpi."
