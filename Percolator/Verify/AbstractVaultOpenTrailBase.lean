import Percolator.Verify.AbstractVaultOpenCore
import LeanSVM.Verify.Hygiene
/-! # Open-Portfolio Trail CPI Transport & Callee Structure (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailBase
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open LeanSVM.Verify.DispatchFrameTactic Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.AbstractVaultWithdrawFull Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenCore

/-- Extract byte `m < n ≤ 32` from equality of two `memReadBytes` slices. -/
theorem trail_byte_at : ∀ (n : Nat) (_hn : n ≤ 32) {m : Nat} {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64},
    m < n → memReadBytes m1 p1 n = memReadBytes m2 p2 n →
    m1 (p1 + UInt64.ofNat m) = m2 (p2 + UInt64.ofNat m)
  | 0, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, hn, 0, _, _, _, _, _, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hEq.1
  | n + 1, hn, m + 1, m1, m2, p1, p2, hm, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have ih := trail_byte_at n (by omega) (m := m) (p1 := p1 + 1) (p2 := p2 + 1) (by omega) hEq.2
    have step (p : UInt64) : p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := by
      rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm 1 m]
    rwa [step p1, step p2] at ih

/-- Extract byte-level equality from equality of two `memReadPubkey` reads. -/
theorem readPubkey_byte_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h : memReadPubkey m1 p1 = memReadPubkey m2 p2) {k : Nat} (hk : k < 32) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) :=
  trail_byte_at 32 (by decide) hk (by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, h])

/-- The actual serialized account at index `k` of an arbitrary resolved CPI. -/
abbrev calleeView (u : SvmState) (inv : CpiInvocation) (k : Nat) : AccountView :=
  accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k

abbrev calleeIx (u : SvmState) (inv : CpiInvocation) : LeanSVM.ByteSlice :=
  ⟨afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8, inv.dataLen⟩

abbrev calleeProgram (u : SvmState) (inv : CpiInvocation) : Ptr :=
  (calleeIx u inv).ptr + inv.dataLen

abbrev calleeMarkets (u : SvmState) (inv : CpiInvocation) : List AccountView :=
  (List.range (inv.infos.length - 7)).map (fun k => calleeView u inv (7 + k))

abbrev coreOp7Writes (u : SvmState) (inv : CpiInvocation) (x : Ptr) : Prop :=
  inSpan ((calleeView u inv 1).dataPtr + PflOff.capital) 8 x ∨
    inSpan ((calleeView u inv 0).dataPtr + DexOff.totalCapital) 8 x ∨
    inSpan ((calleeView u inv 0).dataPtr + DexOff.vaultBalance) 8 x ∨
    transferBalanceWrites (calleeView u inv 5) (calleeView u inv 3) x

/-- Read-level transport geometry for a resolved `7 + k` invocation. No callee execution is assumed. -/
structure TrailCpiTransport (u : SvmState) (inv : CpiInvocation) (views : List AccountView)
    (program : Pubkey) : Prop where
  target : isProgInv program u.mem inv
  resolve : resolveCpiInfos u.mem inv = some inv.infos
  unique : (inv.infos.map (cpiInfoKey u.mem)).Nodup
  count : inv.infos.length ≤ 15
  ixLen : inv.dataLen = 9
  lengthEq : inv.infos.length = views.length
  shape : ∀ i (hi : i < inv.infos.length), InfoSlotShape (inv.infos[i]'hi) (views[i]'(by omega))
  disjoint : ∀ i j (hi : i < inv.infos.length) (hj : j < inv.infos.length), i ≠ j →
    ((views[i]'(by omega)).toNat + 88 + (inv.infos[i]'hi).dataLen.toNat ≤ (views[j]'(by omega)).toNat ∨
      (views[j]'(by omega)).toNat + 88 + (inv.infos[j]'hj).dataLen.toNat ≤ (views[i]'(by omega)).toNat) ∧
    ((inv.infos[i]'hi).infoPtr.toNat + 24 ≤ (inv.infos[j]'hj).infoPtr.toNat ∨
      (inv.infos[j]'hj).infoPtr.toNat + 24 ≤ (inv.infos[i]'hi).infoPtr.toNat)
  originalLength : ∀ i (hi : i < inv.infos.length),
    (inv.infos[i]'hi).dataLen = memReadU64 u.mem ((inv.infos[i]'hi).lamportsPtr + 8) ∧
    (inv.infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN

theorem TrailCpiTransport.specs {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program) :
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
  unfold cpiCalleeAccSpecs
  rw [h.resolve]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos h.unique

theorem TrailCpiTransport.nondup {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (i : Fin inv.infos.length) :
    ((cpiCalleeAccSpecs u.mem inv)[i.val]'(by
      rw [cpiCalleeAccSpecs_length h.resolve]
      exact i.isLt)).isDup = false := by
  simp only [h.specs, List.getElem_map]
  rfl

theorem TrailCpiTransport.geom {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program) :
    CpiCommitAuto.CpiSlotsGeom inv.infos views :=
  ⟨h.lengthEq, fun j hj =>
    let s := h.shape j hj
    ⟨s.keyEq, s.ownEq, s.lamEq, s.dataEq, s.infoHi, s.accLo, s.accNW⟩,
    h.disjoint⟩

/-- Read back any writable data word, independently of the number of trailing markets. -/
theorem TrailCpiTransport.committed_word {u cs t : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (_marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (i : Nat) (hi : i < inv.infos.length) (writable : cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true)
    (off : UInt64) (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem inv t) ((views[i]'(h.lengthEq ▸ hi)).dataPtr + off) =
      t.readU64 ((calleeView u inv i).dataPtr + off) := by
  rw [← (h.shape i hi).dataEq]
  exact CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 h.resolve h.unique h.geom hi writable fit

/-- Initial callee data words are the exact words supplied to the marshaler. -/
theorem TrailCpiTransport.initial_word {u cs : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
    (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
    cs.readU64 ((calleeView u inv i).dataPtr + off) =
      memReadU64 u.mem ((views[i]'(h.lengthEq ▸ hi)).dataPtr + off) := by
  have sh := h.shape i hi
  have dp := dataPtr_toNat_of_lt (a := views[i]'(h.lengthEq ▸ hi)) (by
    have := sh.accNW
    omega)
  have nw : (inv.infos[i]'hi).dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
    rw [sh.dataEq, dp]
    have := sh.accNW
    omega
  simpa only [UInt64.ofNat_toNat, sh.dataEq] using
    marshalCpiCalleeState_data_u64 marshal h.resolve hi (h.nondup ⟨i, hi⟩) fit nw

private theorem trail_totalAccsBytes_map_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo)
    (hLenMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha := UInt64.le_iff_toNat_le.mp (hLenMax a List.mem_cons_self)
    have : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hDsz : a.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by omega
    have hStr := accStride_bounds a.dataLen hDsz
    have hRec := ih fun x hx => hLenMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hDsz) (hRec.2 x)⟩
    simp only [List.map_cons, List.length_cons, Nat.succ_mul]
    change (cpiCalleeAccSpec mem inv a).stride.toNat + totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) ≤ _
    change (a.dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat + _ ≤ _
    omega

/-- Marshaling existence for every resolved `7 + k` account invocation with `k ≤ 8`. -/
theorem TrailCpiTransport.marshal_exists {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (h : TrailCpiTransport u inv views program) :
    ∃ cs, marshalCpiCalleeState program u.mem inv = some cs := by
  have maxLen : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hmem =>
    let ⟨i, hlt, e⟩ := List.mem_iff_getElem.mp hmem
    e ▸ (h.originalLength i hlt).2
  obtain ⟨total, small⟩ := trail_totalAccsBytes_map_le (mem := u.mem) (inv := inv) inv.infos maxLen
  have bounds : CpiCalleeMarshalBounds u.mem inv := by
    unfold CpiCalleeMarshalBounds
    rw [h.resolve, h.specs, h.ixLen]
    have := h.count
    have : ACC_MEM_LO.toNat = 17179869184 := rfl
    refine ⟨by omega, small, by
      change ACC_MEM_LO.toNat + 8 + totalAccsBytes (inv.infos.map (cpiCalleeAccSpec u.mem inv)) + 8 + 9 + 32 < 2 ^ 64
      omega⟩
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem inv).mpr bounds]
  exact ⟨_, rfl⟩

/-- Callee read facts required by the compiled open Op 7 theorem, plus header separation. -/
structure OpenOp7CalleeFacts (u : SvmState) (inv : CpiInvocation) (amount : UInt64)
    (cs : SvmState) : Prop where
  collateral : CoreCollateralHyps cs ACC_MEM_LO
    (calleeView u inv 0) (calleeView u inv 1) (calleeView u inv 2) (calleeView u inv 3)
    (calleeView u inv 4) (calleeView u inv 5) (calleeView u inv 6)
    (calleeView u inv 7) (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount
  parsed : Input.parseIxOnly ACC_MEM_LO cs =
    .ok (UInt64.ofNat inv.infos.length, calleeView u inv 0, calleeIx u inv, calleeProgram u inv) cs
  opcode : cs.readU8 (calleeIx u inv).ptr = IxOp.withdrawCollateral
  fresh : OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
    (UInt64.ofNat (inv.infos.length - 7)) cs.slot (calleeMarkets u inv) cs
  room : StackRoom cs 1024
  five : 5 * (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.totalIm)).toNat ≤
    (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.capital)).toNat - amount.toNat +
      (cs.readU64 ((calleeView u inv 1).dataPtr + PflOff.totalLockedMm)).toNat
  headerMem : ∀ i, i < inv.infos.length → inAccMem (calleeView u inv i) 88
  headerClear : ∀ i, i < inv.infos.length → Avoids (calleeView u inv i) 88 (coreOp7Writes u inv)

/-- Propagate the transaction Clock slot into the exact compiled Core dispatcher. -/
def coreDispatchAtSlot (slot : UInt64) : SvmProgram :=
  fun input s => Core.dispatch input { s with slot := slot }

end Percolator.Verify.AbstractVaultOpenTrailBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailBase."
