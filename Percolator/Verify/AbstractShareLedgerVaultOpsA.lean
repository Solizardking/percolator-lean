import Percolator.Verify.AbstractShareLedgerVaultG
/-!
Original-slot CPI capacities and counter frames for vault takeover liquidation.
Entry serialization fixes slot geometry independently of subsequent data lengths.
The original-capacity contract is inhabited by the builtin callbacks. Direct CPI
writeback preserves this capacity invariant, frames read-only slots, and protects
caller-owned slots except for creditable lamports. Sequential calls and the final
counter frame reuse the original geometry without reparsing a changed layout.
The compiled takeover handler-to-commit refinement and unified non-liquidity
preservation theorem remain outstanding.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
/-- Immutable transaction slot geometry. Current lengths do not determine slot addresses. -/
structure OriginalSlotLayout (ι : Type) where
  slotPtr : ι → Ptr
  origLen : ι → Nat
  above : ∀ i, STACK_MEM_HI.toNat ≤ (slotPtr i).toNat
  fits : ∀ i, (slotPtr i).toNat + 88 + origLen i + 10240 < 2 ^ 64
  disjoint : ∀ i j, i ≠ j →
    (slotPtr i).toNat + 88 + origLen i + 10240 ≤ (slotPtr j).toNat ∨
    (slotPtr j).toNat + 88 + origLen j + 10240 ≤ (slotPtr i).toNat
namespace OriginalSlotLayout
variable {ι : Type} (L : OriginalSlotLayout ι)
def keyPtr (i : ι) : Ptr := AccountView.keyPtr (L.slotPtr i)
def ownerPtr (i : ι) : Ptr := AccountView.ownerPtr (L.slotPtr i)
def lamportsPtr (i : ι) : Ptr := L.slotPtr i + ABI.accLamportsOffset
def dataPtr (i : ι) : Ptr := AccountView.dataPtr (L.slotPtr i)
def capacity (i : ι) : Nat := L.origLen i + 10240
def inWindow (i : ι) (x : Ptr) : Prop :=
  (L.slotPtr i).toNat ≤ x.toNat ∧ x.toNat < (L.slotPtr i).toNat + 88 + L.capacity i
/-- The changing part of the original-slot invariant permits both shrink and growth. -/
def Capacity (s : SvmState) : Prop :=
  ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat ≤ L.capacity i
/-- CPI account pointers refer to an original slot, with the info header on the stack. -/
def Binds (info : CpiAccountInfo) (i : ι) : Prop :=
  info.keyPtr = L.keyPtr i ∧ info.ownerPtr = L.ownerPtr i ∧
  info.lamportsPtr = L.lamportsPtr i ∧ info.dataPtr = L.dataPtr i ∧
  (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
theorem dataPtr_toNat (i : ι) : (L.dataPtr i).toNat = (L.slotPtr i).toNat + 88 :=
  dataPtr_toNat_of_lt (by
    have := L.fits i
    omega)
theorem ownerPtr_toNat (i : ι) : (L.ownerPtr i).toNat = (L.slotPtr i).toNat + 40 :=
  u64_add_toNat_noWrap (by
    have := L.fits i
    change (L.slotPtr i).toNat + 40 < 2 ^ 64
    omega)
theorem lamportsPtr_toNat (i : ι) : (L.lamportsPtr i).toNat = (L.slotPtr i).toNat + 72 :=
  u64_add_toNat_noWrap (by
    have := L.fits i
    change (L.slotPtr i).toNat + 72 < 2 ^ 64
    omega)
theorem lengthPtr_toNat (i : ι) : (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 := by
  rw [u64_add_toNat_noWrap (by
    rw [L.lamportsPtr_toNat]
    have := L.fits i
    change (L.slotPtr i).toNat + 72 + 8 < 2 ^ 64
    omega)]
  rw [L.lamportsPtr_toNat]
  rfl
theorem window_disjoint {i j : ι} (different : i ≠ j) {x : Ptr}
    (hi : L.inWindow i x) : ¬ L.inWindow j x := by
  have := L.disjoint i j different
  unfold inWindow capacity at hi ⊢
  omega
end OriginalSlotLayout
/-- Only canonical, nonduplicate serialized slots have independent reserved windows. -/
def OriginalSlotIndex (accs : List SerializedAccSpec) :=
  {i : Fin accs.length // accs[i.val].isDup = false}
private theorem serialized_original_slot_facts {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s input accs ixLen) (i : OriginalSlotIndex accs) :
    STACK_MEM_HI.toNat ≤ (accPtr input accs i.val.val).toNat ∧
    (accPtr input accs i.val.val).toNat + 88 + accs[i.val.val].dataLen.toNat + 10240 < 2 ^ 64 ∧
    88 + accs[i.val.val].dataLen.toNat + 10240 ≤ accs[i.val.val].stride.toNat ∧
    s.readU64 (accPtr input accs i.val.val + ABI.accDataLenOffset) = accs[i.val.val].dataLen := by
  have slot := valid.slotsValid i.val.val i.val.isLt
  simp only [ValidAccSlot, i.property, Bool.false_eq_true, ite_false] at slot
  have stride := accStride_bounds accs[i.val.val].dataLen slot.2.2.2.2.2.2.2.2
  have strideEq : accs[i.val.val].stride =
      (accs[i.val.val].dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [SerializedAccSpec.stride, i.property, Bool.false_eq_true, ite_false]
  rw [← strideEq] at stride
  have ptr := valid.accPtr_toNat (Nat.le_of_lt i.val.isLt)
  have total := accOffsetNat_add_stride_le_total i.val.isLt
  have nowrap := valid.noWrap
  have above := valid.aboveAccLo
  have separate : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have growth : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [growth] at stride
  exact ⟨by omega, by omega, by omega, slot.2.2.2.2.2.2.2.1⟩
/-- Entry serialization fixes slot addresses and capacities once, before either CPI. -/
def originalSlotLayoutOfValid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (valid : ValidSerializedInput s input accs ixLen) :
    OriginalSlotLayout (OriginalSlotIndex accs) where
  slotPtr i := accPtr input accs i.val.val
  origLen i := accs[i.val.val].dataLen.toNat
  above i := (serialized_original_slot_facts valid i).1
  fits i := (serialized_original_slot_facts valid i).2.1
  disjoint i j different := by
    have ne : i.val.val ≠ j.val.val := by
      intro same
      apply different
      exact Subtype.ext (Fin.ext same)
    have apart := valid.slots_disjoint i.val.isLt j.val.isLt ne
    have si := (serialized_original_slot_facts valid i).2.2.1
    have sj := (serialized_original_slot_facts valid j).2.2.1
    unfold spansDisjoint at apart
    omega
theorem originalSlotLayoutOfValid_capacity {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s input accs ixLen) : (originalSlotLayoutOfValid valid).Capacity s := by
  intro i
  have length := (serialized_original_slot_facts valid i).2.2.2
  change (s.readU64 (accPtr input accs i.val.val + ABI.accLamportsOffset + 8)).toNat ≤ _
  have addr : accPtr input accs i.val.val + ABI.accLamportsOffset + 8 =
      accPtr input accs i.val.val + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  rw [addr, length]
  exact Nat.le_add_right _ _
/-- Stack-only preparation between CPIs leaves every original capacity available. -/
theorem originalSlot_capacity_of_stack_frame {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (frame : MemStackOr s t (fun _ => False)) (before : L.Capacity s) : L.Capacity t := by
  intro i
  have same : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
    apply readU64_eq_of_memEqRange (by
      rw [L.lengthPtr_toNat]
      have := L.fits i
      omega)
    intro x hx
    apply frame x
    intro hit
    rcases hit with stack | impossible
    · have above := L.above i
      unfold inSpan at hx
      rw [L.lengthPtr_toNat] at hx
      omega
    · exact impossible
  rw [same]
  exact before i
/-- Accepted proposals respect original capacities whenever their infos bind to this layout. -/
def CpiTxReallocBounded {ι : Type} (L : OriginalSlotLayout ι) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ mem inv post, hCpi mem inv = (0, post) →
    (∀ info ∈ inv.infos, ∃ i, L.Binds info i) →
    (∀ i, (memReadU64 mem (L.lamportsPtr i + 8)).toNat ≤ L.capacity i) →
    ∀ info ∈ inv.infos, ∀ i, L.Binds info i → (memReadU64 post (L.lamportsPtr i + 8)).toNat ≤ L.capacity i
/-- The writeback clamp is bounded by any capacity containing both endpoint lengths. -/
theorem cpiWritebackDataLen_le_capacity {old proposed : UInt64} {capacity : Nat}
    (before : old.toNat ≤ capacity) (after : proposed.toNat ≤ capacity) :
    (cpiWritebackDataLen old proposed).toNat ≤ capacity := by
  have capped : (cpiCappedDataLen old proposed).toNat ≤ capacity := by
    unfold cpiCappedDataLen
    split
    · split
      · exact after
      · rename_i grows tooLarge
        have less := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp tooLarge)
        omega
    · exact before
  unfold cpiWritebackDataLen
  split
  · exact capped
  · rename_i tooLarge
    have less := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp tooLarge)
    omega
private theorem cpi_sub_lt_span {x base width : Ptr}
    (fit : base.toNat + width.toNat ≤ 2 ^ 64) (hit : x - base < width) : inSpan base width x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at hit
  have := x.toNat_lt
  unfold inSpan
  omega
/-- A successful owned writeback uses at most the original transaction capacity. -/
theorem originalSlot_cpi_data_bound {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (before : L.Capacity s)
    (binds : L.Binds info i) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (after : (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat ≤ L.capacity i) :
    (cpiWritebackDataLen info.dataLen
      (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity i := by
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  apply cpiWritebackDataLen_le_capacity
  · rw [lengths.1.1.1.1, binds.2.2.1]
    exact before i
  · rw [lengths.1.1.2]
    exact after
/-- Exact field containment, retaining the distinction between lamports and owned fields. -/
theorem originalSlot_cpi_write_fields {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (binds : L.Binds info i) (bound : memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤ L.capacity i)
    (hit : cpiAccountWritable mem proposed inv info x = true) : cpiMetaAllowsWrite mem inv info = true ∧
      (inSpan (L.lamportsPtr i) 8 x ∨ memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
          (inSpan (L.ownerPtr i) 32 x ∨ inSpan (info.infoPtr + 16) 8 x ∨
            inSpan (L.lamportsPtr i + 8) 8 x ∨ inSpanNat (L.dataPtr i) (L.capacity i) x)) := by
  have fit := L.fits i
  have lp := L.lamportsPtr_toNat i
  have op := L.ownerPtr_toNat i
  have dp := L.dataPtr_toNat i
  have len := L.lengthPtr_toNat i
  have stack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have direct : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
  unfold cpiAccountWritable cpiWriteWindowOf at hit
  cases writable : cpiMetaAllowsWrite mem inv info
  · simp only [writable, Bool.not_false, ite_true, Bool.false_eq_true] at hit
  · refine ⟨rfl, ?_⟩
    simp only [writable, Bool.not_true, Bool.false_eq_true, ite_false, CpiWriteWindow.contains, direct,
      Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with ⟨_, lamports⟩ | ⟨owned, fields⟩
    · left
      rw [binds.2.2.1] at lamports
      exact cpi_sub_lt_span (by
        rw [lp]
        change (L.slotPtr i).toNat + 72 + 8 ≤ 2 ^ 64
        omega) lamports
    · right
      refine ⟨owned, ?_⟩
      simp only [owned, ite_true] at fields
      rcases fields with ((owner | scratch) | length) | data
      · left
        rw [binds.2.1] at owner
        exact cpi_sub_lt_span (by
          rw [op]
          change (L.slotPtr i).toNat + 40 + 32 ≤ 2 ^ 64
          omega) owner
      · right
        left
        exact cpi_sub_lt_span (by
          have := binds.2.2.2.2
          change _ + 8 ≤ 2 ^ 64
          omega) scratch
      · right
        right
        left
        rw [binds.2.2.1] at length
        exact cpi_sub_lt_span (by
          rw [len]
          change (L.slotPtr i).toNat + 80 + 8 ≤ 2 ^ 64
          omega) length
      · right
        right
        right
        have capacity := bound owned
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, binds.2.2.2.1] at data
        unfold inSpanNat
        rw [dp] at data ⊢
        unfold OriginalSlotLayout.capacity at capacity ⊢
        have := x.toNat_lt
        omega
/-- Every account-memory write belongs to its writable account's original slot. -/
theorem originalSlot_cpi_write_in_window {ι : Type} {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i : ι} {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (binds : L.Binds info i) (high : STACK_MEM_HI.toNat ≤ x.toNat)
    (bound : memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))).toNat ≤ L.capacity i)
    (hit : cpiAccountWritable mem proposed inv info x = true) : L.inWindow i x := by
  obtain ⟨_, fields⟩ := originalSlot_cpi_write_fields binds bound hit
  have lp := L.lamportsPtr_toNat i
  have op := L.ownerPtr_toNat i
  have dp := L.dataPtr_toNat i
  have len := L.lengthPtr_toNat i
  have scratch := binds.2.2.2.2
  unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
  rcases fields with lamports | ⟨_, owner | small | length | data⟩
  · unfold inSpan at lamports
    rw [lp] at lamports
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
    omega
  · unfold inSpan at owner
    rw [op] at owner
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at owner
    omega
  · unfold inSpan at small
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at small
    omega
  · unfold inSpan at length
    rw [len] at length
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at length
    omega
  · unfold inSpanNat OriginalSlotLayout.capacity at data
    rw [dp] at data
    omega
end Percolator.Verify.AbstractShareLedgerVaultOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultOps."
