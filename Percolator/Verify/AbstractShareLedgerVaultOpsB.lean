import Percolator.Verify.AbstractShareLedgerVaultOpsA
namespace Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
/-- One CPI preserves the original capacities and frames all other original slots. -/
theorem originalSlot_cpi_preserves {ι : Type} {L : OriginalSlotLayout ι} {call : CpiCallArgs} {s t : SvmState}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler) (binding : ∀ info ∈ (call.inv s).infos, ∃ i, L.Binds info i)
    (before : L.Capacity s) :
    L.Capacity t ∧ MemStackOr s t (fun x => ∃ info ∈ (call.inv s).infos,
      ∃ i, L.Binds info i ∧ cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧ L.inWindow i x) := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  have dataBound (info : CpiAccountInfo) (member : info ∈ (call.inv s).infos) (i : ι)
      (binds : L.Binds info i) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
      (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
      (cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity i := by
    apply originalSlot_cpi_data_bound ok before binds member writable owned
    rw [binds.2.2.1]
    exact after info member i binds
  have fields (info : CpiAccountInfo) (member : info ∈ (call.inv s).infos) (i : ι)
      (binds : L.Binds info i) (x : Ptr)
      (hit : cpiAccountWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) info x = true) := by
    have writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases off : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, off, Bool.not_false, ite_true] at hit
        cases hit
      · rfl
    exact originalSlot_cpi_write_fields binds (dataBound info member i binds writable) hit
  constructor
  · intro i
    by_cases owned : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
        cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
        memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
    · obtain ⟨info, member, binds, writable, owner⟩ := owned
      have fit := L.fits i
      have header := vault_cpi_owned_header ok member writable owner
        (by
          rw [binds.2.1, L.ownerPtr_toNat]
          change _ + 40 + 32 ≤ 2 ^ 64
          omega)
        (by
          rw [binds.2.2.1, L.lengthPtr_toNat]
          change _ + 80 + 8 ≤ 2 ^ 64
          omega)
      rw [binds.2.2.1] at header
      rw [header.2]
      exact after info member i binds
    · have same : t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8) := by
        apply readU64_eq_of_memEqRange (by
          rw [L.lengthPtr_toNat]
          have := L.fits i
          omega)
        intro x hx
        rw [ok.writeback x, direct]
        split
        · rename_i hit
          obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
          obtain ⟨j, binds⟩ := binding info member
          obtain ⟨write, regions⟩ := fields info member j binds x writable
          have high : STACK_MEM_HI.toNat ≤ x.toNat := by
            have := L.above i
            unfold inSpan at hx
            rw [show (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 from L.lengthPtr_toNat i] at hx
            exact Nat.le_trans (by omega) hx.1
          by_cases eq : j = i
          · subst j
            rcases regions with lamports | ⟨owner, _⟩
            · have lp := L.lamportsPtr_toNat i
              have len := L.lengthPtr_toNat i
              unfold inSpan at lamports hx
              rw [lp] at lamports
              rw [len] at hx
              change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamports
              omega
            · exact False.elim (owned ⟨info, member, binds, write, owner⟩)
          · have inI : L.inWindow i x := by
              have len := L.lengthPtr_toNat i
              unfold inSpan at hx
              rw [len] at hx
              change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
              unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
              omega
            have inJ := originalSlot_cpi_write_in_window binds high (dataBound info member j binds write) writable
            exact False.elim (L.window_disjoint eq inJ inI)
        · rfl
      rw [same]
      exact before i
  · intro x outside
    rw [ok.writeback x, direct]
    split
    · rename_i hit
      obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
      obtain ⟨i, binds⟩ := binding info member
      have write := (fields info member i binds x writable).1
      have high : STACK_MEM_HI.toNat ≤ x.toNat := by
        by_cases low : x.toNat < STACK_MEM_HI.toNat
        · exact False.elim (outside (Or.inl low))
        · omega
      have inside := originalSlot_cpi_write_in_window binds high (dataBound info member i binds write) writable
      exact False.elim (outside (Or.inr ⟨info, member, i, binds, write, inside⟩))
    · rfl
/-- A caller-owned slot retains all bytes except its independently creditable lamports. -/
theorem originalSlot_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} {i : ι} (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler) (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  have external := env.noSelf _ _ _ ok.success
  change readPubkey s (call.inv s).progKeyPtr ≠ progId at external
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds⟩ := binding info member
    have write : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases flag : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, flag, Bool.not_false, ite_true] at writable
        cases writable
      · rfl
    have bound (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j := by
      apply originalSlot_cpi_data_bound ok before binds member write owned
      rw [binds.2.2.1]
      exact after info member j binds
    by_cases same : j = i
    · subst j
      obtain ⟨_, regions⟩ := originalSlot_cpi_write_fields binds bound writable
      rcases regions with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · have eq := (memEq32_iff_readPubkey s _ _).mp owned
        rw [binds.2.1, owner] at eq
        exact False.elim (external eq.symm)
    · have hitJ := originalSlot_cpi_write_in_window binds high bound writable
      exact False.elim (L.window_disjoint same hitJ inside)
  · rfl
namespace OriginalSlotLayout
variable {ι : Type} {L : OriginalSlotLayout ι}
/-- A byte region that cannot overwrite any original slot's serialized length word. -/
def HeaderSafe (L : OriginalSlotLayout ι) (p : Ptr) (width : Nat) : Prop :=
  p.toNat + width ≤ 2 ^ 64 ∧ ∀ i x, inSpanNat p width x → ¬ inSpan (L.lamportsPtr i + 8) 8 x
theorem headerSafe_field (i : ι) {off : Ptr} {width : Nat} (fit : off.toNat + width ≤ 88 + L.capacity i)
    (apart : off.toNat + width ≤ 80 ∨ 88 ≤ off.toNat) : HeaderSafe L (L.slotPtr i + off) width := by
  have cap := L.fits i
  have add : (L.slotPtr i + off).toNat = (L.slotPtr i).toNat + off.toNat :=
    u64_add_toNat_noWrap (by
      unfold capacity at fit
      omega)
  refine ⟨?_, ?_⟩
  · rw [add]
    unfold capacity at fit
    omega
  · intro j x hx hit
    unfold inSpanNat at hx
    rw [add] at hx
    unfold inSpan at hit
    rw [L.lengthPtr_toNat] at hit
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    by_cases same : i = j
    · subst j
      omega
    · have windows := L.disjoint i j same
      unfold capacity at fit
      omega
theorem headerSafe_stack {p : Ptr} {width : Nat}
    (fit : p.toNat + width ≤ STACK_MEM_HI.toNat) : HeaderSafe L p width := by
  have stack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨by omega, ?_⟩
  intro i x hx hit
  have above := L.above i
  unfold inSpanNat at hx
  unfold inSpan at hit
  rw [L.lengthPtr_toNat] at hit
  omega
theorem HeaderSafe.sub {p off : Ptr} {width subwidth : Nat}
    (safe : HeaderSafe L p width) (fit : off.toNat + subwidth ≤ width) (positive : 0 < subwidth) :
    HeaderSafe L (p + off) subwidth := by
  have add : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by
    have := p.toNat_lt
    have := safe.1
    omega)
  refine ⟨?_, ?_⟩
  · rw [add]
    have := safe.1
    omega
  · intro i x hx
    apply safe.2 i x
    unfold inSpanNat at hx ⊢
    rw [add] at hx
    omega
private theorem capacity_of_header_agreement {mem post : Ptr → UInt8}
    (before : L.Capacity { mem := mem })
    (agree : ∀ i x, inSpan (L.lamportsPtr i + 8) 8 x → post x = mem x) :
    L.Capacity { mem := post } := by
  intro i
  have same := readU64_eq_of_memEqRange (s1 := { mem := post }) (s2 := { mem := mem })
    (a := L.lamportsPtr i + 8) (by
      rw [L.lengthPtr_toNat]
      have := L.fits i
      omega) (agree i)
  change (({ mem := post } : SvmState).readU64 _).toNat ≤ _
  rw [same]
  exact before i
theorem capacity_write64 {mem : Ptr → UInt8} {p value : Ptr}
    (safe : HeaderSafe L p 8) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU64 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memWriteU64_outside mem p x value safe.1 (fun hit => safe.2 i x hit hx)
theorem capacity_write32 {mem : Ptr → UInt8} {p : Ptr} {value : UInt32}
    (safe : HeaderSafe L p 4) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU32 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memWriteU32_outside mem p x value safe.1 (fun hit => safe.2 i x hit hx)
theorem capacity_write8 {mem : Ptr → UInt8} {p : Ptr} {value : UInt8}
    (safe : HeaderSafe L p 1) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU8 mem p value } := by
  apply capacity_of_header_agreement before
  intro i x hx
  have ne : x ≠ p := by
    intro eq
    subst x
    exact safe.2 i p (by
      unfold inSpanNat
      omega) hx
  simp only [memWriteU8, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false]
theorem capacity_copy {mem : Ptr → UInt8} {dst src : Ptr} {width : Nat}
    (safe : HeaderSafe L dst width) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memCopyBytes mem dst src width } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memCopyBytes_outside mem dst src x width safe.1 (fun hit => safe.2 i x hit hx)
theorem capacity_zero {mem : Ptr → UInt8} {dst : Ptr} {width : Nat}
    (safe : HeaderSafe L dst width) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memZeroBytes mem dst width } := by
  apply capacity_of_header_agreement before
  intro i x hx
  exact memZeroBytes_outside mem dst x width safe.1 (fun hit => safe.2 i x hit hx)
/-- Allocate writes at most one growth allowance into its original length cell. -/
theorem capacity_length64 {mem : Ptr → UInt8} {i : ι} {value : Ptr}
    (valueFit : value.toNat ≤ 10240) (before : L.Capacity { mem := mem }) :
    L.Capacity { mem := memWriteU64 mem (L.lamportsPtr i + 8) value } := by
  intro j
  rw [← memReadU64_eq_readU64]
  by_cases same : i = j
  · subst j
    rw [memReadU64_writeU64_same]
    unfold capacity
    omega
  · have apart := L.disjoint i j same
    have fitI := L.fits i
    have fitJ := L.fits j
    have li := L.lengthPtr_toNat i
    have lj := L.lengthPtr_toNat j
    have ni : (L.lamportsPtr i + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [li]
      omega
    have nj : (L.lamportsPtr j + 8).toNat + 8 ≤ 2 ^ 64 := by
      rw [lj]
      omega
    have separate : spansDisjoint (L.lamportsPtr i + 8) 8 (L.lamportsPtr j + 8) 8 := by
      unfold spansDisjoint
      rw [li, lj]
      change _ + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
    rw [memReadU64_writeU64_disjoint mem _ _ value ni nj separate]
    exact before j
end OriginalSlotLayout
end Percolator.Verify.AbstractShareLedgerVaultOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultOps."
