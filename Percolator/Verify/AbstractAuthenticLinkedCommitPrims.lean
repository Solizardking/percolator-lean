import Percolator.Verify.AbstractAuthenticLinkedCpiReplay

/-!
Primitive lemmas for `.committed`-mode 7-account Core CPI commit equivalence:
- `cpiWritebackDataLen_self`: `cpiWritebackDataLen origLen origLen = origLen` when `origLen ≤ MAX_ACCOUNT_DATA_LEN`
- `metaIsWritable_of_cpiMetaAllowsWrite`: derives outer `metaIsWritable` from `cpiMetaAllowsWrite`
- `commitOneCpiAccount_read`: exact 5-field readback (`owner`, `lamports`, `dataLen`, `infoLen`, `data`)
-/
namespace Percolator.Verify.AbstractAuthenticLinkedCommitPrims

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMarshal

theorem cpiWritebackDataLen_self {origLen : UInt64} (hLe : origLen ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiWritebackDataLen origLen origLen = origLen := by
  unfold cpiWritebackDataLen
  have h : cpiCappedDataLen origLen origLen = origLen := by
    unfold cpiCappedDataLen
    simp
  rw [h]
  simp only [hLe, ↓reduceIte]

private theorem find_range_eq_of_unique {n j : Nat} {p : Nat → Bool}
    (hj : j < n) (hTrue : p j = true) (hUniq : ∀ i, i < n → p i = true → i = j) :
    (List.range n).find? p = some j := by
  cases hf : (List.range n).find? p with
  | none =>
    exfalso
    exact (List.find?_eq_none.mp hf j (List.mem_range.mpr hj)) hTrue
  | some i =>
    exact congrArg some (hUniq i (List.mem_range.mp (List.mem_of_find?_eq_some hf)) (List.find?_some hf))

theorem metaIsWritable_of_cpiMetaAllowsWrite {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u : SvmState} {inv : CpiInvocation} {pI : Ptr} {j : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (hj : j < metas.length)
    (hNd : ((txAccSpecs c metas sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hPrivEq : inv.callerSlotPrivileges = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hWr : cpiMetaAllowsWrite u.mem inv
      (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) = true) :
    metaIsWritable metas (metas[j]'hj).key = true := by
  let specs := txAccSpecs c metas sg
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hCallerW : (cpiCallerPrivileges inv.callerSlotPrivileges u.mem
      (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j))).2 = true := by
    unfold cpiMetaAllowsWrite at hWr
    split at hWr
    · cases hWr
    · rename_i hN
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hN
      cases hC : (cpiCallerPrivileges inv.callerSlotPrivileges u.mem
          (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j))).2
      · exact absurd hC hN.1.1
      · rfl
  have hFind : (List.range specs.length).find? (fun i =>
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) =
      some j := by
    apply find_range_eq_of_unique (p := fun i =>
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset)
      (by omega) (beq_self_eq_true _)
    intro i hi hEq
    have hE : accPtr ACC_MEM_LO specs j = accPtr ACC_MEM_LO specs i := by
      have h0 := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
      simp only [UInt64.toNat_add] at h0
      apply UInt64.toNat_inj.mp
      have hLj : (accPtr ACC_MEM_LO specs j).toNat < 2 ^ 64 := UInt64.toNat_lt _
      have hLi : (accPtr ACC_MEM_LO specs i).toNat < 2 ^ 64 := UInt64.toNat_lt _
      omega
    by_cases hEqIJ : i = j
    · exact hEqIJ
    · exfalso
      have hDisj := slot_disj_other hv (by omega) hi (Ne.symm hEqIJ)
      have hSi : 0 < (specs[i]'hi).stride.toNat := by
        cases hd : (specs[i]'hi).isDup
        · obtain ⟨_, _, h3, _, h5, _⟩ := nonDup_slot_bounds hv hi hd
          rw [h3] at h5
          omega
        · simp [SerializedAccSpec.stride, hd]
      obtain ⟨_, _, h3j, _, h5j, _⟩ := nonDup_slot_bounds hv (by omega) hNd
      rw [h3j] at h5j
      have hEqN := congrArg UInt64.toNat hE
      omega
  have hPin : inv.callerSlotPrivileges (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) =
      some ((specs[j]'(by omega)).isSigner != 0, (specs[j]'(by omega)).isWritable != 0) := by
    have hNe0 : (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset == 0) = false := by
      obtain ⟨_, h2j, h3j, _, h5j, h6j⟩ := nonDup_slot_bounds hv (by omega) hNd
      rw [h3j] at h5j
      have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have hAddJ : (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO specs j).toNat + 72 := u64_add_toNat_noWrap (by omega)
      exact beq_false_of_ne fun h0 => by
        have hZ := congrArg UInt64.toNat h0
        have h0N : (0 : UInt64).toNat = 0 := rfl
        omega
    rw [hPrivEq]
    dsimp only [serializeLinkedCoreTx, serializeTxWithCpi, serializeTx, pinCpiCallerSlots]
    change (if (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset == 0) = true then some (false, false)
      else ((List.range specs.length).find? (fun i =>
        (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset)).bind
        (fun i => match specs[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none)) = _
    rw [hNe0]
    simp only [Bool.false_eq_true, ↓reduceIte, hFind, Option.bind_some]
    rw [List.getElem?_eq_getElem (by omega)]
    dsimp only
    rw [hNd]
    rfl
  unfold cpiCallerPrivileges expectedCpiInfo at hCallerW
  dsimp only at hCallerW
  rw [hPin] at hCallerW
  have hSpW : (specs[j]'(by omega)).isWritable = if metaIsWritable metas (metas[j]'hj).key then 1 else 0 :=
    (txAccSpecs_nonDup_fields c metas sg hj hNd).2.2.2.2.1
  rw [hSpW] at hCallerW
  cases hMW : metaIsWritable metas (metas[j]'hj).key
  · simp [hMW] at hCallerW
  · rfl

theorem commitOneCpiAccount_read {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr pI accPtrV : Ptr} {origLen : UInt64} {bS bW : Bool}
    (hW : cpiMetaAllowsWrite origMem inv
      { infoPtr := pI, keyPtr := accPtrV + ABI.accKeyOffset, lamportsPtr := accPtrV + ABI.accLamportsOffset,
        dataLen := origLen, dataPtr := AccountView.dataPtr accPtrV, ownerPtr := AccountView.ownerPtr accPtrV,
        isSigner := bS, isWritable := bW } = true)
    (hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat) (hLo : STACK_MEM_HI.toNat < accPtrV.toNat)
    (hHi : accPtrV.toNat + 88 + origLen.toNat < 2 ^ 64) :
    let info : CpiAccountInfo :=
      { infoPtr := pI, keyPtr := accPtrV + ABI.accKeyOffset, lamportsPtr := accPtrV + ABI.accLamportsOffset,
        dataLen := origLen, dataPtr := AccountView.dataPtr accPtrV, ownerPtr := AccountView.ownerPtr accPtrV,
        isSigner := bS, isWritable := bW }
    let m := commitOneCpiAccount origMem inv cs' slotPtr info curMem
    (∀ d, d < 32 → m (info.ownerPtr + UInt64.ofNat d) = cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat d)) ∧
    memReadU64 m info.lamportsPtr = cs'.readU64 (slotPtr + ABI.accLamportsOffset) ∧
    (∀ d, d < 8 → m (info.lamportsPtr + 8 + UInt64.ofNat d) = cs'.mem (slotPtr + accDataLenOffset + UInt64.ofNat d)) ∧
    (∀ d, d < 8 → m (info.infoPtr + 16 + UInt64.ofNat d) = cs'.mem (slotPtr + accDataLenOffset + UInt64.ofNat d)) ∧
    (∀ d, d < origLen.toNat → m (info.dataPtr + UInt64.ofNat d) = cs'.mem (dataPtr slotPtr + UInt64.ofNat d)) := by
  intro info m
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOwnA : info.ownerPtr.toNat = accPtrV.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamA : info.lamportsPtr.toNat = accPtrV.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenA : (info.lamportsPtr + 8).toNat = accPtrV.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLamA, h8]
  have hDatA : info.dataPtr.toNat = accPtrV.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hInfA : (info.infoPtr + 16).toNat = pI.toNat + 16 := by
    have : info.infoPtr.toNat = pI.toNat := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hLamNW : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
  have hW' : cpiMetaAllowsWrite origMem inv info = true := hW
  have hOutS (p l x : Ptr) (h : x.toNat < p.toNat ∨ p.toNat + l.toNat ≤ x.toNat) : ¬ inSpan p l x := by
    unfold inSpan
    omega
  have hOutN (p : Ptr) (l : Nat) (x : Ptr) (h : x.toNat < p.toNat ∨ p.toNat + l ≤ x.toNat) : ¬ inSpanNat p l x := by
    unfold inSpanNat
    omega
  let baseMem := memPatchRange (memPatchRange (memPatchRange
      (memPatchRange curMem cs'.mem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32)
      cs'.mem (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8)
    cs'.mem (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8)
    cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) origLen.toNat
  have hmDef : m = memWriteU64 baseMem info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)) := by
    change commitOneCpiAccount origMem inv cs' slotPtr info curMem = _
    unfold commitOneCpiAccount
    simp only [hW', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLamNW, decide_true]
    rfl
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · have hx : (info.ownerPtr + UInt64.ofNat d).toNat = accPtrV.toNat + 40 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hOwnA]
    rw [hmDef, memWriteU64_outside _ _ _ _ hLamNW (hOutS _ _ _ (by omega))]
    dsimp only [baseMem]
    rw [memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega)),
      memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega)),
      memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega))]
    exact memPatchRange_inside_of_lt _ _ _ _ 32 d (by omega) hd
  · rw [hmDef]
    let baseS : SvmState := { cs' with mem := baseMem }
    change memReadU64 (memWriteU64 baseS.mem info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)))
      info.lamportsPtr = _
    rw [memWriteU64_eq_writeU64_fun baseS info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset))]
    exact readU64_writeU64_same' baseS info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset))
  · have hx : (info.lamportsPtr + 8 + UInt64.ofNat d).toNat = accPtrV.toNat + 80 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hLenA]
    rw [hmDef, memWriteU64_outside _ _ _ _ hLamNW (hOutS _ _ _ (by omega))]
    dsimp only [baseMem]
    rw [memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega))]
    exact memPatchRange_inside_of_lt _ _ _ _ 8 d (by omega) hd
  · have hx : (info.infoPtr + 16 + UInt64.ofNat d).toNat = pI.toNat + 16 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hInfA]
    rw [hmDef, memWriteU64_outside _ _ _ _ hLamNW (hOutS _ _ _ (by omega))]
    dsimp only [baseMem]
    rw [memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega)),
      memPatchRange_outside _ _ _ _ _ _ (hOutN _ _ _ (by omega))]
    exact memPatchRange_inside_of_lt _ _ _ _ 8 d (by omega) hd
  · have hx : (info.dataPtr + UInt64.ofNat d).toNat = accPtrV.toNat + 88 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hDatA]
    rw [hmDef, memWriteU64_outside _ _ _ _ hLamNW (hOutS _ _ _ (by omega))]
    exact memPatchRange_inside_of_lt _ _ _ _ origLen.toNat d (by omega) hd

end Percolator.Verify.AbstractAuthenticLinkedCommitPrims
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedCommitPrims."
