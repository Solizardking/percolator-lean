import Percolator.Verify.TypedInsDelayedExitDirectWd
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.Hygiene

/-!
# Generic `serializeTx` 10-Account Geometry & Slot Helpers (Issue #148)

Derives `Parsed10`, slot disjointness (including `+10240` realloc padding), `CallerAccount`,
and `accCallerWritable` algebraically from `AgaveTxBounds` for any 10-account non-duplicate
transaction (avoiding kernel evaluation of `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitTxGeom

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge

theorem nextCursor_of_valid {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    AccountView.nextCursor (accPtr ACC_MEM_LO specs k) s =
      .ok (accPtr ACC_MEM_LO specs (k + 1)) s := by
  have hS := hv.slotsValid k hk
  unfold ValidAccSlot at hS
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hM : s.readU8 (accPtr ACC_MEM_LO specs k) = ABI.nonDupMarker := hS.1
  have hL : s.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'hk).dataLen :=
    hS.2.2.2.2.2.2.2.1
  have hStep : accPtr ACC_MEM_LO specs (k + 1) =
      accPtr ACC_MEM_LO specs k + (specs[k]'hk).stride := by
    have hP1 := hv.accPtr_toNat (Nat.le_of_lt hk)
    have hP2 := hv.accPtr_toNat (Nat.succ_le_of_lt hk)
    have hOff : accOffsetNat specs (k + 1) = accOffsetNat specs k + (specs[k]'hk).stride.toNat :=
      accOffsetNat_succ hk
    have hTot := accOffsetNat_add_stride_le_total hk
    have hNW := hv.noWrap
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by omega), hP1, hP2, hOff]
    omega
  have hStr : (specs[k]'hk).stride =
      ((specs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnd]
  refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
  simp only [hM, beq_self_eq_true, ↓reduceIte, hL, ← hStr, hStep]

theorem parsed10_of_bounds {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hLen : metas.length = 10) (hIxLen : ix.size = 9)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length, hLen]
      exact k.isLt)).isDup = false)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) 9) :
    let sp := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO sp
    Parsed10 s ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
      (afterAccsPtr ACC_MEM_LO sp + 8 + 9) ⟨afterAccsPtr ACC_MEM_LO sp + 8, 9⟩ := by
  let _ := hB
  let _ := hIxLen
  have hSL : (txAccSpecs c metas sg).length = 10 := by
    rw [txAccSpecs_length, hLen]
  have hP := hv.parseIxOnly_valid
  rw [hSL] at hP
  refine ⟨hP, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨0, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨1, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨2, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨3, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨4, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨5, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨6, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨7, by decide⟩)
  · exact nextCursor_of_valid hv (by omega) (hNd ⟨8, by decide⟩)

theorem slot_disj_10240 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas sg ix) {i j : Nat}
    (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'(by
      rw [txAccSpecs_length]
      exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false) :
    let sp := txAccSpecs c metas sg
    let s := serializeTx c metas sg ix progId
    let pi := accPtr ACC_MEM_LO sp i
    let pj := accPtr ACC_MEM_LO sp j
    (AccountView.dataPtr pi).toNat + (s.readU64 (pi + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ pj.toNat ∨
      (AccountView.dataPtr pj).toNat + (s.readU64 (pj + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ pi.toNat := by
  dsimp only
  have hv := serializeTx_valid_input_of_bounds c metas sg ix progId hB
  have hi' : i < (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hi
  have hj' : j < (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have hDj := hv.slots_disjoint hi' hj' hne
  have hGe : ∀ (k : Nat) (hk : k < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[k]'hk).isDup = false →
      88 + ((serializeTx c metas sg ix progId).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ ((txAccSpecs c metas sg)[k]'hk).stride.toNat := fun k hk hndk => by
    have hS := hv.slotsValid k hk
    unfold ValidAccSlot at hS
    simp only [hndk, Bool.false_eq_true, ↓reduceIte] at hS
    have hBnd := accStride_bounds ((txAccSpecs c metas sg)[k]'hk).dataLen hS.2.2.2.2.2.2.2.2
    have hStr : ((txAccSpecs c metas sg)[k]'hk).stride =
        (((txAccSpecs c metas sg)[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hndk]
    rw [hStr, hS.2.2.2.2.2.2.2.1]
    have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have hIi := serializeTx_slot_info c metas sg ix progId hB hi hndi
  have hIj := serializeTx_slot_info c metas sg ix progId hB hj hndj
  have hIi2 := hIi.2.1
  have hIj2 := hIj.2.1
  have hDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (by omega)
  have hDjP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
  have hGi := hGe i hi' hndi
  have hGj := hGe j hj' hndj
  rcases hDj with hl | hr
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem slot_inAccMem_and_len {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hSzLe : (c.acctOrEmpty (metas[j]'hj).key).data.size ≤ 10485760) :
    let sp := txAccSpecs c metas sg
    let s := serializeTx c metas sg ix progId
    let p := accPtr ACC_MEM_LO sp j
    inAccMem p 88 ∧
      (AccountView.dataPtr p).toNat + (s.readU64 (p + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (p + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  dsimp only
  have hv := serializeTx_valid_input_of_bounds c metas sg ix progId hB
  have hj' : j < (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have hS := hv.slotsValid j hj'
  unfold ValidAccSlot at hS
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hI := serializeTx_slot_info c metas sg ix progId hB hj hnd
  have hI1 := hI.1
  have hI2 := hI.2.1
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hLN : ((serializeTx c metas sg ix progId).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hI.2.2.2.2.2.2.1]
    exact UInt64.toNat_ofNat_of_lt (by omega)
  refine ⟨⟨by omega, by omega⟩, by
      have : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
      omega,
    UInt64.le_iff_toNat_le.mpr (by
      rw [hLN]
      have : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
      omega)⟩

private theorem list_find?_unique_idx {α : Type} (l : List α) (p : α → Bool) (a : α)
    (hmem : a ∈ l) (hpa : p a = true) (huniq : ∀ b ∈ l, p b = true → b = a) :
    l.find? p = some a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.find?_cons]
    cases hx : p x
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hpa] at hx
        cases hx
      · exact ih hmem' fun y hy hpy => huniq y (List.mem_cons_of_mem x hy) hpy
    · exact congrArg some (huniq x (List.mem_cons_self ..) hx)

theorem callerAccount_of_bounds {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas sg ix) {sMid : SvmState}
    (hPriv : sMid.callerSlotPrivileges = (serializeTx c metas sg ix progId).callerSlotPrivileges)
    (hAllNd : ∀ (k : Nat) (hk : k < metas.length), ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false)
    {j : Nat} (hj : j < metas.length) :
    CallerAccount sMid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) := by
  have hnd := hAllNd j hj
  have hj' : j < (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have hv := serializeTx_valid_input_of_bounds c metas sg ix progId hB
  have hI := serializeTx_slot_info c metas sg ix progId hB hj hnd
  have hI1 := hI.1
  have hI2 := hI.2.1
  have hLam : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hNZ : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accLamportsOffset == 0) = false :=
    beq_false_of_ne fun eq => by
      have z := congrArg UInt64.toNat eq
      rw [hLam] at z
      have : (0 : UInt64).toNat = 0 := rfl
      omega
  have hStride88 : ∀ (k : Nat) (hk : k < (txAccSpecs c metas sg).length),
      88 ≤ ((txAccSpecs c metas sg)[k]'hk).stride.toNat := fun k hk => by
    have hdk : ((txAccSpecs c metas sg)[k]'hk).isDup = false := hAllNd k (by
      rw [txAccSpecs_length] at hk
      exact hk)
    have hS := hv.slotsValid k hk
    unfold ValidAccSlot at hS
    simp only [hdk, Bool.false_eq_true, ↓reduceIte] at hS
    have hBnd := accStride_bounds ((txAccSpecs c metas sg)[k]'hk).dataLen hS.2.2.2.2.2.2.2.2
    have hStr : ((txAccSpecs c metas sg)[k]'hk).stride =
        (((txAccSpecs c metas sg)[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hdk]
    rw [hStr]
    omega
  have hFind : (List.range (txAccSpecs c metas sg).length).find?
      (fun i => (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accLamportsOffset) ==
        accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + ABI.accLamportsOffset) = some j := by
    refine list_find?_unique_idx _ _ j (List.mem_range.mpr hj') (beq_self_eq_true _) fun x hx hfx => ?_
    have hx' : x < (txAccSpecs c metas sg).length := List.mem_range.mp hx
    have hEq := congrArg UInt64.toNat (beq_iff_eq.mp hfx)
    have hPx := hv.accPtr_toNat (Nat.le_of_lt hx')
    have hTotx := accOffsetNat_add_stride_le_total hx'
    have hNW := hv.noWrap
    have hSpX := hStride88 x hx'
    have hLamX : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) x + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) x).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    rw [hLam, hLamX] at hEq
    exact Classical.byContradiction fun hne => by
      rcases hv.slots_disjoint hj' hx' (Ne.symm hne) with hl | hr
      · have := hStride88 j hj'
        omega
      · omega
  have hSome : (sMid.callerSlotPrivileges
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accLamportsOffset)).isSome = true := by
    rw [hPriv]
    dsimp only [serializeTx, pinCpiCallerSlots]
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
    rw [hFind]
    simp only [Option.bind_some, List.getElem?_eq_getElem hj', hnd, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_some]
  refine ⟨hI1, by omega, ?_⟩
  rw [hSome]
  simp

theorem ix_readU8_of_memEq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {s : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hMem : s.mem = (serializeTx c metas sg ix progId).mem) {off : Nat} (hfit : off < ix.size) :
    s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat off) = byteArrayRead ix off := by
  have h := serializeTx_ix_readU8 c metas sg ix progId hB off hfit
  rw [hMem]
  exact h

#print axioms parsed10_of_bounds
#print axioms slot_disj_10240
#print axioms callerAccount_of_bounds

end Percolator.Verify.TypedInsDelayedExitTxGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitTxGeom."
