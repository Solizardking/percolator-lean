import Percolator.Verify.TypedRewardLinkedCoreVm

/-!
`CalleeLink` marshaling readbacks and `commitCpiCalleeWritable` byte-preservation frame for
linked `Percolator.Core.dispatch` Op `IxOp.claimReward` (`handleClaimReward`) invocations.
-/
namespace Percolator.Verify.TypedRewardLinkedCommitFrame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core
open Percolator.Verify.TypedRewardLinkedCoreHelpers
open Percolator.Verify.TypedRewardLinkedCoreVm

private theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : Ptr) (j : Nat) (hj : j < 8) :
    u64Byte (memReadU64 m p) j = m (p + UInt64.ofNat j) := by
  have hMod : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hMod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold u64Byte memReadU64 memReadU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
        show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
        show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
        u64_add_0, u64_add_assoc, UInt64.reduceAdd]
      simp

private theorem mem_eq_of_memReadU64_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (hEq : memReadU64 m1 p1 = memReadU64 m2 p2) {j : Nat} (hj : j < 8) :
    m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := by
  rw [← u64Byte_memReadU64 m1 p1 j hj, ← u64Byte_memReadU64 m2 p2 j hj, hEq]

private theorem mem_eq_of_memReadPubkey_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (hEq : memReadPubkey m1 p1 = memReadPubkey m2 p2) {j : Nat} (hj : j < 32) :
    m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := by
  have hAdd (p : Ptr) (c r : Nat) :
      p + UInt64.ofNat c + UInt64.ofNat r = p + UInt64.ofNat (c + r) := by
    rw [u64_add_assoc, ← UInt64.ofNat_add]
  by_cases h8 : j < 8
  · exact mem_eq_of_memReadU64_eq (congrArg Pubkey.w0 hEq) h8
  · by_cases h16 : j < 16
    · have h := mem_eq_of_memReadU64_eq (congrArg Pubkey.w1 hEq) (j := j - 8) (by omega)
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hAdd p1 8 (j - 8), hAdd p2 8 (j - 8),
        show 8 + (j - 8) = j by omega] at h
      exact h
    · by_cases h24 : j < 24
      · have h := mem_eq_of_memReadU64_eq (congrArg Pubkey.w2 hEq) (j := j - 16) (by omega)
        rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, hAdd p1 16 (j - 16), hAdd p2 16 (j - 16),
          show 16 + (j - 16) = j by omega] at h
        exact h
      · have h := mem_eq_of_memReadU64_eq (congrArg Pubkey.w3 hEq) (j := j - 24) (by omega)
        rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, hAdd p1 24 (j - 24), hAdd p2 24 (j - 24),
          show 24 + (j - 24) = j by omega] at h
        exact h

theorem marshal_owner_eq {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false) :
    accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) =
      memReadPubkey mem (resolved[k]'hk).ownerPtr := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hk
  have hSl := hv.slotsValid k hk'
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNd ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNd
  have hOwn := hSl.2.2.2.2.2.1
  rw [hSpecEq] at hOwn
  exact hOwn

theorem marshal_key_eq {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false) :
    accKey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) =
      memReadPubkey mem (resolved[k]'hk).keyPtr := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hk
  have hSl := hv.slotsValid k hk'
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNd ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNd
  have hKey := hSl.2.2.2.2.1
  rw [hSpecEq] at hKey
  exact hKey

theorem marshal_dataLen_eq {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false) :
    cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80) = (resolved[k]'hk).dataLen := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hk
  have hSl := hv.slotsValid k hk'
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNd ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNd
  have hDl := hSl.2.2.2.2.2.2.2.1
  rw [hSpecEq] at hDl
  exact hDl

theorem marshal_owner_byte {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    {j : Nat} (hj : j < 32) :
    cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 40 + UInt64.ofNat j) =
      mem ((resolved[k]'hk).ownerPtr + UInt64.ofNat j) :=
  mem_eq_of_memReadPubkey_eq (marshal_owner_eq hM hRes hk hNd) hj

theorem marshal_dataLen_byte {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    (hDl : (resolved[k]'hk).dataLen = memReadU64 mem ((resolved[k]'hk).lamportsPtr + 8))
    {j : Nat} (hj : j < 8) :
    cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80 + UInt64.ofNat j) =
      mem ((resolved[k]'hk).lamportsPtr + 8 + UInt64.ofNat j) :=
  mem_eq_of_memReadU64_eq ((marshal_dataLen_eq hM hRes hk hNd).trans hDl) hj

/-- One step of `commitOneCpiAccount` preserves `origMem x` whenever `x` avoids `lamportsPtr` and
`infoPtr + 16`, and any overlapping `owner`/`dataLen`/`data` byte in `cs'` equals `origMem x`. -/
theorem commitOneCpiAccount_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hCur : curMem x = origMem x)
    (hLam : cpiMetaAllowsWrite origMem inv info = true → ¬ inSpan info.lamportsPtr 8 x)
    (hOwn : cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.ownerPtr 32 x →
      cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) =
        origMem x)
    (hInfoLen : cpiMetaAllowsWrite origMem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (hLamLen : cpiMetaAllowsWrite origMem inv info = true → inSpanNat (info.lamportsPtr + 8) 8 x →
      cs'.mem (slotPtr + ABI.accDataLenOffset + UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) =
        origMem x)
    (hData : cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.dataPtr info.dataLen.toNat x →
      cs'.mem (AccountView.dataPtr slotPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat)) =
        origMem x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = origMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact hCur
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hStep :
        memPatchRange
          (memPatchRange
            (memPatchRange
              (memPatchRange curMem cs'.mem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32)
              cs'.mem (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8)
            cs'.mem (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8)
          cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat x = origMem x := by
      unfold memPatchRange
      split
      · exact hData hW ‹_›
      · split
        · exact hLamLen hW ‹_›
        · split
          · exact False.elim (hInfoLen hW ‹_›)
          · split
            · exact hOwn hW ‹_›
            · exact hCur
    split
    · rename_i hNW
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) (hLam hW)]
      exact hStep
    · exact hStep

/-- List-level `commitCpiCalleeWritableGo` preservation when every `(info, spec)` pair preserves
`origMem x`. -/
theorem commitCpiCalleeWritableGo_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) (x : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8),
      curMem x = origMem x →
      (∀ (j : Nat) (hjI : j < infos.length) (hjS : j < specsTail.length),
        (specsTail[j]'hjS).isDup = false →
        let info := infos[j]'hjI
        let slotPtr := accPtr ACC_MEM_LO allSpecs (idx + j)
        (cpiMetaAllowsWrite origMem inv info = true → ¬ inSpan info.lamportsPtr 8 x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.ownerPtr 32 x →
          cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) =
            origMem x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat (info.lamportsPtr + 8) 8 x →
          cs'.mem (slotPtr + ABI.accDataLenOffset +
            UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) = origMem x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.dataPtr info.dataLen.toNat x →
          cs'.mem (AccountView.dataPtr slotPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat)) =
            origMem x)) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem x = origMem x
  | _, [], _, curMem, hCur, _ => hCur
  | _, _ :: _, [], curMem, hCur, _ => hCur
  | idx, info :: restI, spec :: restS, curMem, hCur, hAll => by
    unfold commitCpiCalleeWritableGo
    have hNext : (if spec.isDup then curMem
        else commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs idx) info curMem) x =
        origMem x := by
      cases hD : spec.isDup with
      | true => exact hCur
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 := hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hD
        dsimp only [Nat.add_zero, List.getElem_cons_zero] at h0
        exact commitOneCpiAccount_preserves_eq origMem inv cs' (accPtr ACC_MEM_LO allSpecs idx)
          info curMem x hCur h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
    refine commitCpiCalleeWritableGo_preserves_eq origMem inv allSpecs cs' x
      (idx + 1) restI restS _ hNext fun j hjI hjS hNd => ?_
    have hj := hAll (j + 1) (Nat.succ_lt_succ hjI) (Nat.succ_lt_succ hjS) hNd
    simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using hj

end Percolator.Verify.TypedRewardLinkedCommitFrame

#print axioms Percolator.Verify.TypedRewardLinkedCommitFrame.marshal_owner_byte
#print axioms Percolator.Verify.TypedRewardLinkedCommitFrame.marshal_dataLen_byte
#print axioms Percolator.Verify.TypedRewardLinkedCommitFrame.commitCpiCalleeWritableGo_preserves_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCommitFrame."
