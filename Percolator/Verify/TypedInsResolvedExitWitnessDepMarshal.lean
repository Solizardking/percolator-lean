import Percolator.Verify.TypedInsResolvedExitWitnessDepSetup
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2d: Flat-Memory Marshaling `s2_marshal_flat` (Issue #163)

Proves `marshalCpiCalleeState fCoreProg s2FlatMem s2InvLit = some s2CoreCs` using O(1)
`s2FlatMem` + `fastSerializeMem` without any kernel evaluation on `s2PreProg`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre

def s2cSpecs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fOwnerB systemProgId true false false 0,
   mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]

def s2cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 4520 1520 3000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 4520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0)]

def s2CoreMem : Ptr → UInt8 :=
  fastSerializeMem s2cDpairs 7 (totalAccsBytes s2cSpecs) rIxCoreDep fCoreProg

def s2CoreCs : SvmState :=
  { mem := s2CoreMem
    stackSp := STACK_MEM_HI
    callerProgramId := pubkeyToBytes fCoreProg
    txDataAllocated := 0
    cpiHandler := defaultCpiHandler
    cpiBaselineMem := some s2CoreMem
    cpiBaselineSlots := cpiBaselineSlotsOf s2cSpecs
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      let idxs := List.range s2cSpecs.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO s2cSpecs i + ABI.accLamportsOffset).bind fun i =>
        match s2cSpecs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none }

private def s2CalleeParentIdx : List Nat := [3, 4, 2, 5, 6, 7, 8]

private def s2FlatHeaderCheck : Bool :=
  cpiCalleeMarshalBoundsBool s2FlatMem s2InvLit &&
  (cpiCalleeAccSpecs s2FlatMem s2InvLit == s2cSpecs) &&
  ((List.range 9).all fun k => s2FlatMem (s2InvLit.dataPtr + UInt64.ofNat k) == byteArrayRead rIxCoreDep k) &&
  match resolveCpiInfos s2FlatMem s2InvLit with
  | none => false
  | some infos =>
    (infos.length == 7) &&
    (List.range 7).all fun j =>
      match infos[j]?, s2CalleeParentIdx[j]?, s2cDpairs[j]? with
      | some info, some pIdx, some (_, sz, _) =>
        (info.dataLen.toNat == sz) &&
        (info.dataPtr == AccountView.dataPtr (s2A pIdx))
      | _, _, _ => false

private theorem s2_flat_header_check : s2FlatHeaderCheck = true := by decide +kernel

private theorem fastReadAccs_skip (ps : List BufPiece) (sz : Nat) (spec : SerializedAccSpec)
    (rest : List (List BufPiece × Nat × SerializedAccSpec)) (rel : Nat)
    (hGe : spec.stride.toNat ≤ rel) :
    fastReadAccsMem rel ((ps, sz, spec) :: rest) = fastReadAccsMem (rel - spec.stride.toNat) rest := by
  rw [fastReadAccsMem]
  simp only [show ¬ (rel < spec.stride.toNat) by omega, ↓reduceIte]

private theorem fastReadAccs_hit (ps : List BufPiece) (sz : Nat) (spec : SerializedAccSpec)
    (rest : List (List BufPiece × Nat × SerializedAccSpec)) (rel : Nat)
    (hNd : spec.isDup = false) (hLt : rel < spec.stride.toNat) (hGe88 : 88 ≤ rel) (hLtSz : rel < 88 + sz) :
    fastReadAccsMem rel ((ps, sz, spec) :: rest) = readPieces ps (rel - 88) := by
  unfold fastReadAccsMem fastSlotByte
  simp only [hLt, hNd, Bool.false_eq_true, ↓reduceIte,
    show (rel == 0) = false from beq_false_of_ne (by omega),
    show (rel == 1) = false from beq_false_of_ne (by omega),
    show (rel == 2) = false from beq_false_of_ne (by omega),
    show (rel == 3) = false from beq_false_of_ne (by omega),
    show ¬ (rel < 8) by omega, show ¬ (rel < 40) by omega, show ¬ (rel < 72) by omega,
    show ¬ (rel < 80) by omega, show ¬ (rel < 88) by omega, hLtSz]

private theorem fastReadAccs_at_idx :
    ∀ (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (idx : Nat)
      (ps : List BufPiece) (sz : Nat) (spec : SerializedAccSpec) (k : Nat),
      dpairs[idx]? = some (ps, sz, spec) →
      spec.isDup = false → k < sz → 88 + sz ≤ spec.stride.toNat →
      fastReadAccsMem (totalAccsBytes ((dpairs.take idx).map (·.2.2)) + 88 + k) dpairs = readPieces ps k
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | (p0, s0, sp0) :: rest, 0, ps, sz, spec, k, h, hNd, hk, hSt => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have h0 : totalAccsBytes ((((p0, s0, sp0) :: rest).take 0).map (·.2.2)) = 0 := rfl
    rw [h0, Nat.zero_add]
    have hHit := fastReadAccs_hit p0 s0 sp0 rest (88 + k) hNd (by omega) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using hHit
  | (p0, s0, sp0) :: rest, idx + 1, ps, sz, spec, k, h, hNd, hk, hSt => by
    have hTot : totalAccsBytes ((((p0, s0, sp0) :: rest).take (idx + 1)).map (·.2.2)) =
        sp0.stride.toNat + totalAccsBytes ((rest.take idx).map (·.2.2)) := by
      simp [totalAccsBytes, List.take_succ_cons, List.map_cons, accOffsetNat]
    rw [hTot, show sp0.stride.toNat + totalAccsBytes ((rest.take idx).map (·.2.2)) + 88 + k =
        sp0.stride.toNat + (totalAccsBytes ((rest.take idx).map (·.2.2)) + 88 + k) by omega,
      fastReadAccs_skip p0 s0 sp0 rest _ (by omega), Nat.add_sub_cancel_left]
    exact fastReadAccs_at_idx rest idx ps sz spec k (by simpa using h) hNd hk hSt

private theorem s2Flat_slot_data (pIdx : Nat) (hIdx : pIdx ∈ s2CalleeParentIdx)
    (ps : List BufPiece) (sz : Nat) (spec : SerializedAccSpec)
    (hPair : s2PostPreDpairs[pIdx]? = some (ps, sz, spec)) (k : Nat) (hk : k < sz) :
    s2FlatMem (AccountView.dataPtr (s2A pIdx) + UInt64.ofNat k) = readPieces ps k := by
  have hCases : pIdx = 3 ∨ pIdx = 4 ∨ pIdx = 2 ∨ pIdx = 5 ∨ pIdx = 6 ∨ pIdx = 7 ∨ pIdx = 8 := by
    simpa [s2CalleeParentIdx] using hIdx
  have hBase : ACC_MEM_LO.toNat + 8 ≤ (AccountView.dataPtr (s2A pIdx)).toNat ∧
      (AccountView.dataPtr (s2A pIdx)).toNat + 500 < 2 ^ 64 ∧
      (AccountView.dataPtr (s2A pIdx)).toNat - ACC_MEM_LO.toNat + 500 < 8 + totalAccsBytes s2Specs ∧
      (AccountView.dataPtr (s2A pIdx)).toNat - ACC_MEM_LO.toNat - 8 =
        totalAccsBytes ((s2PostPreDpairs.take pIdx).map (·.2.2)) + 88 := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hSpec : sz ≤ 464 ∧ spec.isDup = false ∧ 88 + sz ≤ spec.stride.toNat := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [s2PostPreDpairs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hPair
      rcases hPair with ⟨_, rfl, rfl⟩
      decide
  have hAddr : (AccountView.dataPtr (s2A pIdx) + UInt64.ofNat k).toNat =
      (AccountView.dataPtr (s2A pIdx)).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hAcc : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (s2A pIdx) + UInt64.ofNat k).toNat := by omega
  unfold s2FlatMem
  simp only [hAcc, ↓reduceIte]
  unfold fastSerializeMem
  rw [hAddr]
  simp only [show ¬ ((AccountView.dataPtr (s2A pIdx)).toNat + k < ACC_MEM_LO.toNat) by omega,
    show ¬ ((AccountView.dataPtr (s2A pIdx)).toNat + k - ACC_MEM_LO.toNat < 8) by omega,
    show (AccountView.dataPtr (s2A pIdx)).toNat + k - ACC_MEM_LO.toNat < 8 + totalAccsBytes s2Specs by omega,
    ↓reduceIte]
  rw [show (AccountView.dataPtr (s2A pIdx)).toNat + k - ACC_MEM_LO.toNat - 8 =
      totalAccsBytes ((s2PostPreDpairs.take pIdx).map (·.2.2)) + 88 + k by omega]
  exact fastReadAccs_at_idx s2PostPreDpairs pIdx ps sz spec k hPair hSpec.2.1 hk hSpec.2.2

private theorem cpiSlotByte_eq_fast (mem : Ptr → UInt8) (spec : SerializedAccSpec)
    (info : CpiAccountInfo) (ps : List BufPiece) (sz : Nat)
    (hLen : info.dataLen.toNat = sz)
    (hDat : ∀ k : Fin sz, mem (info.dataPtr + UInt64.ofNat k.val) = readPieces ps k.val)
    (off : Nat) : cpiSlotByte mem spec info off = fastSlotByte spec ps sz off := by
  unfold cpiSlotByte fastSlotByte
  rw [hLen]
  by_cases hd : spec.isDup
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    repeat (first | split | rfl)
    · rename_i hLt
      exact hDat ⟨off - 88, by omega⟩
    · rfl

private theorem readCpiAccs_eq_fast (mem : Ptr → UInt8) :
    ∀ (pairs : List (CpiAccountInfo × SerializedAccSpec))
      (dpairs : List (List BufPiece × Nat × SerializedAccSpec)),
      pairs.length = dpairs.length →
      (∀ j (h1 : j < pairs.length) (h2 : j < dpairs.length),
        (pairs[j]'h1).2 = (dpairs[j]'h2).2.2 ∧
        (pairs[j]'h1).1.dataLen.toNat = (dpairs[j]'h2).2.1 ∧
        ∀ k : Fin (dpairs[j]'h2).2.1,
          mem ((pairs[j]'h1).1.dataPtr + UInt64.ofNat k.val) = readPieces (dpairs[j]'h2).1 k.val) →
      ∀ rel, readCpiAccsMem mem rel pairs = fastReadAccsMem rel dpairs
  | [], [], _, _, _ => rfl
  | (info, spec) :: rest, (ps, sz, spec') :: drest, hLen, hAll, rel => by
    have h0 := hAll 0 (by simp) (by simp)
    dsimp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨hSp, hDl, hDat⟩
    subst hSp
    unfold readCpiAccsMem fastReadAccsMem
    split
    · exact cpiSlotByte_eq_fast mem spec info ps sz hDl hDat rel
    · exact readCpiAccs_eq_fast mem rest drest (by simpa using hLen)
        (fun j h1 h2 => hAll (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (rel - spec.stride.toNat)

theorem s2_marshal_flat :
    marshalCpiCalleeState fCoreProg s2FlatMem s2InvLit = some s2CoreCs := by
  have h := s2_flat_header_check
  unfold s2FlatHeaderCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hB, hSpecs⟩, hIx⟩, hRes⟩ := h
  cases hR : resolveCpiInfos s2FlatMem s2InvLit with
  | none => simp [hR] at hRes
  | some infos =>
    simp only [hR, Bool.and_eq_true, beq_iff_eq] at hRes
    obtain ⟨hLen7, hSlots⟩ := hRes
    have hSpEq : ∀ j (h1 : j < s2cSpecs.length) (h2 : j < s2cDpairs.length),
        s2cSpecs[j]'h1 = (s2cDpairs[j]'h2).2.2 := by decide
    have hSlotEq : ∀ j (h1 : j < infos.length) (h2 : j < s2cDpairs.length),
        (infos[j]'h1).dataLen.toNat = (s2cDpairs[j]'h2).2.1 ∧
        ∃ pIdx, s2CalleeParentIdx[j]? = some pIdx ∧
          (infos[j]'h1).dataPtr = AccountView.dataPtr (s2A pIdx) := by
      intro j h1 h2
      have hj := List.all_eq_true.mp hSlots j (List.mem_range.mpr (hLen7 ▸ h1))
      have hp : j < s2CalleeParentIdx.length := by
        have : s2CalleeParentIdx.length = 7 := rfl
        omega
      simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem h2,
        Bool.and_eq_true, beq_iff_eq] at hj
      exact ⟨hj.1, s2CalleeParentIdx[j]'hp, List.getElem?_eq_getElem hp, hj.2⟩
    have hDataEq : ∀ j (h1 : j < infos.length) (h2 : j < s2cDpairs.length),
        ∀ k : Fin (s2cDpairs[j]'h2).2.1,
          s2FlatMem ((infos[j]'h1).dataPtr + UInt64.ofNat k.val) = readPieces (s2cDpairs[j]'h2).1 k.val := by
      intro j h1 h2 k
      obtain ⟨_, pIdx, hpIdx, hPtr⟩ := hSlotEq j h1 h2
      rw [hPtr]
      have hParentMatch : s2PostPreDpairs[pIdx]? = some ((s2cDpairs[j]'h2).1, (s2cDpairs[j]'h2).2.1,
          (s2PostPreDpairs[pIdx]?.getD ([], 0, mkSpec fOwnerB systemProgId true false false 0)).2.2) := by
        match j, h2 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
          simp only [s2CalleeParentIdx, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hpIdx
          subst hpIdx
          rfl
      exact s2Flat_slot_data pIdx (List.mem_of_getElem? hpIdx) _ _ _ hParentMatch k.val k.isLt
    have hMemEq : marshalCpiCalleeMem fCoreProg s2FlatMem s2InvLit = s2CoreMem := by
      funext a
      unfold marshalCpiCalleeMem s2CoreMem fastSerializeMem
      have hIxSz : rIxCoreDep.size = 9 := rfl
      have hIxLen : s2InvLit.dataLen.toNat = 9 := rfl
      have hIxDl : s2InvLit.dataLen = 9 := rfl
      have hLenS : s2cSpecs.length = 7 := rfl
      rw [hR, hSpecs, hLenS, hIxSz, hIxLen, hIxDl]
      dsimp only [Option.getD_some]
      split
      · rfl
      · split
        · rfl
        · split
          · exact readCpiAccs_eq_fast s2FlatMem (infos.zip s2cSpecs) s2cDpairs
              (by simp [hLen7, s2cSpecs, s2cDpairs]) (fun j h1 h2 => by
                have h1i : j < infos.length := by
                  simp only [List.length_zip, hLen7, s2cSpecs, List.length_cons, List.length_nil,
                    Nat.min_self] at h1
                  omega
                have h1s : j < s2cSpecs.length := by
                  simp only [List.length_zip, hLen7, s2cSpecs, List.length_cons, List.length_nil,
                    Nat.min_self] at h1
                  exact h1
                simp only [List.getElem_zip]
                exact ⟨hSpEq j h1s h2, (hSlotEq j h1i h2).1, hDataEq j h1i h2⟩) _
          · split
            · rfl
            · split
              · rename_i _ _ _ _ hLt
                exact eq_of_beq (List.all_eq_true.mp hIx _ (List.mem_range.mpr (by omega)))
              · split
                · rfl
                · rfl
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith
    simp only [hB, ↓reduceIte, hSpecs, hMemEq]
    rfl

#print axioms s2_marshal_flat

end Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal."
