import Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 CPI Memory Congruence Part A (Privileges, Resolution, Marshaling, Issue #163)

Transports `cpiMetaAllowsWrite`, `cpiMetaAllowsSign`, `cpiPrivilegesValid`, `resolveCpiInfos`,
`cpiCalleeAccSpecs`, and `marshalCpiCalleeState` between `m` and `s2FlatMem` for `s2InvLit`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCongrA

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU

theorem callerPriv_eq {m : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    {info : CpiAccountInfo} (hMem : info ∈ s2InvLit.infos) :
    cpiCallerPrivileges s2InvLit.callerSlotPrivileges m info =
      cpiCallerPrivileges s2InvLit.callerSlotPrivileges s2FlatMem info := by
  have hL := (infoInAcc_elim (info_in_acc hMem)).2.2.2.2.1
  have ⟨hLo, hHi⟩ := of_decide_eq_true hL
  have ⟨hLLo, _⟩ := of_decide_eq_true (infoInAcc_elim (info_in_acc hMem)).2.2.2.1
  have hAc : 71 ≤ ACC_MEM_LO.toNat := by decide
  have hSub : info.lamportsPtr - 70 = (info.lamportsPtr - 71) + 1 := by
    have h70 : (70 : UInt64) ≤ info.lamportsPtr := by
      show (70 : UInt64).toNat ≤ info.lamportsPtr.toNat
      have : (70 : UInt64).toNat = 70 := rfl
      omega
    have h71 : (71 : UInt64) ≤ info.lamportsPtr := by
      show (71 : UInt64).toNat ≤ info.lamportsPtr.toNat
      have : (71 : UInt64).toNat = 71 := rfl
      omega
    have h70n : (70 : UInt64).toNat = 70 := rfl
    have h71n : (71 : UInt64).toNat = 71 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_lt (by
      rw [UInt64.toNat_sub_of_le _ _ h71]
      omega),
      UInt64.toNat_sub_of_le _ _ h70, UInt64.toNat_sub_of_le _ _ h71]
    omega
  unfold cpiCallerPrivileges
  cases s2InvLit.callerSlotPrivileges info.lamportsPtr with
  | some _ => rfl
  | none =>
    cases s2InvLit.callerSlotPrivileges info.keyPtr with
    | some _ => rfl
    | none =>
      have h1 : m ((info.lamportsPtr - 71) + 1) = s2FlatMem ((info.lamportsPtr - 71) + 1) :=
        span_acc_eq hAcc hL (k := 1) (by decide)
      rw [hAcc (info.lamportsPtr - 71) hLo, hSub, h1]

theorem metaAllowsWrite_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    {info : CpiAccountInfo} (hMem : info ∈ s2InvLit.infos) :
    cpiMetaAllowsWrite m s2InvLit info = cpiMetaAllowsWrite s2FlatMem s2InvLit info := by
  have hMp : s2InvLit.metasPtr = s2Buf + 40 := rfl
  have hMl : s2InvLit.metasLen.toNat = 7 := rfl
  unfold cpiMetaAllowsWrite
  rw [callerPriv_eq hAcc hMem, hMp, hMl, hMetas]
  split
  · rfl
  · exact list_any_congr fun mt hMt => by
      rw [memEq32_acc hAcc (infoInAcc_elim (info_in_acc hMem)).1
        (List.all_eq_true.mp s2_inv_ptrs_ok.2.2.1 mt hMt)]

theorem metaAllowsSign_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    {info : CpiAccountInfo} (hMem : info ∈ s2InvLit.infos) :
    cpiMetaAllowsSign m s2InvLit info = cpiMetaAllowsSign s2FlatMem s2InvLit info := by
  have hMp : s2InvLit.metasPtr = s2Buf + 40 := rfl
  have hMl : s2InvLit.metasLen.toNat = 7 := rfl
  have hSl : s2InvLit.seedsLen = 0 := rfl
  unfold cpiMetaAllowsSign
  rw [callerPriv_eq hAcc hMem, hSl, hMp, hMl, hMetas]
  have hS : cpiSignedBySeeds m s2InvLit.callerProgramId info.keyPtr s2InvLit.seedsPtr 0 =
      cpiSignedBySeeds s2FlatMem s2InvLit.callerProgramId info.keyPtr s2InvLit.seedsPtr 0 := by
    simp [cpiSignedBySeeds]
  rw [hS]
  split
  · rfl
  · refine congrArg (fun b => ((cpiCallerPrivileges s2InvLit.callerSlotPrivileges s2FlatMem info).1 ||
        cpiSignedBySeeds s2FlatMem s2InvLit.callerProgramId info.keyPtr s2InvLit.seedsPtr 0) && b) ?_
    exact list_any_congr fun mt hMt => by
      rw [memEq32_acc hAcc (infoInAcc_elim (info_in_acc hMem)).1
        (List.all_eq_true.mp s2_inv_ptrs_ok.2.2.1 mt hMt)]

theorem privValid_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    cpiPrivilegesValid m s2InvLit = cpiPrivilegesValid s2FlatMem s2InvLit := by
  have hMp : s2InvLit.metasPtr = s2Buf + 40 := rfl
  have hMl : s2InvLit.metasLen.toNat = 7 := rfl
  have hSl : s2InvLit.seedsLen = 0 := rfl
  unfold cpiPrivilegesValid
  rw [hMp, hMl, hSl, hMetas]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · apply list_all_congr
        intro mt hMt
        have hPk := List.all_eq_true.mp s2_inv_ptrs_ok.2.2.1 mt hMt
        have hFind : s2InvLit.infos.find? (fun info => memEq32 m info.keyPtr mt.pubkeyPtr) =
            s2InvLit.infos.find? (fun info => memEq32 s2FlatMem info.keyPtr mt.pubkeyPtr) :=
          list_find?_congr fun info hI => memEq32_acc hAcc (infoInAcc_elim (info_in_acc hI)).1 hPk
        rw [hFind]
        cases hF : s2InvLit.infos.find? (fun info => memEq32 s2FlatMem info.keyPtr mt.pubkeyPtr) with
        | none => rfl
        | some info =>
          dsimp only
          rw [callerPriv_eq hAcc (List.mem_of_find?_eq_some hF)]
          rfl

theorem resolve_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    resolveCpiInfos m s2InvLit = resolveCpiInfos s2FlatMem s2InvLit := by
  have hMp : s2InvLit.metasPtr = s2Buf + 40 := rfl
  have hMl : s2InvLit.metasLen.toNat = 7 := rfl
  have hMap : (decodeCpiMetas m (s2Buf + 40) 7).map (cpiMetaKey m) =
      (decodeCpiMetas s2FlatMem (s2Buf + 40) 7).map (cpiMetaKey s2FlatMem) := by
    rw [hMetas]
    exact List.map_congr_left fun mt hMt =>
      memReadPubkey_acc hAcc (List.all_eq_true.mp s2_inv_ptrs_ok.2.2.1 mt hMt)
  have hRk : ∀ ks, resolveKeys (cpiInfoKey m) s2InvLit.infos ks =
      resolveKeys (cpiInfoKey s2FlatMem) s2InvLit.infos ks := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      unfold resolveKeys
      have hF : resolveKey (cpiInfoKey m) s2InvLit.infos k =
          resolveKey (cpiInfoKey s2FlatMem) s2InvLit.infos k := by
        unfold resolveKey
        exact list_find?_congr fun info hI => by
          rw [cpiInfoKey, cpiInfoKey, memReadPubkey_acc hAcc (infoInAcc_elim (info_in_acc hI)).1]
      rw [hF, ih]
  unfold resolveCpiInfos
  rw [hMp, hMl, hMap]
  exact hRk _

theorem specsAux_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    ∀ (seen : List Pubkey) (infos : List CpiAccountInfo),
      (∀ info ∈ infos, info ∈ s2InvLit.infos) →
      cpiCalleeAccSpecsAux m s2InvLit seen infos =
        cpiCalleeAccSpecsAux s2FlatMem s2InvLit seen infos
  | _, [], _ => rfl
  | seen, info :: rest, hSub => by
    have hI := hSub info List.mem_cons_self
    have ⟨hK, hSl, hO, hL, _, _, _⟩ := infoInAcc_elim (info_in_acc hI)
    have hKey : cpiInfoKey m info = cpiInfoKey s2FlatMem info := memReadPubkey_acc hAcc hK
    have hSpec : cpiCalleeAccSpec m s2InvLit info = cpiCalleeAccSpec s2FlatMem s2InvLit info := by
      have hS0 : m (info.keyPtr - ABI.accKeyOffset) = s2FlatMem (info.keyPtr - ABI.accKeyOffset) := by
        simpa [u64_add_0] using span_acc_eq hAcc hSl (k := 0) (by decide)
      have hSe : m (info.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) =
          s2FlatMem (info.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) :=
        span_acc_eq hAcc hSl (k := 3) (by decide)
      unfold cpiCalleeAccSpec
      dsimp only
      rw [metaAllowsSign_eq hMetas hAcc hI, metaAllowsWrite_eq hMetas hAcc hI,
        memReadPubkey_acc hAcc hK, memReadPubkey_acc hAcc hO,
        memReadU64_acc hAcc hL (by decide), hS0, hSe]
    unfold cpiCalleeAccSpecsAux
    dsimp only
    rw [hKey, hSpec, specsAux_eq hMetas hAcc (cpiInfoKey s2FlatMem info :: seen) rest
      (fun x hx => hSub x (List.mem_cons_of_mem info hx))]

theorem specs_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    cpiCalleeAccSpecs m s2InvLit = cpiCalleeAccSpecs s2FlatMem s2InvLit := by
  unfold cpiCalleeAccSpecs cpiCalleeAccSpecsOf
  rw [resolve_eq hMetas hAcc, s2_resolve_flat]
  exact specsAux_eq hMetas hAcc [] s2InvLit.infos (fun _ h => h)

theorem marshal_eq {m : Ptr → UInt8}
    (hMetas : decodeCpiMetas m (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7)
    (hIx : ∀ k < 9, m (s2Buf + 544 + UInt64.ofNat k) = s2FlatMem (s2Buf + 544 + UInt64.ofNat k))
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    marshalCpiCalleeState fCoreProg m s2InvLit = marshalCpiCalleeState fCoreProg s2FlatMem s2InvLit := by
  have hB : cpiCalleeMarshalBoundsBool m s2InvLit = cpiCalleeMarshalBoundsBool s2FlatMem s2InvLit := by
    unfold cpiCalleeMarshalBoundsBool
    rw [resolve_eq hMetas hAcc, specs_eq hMetas hAcc]
  have hMem : marshalCpiCalleeMem fCoreProg m s2InvLit =
      marshalCpiCalleeMem fCoreProg s2FlatMem s2InvLit := by
    funext a
    unfold marshalCpiCalleeMem
    rw [resolve_eq hMetas hAcc, specs_eq hMetas hAcc]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · have hR : ∀ (ps : List (CpiAccountInfo × SerializedAccSpec)) (rel : Nat),
              (∀ p ∈ ps, p.1 ∈ s2InvLit.infos) →
              readCpiAccsMem m rel ps = readCpiAccsMem s2FlatMem rel ps := by
            intro ps
            induction ps with
            | nil =>
              intro _ _
              rfl
            | cons p rest ih =>
              intro rel hP
              unfold readCpiAccsMem
              split
              · unfold cpiSlotByte
                by_cases hLt : rel < 88 + p.1.dataLen.toNat
                · by_cases h88 : rel < 88
                  · simp only [h88, ↓reduceIte]
                  · have hEq := span_acc_eq hAcc
                      (infoInAcc_elim (info_in_acc (hP p List.mem_cons_self))).2.2.2.2.2.1
                      (k := rel - 88) (by omega)
                    rw [hEq]
                · simp only [hLt, ↓reduceIte]
              · exact ih _ (fun x hx => hP x (List.mem_cons_of_mem p hx))
          apply hR
          intro p hp
          have h1 := List.of_mem_zip hp
          rw [s2_resolve_flat] at h1
          exact h1.1
        · split
          · rfl
          · split
            · rename_i hLt
              have hDL : s2InvLit.dataLen.toNat = 9 := rfl
              exact hIx _ (by omega)
            · rfl
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [hB, hMem, specs_eq hMetas hAcc]

#print axioms marshal_eq

end Percolator.Verify.TypedInsResolvedExitWitnessDepCongrA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCongrA."
