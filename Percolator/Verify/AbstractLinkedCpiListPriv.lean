import Percolator.Verify.AbstractOracleLinkedPriv
import LeanSVM.Verify.Hygiene

/-!
List-generic callee privileges of a staged linked CPI (Issue #176).

For a marshalled wire with an arbitrary entry list `es` (account view, write flag, sign flag) whose views are
`es.map (·.1)` and whose keys in the syscall state are pairwise distinct, `list_allows` computes the callee
privileges of the `k`-th account info exactly: it is writable for the callee iff the `k`-th write flag is
set, and a signer for the callee iff the `k`-th sign flag is set. The positive direction uses the runtime
privilege check of the syscall (`cpiPrivilegesValid`), the negative one the distinct keys.
-/
namespace Percolator.Verify.AbstractLinkedCpiListPriv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractOracleLinkedPriv

theorem metasList_length : ∀ es : List MetaEntry, (expectedCpiMetasList es).length = es.length
  | [] => rfl
  | (_, _, _) :: rest => congrArg Nat.succ (metasList_length rest)

theorem metasList_getElem : ∀ (es : List MetaEntry) (k : Nat) (hk : k < es.length),
    (expectedCpiMetasList es)[k]'(metasList_length es ▸ hk) =
      expectedCpiMeta (es[k]'hk).1 (es[k]'hk).2.1 (es[k]'hk).2.2
  | (_, _, _) :: _, 0, _ => rfl
  | (_, _, _) :: rest, k + 1, hk => metasList_getElem rest k (Nat.lt_of_succ_lt_succ hk)

theorem infosList_length (s : SvmState) : ∀ (p : Ptr) (vs : List AccountView),
    (expectedCpiInfosList s p vs).length = vs.length
  | _, [] => rfl
  | p, _ :: rest => congrArg Nat.succ (infosList_length s (p + 56) rest)

theorem infosList_getElem (s : SvmState) : ∀ (p : Ptr) (vs : List AccountView) (k : Nat) (hk : k < vs.length),
    ∃ pI, (expectedCpiInfosList s p vs)[k]'(infosList_length s p vs ▸ hk) = expectedCpiInfo s pI (vs[k]'hk)
  | p, _ :: _, 0, _ => ⟨p, rfl⟩
  | p, _ :: rest, k + 1, hk => infosList_getElem s (p + 56) rest k (Nat.lt_of_succ_lt_succ hk)

/-- The key of an account view as read in the syscall state. -/
abbrev keyAt (u : SvmState) (a : AccountView) : Pubkey := memReadPubkey u.mem (AccountView.keyPtr a)

section Allows
variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
  {es : List MetaEntry}

private theorem decoded_getElem? (wire : CpiInvokeSpec s u call program ix es (es.map (·.1)))
    {k : Nat} (hk : k < es.length) :
    (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? =
      some (expectedCpiMeta (es[k]'hk).1 (es[k]'hk).2.1 (es[k]'hk).2.2) := by
  rw [wire.metas, List.getElem?_eq_getElem (metasList_length es ▸ hk), metasList_getElem es k hk]

private theorem info_keyPtr (wire : CpiInvokeSpec s u call program ix es (es.map (·.1)))
    {k : Nat} (hk : k < es.length) (hkI : k < (call.inv u).infos.length) :
    ((call.inv u).infos[k]'hkI).keyPtr = AccountView.keyPtr (es[k]'hk).1 := by
  obtain ⟨pI, hEl⟩ := infosList_getElem s call.infosPtr (es.map (·.1)) k (by simpa using hk)
  have h : (call.inv u).infos[k]'hkI = expectedCpiInfo s pI ((es.map (·.1))[k]'(by simpa using hk)) := by
    simp only [wire.infos]
    exact hEl
  rw [h, List.getElem_map]
  rfl

private theorem any_meta_false (wire : CpiInvokeSpec s u call program ix es (es.map (·.1)))
    (hNd : (es.map (fun e => keyAt u e.1)).Nodup) {k : Nat} (hk : k < es.length)
    (flag : CpiAccountMeta → Bool) (hFlag : ∀ j (hj : j < es.length),
      flag (expectedCpiMeta (es[j]'hj).1 (es[j]'hj).2.1 (es[j]'hj).2.2) = true → j ≠ k) :
    (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).any
      (fun m => flag m && memEq32 u.mem (AccountView.keyPtr (es[k]'hk).1) m.pubkeyPtr) = false := by
  rw [wire.metas]
  apply Bool.eq_false_iff.mpr
  intro hAny
  obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hAny
  obtain ⟨j, hjL, rfl⟩ := List.getElem_of_mem hm
  have hj : j < es.length := metasList_length es ▸ hjL
  rw [metasList_getElem es j hj, Bool.and_eq_true] at hc
  have hKey : keyAt u (es[k]'hk).1 = keyAt u (es[j]'hj).1 := (memEq32_iff_memReadPubkey u.mem _ _).mp hc.2
  have hPw := List.pairwise_iff_getElem.mp hNd
  have hIdx : k = j := by
    rcases Nat.lt_trichotomy k j with h | h | h
    · exact absurd (by rw [List.getElem_map, List.getElem_map]
                       exact hKey) (hPw k j (by simpa using hk) (by simpa using hj) h)
    · exact h
    · exact absurd (by rw [List.getElem_map, List.getElem_map]
                       exact hKey.symm) (hPw j k (by simpa using hj) (by simpa using hk) h)
  exact hFlag j hj hc.1 hIdx.symm

/-- **Exact callee privileges of the `k`-th info**: writable iff the write flag is set, signer iff the sign
    flag is set. -/
theorem list_allows (wire : CpiInvokeSpec s u call program ix es (es.map (·.1)))
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hNd : (es.map (fun e => keyAt u e.1)).Nodup) {k : Nat} (hk : k < es.length)
    (hkI : k < (call.inv u).infos.length) :
    cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = ((es[k]'hk).2.1 != 0) ∧
    cpiMetaAllowsSign u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = ((es[k]'hk).2.2 != 0) := by
  obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
    cases es with
    | nil => exact absurd hk (Nat.not_lt_zero _)
    | cons e0 rest => exact ⟨e0, rest, rfl⟩
  obtain ⟨hMLne, hMPne, hCheck⟩ := metas_check wire hRes hPriv
  have hMk := decoded_getElem? wire hk
  obtain ⟨hkM, hmEl⟩ := List.getElem_of_getElem? hMk
  have hc := hCheck k hkM hkI
  rw [hmEl] at hc
  have hKP := info_keyPtr wire hk hkI
  have hSelf : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr
      (AccountView.keyPtr ((e0 :: rest)[k]'hk).1) = true :=
    (memEq32_iff_memReadPubkey u.mem _ _).mpr (by rw [hKP])
  have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by simp [hMLne, hMPne]
  constructor
  · cases hw : (((e0 :: rest)[k]'hk).2.1 != 0) with
    | true =>
      refine cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k _ ?_
      have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem
          ((call.inv u).infos[k]'hkI)).2 = true := by
        have h1 := hc.1
        simp only [expectedCpiMeta, hw, Bool.not_true, Bool.false_or] at h1
        exact h1
      simp [cpiCalleeIsWritable, hCw, hMLne, hMPne, hMk, expectedCpiMeta, hw, hSelf]
    | false =>
      unfold cpiMetaAllowsWrite
      split
      · rfl
      · rw [hKP]
        exact any_meta_false wire hNd hk (fun m => m.isWritable) fun j hj hT hjk => by
          subst hjk
          simp only [expectedCpiMeta] at hT
          exact absurd (hw.symm.trans hT) (by decide)
  · cases hs : (((e0 :: rest)[k]'hk).2.2 != 0) with
    | true =>
      apply cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) k
      have hAuth : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).1 ||
          cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[k]'hkI).keyPtr
            (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
        have h2 := hc.2
        simp only [expectedCpiMeta, hs, Bool.not_true, Bool.false_or] at h2
        exact h2
      unfold cpiCalleeIsSigner
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hAuth, expectedCpiMeta, hs, hSelf, Bool.and_self]
    | false =>
      unfold cpiMetaAllowsSign
      split
      · rfl
      · rw [hKP]
        have hF := any_meta_false wire hNd hk (fun m => m.isSigner) fun j hj hT hjk => by
          subst hjk
          simp only [expectedCpiMeta] at hT
          exact absurd (hs.symm.trans hT) (by decide)
        simp only [hF, Bool.and_false]

end Allows

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListPriv."
end Percolator.Verify.AbstractLinkedCpiListPriv
