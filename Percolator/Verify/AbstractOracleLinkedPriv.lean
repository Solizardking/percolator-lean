import Percolator.Verify.AbstractCoreCpiEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Positional resolution and privilege facts for the 2-account Core `UpdateOracle` CPI (Issue #176).

`resolve_positional` is list-generic: a marshalled wire whose views have pairwise distinct keys resolves its
metas positionally. The privilege lemmas are for the oracle shape `[(mkt, writable), (auth, signer)]`: the
market info is writable, the authority info is a signer, and any info with another key is neither.
-/
namespace Percolator.Verify.AbstractOracleLinkedPriv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs

theorem above_accKey {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {a : AccountView} (wa : AccWindow a) : accKey u a = accKey s a := by
  have h1 := wa.1
  have h2 := wa.2
  have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hk : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    wire.above x (Nat.le_trans hi (by
      unfold inSpan at hx
      omega))

theorem infos_map_key {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {allViews : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries allViews) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (p : Ptr) (vs : List AccountView), (∀ a ∈ vs, AccWindow a) →
      (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s)
  | _, [], _ => rfl
  | p, a :: rest, wins => by
    simp only [expectedCpiInfosList, List.map_cons]
    exact congr (congrArg List.cons ((memReadPubkey_eq_readPubkey u _).trans
      (above_accKey wire hi (wins a List.mem_cons_self))))
      (infos_map_key wire hi (p + 56) rest fun b hb => wins b (List.mem_cons_of_mem _ hb))

theorem metas_map_key {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {allEntries : List MetaEntry} {allViews : List AccountView}
    (wire : CpiInvokeSpec s u call program ix allEntries allViews) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (es : List MetaEntry), (∀ e ∈ es, AccWindow e.1) →
      (expectedCpiMetasList es).map (cpiMetaKey u.mem) = es.map (fun e => accKey s e.1)
  | [], _ => rfl
  | (a, w, sg) :: rest, wins => by
    simp only [expectedCpiMetasList, List.map_cons]
    exact congr (congrArg List.cons ((memReadPubkey_eq_readPubkey u _).trans
      (above_accKey wire hi (wins (a, w, sg) List.mem_cons_self))))
      (metas_map_key wire hi rest fun b hb => wins b (List.mem_cons_of_mem _ hb))

/-- A wire whose views have pairwise distinct keys, listed in meta order, resolves positionally. -/
theorem resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hEV : entries.map (fun e => e.1) = views) (wins : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    inv.infos = expectedCpiInfosList s call.infosPtr views := by
  intro inv
  have hInfos := wire.infos
  have hMapI : inv.infos.map (cpiInfoKey u.mem) = views.map (accKey s) := by
    rw [hInfos]
    exact infos_map_key wire hi call.infosPtr _ wins
  have hNdI : (inv.infos.map (cpiInfoKey u.mem)).Nodup := hMapI ▸ nodup
  have hMapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, hMapI, ← hEV, List.map_map]
    exact metas_map_key wire hi _ (fun e he => wins e.1 (hEV ▸ List.mem_map_of_mem he))
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [hMapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNdI
  have hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNdI
  exact ⟨hRes, hSpecs, hNdI, hInfos⟩

theorem metas_check {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {e0 : MetaEntry} {es : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix (e0 :: es) views)
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    (call.inv u).metasLen ≠ 0 ∧ (call.inv u).metasPtr ≠ 0 ∧
    ∀ (k : Nat) (hkM : k < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length)
      (hkI : k < (call.inv u).infos.length),
      let m := (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]'hkM
      let info := (call.inv u).infos[k]'hkI
      (!m.isWritable || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).2) = true ∧
      (!m.isSigner || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId info.keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  cases Option.some.inj (hResP.symm.trans hRes)
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have h1 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length =
        (expectedCpiMetasList (e0 :: es)).length := by rw [wire.metas]
    have h2 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    obtain ⟨a, w, sg⟩ := e0
    simp [expectedCpiMetasList, h2] at h1
  exact ⟨hMLne, hMLZ hMLne, hCheck⟩

private theorem memEq32_false_of_ne {m : Ptr → UInt8} {p q : Ptr}
    (hne : memReadPubkey m p ≠ memReadPubkey m q) : memEq32 m p q = false := by
  by_cases h : memReadU64 m p = memReadU64 m q
  · by_cases h8 : memReadU64 m (p + 8) = memReadU64 m (q + 8)
    · by_cases h16 : memReadU64 m (p + 16) = memReadU64 m (q + 16)
      · by_cases h24 : memReadU64 m (p + 24) = memReadU64 m (q + 24)
        · exfalso
          apply hne
          simp only [memReadPubkey]
          rw [h, h8, h16, h24]
        · simp [memEq32, h, h8, h16, h24]
      · simp [memEq32, h, h8, h16]
    · simp [memEq32, h, h8]
  · simp [memEq32, h]

section Shape
variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
  {a0 a1 : AccountView}

/-- The market info (position 0) is writable for the callee. -/
theorem allows_write0 (wire : CpiInvokeSpec s u call program ix [(a0, 1, 0), (a1, 0, 1)] [a0, a1])
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr [a0, a1])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) (h0 : 0 < (call.inv u).infos.length) :
    cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[0]'h0) = true := by
  obtain ⟨hMLne, hMPne, hCheck⟩ := metas_check wire hRes hPriv
  have hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? =
      some (expectedCpiMeta a0 1 0) := by
    rw [wire.metas]
    rfl
  obtain ⟨hkM, hmEl⟩ := List.getElem_of_getElem? hMk
  have hc := (hCheck 0 hkM h0).1
  rw [hmEl] at hc
  have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[0]'h0)).2 = true := by
    simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
    exact hc.resolve_left (by decide)
  refine cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) 0 ((call.inv u).infos[0]'h0) ?_
  have hiEl : (call.inv u).infos[0]'h0 = expectedCpiInfo s call.infosPtr a0 := by
    simp only [hInfos]
    rfl
  have hEq32 : memEq32 u.mem ((call.inv u).infos[0]'h0).keyPtr (expectedCpiMeta a0 1 0).pubkeyPtr = true :=
    hiEl.symm ▸ (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
  have hWrtTrue : (expectedCpiMeta a0 1 0).isWritable = true := rfl
  simp [cpiCalleeIsWritable, hCw, hMLne, hMPne, hMk, hWrtTrue, hEq32]

/-- The authority info (position 1) is a signer for the callee. -/
theorem allows_sign1 (wire : CpiInvokeSpec s u call program ix [(a0, 1, 0), (a1, 0, 1)] [a0, a1])
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr [a0, a1])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) (h1 : 1 < (call.inv u).infos.length) :
    cpiMetaAllowsSign u.mem (call.inv u) ((call.inv u).infos[1]'h1) = true := by
  obtain ⟨hMLne, hMPne, hCheck⟩ := metas_check wire hRes hPriv
  have hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? =
      some (expectedCpiMeta a1 0 1) := by
    rw [wire.metas]
    rfl
  obtain ⟨hkM, hmEl⟩ := List.getElem_of_getElem? hMk
  have hc := (hCheck 1 hkM h1).2
  rw [hmEl] at hc
  have hAuth : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[1]'h1)).1 ||
      cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[1]'h1).keyPtr
        (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
    simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc ⊢
    rcases hc with (hF | hA) | hB
    · exact absurd hF (by decide)
    · exact Or.inl hA
    · exact Or.inr hB
  have hKeyEq : ((call.inv u).infos[1]'h1).keyPtr = (expectedCpiMeta a1 0 1).pubkeyPtr := by
    simp only [hInfos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero]
    rfl
  apply cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 1 ((call.inv u).infos[1]'h1)
  unfold cpiCalleeIsSigner
  have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
    simp [hMLne, hMPne]
  have hEq32 : memEq32 u.mem ((call.inv u).infos[1]'h1).keyPtr (expectedCpiMeta a1 0 1).pubkeyPtr = true :=
    (memEq32_iff_memReadPubkey u.mem _ _).mpr (by rw [hKeyEq])
  simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hAuth, hEq32]
  rfl

/-- An info whose key is not the market key is not writable for the callee. -/
theorem disallows_write {info : CpiAccountInfo}
    (wire : CpiInvokeSpec s u call program ix [(a0, 1, 0), (a1, 0, 1)] [a0, a1])
    (hNe0 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a0)) :
    cpiMetaAllowsWrite u.mem (call.inv u) info = false := by
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [wire.metas]
    simp [expectedCpiMetasList, expectedCpiMeta, memEq32_false_of_ne hNe0]

/-- An info whose key is not the authority key is not a signer for the callee. -/
theorem disallows_sign {info : CpiAccountInfo}
    (wire : CpiInvokeSpec s u call program ix [(a0, 1, 0), (a1, 0, 1)] [a0, a1])
    (hNe1 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a1)) :
    cpiMetaAllowsSign u.mem (call.inv u) info = false := by
  unfold cpiMetaAllowsSign
  split
  · rfl
  · rw [wire.metas]
    simp [expectedCpiMetasList, expectedCpiMeta, memEq32_false_of_ne hNe1]

end Shape

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedPriv."
end Percolator.Verify.AbstractOracleLinkedPriv
