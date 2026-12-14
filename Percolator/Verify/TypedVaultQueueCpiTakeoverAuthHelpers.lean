import Percolator.Verify.TypedVaultQueueCpiLiqPost
import Percolator.Verify.TypedVaultQueueCpiSys
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas and slot-7 geometry (`TakeoverSlot7Geom`) for the universal `AuthenticCpi`
Core Op 12 (`handleLiquidate`) takeover CPI proof.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiSys

theorem sysInvokeSignedC_ok0 {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s t : SvmState} (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    let res := s.cpiHandler s.mem inv
    cpiPrivilegesValid s.mem inv = true ∧ res.1 = 0 ∧
    cpiDataLensValid s.mem res.2 inv inv.infos = true ∧
    ∀ x : Ptr, t.mem x =
      if cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) then res.2 x else s.mem x := by
  intro inv res
  unfold sysInvokeSignedC at hCall
  split at hCall
  · cases hCall
  · dsimp only at hCall
    split at hCall
    · cases hCall
    · split at hCall
      · cases hCall
      · split at hCall
        · cases hCall
        · split at hCall
          · cases hCall
          · split at hCall
            · cases hCall
            · split at hCall
              · cases hCall
              · rename_i hPriv _ hRc _ hLens _
                cases hCall
                refine ⟨by cases hP : cpiPrivilegesValid s.mem inv
                           · simp [inv, hP] at hPriv
                           · rfl,
                  by cases hEq : (res.1 == 0)
                     · exact absurd (by simp [res, inv, bne, hEq]) hRc
                     · exact beq_iff_eq.mp hEq,
                  by cases hL : cpiDataLensValid s.mem res.2 inv inv.infos
                     · simp [inv, res, hL] at hLens
                     · rfl,
                  fun x => by
                    dsimp only
                    rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf s inv)]
                    rfl⟩

theorem resolved_at_k {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length) {mi : CpiAccountInfo}
    (hMi : cpiMetaInfo mem inv k = some mi) : resolved[k]'hk = mi := by
  have hLen := resolveCpiInfos_length hRes
  have hML := decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat
  have hm : k < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hGe := resolveCpiInfos_getElem hRes hm hk
  unfold cpiMetaInfo at hMi
  rw [List.getElem?_eq_getElem hm, Option.bind_some] at hMi
  exact Option.some.inj (hGe.symm.trans hMi)

theorem commitOne_at_owner {mem cur : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {mi : CpiAccountInfo} {k : Nat}
    (hAllow : cpiMetaAllowsWrite mem inv mi = true) (hk : k < 32)
    (hOwnNW : mi.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (hOL : spansDisjoint mi.ownerPtr 32 mi.lamportsPtr 8)
    (hOL8 : spansDisjoint mi.ownerPtr 32 (mi.lamportsPtr + 8) 8)
    (hOI : spansDisjoint mi.ownerPtr 32 (mi.infoPtr + 16) 8)
    (hOD : spansDisjoint mi.ownerPtr 32 mi.dataPtr mi.dataLen) :
    commitOneCpiAccount mem inv cs' slotPtr mi cur (mi.ownerPtr + UInt64.ofNat k) =
      cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat k) := by
  unfold commitOneCpiAccount
  simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hS0 : ∀ f : UInt64 → UInt8, (if decide (mi.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
      memWriteU64 f mi.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)) else f)
      (mi.ownerPtr + UInt64.ofNat k) = f (mi.ownerPtr + UInt64.ofNat k) := by
    intro f
    split
    · rename_i hNW
      exact memWriteU64_outside f mi.lamportsPtr _ _ (of_decide_eq_true hNW)
        (span_not_in8 (spansDisjoint_symm hOL) hk hOwnNW)
    · rfl
  rw [hS0]
  unfold memPatchRange
  have hND := span_not_nat (spansDisjoint_symm hOD) hk hOwnNW
  have hNL := span_not_nat (spansDisjoint_symm hOL8) hk hOwnNW
  have hNI := span_not_nat (spansDisjoint_symm hOI) hk hOwnNW
  simp only [inSpanNat, show (8 : UInt64).toNat = 8 from rfl] at hND hNL hNI
  have hSub : (mi.ownerPtr + UInt64.ofNat k).toNat - mi.ownerPtr.toNat = k := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hInO : mi.ownerPtr.toNat ≤ (mi.ownerPtr + UInt64.ofNat k).toNat ∧
      (mi.ownerPtr + UInt64.ofNat k).toNat < mi.ownerPtr.toNat + 32 := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  simp only [hND, hNL, hNI, hInO.1, hInO.2, and_self, ↓reduceIte, hSub]

theorem commitOne_at_len {mem cur : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {mi : CpiAccountInfo} {k : Nat}
    (hAllow : cpiMetaAllowsWrite mem inv mi = true) (hk : k < 8)
    (hLenNW : (mi.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (hL8L : spansDisjoint (mi.lamportsPtr + 8) 8 mi.lamportsPtr 8)
    (hL8D : spansDisjoint (mi.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen) :
    commitOneCpiAccount mem inv cs' slotPtr mi cur (mi.lamportsPtr + 8 + UInt64.ofNat k) =
      cs'.mem (slotPtr + ABI.accDataLenOffset + UInt64.ofNat k) := by
  unfold commitOneCpiAccount
  simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hS0 : ∀ f : UInt64 → UInt8, (if decide (mi.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
      memWriteU64 f mi.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)) else f)
      (mi.lamportsPtr + 8 + UInt64.ofNat k) = f (mi.lamportsPtr + 8 + UInt64.ofNat k) := by
    intro f
    split
    · rename_i hNW
      exact memWriteU64_outside f mi.lamportsPtr _ _ (of_decide_eq_true hNW)
        (span_not_in8 (spansDisjoint_symm hL8L) hk hLenNW)
    · rfl
  rw [hS0]
  unfold memPatchRange
  have hND := span_not_nat (spansDisjoint_symm hL8D) hk hLenNW
  simp only [inSpanNat] at hND
  have hSub : (mi.lamportsPtr + 8 + UInt64.ofNat k).toNat - (mi.lamportsPtr + 8).toNat = k := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hInL : (mi.lamportsPtr + 8).toNat ≤ (mi.lamportsPtr + 8 + UInt64.ofNat k).toNat ∧
      (mi.lamportsPtr + 8 + UInt64.ofNat k).toNat < (mi.lamportsPtr + 8).toNat + 8 := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  simp only [hND, hInL.1, hInL.2, and_self, ↓reduceIte, hSub]

private theorem commitGo_after_clean {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs' : SvmState} {x : Ptr} :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec) (cur : UInt64 → UInt8),
      (∀ k (hk : k < infos.length) (hks : k < specs.length), (specs[k]'hks).isDup = false →
        ∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs (idx + k)) (infos[k]'hk) c' x = c' x) →
      commitCpiCalleeWritableGo mem inv allSpecs cs' idx infos specs cur x = cur x
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | idx, info :: rI, spec :: rS, cur, hClean => by
    unfold commitCpiCalleeWritableGo
    have hEq : (if spec.isDup then cur else
        commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs idx) info cur) x = cur x := by
      cases hD : spec.isDup
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hClean 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hD cur
      · rfl
    rw [commitGo_after_clean (idx + 1) rI rS _ (fun k hk hks hnd c' => by
      have h := hClean (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hks) hnd c'
      rwa [show idx + (k + 1) = idx + 1 + k by omega] at h), hEq]

private theorem commitGo_at_target {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs' : SvmState} {x : Ptr} {val : UInt8} :
    ∀ (t idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec) (cur : UInt64 → UInt8),
      (ht : t < infos.length) → (hts : t < specs.length) → (specs[t]'hts).isDup = false →
      (∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs (idx + t)) (infos[t]'ht) c' x = val) →
      (∀ k (hk : k < infos.length) (hks : k < specs.length), t < k → (specs[k]'hks).isDup = false →
        ∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs (idx + k)) (infos[k]'hk) c' x = c' x) →
      commitCpiCalleeWritableGo mem inv allSpecs cs' idx infos specs cur x = val
  | 0, idx, info :: rI, spec :: rS, cur, _, _, hNd, hAt, hAfter => by
    unfold commitCpiCalleeWritableGo
    rw [commitGo_after_clean (idx + 1) rI rS _ (fun k hk hks hnd c' => by
      have h := hAfter (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hks) (Nat.zero_lt_succ k) hnd c'
      rwa [show idx + (k + 1) = idx + 1 + k by omega] at h)]
    simp only [List.getElem_cons_zero] at hNd
    simp only [hNd, Bool.false_eq_true, ↓reduceIte]
    exact hAt cur
  | t + 1, idx, info :: rI, spec :: rS, cur, ht, hts, hNd, hAt, hAfter => by
    unfold commitCpiCalleeWritableGo
    exact commitGo_at_target t (idx + 1) rI rS _ (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hts) hNd
      (fun c' => by
        have h := hAt c'
        rwa [show idx + (t + 1) = idx + 1 + t by omega] at h)
      (fun k hk hks hlt hnd c' => by
        have h := hAfter (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hks) (Nat.succ_lt_succ hlt) hnd c'
        rwa [show idx + (k + 1) = idx + 1 + k by omega] at h)

theorem commit_slot7_byte {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs' : SvmState}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    (hLen : 7 < resolved.length) {mi : CpiAccountInfo} (hR7 : resolved[7]'hLen = mi)
    (hNd7 : ((cpiCalleeAccSpecs mem inv)[7]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                exact hLen)).isDup = false)
    {p : Ptr} {val : UInt8}
    (hAfter : ∀ (j : Nat) (hj : j < resolved.length), 7 < j →
      ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                          exact hj)).isDup = false →
      ∀ cur, commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)
        (resolved[j]'hj) cur p = cur p)
    (hAt7 : ∀ cur, commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 7)
      mi cur p = val) :
    commitCpiCalleeWritable mem inv cs' p = val := by
  have hSpecLen : (cpiCalleeAccSpecs mem inv).length = resolved.length := cpiCalleeAccSpecs_length hRes
  unfold commitCpiCalleeWritable
  simp only [hRes]
  have hSpecOf : cpiCalleeAccSpecsOf mem inv resolved = cpiCalleeAccSpecs mem inv := by
    simp [cpiCalleeAccSpecs, hRes]
  rw [hSpecOf]
  exact commitGo_at_target 7 0 resolved (cpiCalleeAccSpecs mem inv) mem hLen (by omega) hNd7
    (fun cur => by
      simp only [Nat.zero_add, hR7]
      exact hAt7 cur)
    (fun j hj _ hgt hnd cur => by
      simp only [Nat.zero_add]
      exact hAfter j hj hgt hnd cur)

/-- Slot-7 (`vaultPfl`) geometry for a Core Op 12 takeover CPI. -/
structure TakeoverSlot7Geom (mem : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop where
  miLen : mi.dataLen = PflOff.size
  miNW : mi.dataPtr.toNat + mi.dataLen.toNat ≤ 2 ^ 64
  ownNW : mi.ownerPtr.toNat + 32 ≤ 2 ^ 64
  lenNW : (mi.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64
  selfLamD : spansDisjoint mi.lamportsPtr 8 mi.dataPtr mi.dataLen
  ownLam : spansDisjoint mi.ownerPtr 32 mi.lamportsPtr 8
  ownLen : spansDisjoint mi.ownerPtr 32 (mi.lamportsPtr + 8) 8
  ownInfo : spansDisjoint mi.ownerPtr 32 (mi.infoPtr + 16) 8
  ownData : spansDisjoint mi.ownerPtr 32 mi.dataPtr mi.dataLen
  lenLam : spansDisjoint (mi.lamportsPtr + 8) 8 mi.lamportsPtr 8
  lenData : spansDisjoint (mi.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen
  other : ∀ info ∈ inv.infos, info ≠ mi →
    spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
    spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
    spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint info.dataPtr info.dataLen mi.ownerPtr 32 ∧
    spansDisjoint info.ownerPtr 32 mi.ownerPtr 32 ∧
    spansDisjoint info.lamportsPtr 8 mi.ownerPtr 32 ∧
    spansDisjoint (info.lamportsPtr + 8) 8 mi.ownerPtr 32 ∧
    spansDisjoint (info.infoPtr + 16) 8 mi.ownerPtr 32 ∧
    spansDisjoint info.dataPtr info.dataLen (mi.lamportsPtr + 8) 8 ∧
    spansDisjoint info.ownerPtr 32 (mi.lamportsPtr + 8) 8 ∧
    spansDisjoint info.lamportsPtr 8 (mi.lamportsPtr + 8) 8 ∧
    spansDisjoint (info.lamportsPtr + 8) 8 (mi.lamportsPtr + 8) 8 ∧
    spansDisjoint (info.infoPtr + 16) 8 (mi.lamportsPtr + 8) 8

theorem sub_lt_of_add {p : Ptr} {k : Nat} {w : UInt64} (hk : k < w.toNat) :
    (p + UInt64.ofNat k) - p < w := by
  have hSub : (p + UInt64.ofNat k) - p = UInt64.ofNat k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [hSub, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk w.toNat_lt)]
  exact hk

theorem cpiWritebackDataLen_le_add_max (old newLen : UInt64)
    (hOld : old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have hCap : (cpiCappedDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    unfold cpiCappedDataLen
    split
    · split
      · rename_i hLe
        have h1 := UInt64.le_iff_toNat_le.mp hLe
        rwa [u64_add_toNat_noWrap hOld] at h1
      · rw [u64_add_toNat_noWrap hOld]
        exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  unfold cpiWritebackDataLen
  split
  · exact hCap
  · rename_i hGt
    have h1 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGt)
    omega

end Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers."
