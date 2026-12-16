import Percolator.Verify.AbstractVaultLpFlatCpiBridge
import Percolator.PercolatorVault
import LeanSVM.Verify.Hygiene
/-!
Decidable checkers (`checkCpiSlotsGeom`, `checkOrigLens`, `checkUnch`) and `PreservesHdl`
combinators for `AbstractVaultLpFlatCpiBridge.sysInvokeSignedC_linked_of_flat` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpFlatCpiCheck
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.PercolatorVault

/-- Decidable `CpiSlotsGeom` checker for concrete `(resolved, views)` lists. -/
def checkCpiSlotsGeom (resolved : List CpiAccountInfo) (views : List AccountView) : Bool :=
  (resolved.length == views.length) &&
  ((List.range resolved.length).all fun i =>
    match resolved[i]?, views[i]? with
    | some info, some v =>
      (info.keyPtr == v + ABI.accKeyOffset) &&
      (info.ownerPtr == v + ABI.accOwnerOffset) &&
      (info.lamportsPtr == v + ABI.accLamportsOffset) &&
      (info.dataPtr == AccountView.dataPtr v) &&
      decide (info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat) &&
      decide (STACK_MEM_HI.toNat ≤ v.toNat) &&
      decide (v.toNat + 88 + info.dataLen.toNat < 2 ^ 64) &&
      ((List.range resolved.length).all fun j =>
        if i == j then true
        else match resolved[j]?, views[j]? with
        | some infoJ, some vJ =>
          decide (v.toNat + 88 + info.dataLen.toNat ≤ vJ.toNat ∨
            vJ.toNat + 88 + infoJ.dataLen.toNat ≤ v.toNat) &&
          decide (info.infoPtr.toNat + 24 ≤ infoJ.infoPtr.toNat ∨
            infoJ.infoPtr.toNat + 24 ≤ info.infoPtr.toNat)
        | _, _ => false)
    | _, _ => false)

/-- Lift `checkCpiSlotsGeom resolved views = true` to `CpiSlotsGeom resolved views`. -/
theorem cpiSlotsGeom_of_check {resolved : List CpiAccountInfo} {views : List AccountView}
    (h : checkCpiSlotsGeom resolved views = true) : CpiSlotsGeom resolved views := by
  unfold checkCpiSlotsGeom at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hLen, hAll⟩ := h
  refine ⟨hLen, fun i hi => ?_, fun i j hi hj hNe => ?_⟩
  · have hI := List.all_eq_true.mp hAll i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hLen ▸ hi),
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hI
    exact ⟨hI.1.1.1.1.1.1.1, hI.1.1.1.1.1.1.2, hI.1.1.1.1.1.2, hI.1.1.1.1.2,
      hI.1.1.1.2, hI.1.1.2, hI.1.2⟩
  · have hI := List.all_eq_true.mp hAll i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hLen ▸ hi),
      Bool.and_eq_true] at hI
    have hJ := List.all_eq_true.mp hI.2 j (List.mem_range.mpr hj)
    simp only [hNe, ↓reduceIte, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hLen ▸ hj), Bool.and_eq_true, decide_eq_true_eq] at hJ
    exact hJ

/-- Decidable checker for `hOrigLen` in `sysInvokeSignedC_linked_of_flat`. -/
def checkOrigLens (mem : UInt64 → UInt8) (resolved : List CpiAccountInfo) : Bool :=
  (List.range resolved.length).all fun i =>
    match resolved[i]? with
    | some info =>
      (info.dataLen == memReadU64 mem (info.lamportsPtr + 8)) &&
      decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    | none => false

theorem origLens_of_check {mem : UInt64 → UInt8} {resolved : List CpiAccountInfo}
    (h : checkOrigLens mem resolved = true) :
    ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 mem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  intro i hi
  have hI := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hI
  exact hI

/-- Decidable checker for `hUnch` (lamports, dataLen, owner unchanged on writable slots). -/
def checkUnch (u flatPost : SvmState) (inv : CpiInvocation) (resolved : List CpiAccountInfo)
    (specs : List SerializedAccSpec) : Bool :=
  (List.range resolved.length).all fun i =>
    match resolved[i]? with
    | some info =>
      if cpiMetaAllowsWrite u.mem inv info then
        let slot := accPtr ACC_MEM_LO specs i
        (flatPost.readU64 (slot + ABI.accLamportsOffset) == memReadU64 u.mem info.lamportsPtr) &&
        (flatPost.readU64 (slot + ABI.accDataLenOffset) == info.dataLen) &&
        ((List.range 32).all fun k =>
          flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) ==
            u.mem (info.ownerPtr + UInt64.ofNat k))
      else true
    | none => false

theorem unch_of_check {u flatPost : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {specs : List SerializedAccSpec}
    (h : checkUnch u flatPost inv resolved specs = true) :
    ∀ i (hi : i < resolved.length),
      cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO specs i
      flatPost.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (resolved[i]'hi).lamportsPtr ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        u.mem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k)) := by
  intro i hi hW
  have hI := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hW, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hI
  refine ⟨hI.1.1, hI.1.2, fun k hk => ?_⟩
  have hK := List.all_eq_true.mp hI.2 k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp hK

/-- Predicate that a `SolanaM` action preserves `SvmState.cpiHandler`. -/
structure PreservesHdl {α : Type} (m : SolanaM α) : Prop where
  run : ∀ s a s', m s = .ok a s' → s'.cpiHandler = s.cpiHandler

theorem preservesHdl_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PreservesHdl m) (hf : ∀ a, PreservesHdl (f a)) : PreservesHdl (m >>= f) :=
  ⟨SvmCpiPres.bind hm.run fun a => (hf a).run⟩

theorem preservesHdl_pure {α : Type} (a : α) : PreservesHdl (pure a) :=
  ⟨SvmCpiPres.pure a⟩

theorem preservesHdl_ite {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    (ha : PreservesHdl a) (hb : PreservesHdl b) : PreservesHdl (if p then a else b) :=
  ⟨SvmCpiPres.ite p ha.run hb.run⟩

theorem preservesHdl_storeU8 (p o : UInt64) (v : UInt8) : PreservesHdl (storeU8 p o v) :=
  ⟨SvmCpiPres.storeU8 p o v⟩

theorem preservesHdl_storeU32 (p o : UInt64) (v : UInt32) : PreservesHdl (storeU32 p o v) :=
  ⟨SvmCpiPres.storeU32 p o v⟩

theorem preservesHdl_storeU64 (p o v : UInt64) : PreservesHdl (storeU64 p o v) :=
  ⟨SvmCpiPres.storeU64 p o v⟩

theorem preservesHdl_rawLoadU8 (p : UInt64) : PreservesHdl (rawLoadU8 p) :=
  ⟨SvmCpiPres.rawLoadU8 p⟩

theorem preservesHdl_rawLoadU64 (p : UInt64) : PreservesHdl (rawLoadU64 p) :=
  ⟨SvmCpiPres.rawLoadU64 p⟩

theorem preservesHdl_loadU8 (p o : UInt64) : PreservesHdl (loadU8 p o) :=
  ⟨SvmCpiPres.loadU8 p o⟩

theorem preservesHdl_loadU64 (p o : UInt64) : PreservesHdl (loadU64 p o) :=
  ⟨SvmCpiPres.loadU64 p o⟩

theorem preservesHdl_stackAlloc (n : UInt64) : PreservesHdl (stackAlloc n) :=
  ⟨SvmCpiPres.stackAlloc n⟩

theorem preservesHdl_fail {α : Type} (e : UInt64) : PreservesHdl (SolanaM.fail e : SolanaM α) :=
  ⟨SvmCpiPres.fail e⟩

theorem preservesHdl_require (b : Bool) (e : UInt64) : PreservesHdl (SolanaM.require b e) :=
  ⟨SvmCpiPres.require b e⟩

/-- Close a `PreservesHdl` goal over straight-line code with the combinators above (`t` is tried last). -/
local macro "pres_hdl " t:term : tactic =>
  `(tactic| repeat
      first
        | apply preservesHdl_bind
        | intro _
        | apply preservesHdl_ite
        | exact preservesHdl_pure _
        | exact preservesHdl_storeU8 _ _ _
        | exact preservesHdl_storeU32 _ _ _
        | exact preservesHdl_storeU64 _ _ _
        | exact preservesHdl_rawLoadU8 _
        | exact preservesHdl_rawLoadU64 _
        | exact preservesHdl_loadU8 _ _
        | exact preservesHdl_loadU64 _ _
        | exact preservesHdl_require _ _
        | exact preservesHdl_fail _
        | exact $t)

theorem preservesHdl_appendTrail (cur metas infos i count : UInt64) :
    PreservesHdl (appendTrailReadonlyLoop cur metas infos i count) := by
  induction cur, i using appendTrailReadonlyLoop.induct count with
  | case1 cur i hSmall hMore ih =>
    rw [appendTrailReadonlyLoop, dite_eq_left hSmall, ite_eq_left hMore]
    unfold PercolatorVault.requireNonDup writeMeta writeAccountInfo AccountView.nextCursor
      AccountView.dataLen AccountView.dataPtr
    pres_hdl ih _
  | case2 cur i hSmall hDone =>
    rw [appendTrailReadonlyLoop, dite_eq_left hSmall, ite_eq_right hDone]
    exact preservesHdl_pure _
  | case3 cur i hDone =>
    rw [appendTrailReadonlyLoop, dite_eq_right hDone]
    exact preservesHdl_pure _

theorem preservesHdl_writeMeta (p a : Ptr) (w sg : UInt8) :
    PreservesHdl (writeMeta p a w sg) := by
  unfold writeMeta
  pres_hdl preservesHdl_pure _

theorem preservesHdl_writeAccountInfo (p a : Ptr) : PreservesHdl (writeAccountInfo p a) := by
  unfold writeAccountInfo
  pres_hdl preservesHdl_pure _

theorem preservesHdl_writeInstruction (b k m n d l : UInt64) :
    PreservesHdl (writeInstruction b k m n d l) := by
  unfold writeInstruction
  pres_hdl preservesHdl_pure _

theorem preservesHdl_writePvPdaSeeds (p k : Ptr) (b : UInt8) :
    PreservesHdl (writePvPdaSeeds p k b) := by
  unfold writePvPdaSeeds
  pres_hdl preservesHdl_pure _

end Percolator.Verify.AbstractVaultLpFlatCpiCheck

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpFlatCpiCheck."
