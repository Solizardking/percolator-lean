import Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
import LeanSVM.Verify.Hygiene

/-!
Committed writeback of the 2-account Core `UpdateOracle` CPI (Issue #176).

`orc_writeback` is `AbstractAuthenticLinkedCommitWriteback.cpi7_writeback_summary` for two infos, the first
writable and the second read-only: the five-field readback of `commitCpiCalleeWritable` on the writable
account, and the exclusion of every address above the stack outside that account from the write windows.
-/
namespace Percolator.Verify.AbstractOracleLinkedWriteback

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommit7
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedCommitWriteback

private theorem commitGo_len2 {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs' : SvmState} {i0 i1 : CpiAccountInfo} {s0 s1 : SerializedAccSpec}
    (hNd : s0.isDup = false ∧ s1.isDup = false) (hRO : cpiMetaAllowsWrite origMem inv i1 = false) :
    commitCpiCalleeWritableGo origMem inv allSpecs cs' 0 [i0, i1] [s0, s1] origMem =
      commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 0) i0 origMem := by
  simp [commitCpiCalleeWritableGo, hNd, commitOneCpiAccount, hRO]

private theorem list_eq_of_len2 {α : Type} {xs : List α} (hL : xs.length = 2) :
    xs = [xs[0]'(by omega), xs[1]'(by omega)] := by
  match xs, hL with
  | [_, _], _ => rfl

theorem orc_writeback {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' cs2' : SvmState} {cSpecs : List SerializedAccSpec}
    {p0 a0 a1 : Ptr} {l0 l1 : UInt64} {bs0 bw0 bs1 bw1 : Bool}
    (hMem2 : cs2'.mem = cs'.mem)
    (hRes : resolveCpiInfos origMem inv = some inv.infos)
    (hInfos : inv.infos = [mkInfo p0 a0 l0 bs0 bw0, mkInfo (p0 + 56) a1 l1 bs1 bw1])
    (hSpecs : cpiCalleeAccSpecs origMem inv = cSpecs) (hCL : cSpecs.length = 2)
    (hNd : ∀ i : Fin 2, (cSpecs[i.val]'(by omega)).isDup = false)
    (hWr : cpiMetaAllowsWrite origMem inv (mkInfo p0 a0 l0 bs0 bw0) = true ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56) a1 l1 bs1 bw1) = false)
    (hStack : p0.toNat + 56 * 2 ≤ STACK_MEM_HI.toNat)
    (hB : STACK_MEM_HI.toNat < a0.toNat ∧ a0.toNat + 88 + l0.toNat < 2 ^ 64)
    (hCB : (accPtr ACC_MEM_LO cSpecs 0).toNat + 88 + l0.toNat < 2 ^ 64)
    (hLens : cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) = l0 ∧ l0 ≤ MAX_ACCOUNT_DATA_LEN) :
    let m := commitCpiCalleeWritable origMem inv cs'
    let sl0 := accPtr ACC_MEM_LO cSpecs 0
    ((∀ d < 32, m (ownerPtr a0 + UInt64.ofNat d) = cs'.mem (sl0 + accOwnerOffset + UInt64.ofNat d)) ∧
     memReadU64 m (a0 + accLamportsOffset) = cs'.readU64 (sl0 + accLamportsOffset) ∧
     (∀ d < 8, m (a0 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < 8, m (p0 + 16 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < l0.toNat, m (dataPtr a0 + UInt64.ofNat d) = cs'.mem (dataPtr sl0 + UInt64.ofNat d))) ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < a0.toNat + 40 ∨ a0.toNat + 88 + l0.toNat ≤ x.toNat) →
      cpiAddrWritable origMem m inv x .committed = false) := by
  intro m sl0
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hmDef : m = commitOneCpiAccount origMem inv cs' sl0 (mkInfo p0 a0 l0 bs0 bw0) origMem := by
    change commitCpiCalleeWritable origMem inv cs' = _
    unfold commitCpiCalleeWritable
    rw [hRes]
    dsimp only
    have hSpOf : cpiCalleeAccSpecsOf origMem inv inv.infos = cSpecs :=
      (by simp [cpiCalleeAccSpecs, hRes] : cpiCalleeAccSpecs origMem inv = _).symm.trans hSpecs
    rw [hSpOf, hInfos]
    have hEqL := list_eq_of_len2 hCL
    have hGo := commitGo_len2 (origMem := origMem) (inv := inv) (allSpecs := cSpecs) (cs' := cs')
      (i0 := mkInfo p0 a0 l0 bs0 bw0) (i1 := mkInfo (p0 + 56) a1 l1 bs1 bw1)
      (s0 := cSpecs[0]'(by omega)) (s1 := cSpecs[1]'(by omega)) ⟨hNd 0, hNd 1⟩ hWr.2
    exact (congrArg (commitCpiCalleeWritableGo origMem inv cSpecs cs' 0 _ · origMem) hEqL).trans hGo
  have hR0 : (∀ d < 32, m (ownerPtr a0 + UInt64.ofNat d) = cs'.mem (sl0 + accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 m (a0 + accLamportsOffset) = cs'.readU64 (sl0 + accLamportsOffset) ∧
      (∀ d < 8, m (a0 + accLamportsOffset + 8 + UInt64.ofNat d) =
        cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < 8, m (p0 + 16 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < l0.toNat, m (dataPtr a0 + UInt64.ofNat d) = cs'.mem (dataPtr sl0 + UInt64.ofNat d)) := by
    rw [hmDef]
    exact commitOneCpiAccount_read hWr.1 (by omega) hB.1 hB.2
  have hInfL : memReadU64 m (p0 + 16) = l0 := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hD80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hCB' : sl0.toNat + 88 + l0.toNat < 2 ^ 64 := hCB
    have hA1 : (p0 + 16).toNat = p0.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hA2 : (sl0 + ABI.accDataLenOffset).toNat = sl0.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_bytes_ptrs (by omega) (by omega) hR0.2.2.2.1).trans (by
      have : memReadU64 cs'.mem (sl0 + ABI.accDataLenOffset) = cs2'.readU64 (sl0 + ABI.accDataLenOffset) := by
        unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
        rw [hMem2]
      exact this.trans hLens.1)
  refine ⟨hR0, fun x hxLo hx0 => ?_⟩
  unfold cpiAddrWritable
  rw [hInfos]
  simp only [List.any_cons, List.any_nil, Bool.or_false, cpiAccWritable_ro hWr.2]
  have hF0 := cpiAccWritable_outside_of_bounds hWr.1 hInfL hLens.2 (by omega) hB.2 hxLo hx0
  simp [mkInfo, hF0]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedWriteback."
end Percolator.Verify.AbstractOracleLinkedWriteback
