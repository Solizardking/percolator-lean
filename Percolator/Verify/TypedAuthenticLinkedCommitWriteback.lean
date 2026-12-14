import Percolator.Verify.TypedAuthenticLinkedCommitSlot

/-!
Abstract 7-slot `.committed`-mode writeback readback and outside-window exclusion theorem
for `commitCpiCalleeWritable` (parameterized by plain pointers/lengths for fast kernel checking).
-/
namespace Percolator.Verify.TypedAuthenticLinkedCommitWriteback

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedCommitPrims Percolator.Verify.TypedAuthenticLinkedCommit7
open Percolator.Verify.TypedAuthenticLinkedCommitSlot

private theorem commitGo_len7 {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs' : SvmState}
    {i0 i1 i2 i3 i4 i5 i6 : CpiAccountInfo} {s0 s1 s2 s3 s4 s5 s6 : SerializedAccSpec}
    (hNd : s0.isDup = false ∧ s1.isDup = false ∧ s2.isDup = false ∧ s3.isDup = false ∧
      s4.isDup = false ∧ s5.isDup = false ∧ s6.isDup = false)
    (hRO : cpiMetaAllowsWrite origMem inv i2 = false ∧ cpiMetaAllowsWrite origMem inv i4 = false ∧
      cpiMetaAllowsWrite origMem inv i6 = false) :
    commitCpiCalleeWritableGo origMem inv allSpecs cs' 0
        [i0, i1, i2, i3, i4, i5, i6] [s0, s1, s2, s3, s4, s5, s6] origMem =
      commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 5) i5
        (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 3) i3
          (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 1) i1
            (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs 0) i0 origMem))) := by
  simp only [commitCpiCalleeWritableGo, hNd.1, hNd.2.1, hNd.2.2.1, hNd.2.2.2.1, hNd.2.2.2.2.1,
    hNd.2.2.2.2.2.1, hNd.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte,
    commitOneCpiAccount_ro hRO.1, commitOneCpiAccount_ro hRO.2.1, commitOneCpiAccount_ro hRO.2.2]

def mkInfo (pI accV : Ptr) (len : UInt64) (bS bW : Bool) : CpiAccountInfo :=
  CpiAccountInfo.mk pI (accV + ABI.accKeyOffset) (accV + ABI.accLamportsOffset)
    len (AccountView.dataPtr accV) (AccountView.ownerPtr accV) bS bW

/-- Bundles the 5-field readback of `commitCpiCalleeWritable` on the 4 writable slots `(0, 1, 3, 5)`
AND outside-window exclusion for any address `x ≥ STACK_MEM_HI` disjoint from those 4 slots. -/
theorem cpi7_writeback_summary {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' cs2' : SvmState} {cSpecs : List SerializedAccSpec}
    {p0 a0 a1 a2 a3 a4 a5 a6 : Ptr} {l0 l1 l2 l3 l4 l5 l6 : UInt64}
    {bs0 bw0 bs1 bw1 bs2 bw2 bs3 bw3 bs4 bw4 bs5 bw5 bs6 bw6 : Bool}
    (hMem2 : cs2'.mem = cs'.mem)
    (hRes : resolveCpiInfos origMem inv = some inv.infos)
    (hInfos : inv.infos = [mkInfo p0 a0 l0 bs0 bw0, mkInfo (p0 + 56) a1 l1 bs1 bw1,
      mkInfo (p0 + 56 + 56) a2 l2 bs2 bw2, mkInfo (p0 + 56 + 56 + 56) a3 l3 bs3 bw3,
      mkInfo (p0 + 56 + 56 + 56 + 56) a4 l4 bs4 bw4,
      mkInfo (p0 + 56 + 56 + 56 + 56 + 56) a5 l5 bs5 bw5,
      mkInfo (p0 + 56 + 56 + 56 + 56 + 56 + 56) a6 l6 bs6 bw6])
    (hSpecs : cpiCalleeAccSpecs origMem inv = cSpecs) (hCL : cSpecs.length = 7)
    (hNd : ∀ i : Fin 7, (cSpecs[i.val]'(by omega)).isDup = false)
    (hWr : cpiMetaAllowsWrite origMem inv (mkInfo p0 a0 l0 bs0 bw0) = true ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56) a1 l1 bs1 bw1) = true ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56 + 56) a2 l2 bs2 bw2) = false ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56 + 56 + 56) a3 l3 bs3 bw3) = true ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56 + 56 + 56 + 56) a4 l4 bs4 bw4) = false ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56 + 56 + 56 + 56 + 56) a5 l5 bs5 bw5) = true ∧
      cpiMetaAllowsWrite origMem inv (mkInfo (p0 + 56 + 56 + 56 + 56 + 56 + 56) a6 l6 bs6 bw6) = false)
    (hStack : p0.toNat + 56 * 7 ≤ STACK_MEM_HI.toNat)
    (hB : (STACK_MEM_HI.toNat < a0.toNat ∧ a0.toNat + 88 + l0.toNat < 2 ^ 64) ∧
      (STACK_MEM_HI.toNat < a1.toNat ∧ a1.toNat + 88 + l1.toNat < 2 ^ 64) ∧
      (STACK_MEM_HI.toNat < a3.toNat ∧ a3.toNat + 88 + l3.toNat < 2 ^ 64) ∧
      (STACK_MEM_HI.toNat < a5.toNat ∧ a5.toNat + 88 + l5.toNat < 2 ^ 64))
    (hCB : (accPtr ACC_MEM_LO cSpecs 0).toNat + 88 + l0.toNat < 2 ^ 64 ∧
      (accPtr ACC_MEM_LO cSpecs 1).toNat + 88 + l1.toNat < 2 ^ 64 ∧
      (accPtr ACC_MEM_LO cSpecs 3).toNat + 88 + l3.toNat < 2 ^ 64 ∧
      (accPtr ACC_MEM_LO cSpecs 5).toNat + 88 + l5.toNat < 2 ^ 64)
    (hDisj :
      (a0.toNat + 88 + l0.toNat ≤ a1.toNat ∨ a1.toNat + 88 + l1.toNat ≤ a0.toNat) ∧
      (a0.toNat + 88 + l0.toNat ≤ a3.toNat ∨ a3.toNat + 88 + l3.toNat ≤ a0.toNat) ∧
      (a0.toNat + 88 + l0.toNat ≤ a5.toNat ∨ a5.toNat + 88 + l5.toNat ≤ a0.toNat) ∧
      (a1.toNat + 88 + l1.toNat ≤ a3.toNat ∨ a3.toNat + 88 + l3.toNat ≤ a1.toNat) ∧
      (a1.toNat + 88 + l1.toNat ≤ a5.toNat ∨ a5.toNat + 88 + l5.toNat ≤ a1.toNat) ∧
      (a3.toNat + 88 + l3.toNat ≤ a5.toNat ∨ a5.toNat + 88 + l5.toNat ≤ a3.toNat))
    (hLens :
      (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) = l0 ∧ l0 ≤ MAX_ACCOUNT_DATA_LEN) ∧
      (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 1 + ABI.accDataLenOffset) = l1 ∧ l1 ≤ MAX_ACCOUNT_DATA_LEN) ∧
      (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 3 + ABI.accDataLenOffset) = l3 ∧ l3 ≤ MAX_ACCOUNT_DATA_LEN) ∧
      (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 5 + ABI.accDataLenOffset) = l5 ∧ l5 ≤ MAX_ACCOUNT_DATA_LEN)) :
    let m := commitCpiCalleeWritable origMem inv cs'
    let sl0 := accPtr ACC_MEM_LO cSpecs 0
    let sl1 := accPtr ACC_MEM_LO cSpecs 1
    let sl3 := accPtr ACC_MEM_LO cSpecs 3
    let sl5 := accPtr ACC_MEM_LO cSpecs 5
    ((∀ d < 32, m (ownerPtr a0 + UInt64.ofNat d) = cs'.mem (sl0 + accOwnerOffset + UInt64.ofNat d)) ∧
     memReadU64 m (a0 + accLamportsOffset) = cs'.readU64 (sl0 + accLamportsOffset) ∧
     (∀ d < 8, m (a0 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < 8, m (p0 + 16 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < l0.toNat, m (dataPtr a0 + UInt64.ofNat d) = cs'.mem (dataPtr sl0 + UInt64.ofNat d))) ∧
    ((∀ d < 32, m (ownerPtr a1 + UInt64.ofNat d) = cs'.mem (sl1 + accOwnerOffset + UInt64.ofNat d)) ∧
     memReadU64 m (a1 + accLamportsOffset) = cs'.readU64 (sl1 + accLamportsOffset) ∧
     (∀ d < 8, m (a1 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl1 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < 8, m (p0 + 56 + 16 + UInt64.ofNat d) = cs'.mem (sl1 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < l1.toNat, m (dataPtr a1 + UInt64.ofNat d) = cs'.mem (dataPtr sl1 + UInt64.ofNat d))) ∧
    ((∀ d < 32, m (ownerPtr a3 + UInt64.ofNat d) = cs'.mem (sl3 + accOwnerOffset + UInt64.ofNat d)) ∧
     memReadU64 m (a3 + accLamportsOffset) = cs'.readU64 (sl3 + accLamportsOffset) ∧
     (∀ d < 8, m (a3 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl3 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < 8, m (p0 + 56 + 56 + 56 + 16 + UInt64.ofNat d) = cs'.mem (sl3 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < l3.toNat, m (dataPtr a3 + UInt64.ofNat d) = cs'.mem (dataPtr sl3 + UInt64.ofNat d))) ∧
    ((∀ d < 32, m (ownerPtr a5 + UInt64.ofNat d) = cs'.mem (sl5 + accOwnerOffset + UInt64.ofNat d)) ∧
     memReadU64 m (a5 + accLamportsOffset) = cs'.readU64 (sl5 + accLamportsOffset) ∧
     (∀ d < 8, m (a5 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl5 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < 8, m (p0 + 56 + 56 + 56 + 56 + 56 + 16 + UInt64.ofNat d) =
       cs'.mem (sl5 + accDataLenOffset + UInt64.ofNat d)) ∧
     (∀ d < l5.toNat, m (dataPtr a5 + UInt64.ofNat d) = cs'.mem (dataPtr sl5 + UInt64.ofNat d))) ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < a0.toNat + 40 ∨ a0.toNat + 88 + l0.toNat ≤ x.toNat) →
      (x.toNat < a1.toNat + 40 ∨ a1.toNat + 88 + l1.toNat ≤ x.toNat) →
      (x.toNat < a3.toNat + 40 ∨ a3.toNat + 88 + l3.toNat ≤ x.toNat) →
      (x.toNat < a5.toNat + 40 ∨ a5.toNat + 88 + l5.toNat ≤ x.toNat) →
      cpiAddrWritable origMem m inv x .committed = false) := by
  intro m sl0 sl1 sl3 sl5
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hp1 : (p0 + 56).toNat = p0.toNat + 56 := u64_add_toNat_noWrap (by omega)
  have hp2 : (p0 + 56 + 56).toNat = p0.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by omega), hp1, h56]
  have hp3 : (p0 + 56 + 56 + 56).toNat = p0.toNat + 168 := by
    rw [u64_add_toNat_noWrap (by omega), hp2, h56]
  have hp4 : (p0 + 56 + 56 + 56 + 56).toNat = p0.toNat + 224 := by
    rw [u64_add_toNat_noWrap (by omega), hp3, h56]
  have hp5 : (p0 + 56 + 56 + 56 + 56 + 56).toNat = p0.toNat + 280 := by
    rw [u64_add_toNat_noWrap (by omega), hp4, h56]
  have hmDef : m = commitOneCpiAccount origMem inv cs' sl5 (mkInfo (p0 + 56 + 56 + 56 + 56 + 56) a5 l5 bs5 bw5)
      (commitOneCpiAccount origMem inv cs' sl3 (mkInfo (p0 + 56 + 56 + 56) a3 l3 bs3 bw3)
        (commitOneCpiAccount origMem inv cs' sl1 (mkInfo (p0 + 56) a1 l1 bs1 bw1)
          (commitOneCpiAccount origMem inv cs' sl0 (mkInfo p0 a0 l0 bs0 bw0) origMem))) := by
    change commitCpiCalleeWritable origMem inv cs' = _
    unfold commitCpiCalleeWritable
    rw [hRes]
    dsimp only
    have hSpOf : cpiCalleeAccSpecsOf origMem inv inv.infos = cSpecs :=
      (by simp [cpiCalleeAccSpecs, hRes] : cpiCalleeAccSpecs origMem inv = _).symm.trans hSpecs
    rw [hSpOf, hInfos]
    have hEqL := list_eq_of_len7 hCL
    have hGo := commitGo_len7 (origMem := origMem) (inv := inv) (allSpecs := cSpecs) (cs' := cs')
      (i0 := mkInfo p0 a0 l0 bs0 bw0) (i1 := mkInfo (p0 + 56) a1 l1 bs1 bw1)
      (i2 := mkInfo (p0 + 56 + 56) a2 l2 bs2 bw2) (i3 := mkInfo (p0 + 56 + 56 + 56) a3 l3 bs3 bw3)
      (i4 := mkInfo (p0 + 56 + 56 + 56 + 56) a4 l4 bs4 bw4)
      (i5 := mkInfo (p0 + 56 + 56 + 56 + 56 + 56) a5 l5 bs5 bw5)
      (i6 := mkInfo (p0 + 56 + 56 + 56 + 56 + 56 + 56) a6 l6 bs6 bw6)
      (s0 := cSpecs[0]'(by omega)) (s1 := cSpecs[1]'(by omega)) (s2 := cSpecs[2]'(by omega))
      (s3 := cSpecs[3]'(by omega)) (s4 := cSpecs[4]'(by omega)) (s5 := cSpecs[5]'(by omega))
      (s6 := cSpecs[6]'(by omega))
      ⟨hNd 0, hNd 1, hNd 2, hNd 3, hNd 4, hNd 5, hNd 6⟩ ⟨hWr.2.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.2⟩
    have hGo2 : commitCpiCalleeWritableGo origMem inv cSpecs cs' 0
        [mkInfo p0 a0 l0 bs0 bw0, mkInfo (p0 + 56) a1 l1 bs1 bw1, mkInfo (p0 + 56 + 56) a2 l2 bs2 bw2,
         mkInfo (p0 + 56 + 56 + 56) a3 l3 bs3 bw3, mkInfo (p0 + 56 + 56 + 56 + 56) a4 l4 bs4 bw4,
         mkInfo (p0 + 56 + 56 + 56 + 56 + 56) a5 l5 bs5 bw5,
         mkInfo (p0 + 56 + 56 + 56 + 56 + 56 + 56) a6 l6 bs6 bw6] cSpecs origMem = _ :=
      (congrArg (commitCpiCalleeWritableGo origMem inv cSpecs cs' 0 _ · origMem) hEqL).trans hGo
    exact hGo2
  have hR0 : (∀ d < 32, m (ownerPtr a0 + UInt64.ofNat d) = cs'.mem (sl0 + accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 m (a0 + accLamportsOffset) = cs'.readU64 (sl0 + accLamportsOffset) ∧
      (∀ d < 8, m (a0 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < 8, m (p0 + 16 + UInt64.ofNat d) = cs'.mem (sl0 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < l0.toNat, m (dataPtr a0 + UInt64.ofNat d) = cs'.mem (dataPtr sl0 + UInt64.ofNat d)) := by
    rw [hmDef]
    exact commitOne_read_preserve (commitOne_read_preserve (commitOne_read_preserve
      (commitOneCpiAccount_read hWr.1 (by omega) hB.1.1 hB.1.2)
      (by omega) (by omega) (by omega) hB.1.1 hB.1.2 hB.2.1.1 hB.2.1.2 hDisj.1)
      (by omega) (by omega) (by omega) hB.1.1 hB.1.2 hB.2.2.1.1 hB.2.2.1.2 hDisj.2.1)
      (by omega) (by omega) (by omega) hB.1.1 hB.1.2 hB.2.2.2.1 hB.2.2.2.2 hDisj.2.2.1
  have hR1 : (∀ d < 32, m (ownerPtr a1 + UInt64.ofNat d) = cs'.mem (sl1 + accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 m (a1 + accLamportsOffset) = cs'.readU64 (sl1 + accLamportsOffset) ∧
      (∀ d < 8, m (a1 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl1 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < 8, m (p0 + 56 + 16 + UInt64.ofNat d) = cs'.mem (sl1 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < l1.toNat, m (dataPtr a1 + UInt64.ofNat d) = cs'.mem (dataPtr sl1 + UInt64.ofNat d)) := by
    rw [hmDef]
    exact commitOne_read_preserve (commitOne_read_preserve
      (commitOneCpiAccount_read hWr.2.1 (by omega) hB.2.1.1 hB.2.1.2)
      (by omega) (by omega) (by omega) hB.2.1.1 hB.2.1.2 hB.2.2.1.1 hB.2.2.1.2 hDisj.2.2.2.1)
      (by omega) (by omega) (by omega) hB.2.1.1 hB.2.1.2 hB.2.2.2.1 hB.2.2.2.2 hDisj.2.2.2.2.1
  have hR3 : (∀ d < 32, m (ownerPtr a3 + UInt64.ofNat d) = cs'.mem (sl3 + accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 m (a3 + accLamportsOffset) = cs'.readU64 (sl3 + accLamportsOffset) ∧
      (∀ d < 8, m (a3 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl3 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < 8, m (p0 + 56 + 56 + 56 + 16 + UInt64.ofNat d) = cs'.mem (sl3 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < l3.toNat, m (dataPtr a3 + UInt64.ofNat d) = cs'.mem (dataPtr sl3 + UInt64.ofNat d)) := by
    rw [hmDef]
    exact commitOne_read_preserve
      (commitOneCpiAccount_read hWr.2.2.2.1 (by omega) hB.2.2.1.1 hB.2.2.1.2)
      (by omega) (by omega) (by omega) hB.2.2.1.1 hB.2.2.1.2 hB.2.2.2.1 hB.2.2.2.2 hDisj.2.2.2.2.2
  have hR5 : (∀ d < 32, m (ownerPtr a5 + UInt64.ofNat d) = cs'.mem (sl5 + accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 m (a5 + accLamportsOffset) = cs'.readU64 (sl5 + accLamportsOffset) ∧
      (∀ d < 8, m (a5 + accLamportsOffset + 8 + UInt64.ofNat d) = cs'.mem (sl5 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < 8, m (p0 + 56 + 56 + 56 + 56 + 56 + 16 + UInt64.ofNat d) =
        cs'.mem (sl5 + accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d < l5.toNat, m (dataPtr a5 + UInt64.ofNat d) = cs'.mem (dataPtr sl5 + UInt64.ofNat d)) := by
    rw [hmDef]
    exact commitOneCpiAccount_read hWr.2.2.2.2.2.1 (by omega) hB.2.2.2.1 hB.2.2.2.2
  have hInfL (pI slotC : Ptr) (origLen : UInt64)
      (hPI : ∀ d, d < 8 → m (pI + 16 + UInt64.ofNat d) = cs'.mem (slotC + ABI.accDataLenOffset + UInt64.ofNat d))
      (hLE : cs2'.readU64 (slotC + ABI.accDataLenOffset) = origLen)
      (hS : pI.toNat + 56 ≤ STACK_MEM_HI.toNat) (hC : slotC.toNat + 88 + origLen.toNat < 2 ^ 64) :
      memReadU64 m (pI + 16) = origLen := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hD80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hA1 : (pI + 16).toNat = pI.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hA2 : (slotC + ABI.accDataLenOffset).toNat = slotC.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_bytes_ptrs (by omega) (by omega) hPI).trans (by
      have : memReadU64 cs'.mem (slotC + ABI.accDataLenOffset) = cs2'.readU64 (slotC + ABI.accDataLenOffset) := by
        unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
        rw [hMem2]
      exact this.trans hLE)
  refine ⟨hR0, hR1, hR3, hR5, fun x hxLo hx0 hx1 hx3 hx5 => ?_⟩
  unfold cpiAddrWritable
  rw [hInfos]
  simp only [List.any_cons, List.any_nil, Bool.or_false,
    cpiAccWritable_ro hWr.2.2.1, cpiAccWritable_ro hWr.2.2.2.2.1, cpiAccWritable_ro hWr.2.2.2.2.2.2]
  have hF0 := cpiAccWritable_outside_of_bounds hWr.1
    (hInfL p0 sl0 l0 hR0.2.2.2.1 hLens.1.1 (by omega) hCB.1) hLens.1.2 (by omega) hB.1.2 hxLo hx0
  have hF1 := cpiAccWritable_outside_of_bounds hWr.2.1
    (hInfL (p0 + 56) sl1 l1 hR1.2.2.2.1 hLens.2.1.1 (by omega) hCB.2.1) hLens.2.1.2 (by omega) hB.2.1.2 hxLo hx1
  have hF3 := cpiAccWritable_outside_of_bounds hWr.2.2.2.1
    (hInfL (p0 + 56 + 56 + 56) sl3 l3 hR3.2.2.2.1 hLens.2.2.1.1 (by omega) hCB.2.2.1)
    hLens.2.2.1.2 (by omega) hB.2.2.1.2 hxLo hx3
  have hF5 := cpiAccWritable_outside_of_bounds hWr.2.2.2.2.2.1
    (hInfL (p0 + 56 + 56 + 56 + 56 + 56) sl5 l5 hR5.2.2.2.1 hLens.2.2.2.1 (by omega) hCB.2.2.2)
    hLens.2.2.2.2 (by omega) hB.2.2.2.2 hxLo hx5
  simp [mkInfo, hF0, hF1, hF3, hF5]

/-- Any non-duplicate slot `j < metas.length` preserves its `dataLen` header in `cpiStart` when
`cpiStart` only mutates stack and slot 0/1 data. -/
theorem cpiStart_slot_dataLen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hNd1 : ((txAccSpecs c metas sg)[1]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    {j : Nat} (hj : j < metas.length)
    (hNdJ : ((txAccSpecs c metas sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false) :
    let oSpecs := txAccSpecs c metas sg
    cpiStart.readU64 (accPtr ACC_MEM_LO oSpecs j + ABI.accDataLenOffset) =
      (oSpecs[j]'(by
        rw [txAccSpecs_length]
        exact hj)).dataLen := by
  intro oSpecs
  have hOL : oSpecs.length = metas.length := txAccSpecs_length c metas sg
  have hvO : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO oSpecs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  obtain ⟨h1j, h2j, h3j, _, h5j, h6j⟩ := nonDup_slot_bounds hvO (by omega) hNdJ
  rw [h3j] at h5j
  rw [← h3j]
  have hD80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hA : (accPtr ACC_MEM_LO oSpecs j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO oSpecs j).toNat + 80 := u64_add_toNat_noWrap (by omega)
  apply readU64_eq_of_memEqRange (by omega)
  intro x hx
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine hFr x fun hBad => ?_
  rcases hBad with hLoX | h01
  · omega
  · rcases h01 with hS0 | hS1
    · obtain ⟨_, _, h30, _, h50, _⟩ := nonDup_slot_bounds hvO (by omega) hNd0
      rw [h30] at h50
      have h88 : accDataOffset.toNat = 88 := rfl
      have hD0 : (dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat = (accPtr ACC_MEM_LO oSpecs 0).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpan at hS0
      change (dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (accPtr ACC_MEM_LO oSpecs 0)).toNat + (oSpecs[0]'(by omega)).dataLen.toNat at hS0
      by_cases hJ0 : j = 0
      · subst hJ0
        omega
      · have hDj := slot_disj_other hvO (by omega) (by omega) hJ0
        omega
    · obtain ⟨_, _, h31, _, h51, _⟩ := nonDup_slot_bounds hvO (by omega) hNd1
      rw [h31] at h51
      have h88 : accDataOffset.toNat = 88 := rfl
      have hD1 : (dataPtr (accPtr ACC_MEM_LO oSpecs 1)).toNat = (accPtr ACC_MEM_LO oSpecs 1).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpan at hS1
      change (dataPtr (accPtr ACC_MEM_LO oSpecs 1)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (accPtr ACC_MEM_LO oSpecs 1)).toNat + (oSpecs[1]'(by omega)).dataLen.toNat at hS1
      by_cases hJ1 : j = 1
      · subst hJ1
        omega
      · have hDj := slot_disj_other hvO (by omega) (by omega) hJ1
        omega

#print axioms cpi7_writeback_summary
#print axioms cpiStart_slot_dataLen
end Percolator.Verify.TypedAuthenticLinkedCommitWriteback
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCommitWriteback."
