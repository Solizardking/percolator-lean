import Percolator.Verify.TypedInsResolvedExitWitnessDepCore
import Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 Constructive Core Callee Execution (`s2Core_dispatch_ok`, Issue #163)

Constructively executes `Percolator.Core.dispatch` Op 8 (`DepositInsurance(1000)`) on `s2CoreCs`,
proves exact 5-word updates (`s2cVlt=5520`, `s2cTot=4000`, `s2cIns=4000`, `s2cSrc=4000`,
`s2cDst=5520`), `MemStackOr s2CoreCs u s2CoreWrite`, and `cpiDirectDiffValid`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
open Percolator.Verify.TypedInsResolvedExitWitnessDepCore
open ConstructiveAuto TxForward SymExec MathSpecs FrameAuto

private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))

private theorem s2Core_keep {u : SvmState} (hK : MemStackOr s2CoreCs u s2CoreWrite) {p : Ptr}
    (sv : SpanValid p 8) (h : s2CoreOff p 8 = true) : u.readU64 p = s2CoreCs.readU64 p :=
  hK.readU64_disjoint sv (s2Core_av h)

private theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat)
    (bound : p.toNat + len < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + len → m x = n x) :
    memEqRangeBool m n p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    have hp : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have one : (1 : UInt64).toNat = 1 := rfl
      omega)
    have head := same p (Nat.le_refl _) (by omega)
    have tail := ih (p + 1) (by omega) (fun x lo hi => same x (by omega) (by omega))
    simp only [memEqRangeBool, head, beq_self_eq_true, tail, Bool.and_self]

private theorem s2Core_diff {s t : SvmState} (hs : MemStackOr s2CoreCs s s2CoreWrite)
    (ht : MemStackOr s t s2CoreDWrite) :
    cpiDirectDiffValid s.mem t.mem (pubkeyToBytes fCoreProg) s2CoreCs.cpiBaselineSlots = true := by
  have len (k : Fin 7) : s.readU64 (s2cA k.1 + 80) = s2cSpecs[k.1].dataLen := by
    have spans : ∀ k : Fin 7, SpanValid (s2cA k.1 + 80) 8 := by decide
    have off : ∀ k : Fin 7, s2CoreOff (s2cA k.1 + 80) 8 = true := by decide
    have init : ∀ k : Fin 7, s2CoreCs.readU64 (s2cA k.1 + 80) = s2cSpecs[k.1].dataLen := by
      decide +kernel
    exact (s2Core_keep hs (spans k) (off k)).trans (init k)
  have owner (k : Fin 7) :
      memReadBytes s.mem (s2cA k.1 + 40) 32 = pubkeyToBytes s2cSpecs[k.1].owner := by
    have spans : ∀ k : Fin 7, SpanValid (s2cA k.1 + 40) 32 := by decide
    have off : ∀ k : Fin 7, s2CoreOff (s2cA k.1 + 40) 32 = true := by decide
    have init : ∀ k : Fin 7, readPubkey s2CoreCs (s2cA k.1 + 40) = s2cSpecs[k.1].owner := by
      decide +kernel
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes
      ((hs.readPubkey_disjoint (spans k) (s2Core_av (off k))).trans (init k))
  have word (k : Fin 7) (off : Fin 2) :
      t.readU64 (s2cA k.1 + (if off.1 = 0 then 72 else 80)) =
        s.readU64 (s2cA k.1 + (if off.1 = 0 then 72 else 80)) := by
    have spans : ∀ k : Fin 7, ∀ off : Fin 2,
        SpanValid (s2cA k.1 + (if off.1 = 0 then 72 else 80)) 8 := by decide
    have away : ∀ k : Fin 7, ∀ off : Fin 2,
        s2CoreDOff (s2cA k.1 + (if off.1 = 0 then 72 else 80)) 8 = true := by decide
    exact ht.readU64_disjoint (spans k off) (s2Core_dav (away k off))
  have ownSame (k : Fin 7) : memEqRangeBool s.mem t.mem (s2cA k.1 + 40) 32 = true := by
    have spans : ∀ k : Fin 7, SpanValid (s2cA k.1 + 40) 32 := by decide
    have away : ∀ k : Fin 7, s2CoreDOff (s2cA k.1 + 40) 32 = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (s2Core_dav (away k)) x ⟨lo, hi⟩
  have dataSame (k : Fin 7) (hk : 2 ≤ k.1) :
      memEqRangeBool s.mem t.mem (s2cA k.1 + 88) s2cSpecs[k.1].dataLen.toNat = true := by
    have spans : ∀ k : Fin 7, SpanValid (s2cA k.1 + 88) s2cSpecs[k.1].dataLen := by decide
    have away : ∀ k : Fin 7, 2 ≤ k.1 →
        s2CoreDOff (s2cA k.1 + 88) s2cSpecs[k.1].dataLen = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (s2Core_dav (away k hk)) x ⟨lo, hi⟩
  unfold cpiDirectDiffValid
  rw [show s2CoreCs.cpiBaselineSlots = (List.finRange 7).map
    (fun k : Fin 7 => (s2cA k.1, s2cSpecs[k.1].isWritable != 0)) from rfl, List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  rintro _ k rfl
  dsimp only
  have lam := word k 0
  have size := word k 1
  change t.readU64 (s2cA k.1 + 72) = s.readU64 (s2cA k.1 + 72) at lam
  change t.readU64 (s2cA k.1 + 80) = s.readU64 (s2cA k.1 + 80) at size
  simp only [memReadU64_eq_readU64, lam, size, len k, owner k, ownSame k]
  have cases : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 := by omega
  rcases cases with h | h | h
  · have hk : k = ⟨0, by decide⟩ := Fin.ext h
    subst k
    rw [show (s2cSpecs[0].isWritable != 0) = true from rfl,
      show (pubkeyToBytes s2cSpecs[0].owner == pubkeyToBytes fCoreProg) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · have hk : k = ⟨1, by decide⟩ := Fin.ext h
    subst k
    rw [show (s2cSpecs[1].isWritable != 0) = true from rfl,
      show (pubkeyToBytes s2cSpecs[1].owner == pubkeyToBytes fCoreProg) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [dataSame k h]
    simp only [beq_self_eq_true, Bool.and_self, UInt64.le_refl]
    split
    · rfl
    · split
      · rfl
      · have bound : ∀ k : Fin 7, s2cSpecs[k.1].dataLen ≤
            s2cSpecs[k.1].dataLen + MAX_PERMITTED_DATA_INCREASE := by decide
        simpa only [decide_eq_true_eq] using bound k

theorem s2Core_dispatch_ok :
    ∃ u, Core.dispatch ACC_MEM_LO s2CoreCs = .ok () u ∧
      u.readU64 s2cVlt = 5520 ∧ u.readU64 s2cTot = 4000 ∧ u.readU64 s2cIns = 4000 ∧
      u.readU64 s2cSrc = 4000 ∧ u.readU64 s2cDst = 5520 ∧ MemStackOr s2CoreCs u s2CoreWrite ∧
      cpiDirectDiffValid (u.cpiBaselineMem.getD s2CoreCs.mem) u.mem
        (pubkeyToBytes fCoreProg) s2CoreCs.cpiBaselineSlots = true := by
  have hP7 : TxExecState (fun _ => False) (VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) s2CoreCs
      (s2cA 0, s2cA 1, s2cA 2, s2cA 3, s2cA 4, s2cA 5, s2cA 6,
       { ptr := s2cIx, len := 9 }, s2cIx + 9) s2CoreCs := by
    apply fwd_of_eq
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    have hnd (k : Nat) (hk : k < 7 := by decide) :=
      (AccountView.requireNonDup_ok_iff (accPtr ACC_MEM_LO s2cSpecs k) PErr.aliasedAccounts
        s2CoreCs s2CoreCs).mpr
        ⟨(by decide +kernel : ∀ k < 7, s2CoreCs.readU8 (accPtr ACC_MEM_LO s2cSpecs k) = ABI.nonDupMarker) k hk, rfl⟩
    simp only [Bind.bind, SolanaM.bind, s2Core_validInput.parse7_valid (by decide),
      hnd 0, hnd 1, hnd 2, hnd 3, hnd 4, hnd 5, hnd 6]
    rfl
  have hDex : readPubkey s2CoreCs (keyPtr (s2cA 0)) =
      readPubkey s2CoreCs (Market.ptr_dex (dataPtr (s2cA 1))) :=
    (by decide +kernel : _ = fDexKey).trans (by decide +kernel : _ = fDexKey).symm
  have hQ : readPubkey s2CoreCs (keyPtr (s2cA 4)) =
      readPubkey s2CoreCs (Dex.ptr_quoteMint (dataPtr (s2cA 0))) :=
    (by decide +kernel : _ = fMintKey).trans (by decide +kernel : _ = fMintKey).symm
  have hV : readPubkey s2CoreCs (keyPtr (s2cA 5)) =
      readPubkey s2CoreCs (Dex.ptr_vaultPda (dataPtr (s2cA 0))) :=
    (by decide +kernel : _ = fVaultKey).trans (by decide +kernel : _ = fVaultKey).symm
  have hMO : readPubkey s2CoreCs (ownerPtr (s2cA 4)) = readPubkey s2CoreCs (keyPtr (s2cA 6)) :=
    (by decide +kernel : _ = splTokenProgId).trans (by decide +kernel : _ = splTokenProgId).symm
  have hVO : readPubkey s2CoreCs (ownerPtr (s2cA 5)) = readPubkey s2CoreCs (keyPtr (s2cA 6)) :=
    (by decide +kernel : _ = splTokenProgId).trans (by decide +kernel : _ = splTokenProgId).symm
  obtain ⟨⟨⟩, t1, exec, hSrc1, hDst1⟩ :=
    tokenTransferChecked_succeeds s2Core_xfer ⟨by decide, by decide⟩ (by decide +kernel)
  obtain ⟨hBase, -⟩ := s2Core_xfer_bl exec.run
  have rd {p : Ptr} {v : UInt64} (hv : s2CoreCs.readU64 p = v) (sv : SpanValid p 8)
      (d : ∀ k ∈ [3, 5], (dataPtr (s2cA k) + 64).toNat + (8 : Ptr).toNat ≤ p.toNat ∨
        p.toNat + (8 : Ptr).toNat ≤ (dataPtr (s2cA k) + 64).toNat) : t1.readU64 p = v :=
    (exec.mem.readU64_disjoint sv fun _ hx h =>
      h.elim (not_inSpan_of_spansDisjoint (d 3 (by decide)) hx)
        (not_inSpan_of_spansDisjoint (d 5 (by decide)) hx)).trans hv
  have hm : t1.readU64 s2cIns = 3000 := rd (by decide +kernel) ⟨by decide, by decide⟩ (by decide)
  have hd1 : t1.readU64 s2cTot = 3000 := rd (by decide +kernel) ⟨by decide, by decide⟩ (by decide)
  have hd2 : t1.readU64 s2cVlt = 4520 := rd (by decide +kernel) ⟨by decide, by decide⟩ (by decide)
  have skip (a b : Ptr) (h : a + 8 ≤ b ∨ b + 8 ≤ a := by decide)
      (ha : a ≤ 0xFFFFFFFFFFFFFFF7 := by decide) (hb : b ≤ 0xFFFFFFFFFFFFFFF7 := by decide)
      (s : SvmState) (v : UInt64) : (s.writeU64 a v).readU64 b = s.readU64 b :=
    SvmState.readU64_writeU64_disjoint s a b v h ha hb
  have ok {s : SvmState} {a : Ptr} {v : UInt64} (h : s.readU64 a = v)
      (hb : v.toNat + (s2CoreCs.readU64 (s2cIx + 1)).toNat < 2 ^ 64) :
      (s.readU64 a).toNat + (s2CoreCs.readU64 (s2cIx + 1)).toNat < 2 ^ 64 := h ▸ hb
  have p1 := ok hm (by decide +kernel)
  have p2 := ok (((skip s2cIns s2cTot) t1 (t1.readU64 s2cIns + s2CoreCs.readU64 (s2cIx + 1))).trans hd1)
    (by decide +kernel)
  have p3 := ok (((skip s2cTot s2cVlt) _
      ((t1.writeU64 s2cIns (t1.readU64 s2cIns + s2CoreCs.readU64 (s2cIx + 1))).readU64 s2cTot +
        s2CoreCs.readU64 (s2cIx + 1))).trans
      (((skip s2cIns s2cVlt) t1 (t1.readU64 s2cIns + s2CoreCs.readU64 (s2cIx + 1))).trans hd2))
    (by decide +kernel)
  have hRun : ∃ u, VaultOps.handleDepositInsurance ACC_MEM_LO s2CoreCs = .ok () u ∧
      u.readU64 s2cVlt = 5520 ∧ u.readU64 s2cTot = 4000 ∧ u.readU64 s2cIns = 4000 ∧
      u.readU64 s2cSrc = 4000 ∧ u.readU64 s2cDst = 5520 ∧ MemStackOr s2CoreCs u s2CoreWrite ∧
      cpiDirectDiffValid (u.cpiBaselineMem.getD s2CoreCs.mem) u.mem
        (pubkeyToBytes fCoreProg) s2CoreCs.cpiBaselineSlots = true := by
    svm_fwd_step using [hP7]
    iterate 16 svm_fwd_step
    svm_fwd_step using [exec]
    iterate 3 svm_fwd_step
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SvmState.readU64_writeU64_same, skip s2cTot s2cVlt, skip s2cIns s2cVlt, hd2]
      decide +kernel
    · rw [skip s2cVlt s2cTot, SvmState.readU64_writeU64_same, skip s2cIns s2cTot, hd1]
      decide +kernel
    · rw [skip s2cVlt s2cIns, skip s2cTot s2cIns, SvmState.readU64_writeU64_same, hm]
      decide +kernel
    · rw [skip s2cVlt s2cSrc, skip s2cTot s2cSrc, skip s2cIns s2cSrc]
      exact (show t1.readU64 s2cSrc = _ from hSrc1).trans (by decide +kernel)
    · rw [skip s2cVlt s2cDst, skip s2cTot s2cDst, skip s2cIns s2cDst]
      exact (show t1.readU64 s2cDst = _ from hDst1).trans (by decide +kernel)
    · refine (exec.mem.trans_union ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide))))).weaken fun x h => ?_
      rcases h with (h | h) | h | h | h
      all_goals exact ⟨_, by decide, h⟩
    · have hs : MemStackOr s2CoreCs t1 s2CoreWrite := exec.mem.weaken fun x h => by
        rcases h with h | h
        all_goals exact ⟨_, by decide, h⟩
      change cpiDirectDiffValid (t1.cpiBaselineMem.getD s2CoreCs.mem) _ _ _ = true
      rw [hBase]
      apply s2Core_diff hs
      refine ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)))).weaken fun x h => ?_
      rcases h with h | h | h
      all_goals exact ⟨_, by decide, h⟩
  obtain ⟨u, hH, h1, h2, h3, h4, h5, hM, hD⟩ := hRun
  have hDisp : Core.dispatch ACC_MEM_LO s2CoreCs = .ok () u := by
    rw [TypedChainComposition.dispatch_eq_route s2Core_validInput.parseIxOnly_valid (by decide)]
    dsimp only
    rw [show s2CoreCs.readU8 (afterAccsPtr ACC_MEM_LO s2cSpecs + 8) = IxOp.depositInsurance by
      decide +kernel]
    exact hH
  exact ⟨u, hDisp, h1, h2, h3, h4, h5, hM, hD⟩

#print axioms s2Core_dispatch_ok

end Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun."
