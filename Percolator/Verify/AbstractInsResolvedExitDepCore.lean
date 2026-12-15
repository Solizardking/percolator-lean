import Percolator.Verify.AbstractInsResolvedExitDepPre
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene
/-! # Stage-2 Constructive Core Callee Execution (`s2Core_dispatch_ok`, Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepCore
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView TypedChainComposition
open TypedInsDelayedExitFixture AbstractInsResolvedExitFixture AbstractInsResolvedExitDepPre
open ConstructiveAuto TxForward SymExec MathSpecs FrameAuto
def s2cIx : Ptr := afterAccsPtr ACC_MEM_LO s2cSpecs + 8
private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))
theorem s2Core_validInput : ValidSerializedInput s2CoreCs ACC_MEM_LO s2cSpecs 9 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have hk7 : k < 7 := (show s2cSpecs.length = 7 from rfl) ▸ hk
  match k, hk7 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    refine ⟨by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel⟩
abbrev s2cIns : Ptr := dataPtr (s2cA 1) + Market.insuranceOff
abbrev s2cTot : Ptr := dataPtr (s2cA 0) + Dex.totalInsuranceOff
abbrev s2cVlt : Ptr := dataPtr (s2cA 0) + Dex.vaultBalanceOff
abbrev s2cSrc : Ptr := dataPtr (s2cA 3) + 64
abbrev s2cDst : Ptr := dataPtr (s2cA 5) + 64
def s2CoreWr : List Ptr := [s2cSrc, s2cDst, s2cIns, s2cTot, s2cVlt]
def s2CoreWrite (x : Ptr) : Prop := ∃ q ∈ s2CoreWr, inSpan q 8 x
def s2CoreOff (p l : Ptr) : Bool :=
  s2CoreWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
theorem s2Core_av {p l : Ptr} (h : s2CoreOff p l = true) (x : Ptr) : inSpan p l x → ¬ s2CoreWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'
private def s2CoreDWr : List Ptr := [s2cIns, s2cTot, s2cVlt]
private def s2CoreDWrite (x : Ptr) : Prop := ∃ q ∈ s2CoreDWr, inSpan q 8 x
private def s2CoreDOff (p l : Ptr) : Bool :=
  s2CoreDWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
private theorem s2Core_dav {p l : Ptr} (h : s2CoreDOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ s2CoreDWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'
private theorem s2Core_xfer :
    TransferInputs s2CoreCs (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff)) := by
  refine ⟨rfl, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    (by decide +kernel : _ = fMintKey).trans (by decide +kernel : _ = fMintKey).symm,
    (by decide +kernel : _ = fMintKey).trans (by decide +kernel : _ = fMintKey).symm,
    by decide +kernel, by decide +kernel,
    (by decide +kernel : _ = fOwnerB).trans (by decide +kernel : _ = fOwnerB).symm,
    by decide +kernel, by decide +kernel, fun x hx y hy hxy => ?_, Or.inl (by decide +kernel),
    Or.inl (by decide +kernel), by decide +kernel, by decide +kernel, ?_, by decide, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rcases hy with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd hxy (by decide)
  · intro _
    exact ⟨by decide +kernel, by decide +kernel⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals unfold CallerAccount
    all_goals decide +kernel

private theorem invoke_bl {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

private theorem s2Core_xfer_bl {t : SvmState}
    (run : CPI.tokenTransferChecked (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff))
      s2CoreCs = .ok () t) :
    t.cpiBaselineMem = some t.mem ∧ t.cpiBaselineSlots = s2CoreCs.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff)) s2CoreCs =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (s2cA 3)
        storeU64 accs4 8 (s2cA 4)
        storeU64 accs4 16 (s2cA 5)
        storeU64 accs4 24 (s2cA 2)
        SplTokenSpecs.mirrorExecTransferChecked (s2cA 6) accs4 (s2CoreCs.readU64 (s2cIx + 1))
          (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff)) 0) s2CoreCs := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  obtain ⟨hBase, hSlots⟩ := invoke_bl hcpi
  have mf {p a : Ptr} {w sg : UInt8} {s u : SvmState} (h : CPI.writeMeta p a w sg s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have inf {p a : Ptr} {s u : SvmState} (h : CPI.writeAccountInfo p a s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have ix {p pk mp nm dp dl : Ptr} {s u : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have base : s₁₈.cpiBaselineMem = s2CoreCs.cpiBaselineMem := by
    rw [(ix hwriteInstruction).1, (inf hwriteAccountInfo_3).1, (inf hwriteAccountInfo_2).1,
      (inf hwriteAccountInfo_1).1, (inf hwriteAccountInfo).1, (mf hwriteMeta_3).1,
      (mf hwriteMeta_2).1, (mf hwriteMeta_1).1, (mf hwriteMeta).1]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have slots : s₁₈.cpiBaselineSlots = s2CoreCs.cpiBaselineSlots := by
    rw [(ix hwriteInstruction).2, (inf hwriteAccountInfo_3).2, (inf hwriteAccountInfo_2).2,
      (inf hwriteAccountInfo_1).2, (inf hwriteAccountInfo).2, (mf hwriteMeta_3).2,
      (mf hwriteMeta_2).2, (mf hwriteMeta_1).2, (mf hwriteMeta).2]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simpa only [base, show s2CoreCs.cpiBaselineMem.isSome = true from rfl, ite_true] using hBase,
    hSlots.trans slots⟩
private theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat) (bound : p.toNat + len < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + len → m x = n x) :
    memEqRangeBool m n p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    have hp : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have one : (1 : UInt64).toNat = 1 := rfl
      omega)
    simp only [memEqRangeBool, same p (Nat.le_refl _) (by omega), beq_self_eq_true,
      ih (p + 1) (by omega) (fun x lo hi => same x (by omega) (by omega)), Bool.and_self]
private theorem s2Core_diff {s t : SvmState} (hs : MemStackOr s2CoreCs s s2CoreWrite)
    (ht : MemStackOr s t s2CoreDWrite) :
    cpiDirectDiffValid s.mem t.mem (pubkeyToBytes fCoreProg) s2CoreCs.cpiBaselineSlots = true := by
  have len (k : Fin 7) : s.readU64 (s2cA k.1 + 80) = s2cSpecs[k.1].dataLen :=
    (hs.readU64_disjoint ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 80) 8) k)
      (s2Core_av ((by decide : ∀ k : Fin 7, s2CoreOff (s2cA k.1 + 80) 8 = true) k))).trans
      ((by decide +kernel : ∀ k : Fin 7, s2CoreCs.readU64 (s2cA k.1 + 80) = s2cSpecs[k.1].dataLen) k)
  have owner (k : Fin 7) : memReadBytes s.mem (s2cA k.1 + 40) 32 = pubkeyToBytes s2cSpecs[k.1].owner := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes ((hs.readPubkey_disjoint
      ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 40) 32) k)
      (s2Core_av ((by decide : ∀ k : Fin 7, s2CoreOff (s2cA k.1 + 40) 32 = true) k))).trans
      ((by decide +kernel : ∀ k : Fin 7, readPubkey s2CoreCs (s2cA k.1 + 40) = s2cSpecs[k.1].owner) k))
  have word (k : Fin 7) (off : Fin 2) :
      t.readU64 (s2cA k.1 + (if off.1 = 0 then 72 else 80)) =
        s.readU64 (s2cA k.1 + (if off.1 = 0 then 72 else 80)) :=
    ht.readU64_disjoint ((by decide : ∀ k : Fin 7, ∀ off : Fin 2,
      SpanValid (s2cA k.1 + (if off.1 = 0 then 72 else 80)) 8) k off)
      (s2Core_dav ((by decide : ∀ k : Fin 7, ∀ off : Fin 2,
        s2CoreDOff (s2cA k.1 + (if off.1 = 0 then 72 else 80)) 8 = true) k off))
  have ownSame (k : Fin 7) : memEqRangeBool s.mem t.mem (s2cA k.1 + 40) 32 = true :=
    range_same _ _ _ _ ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 40) 32) k).2 fun x lo hi =>
      ht.accMemUnchanged ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 40) 32) k)
        (s2Core_dav ((by decide : ∀ k : Fin 7, s2CoreDOff (s2cA k.1 + 40) 32 = true) k)) x ⟨lo, hi⟩
  have dataSame (k : Fin 7) (hk : 2 ≤ k.1) :
      memEqRangeBool s.mem t.mem (s2cA k.1 + 88) s2cSpecs[k.1].dataLen.toNat = true :=
    range_same _ _ _ _ ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 88) s2cSpecs[k.1].dataLen) k).2
      fun x lo hi => ht.accMemUnchanged
        ((by decide : ∀ k : Fin 7, SpanValid (s2cA k.1 + 88) s2cSpecs[k.1].dataLen) k)
        (s2Core_dav ((by decide : ∀ k : Fin 7, 2 ≤ k.1 → s2CoreDOff (s2cA k.1 + 88) s2cSpecs[k.1].dataLen = true)
          k hk)) x ⟨lo, hi⟩
  unfold cpiDirectDiffValid
  rw [show s2CoreCs.cpiBaselineSlots = (List.finRange 7).map
    (fun k : Fin 7 => (s2cA k.1, s2cSpecs[k.1].isWritable != 0)) from rfl, List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  rintro _ k rfl
  dsimp only
  simp only [memReadU64_eq_readU64, show t.readU64 (s2cA k.1 + 72) = s.readU64 (s2cA k.1 + 72) from word k 0,
    show t.readU64 (s2cA k.1 + 80) = s.readU64 (s2cA k.1 + 80) from word k 1, len k, owner k, ownSame k]
  by_cases h : k.1 < 2
  · rw [(by decide : ∀ j : Fin 7, j.1 < 2 → (s2cSpecs[j.1].isWritable != 0) = true) k h,
      (by decide : ∀ j : Fin 7, j.1 < 2 →
        (pubkeyToBytes s2cSpecs[j.1].owner == pubkeyToBytes fCoreProg) = true) k h]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simpa only [decide_eq_true_eq] using
      (by decide : ∀ j : Fin 7, s2cSpecs[j.1].dataLen ≤ s2cSpecs[j.1].dataLen + MAX_PERMITTED_DATA_INCREASE) k
  · rw [dataSame k (by omega)]
    simp only [beq_self_eq_true, Bool.and_self, UInt64.le_refl]
    split
    · rfl
    · split
      · rfl
      · simpa only [decide_eq_true_eq] using
          (by decide : ∀ j : Fin 7, s2cSpecs[j.1].dataLen ≤ s2cSpecs[j.1].dataLen + MAX_PERMITTED_DATA_INCREASE) k
theorem s2Core_dispatch_ok :
    ∃ u, Core.dispatch ACC_MEM_LO s2CoreCs = .ok () u ∧ u.readU64 s2cVlt = 5520 ∧
      u.readU64 s2cTot = 4000 ∧ u.readU64 s2cIns = 4000 ∧ u.readU64 s2cSrc = 4000 ∧ u.readU64 s2cDst = 5520 ∧
      MemStackOr s2CoreCs u s2CoreWrite ∧
      cpiDirectDiffValid (u.cpiBaselineMem.getD s2CoreCs.mem) u.mem
        (pubkeyToBytes fCoreProg) s2CoreCs.cpiBaselineSlots = true := by
  have hP7 : TxExecState (fun _ => False) (VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) s2CoreCs
      (s2cA 0, s2cA 1, s2cA 2, s2cA 3, s2cA 4, s2cA 5, s2cA 6, { ptr := s2cIx, len := 9 }, s2cIx + 9) s2CoreCs := by
    apply fwd_of_eq
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    have hnd (k : Nat) (hk : k < 7 := by decide) :=
      (AccountView.requireNonDup_ok_iff (accPtr ACC_MEM_LO s2cSpecs k) PErr.aliasedAccounts s2CoreCs s2CoreCs).mpr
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
    have hT1U (v1 v2 v3 : UInt64) : MemStackOr t1
        (((t1.writeU64 s2cIns v1).writeU64 s2cTot v2).writeU64 s2cVlt v3) s2CoreDWrite :=
      ((WireAuto.CpiBufAuto.memStackOr_writeU64 (a := s2cIns) v1 (by decide)).trans_union
        ((WireAuto.CpiBufAuto.memStackOr_writeU64 (a := s2cTot) v2 (by decide)).trans_union
        (WireAuto.CpiBufAuto.memStackOr_writeU64 (a := s2cVlt) v3 (by decide)))).weaken fun x h => by
        rcases h with h | h | h
        all_goals exact ⟨_, by decide, h⟩
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, (exec.mem.trans_union (hT1U _ _ _)).weaken fun x h => ?_, ?_⟩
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
    · rcases h with (h | h) | ⟨q, hq, h⟩
      · exact ⟨_, by decide, h⟩
      · exact ⟨_, by decide, h⟩
      · simp only [s2CoreDWr, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        all_goals exact ⟨_, by decide, h⟩
    · have hs : MemStackOr s2CoreCs t1 s2CoreWrite := exec.mem.weaken fun x h => by
        rcases h with h | h
        all_goals exact ⟨_, by decide, h⟩
      change cpiDirectDiffValid (t1.cpiBaselineMem.getD s2CoreCs.mem) _ _ _ = true
      rw [hBase]
      exact s2Core_diff hs (hT1U _ _ _)
  obtain ⟨u, hH, h1, h2, h3, h4, h5, hM, hD⟩ := hRun
  refine ⟨u, ?_, h1, h2, h3, h4, h5, hM, hD⟩
  rw [TypedChainComposition.dispatch_eq_route s2Core_validInput.parseIxOnly_valid (by decide)]
  dsimp only
  rw [show s2CoreCs.readU8 (afterAccsPtr ACC_MEM_LO s2cSpecs + 8) = IxOp.depositInsurance by decide +kernel]
  exact hH
end Percolator.Verify.AbstractInsResolvedExitDepCore
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepCore."
