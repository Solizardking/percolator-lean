import Percolator.Verify.TypedAuthenticPoolWitnessCore

/-!
Constructive execution of compiled `Percolator.Core.dispatch` on `witCoreCs`, proving
the 100-unit funded insurance deposit atomically moves SPL token balances (`userTok: 1000 → 900`,
`vault: 4000 → 4100`), DEX accounting (`vaultBalance: 4000 → 4100`, `totalInsurance: 500 → 600`),
and market insurance (`500 → 600`) while satisfying Agave's `cpiDirectDiffValid` guard.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessCoreRun

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open ConstructiveAuto TxForward SymExec MathSpecs FrameAuto

private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))

private theorem witCore_keep {u : SvmState} (hK : MemStackOr witCoreCs u witCoreWrite) {p : Ptr}
    (sv : SpanValid p 8) (h : witCoreOff p 8 = true) : u.readU64 p = witCoreCs.readU64 p :=
  hK.readU64_disjoint sv (witCore_av h)

theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat) (bound : p.toNat + len < 2 ^ 64)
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

private theorem witCore_diff {s t : SvmState} (hs : MemStackOr witCoreCs s witCoreWrite)
    (ht : MemStackOr s t witCoreDWrite) :
    cpiDirectDiffValid s.mem t.mem (pubkeyToBytes concreteTypedWorld.progId)
      witCoreCs.cpiBaselineSlots = true := by
  have len (k : Fin 7) : s.readU64 (witCoreA k.1 + 80) = witCoreSpecs[k.1].dataLen := by
    have spans : ∀ k : Fin 7, SpanValid (witCoreA k.1 + 80) 8 := by decide
    have off : ∀ k : Fin 7, witCoreOff (witCoreA k.1 + 80) 8 = true := by decide
    have init : ∀ k : Fin 7, witCoreCs.readU64 (witCoreA k.1 + 80) = witCoreSpecs[k.1].dataLen := by decide
    exact (witCore_keep hs (spans k) (off k)).trans (init k)
  have owner (k : Fin 7) :
      memReadBytes s.mem (witCoreA k.1 + 40) 32 = pubkeyToBytes witCoreSpecs[k.1].owner := by
    have spans : ∀ k : Fin 7, SpanValid (witCoreA k.1 + 40) 32 := by decide
    have off : ∀ k : Fin 7, witCoreOff (witCoreA k.1 + 40) 32 = true := by decide
    have init : ∀ k : Fin 7, readPubkey witCoreCs (witCoreA k.1 + 40) = witCoreSpecs[k.1].owner := by decide
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes ((hs.readPubkey_disjoint (spans k) (witCore_av (off k))).trans (init k))
  have word (k : Fin 7) (off : Fin 2) :
      t.readU64 (witCoreA k.1 + (if off.1 = 0 then 72 else 80)) =
        s.readU64 (witCoreA k.1 + (if off.1 = 0 then 72 else 80)) := by
    have spans : ∀ k : Fin 7, ∀ off : Fin 2,
        SpanValid (witCoreA k.1 + (if off.1 = 0 then 72 else 80)) 8 := by decide
    have away : ∀ k : Fin 7, ∀ off : Fin 2,
        witCoreDOff (witCoreA k.1 + (if off.1 = 0 then 72 else 80)) 8 = true := by decide
    exact ht.readU64_disjoint (spans k off) (witCore_dav (away k off))
  have ownSame (k : Fin 7) : memEqRangeBool s.mem t.mem (witCoreA k.1 + 40) 32 = true := by
    have spans : ∀ k : Fin 7, SpanValid (witCoreA k.1 + 40) 32 := by decide
    have away : ∀ k : Fin 7, witCoreDOff (witCoreA k.1 + 40) 32 = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (witCore_dav (away k)) x ⟨lo, hi⟩
  have dataSame (k : Fin 7) (hk : 2 ≤ k.1) :
      memEqRangeBool s.mem t.mem (witCoreA k.1 + 88) witCoreSpecs[k.1].dataLen.toNat = true := by
    have spans : ∀ k : Fin 7, SpanValid (witCoreA k.1 + 88) witCoreSpecs[k.1].dataLen := by decide
    have away : ∀ k : Fin 7, 2 ≤ k.1 →
        witCoreDOff (witCoreA k.1 + 88) witCoreSpecs[k.1].dataLen = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (witCore_dav (away k hk)) x ⟨lo, hi⟩
  unfold cpiDirectDiffValid
  rw [show witCoreCs.cpiBaselineSlots = (List.finRange 7).map
    (fun k : Fin 7 => (witCoreA k.1, witCoreSpecs[k.1].isWritable != 0)) from rfl, List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  rintro _ k rfl
  dsimp only
  have lam := word k 0
  have size := word k 1
  change t.readU64 (witCoreA k.1 + 72) = s.readU64 (witCoreA k.1 + 72) at lam
  change t.readU64 (witCoreA k.1 + 80) = s.readU64 (witCoreA k.1 + 80) at size
  simp only [memReadU64_eq_readU64, lam, size, len k, owner k, ownSame k]
  have cases : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 := by omega
  rcases cases with h | h | h
  · have hk : k = ⟨0, by decide⟩ := Fin.ext h
    subst k
    rw [show (witCoreSpecs[0].isWritable != 0) = true from rfl,
      show (pubkeyToBytes witCoreSpecs[0].owner == pubkeyToBytes concreteTypedWorld.progId) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · have hk : k = ⟨1, by decide⟩ := Fin.ext h
    subst k
    rw [show (witCoreSpecs[1].isWritable != 0) = true from rfl,
      show (pubkeyToBytes witCoreSpecs[1].owner == pubkeyToBytes concreteTypedWorld.progId) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [dataSame k h]
    simp only [beq_self_eq_true, Bool.and_self, UInt64.le_refl]
    split
    · rfl
    · split
      · rfl
      · have bound : ∀ k : Fin 7, witCoreSpecs[k.1].dataLen ≤
            witCoreSpecs[k.1].dataLen + MAX_PERMITTED_DATA_INCREASE := by decide
        simpa only [decide_eq_true_eq] using bound k

theorem witCore_dispatch_ok :
    ∃ u, Core.dispatch ACC_MEM_LO witCoreCs = .ok () u ∧
      u.readU64 cVlt = 4100 ∧ u.readU64 cTot = 600 ∧ u.readU64 cIns = 600 ∧
      u.readU64 cSrc = 900 ∧ u.readU64 cDst = 4100 ∧ MemStackOr witCoreCs u witCoreWrite ∧
      cpiDirectDiffValid (u.cpiBaselineMem.getD witCoreCs.mem) u.mem
        (pubkeyToBytes concreteTypedWorld.progId) witCoreCs.cpiBaselineSlots = true := by
  have hP7 : TxExecState (fun _ => False) (VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) witCoreCs
      (witCoreA 0, witCoreA 1, witCoreA 2, witCoreA 3, witCoreA 4, witCoreA 5, witCoreA 6,
       { ptr := witCoreIx, len := 9 }, witCoreIx + 9) witCoreCs := by
    apply fwd_of_eq
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    have hnd (k : Nat) (hk : k < 7 := by decide) :=
      (AccountView.requireNonDup_ok_iff (accPtr ACC_MEM_LO witCoreSpecs k) PErr.aliasedAccounts
        witCoreCs witCoreCs).mpr
        ⟨(by decide : ∀ k < 7, witCoreCs.readU8 (accPtr ACC_MEM_LO witCoreSpecs k) = ABI.nonDupMarker) k hk, rfl⟩
    simp only [Bind.bind, SolanaM.bind, witCore_validInput.parse7_valid (by decide),
      hnd 0, hnd 1, hnd 2, hnd 3, hnd 4, hnd 5, hnd 6]
    rfl
  have hDex : readPubkey witCoreCs (keyPtr (witCoreA 0)) =
      readPubkey witCoreCs (Market.ptr_dex (dataPtr (witCoreA 1))) :=
    (by decide : _ = concreteTypedWorld.dexKey).trans (by decide : _ = concreteTypedWorld.dexKey).symm
  have hQ : readPubkey witCoreCs (keyPtr (witCoreA 4)) =
      readPubkey witCoreCs (Dex.ptr_quoteMint (dataPtr (witCoreA 0))) :=
    (by decide : _ = witMintKey).trans (by decide : _ = witMintKey).symm
  have hV : readPubkey witCoreCs (keyPtr (witCoreA 5)) =
      readPubkey witCoreCs (Dex.ptr_vaultPda (dataPtr (witCoreA 0))) :=
    (by decide : _ = concreteTypedWorld.vaultKey).trans
      (by decide : _ = concreteTypedWorld.vaultKey).symm
  have hMO : readPubkey witCoreCs (ownerPtr (witCoreA 4)) = readPubkey witCoreCs (keyPtr (witCoreA 6)) :=
    (by decide : _ = splTokenProgId).trans (by decide : _ = splTokenProgId).symm
  have hVO : readPubkey witCoreCs (ownerPtr (witCoreA 5)) = readPubkey witCoreCs (keyPtr (witCoreA 6)) :=
    (by decide : _ = splTokenProgId).trans (by decide : _ = splTokenProgId).symm
  obtain ⟨⟨⟩, t1, exec, hSrc1, hDst1⟩ :=
    tokenTransferChecked_succeeds witCore_xfer ⟨by decide, by decide⟩ (by decide)
  obtain ⟨hBase, -⟩ := witCore_xfer_bl exec.run
  have rd {p : Ptr} {v : UInt64} (hv : witCoreCs.readU64 p = v) (sv : SpanValid p 8)
      (d : ∀ k ∈ [3, 5], (dataPtr (witCoreA k) + 64).toNat + (8 : Ptr).toNat ≤ p.toNat ∨
        p.toNat + (8 : Ptr).toNat ≤ (dataPtr (witCoreA k) + 64).toNat) : t1.readU64 p = v :=
    (exec.mem.readU64_disjoint sv fun _ hx h =>
      h.elim (not_inSpan_of_spansDisjoint (d 3 (by decide)) hx)
        (not_inSpan_of_spansDisjoint (d 5 (by decide)) hx)).trans hv
  have hm : t1.readU64 cIns = 500 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have hd1 : t1.readU64 cTot = 500 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have hd2 : t1.readU64 cVlt = 4000 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have skip (a b : Ptr) (h : a + 8 ≤ b ∨ b + 8 ≤ a := by decide)
      (ha : a ≤ 0xFFFFFFFFFFFFFFF7 := by decide) (hb : b ≤ 0xFFFFFFFFFFFFFFF7 := by decide)
      (s : SvmState) (v : UInt64) : (s.writeU64 a v).readU64 b = s.readU64 b :=
    SvmState.readU64_writeU64_disjoint s a b v h ha hb
  have ok {s : SvmState} {a : Ptr} {v : UInt64} (h : s.readU64 a = v)
      (hb : v.toNat + (witCoreCs.readU64 (witCoreIx + 1)).toNat < 2 ^ 64) :
      (s.readU64 a).toNat + (witCoreCs.readU64 (witCoreIx + 1)).toNat < 2 ^ 64 := h ▸ hb
  have p1 := ok hm (by decide)
  have p2 := ok (((skip cIns cTot) t1 (t1.readU64 cIns + witCoreCs.readU64 (witCoreIx + 1))).trans hd1)
    (by decide)
  have p3 := ok (((skip cTot cVlt) _
      ((t1.writeU64 cIns (t1.readU64 cIns + witCoreCs.readU64 (witCoreIx + 1))).readU64 cTot +
        witCoreCs.readU64 (witCoreIx + 1))).trans
      (((skip cIns cVlt) t1 (t1.readU64 cIns + witCoreCs.readU64 (witCoreIx + 1))).trans hd2)) (by decide)
  have hRun : ∃ u, VaultOps.handleDepositInsurance ACC_MEM_LO witCoreCs = .ok () u ∧
      u.readU64 cVlt = 4100 ∧ u.readU64 cTot = 600 ∧ u.readU64 cIns = 600 ∧
      u.readU64 cSrc = 900 ∧ u.readU64 cDst = 4100 ∧ MemStackOr witCoreCs u witCoreWrite ∧
      cpiDirectDiffValid (u.cpiBaselineMem.getD witCoreCs.mem) u.mem
        (pubkeyToBytes concreteTypedWorld.progId) witCoreCs.cpiBaselineSlots = true := by
    svm_fwd_step using [hP7]
    iterate 16 svm_fwd_step
    svm_fwd_step using [exec]
    iterate 3 svm_fwd_step
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SvmState.readU64_writeU64_same, skip cTot cVlt, skip cIns cVlt, hd2]
      decide
    · rw [skip cVlt cTot, SvmState.readU64_writeU64_same, skip cIns cTot, hd1]
      decide
    · rw [skip cVlt cIns, skip cTot cIns, SvmState.readU64_writeU64_same, hm]
      decide
    · rw [skip cVlt cSrc, skip cTot cSrc, skip cIns cSrc]
      exact (show t1.readU64 cSrc = _ from hSrc1).trans (by decide)
    · rw [skip cVlt cDst, skip cTot cDst, skip cIns cDst]
      exact (show t1.readU64 cDst = _ from hDst1).trans (by decide)
    · refine (exec.mem.trans_union ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide))))).weaken fun x h => ?_
      rcases h with (h | h) | h | h | h
      all_goals exact ⟨_, by decide, h⟩
    · have hs : MemStackOr witCoreCs t1 witCoreWrite := exec.mem.weaken fun x h => by
        rcases h with h | h
        all_goals exact ⟨_, by decide, h⟩
      change cpiDirectDiffValid (t1.cpiBaselineMem.getD witCoreCs.mem) _ _ _ = true
      rw [hBase]
      apply witCore_diff hs
      refine ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
        (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)))).weaken fun x h => ?_
      rcases h with h | h | h
      all_goals exact ⟨_, by decide, h⟩
  obtain ⟨u, hH, h1, h2, h3, h4, h5, hM, hD⟩ := hRun
  have hDisp : Core.dispatch ACC_MEM_LO witCoreCs = .ok () u := by
    rw [TypedChainComposition.dispatch_eq_route witCore_validInput.parseIxOnly_valid (by decide)]
    dsimp only
    rw [show witCoreCs.readU8 (afterAccsPtr ACC_MEM_LO witCoreSpecs + 8) = IxOp.depositInsurance by decide]
    exact hH
  exact ⟨u, hDisp, h1, h2, h3, h4, h5, hM, hD⟩

end Percolator.Verify.TypedAuthenticPoolWitnessCoreRun
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessCoreRun."
