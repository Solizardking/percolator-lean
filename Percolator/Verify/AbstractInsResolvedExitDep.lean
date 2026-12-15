import Percolator.Verify.AbstractInsResolvedExitDepExec
import Percolator.Verify.TypedAuthenticLinkedCommit
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2: Linked LP B `Deposit(1000)` Dispatch & Commit (`stage2_lpB_deposit`, Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDep
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto Percolator Percolator.Core AccountView
open Percolator.InsuranceModule TypedChainComposition TypedInsDelayedExitFixture TypedInsDelayedExitBridge
open TypedAuthenticLinkedMarshal TypedAuthenticLinkedCommit TypedAuthenticLinkedCommitOther
open AbstractInsResolvedExitFixture AbstractInsResolvedExitSteps AbstractInsResolvedExitDepPre
open AbstractInsResolvedExitDepCpi AbstractInsResolvedExitDepCore AbstractInsResolvedExitDepExec
private abbrev s2CpiMetas : List TxAccMeta := [⟨fDexKey, true⟩, ⟨fMktKey, true⟩, ⟨fOwnerB, false⟩,
  ⟨fSrcB, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩]
private theorem s2_pre_slots : checkSlot { mem := s2PostPreMem } (s2A 0) fModProg 10000000
    (rPoolPieces 0 1 4000) 168 = true ∧ checkSlot { mem := s2PostPreMem } (s2A 1) fModProg 10000000
    rRecBDepPieces 136 = true := ⟨by decide +kernel, by decide +kernel⟩
theorem stage2_lpB_deposit : ∃ s2, InsuranceModule.dispatch ACC_MEM_LO
    (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg) = .ok () s2 ∧
    commitTx rChain1 rMetasDep rSgDep s2 = rChain2 := by
  obtain ⟨sW, sPre, hProg, hWire, hAccPre, hSpW, hAccW, hBl, hAllocPre, hLnkPre, hHndPre, hPrivW, hFr,
    hPrivV, hNodupK, hRes, hLenI, hInfosEq, hNdInfo, hWrIdx, hSpecsEq', hTxCpiEq, hMar, hV7⟩ := s2_cpi_marshal
  obtain ⟨u, hCore, hV, hT, hI, hS, hD, hM, hDiff⟩ := s2Core_dispatch_ok
  dsimp only at hPrivV hRes hLenI hInfosEq hNdInfo hWrIdx hSpecsEq' hMar hTxCpiEq
  obtain ⟨s2, hD2, hCpiMem⟩ := s2_exec_cpi hProg hWire hAccPre hAccW hBl hAllocPre hLnkPre hHndPre hPrivW hPrivV
    hRes hLenI hInfosEq hNdInfo hWrIdx hSpecsEq' hTxCpiEq hMar hV7 hCore hM hDiff
  have hCs := s2_core_slots hM hV hT hI hS hD
  let cMid := commitTx rChain1 rMetasDep rSgDep sW
  let k (j : Fin 10) : Pubkey := (rMetasDep[j.1]'j.isLt).key
  let cpiMetas : List TxAccMeta := [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k ⟨2, by decide⟩, false⟩,
    ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
  have hSp : txAccSpecs rChain1 rMetasDep rSgDep = s2Specs := s2_dep_sp
  have hDl10 (m : Fin 10) : (txAccSpecs rChain1 rMetasDep rSgDep)[m.1]'(txAccSpecs_length .. ▸ m.isLt) =
      s2Specs[m.1]'(show m.1 < s2Specs.length from m.isLt) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hSp])
  have hAgB : AgaveTxBounds cMid cpiMetas [k ⟨2, by decide⟩] ByteArray.empty := ⟨by decide, fun m hm => by
      have hSz (j : Fin 10) : (cMid.acctOrEmpty (k j)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
        rw [show (cMid.acctOrEmpty (k j)).data.size = ((txAccSpecs rChain1 rMetasDep rSgDep)[j.1]'(txAccSpecs_length
          .. ▸ j.isLt)).dataLen.toNat from (cMid_slot_agree s2_dep_bounds (by decide) s2_dep_nd10 (by decide)
          (by decide) (s2_dep_fr hFr) j).2.2.2.1, congrArg SerializedAccSpec.dataLen (hDl10 j)]
        exact (by decide : ∀ j : Fin 10, (s2Specs[j.1]'(show j.1 < s2Specs.length from j.isLt)).dataLen.toNat +
          ABI.accStrideRoundAdd.toNat < 2 ^ 64) j
      simp only [cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact hSz _, hTxCpiEq ▸ by decide⟩
  have hLens : Cpi7LensPreserved rChain1 rMetasDep rSgDep (by decide) ⟨2, by decide⟩ sW u :=
    have hDl {j : Fin 7} {m : Fin 10} (hS1 : SpanValid (s2cA j.1 + accDataLenOffset) 8 := by decide)
        (hO : s2CoreOff (s2cA j.1 + accDataLenOffset) 8 = true := by decide)
        (hEq : s2CoreCs.readU64 (s2cA j.1 + accDataLenOffset) =
          (s2Specs[m.1]'(show m.1 < s2Specs.length from m.isLt)).dataLen := by decide +kernel) :
        u.readU64 (accPtr ACC_MEM_LO (txAccSpecs cMid cpiMetas [k ⟨2, by decide⟩]) j.1 + accDataLenOffset) =
          ((txAccSpecs rChain1 rMetasDep rSgDep)[m.1]'(txAccSpecs_length .. ▸ m.isLt)).dataLen ∧
        ((txAccSpecs rChain1 rMetasDep rSgDep)[m.1]'(txAccSpecs_length .. ▸ m.isLt)).dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      ⟨(congrArg (fun x => u.readU64 (accPtr ACC_MEM_LO x j.1 + accDataLenOffset)) hTxCpiEq).trans
        (((hM.readU64_disjoint hS1 (s2Core_av hO)).trans hEq).trans (congrArg (·.dataLen) (hDl10 m)).symm),
       (congrArg (·.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (hDl10 m)).mpr ((by decide : ∀ m : Fin 10,
         (s2Specs[m.1]'(show m.1 < s2Specs.length from m.isLt)).dataLen ≤ MAX_ACCOUNT_DATA_LEN) m)⟩
    ⟨hDl (j := 0) (m := 3), hDl (j := 1) (m := 4), hDl (j := 3) (m := 5), hDl (j := 5) (m := 7)⟩
  have hCommitEq (key : Pubkey) : (commitTx rChain1 rMetasDep rSgDep s2).accts key =
      (commitTx cMid s2CpiMetas [fOwnerB] u).accts key := by
    refine (committed_cpi7_commit_eq s2_dep_bounds (by decide) s2_dep_nd10 (by decide) (by decide)
      (j2 := ⟨2, by decide⟩) (by decide) (s2_dep_fr hFr) (hSpW ▸ by decide) (by simpa only [hSp, s2CpiEntries,
      s2CpiViews] using hWire) (hWire.privileges.symm.trans (hPrivW.trans (congrArg SvmState.callerSlotPrivileges
      s2_fast_eq.symm))) hRes hLenI (by simpa only [hSp, s2CpiViews, show s2CpiLayout.call.infosPtr = s2Infos
      from rfl] using hInfosEq) hWrIdx hSpecsEq' hAgB rfl hCpiMem hLens key).trans
      (congrArg (·.accts key) (congrFun (congr (congrArg (commitTx cMid) ?_) ?_) u))
    all_goals rfl
  have hTxS : txAccSpecs cMid s2CpiMetas [fOwnerB] = s2cSpecs := (congrArg (fun p => txAccSpecs cMid p.1 p.2)
    (by decide : (s2CpiMetas, [fOwnerB]) = (cpiMetas, [k ⟨2, by decide⟩]))).trans hTxCpiEq
  refine ⟨s2, s2_fast_eq.symm ▸ hD2, commitTx_eq_target rfl (fun key hw => ?_) (fun key hw => rChainOf_ro hw
    (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inr
    (by decide +kernel)) (Or.inl rfl) (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inl rfl)
    (Or.inl rfl))⟩
  have hCal (idx : Fin 7) (own : Pubkey) {pcs : List BufPiece} {n : Nat} (hC : checkSlot u (s2cA idx.1) own 10000000
      pcs n = true) (hLen : piecesLen pcs = n := by rfl) (hLt : n < 2 ^ 64 := by decide) (hx : idx.1 ∈ [0, 1, 3, 5]
      := by decide) (hW : metaIsWritable s2CpiMetas (s2CpiMetas[idx.1]'idx.isLt).key = true := by decide) :
      (commitTx cMid s2CpiMetas [fOwnerB] u).accts (s2CpiMetas[idx.1]'idx.isLt).key = some (mkAcct
      (s2CpiMetas[idx.1]'idx.isLt).key own 10000000 (baOfPieces pcs)) := by
    have hS : (txAccSpecs cMid s2CpiMetas [fOwnerB])[idx.1]'(txAccSpecs_length .. ▸ idx.isLt) =
        s2cSpecs[idx.1]'(show idx.1 < s2cSpecs.length from idx.isLt) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hTxS])
    rw [WitnessExecTactic.commitTx_slot_lookup _ s2CpiMetas _ u (by decide) _ _ hW
        ((congrArg SerializedAccSpec.isDup hS).trans (s2c_ok idx).1),
      (congrArg SerializedAccSpec.isExecutable hS).trans ((s2c_ok idx).2 hx), hTxS, bne_self_eq_false]
    exact congrArg some (readChainAcctFromSlot_eq_of_checkSlot hC hLen hLt)
  have hPreSlot (j : Fin 2) (pcs : List BufPiece) (n : Nat) (hC : checkSlot { mem := s2PostPreMem }
      (s2A j.1) fModProg 10000000 pcs n = true) (hLen : piecesLen pcs = n := by rfl) (hn : n ≤ 168 := by decide)
      (hj : j.1 < rMetasDep.length := by decide) : cMid.accts (rMetasDep[j.1]'hj).key =
        some (mkAcct (rMetasDep[j.1]'hj).key fModProg 10000000 (baOfPieces pcs)) := by
    have hB := (by decide : ∀ x : Fin 2, metaIsWritable rMetasDep (rMetasDep[x.1]'(Nat.lt_trans x.isLt
      (by decide))).key = true ∧ (s2Specs[x.1]'(Nat.lt_trans x.isLt (by decide))).isExecutable = 0 ∧ ACC_MEM_LO.toNat ≤
      (ownerPtr (s2A x.1)).toNat ∧ (ownerPtr (s2A x.1)).toNat + 32 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ (s2A x.1 +
      accLamportsOffset).toNat ∧ (s2A x.1 + accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ (s2A x.1 +
      accDataLenOffset).toNat ∧ (s2A x.1 + accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ (dataPtr
      (s2A x.1)).toNat ∧ (dataPtr (s2A x.1)).toNat + 168 < 2 ^ 64) j
    rw [WitnessExecTactic.commitTx_slot_lookup _ _ _ sW (by decide) j.1 hj hB.1 (s2_dep_nd10 ⟨j.1, by omega⟩)]
    simp only [hSp, hB.2.1, bne_self_eq_false]
    rw [TypedAuthenticLinkedCommit7.readChainAcct_eq_of_fields (p2 := s2A j.1) (s2 := { mem := s2PostPreMem })
        (by simp only [← memReadPubkey_eq_readPubkey, pk_eq hAccW hB.2.2.1 hB.2.2.2.1])
        (by simp only [← memReadU64_eq_readU64, u64_eq hAccW hB.2.2.2.2.1 hB.2.2.2.2.2.1])
        (by simp only [← memReadU64_eq_readU64, u64_eq hAccW hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1]) (fun d hd => by
          simp only [checkSlot, Bool.and_eq_true, beq_iff_eq] at hC
          rw [← memReadU64_eq_readU64, u64_eq hAccW hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1,
            (memReadU64_eq_readU64 { mem := s2PostPreMem } _).trans hC.1.2, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega)] at hd
          exact hAccW _ (u64_add_ofNat_toNat_noWrap (a := dataPtr (s2A j.1)) (k := d) (by omega) ▸
            Nat.le_trans hB.2.2.2.2.2.2.2.2.1 (Nat.le_add_right _ _))),
      readChainAcctFromSlot_eq_of_checkSlot hC hLen (by omega)]
  have hRo : metaIsWritable s2CpiMetas fInsPool = false ∧ metaIsWritable s2CpiMetas fRecB = false := by decide
  rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using (metaIsWritable_mem_dirty
    (dirty := [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey]) (by decide +kernel) hw)) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hCommitEq fInsPool, commitTx_readOnly_eq _ _ _ _ hRo.1]
    exact (hPreSlot 0 (rPoolPieces 0 1 4000) 168 s2_pre_slots.1).trans s2_rChain2_accts.1
  · rw [hCommitEq fRecB, commitTx_readOnly_eq _ _ _ _ hRo.2]
    exact (hPreSlot 1 rRecBDepPieces 136 s2_pre_slots.2).trans s2_rChain2_accts.2.1
  · exact (hCommitEq fDexKey).trans ((hCal 0 fCoreProg hCs.1).trans s2_rChain2_accts.2.2.1)
  · exact (hCommitEq fMktKey).trans ((hCal 1 fCoreProg hCs.2.1).trans s2_rChain2_accts.2.2.2.1)
  · exact (hCommitEq fSrcB).trans ((hCal 3 splTokenProgId hCs.2.2.1).trans s2_rChain2_accts.2.2.2.2.1)
  · exact (hCommitEq fVaultKey).trans ((hCal 5 splTokenProgId hCs.2.2.2).trans s2_rChain2_accts.2.2.2.2.2)
end Percolator.Verify.AbstractInsResolvedExitDep
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDep."
