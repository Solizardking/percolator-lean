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

theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_find?_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_filterMap_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem memReadU64_eq_of_span {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ k < 8, m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : m1 (p + 1) = m2 (p + 1) := h 1 (by decide)
  have h2 : m1 (p + 2) = m2 (p + 2) := h 2 (by decide)
  have h3 : m1 (p + 3) = m2 (p + 3) := h 3 (by decide)
  have h4 : m1 (p + 4) = m2 (p + 4) := h 4 (by decide)
  have h5 : m1 (p + 4 + 1) = m2 (p + 4 + 1) := by
    rw [show p + 4 + 1 = p + UInt64.ofNat 5 from by
      rw [u64_add_assoc]
      rfl]
    exact h 5 (by decide)
  have h6 : m1 (p + 4 + 2) = m2 (p + 4 + 2) := by
    rw [show p + 4 + 2 = p + UInt64.ofNat 6 from by
      rw [u64_add_assoc]
      rfl]
    exact h 6 (by decide)
  have h7 : m1 (p + 4 + 3) = m2 (p + 4 + 3) := by
    rw [show p + 4 + 3 = p + UInt64.ofNat 7 from by
      rw [u64_add_assoc]
      rfl]
    exact h 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem memWriteU8_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt8}
    (h : f1 a = f2 a) : memWriteU8 f1 p v a = memWriteU8 f2 p v a := by
  unfold memWriteU8
  split
  · rfl
  · exact h

theorem memWriteU64_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt64}
    (h : f1 a = f2 a) : memWriteU64 f1 p v a = memWriteU64 f2 p v a := by
  unfold memWriteU64
  exact memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves
    (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves h)))))))

theorem memPatchRange_eq_inside {f1 f2 srcM : Ptr → UInt8} {dst src a : Ptr} {n : Nat}
    (h : inSpanNat dst n a) :
    memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  simp only [h.1, h.2, and_self, ↓reduceIte]

theorem memPatchRange_preserves {f1 f2 srcM : Ptr → UInt8} {a dst src : Ptr} {n : Nat}
    (h : f1 a = f2 a) : memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  split
  · rfl
  · exact h

theorem chain_eq_of_accts_eq {c1 c2 : Chain}
    (hSl : c1.slot = c2.slot) (hEst : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hUt : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAccts : ∀ k, c1.accts k = c2.accts k) : c1 = c2 := by
  cases c1 with
  | mk a1 sl1 est1 ep1 lse1 ut1 r1 kc1 =>
    cases c2 with
    | mk a2 sl2 est2 ep2 lse2 ut2 r2 kc2 =>
      dsimp only at hSl hEst hEp hLse hUt hRent hAccts
      subst hSl hEst hEp hLse hUt hRent
      have hFun : a1 = a2 := funext hAccts
      subst hFun
      rfl

theorem commitTx_accts_eq_go {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {s : SvmState} {specs : List SerializedAccSpec}
    (hSp : txAccSpecs c metas signers = specs) (k : Pubkey) :
    (commitTx c metas signers s).accts k =
      commitAcctsGo metas specs s 0 metas specs c.accts k := by
  unfold commitTx
  dsimp only
  rw [hSp]
end Percolator.Verify.AbstractInsResolvedExitDep
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDep."
