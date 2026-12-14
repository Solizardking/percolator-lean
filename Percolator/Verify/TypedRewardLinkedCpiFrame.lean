import Percolator.Verify.TypedRewardLinkedCpiWriteback

/-!
Lifts `TypedRewardLinkedCoreVm.handleClaimReward_vm_post` and
`TypedRewardLinkedCpiWriteback.commit_claim_writable_eq` across
`cpiClaimReward` (`claimBody`) under `rewardLinkedCpi coreProgId`.
-/
namespace Percolator.Verify.TypedRewardLinkedCpiFrame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.AccountView
open Percolator Percolator.RewardModule Percolator.Core
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbStartSkip
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedCoreHelpers
open Percolator.Verify.TypedRewardLinkedCoreVm
open Percolator.Verify.TypedRewardLinkedCommitFrame
open Percolator.Verify.TypedRewardLinkedCpiHelpers
open Percolator.Verify.TypedRewardLinkedCpiWriteback

private theorem writePdaSigner3_priv {sbuf keyPtr : Ptr} {tag : UInt32} {bump : UInt8}
    {s z : SvmState} {g : Ptr}
    (h : CPI.writePdaSigner3 sbuf tag keyPtr bump s = .ok g z) :
    z.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writePdaSigner3 at h
  svm_symexec h
  subst_vars
  rfl

/-- Caller-memory preservation and account-owner facts for `claimBody` (`cpiClaimReward`)
under `rewardLinkedCpi coreProgId`. -/
theorem claimBody_linked_frame {coreProgId : Pubkey}
    {prog dex mkt auth mint vault dest tok : AccountView}
    {amount : UInt64} {cfg : Ptr} {bump : UInt8} {s t : SvmState}
    (room : MathSpecs.StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      WireAuto.CpiBufAuto.inAccMem a 88)
    (hVaultEnd : vault.toNat + 88 + (s.readU64 (vault + 80)).toNat < 2 ^ 64)
    (hNd : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hd : s.cpiHandler = rewardLinkedCpi coreProgId)
    (run : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t) :
    accOwner s dex = coreProgId ∧
    accOwner s mkt = coreProgId ∧
    accOwner s vault = splTokenProgId ∧
    accOwner s dest = splTokenProgId ∧
    accKey s dest ≠ accKey s vault ∧
    s.readU64 (vault + 80) = 165 ∧
    s.readU64 (dest + 80) = 165 ∧
    SplTokenSpecs.accCallerWritable s dest = true ∧
    StackStep s t 632 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ v ∈ [dex, mkt, vault, dest], ¬ inSpan (v + ABI.accLamportsOffset) 8 x) →
      ¬ inSpanNat dex.dataPtr (s.readU64 (dex + 80)).toNat x →
      ¬ inSpanNat mkt.dataPtr (s.readU64 (mkt + 80)).toNat x →
      ¬ inSpanNat (dest.dataPtr + 64) 8 x →
      (if s.readU32 (vault.dataPtr + 72) = 0 then ¬ inSpanNat (vault.dataPtr + 64) 8 x
        else ¬ inSpanNat vault.dataPtr 165 x) →
      t.mem x = s.mem x) := by
  let buf := s.stackSp - 632
  let vs := [dex, mkt, auth, mint, vault, dest, tok]
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok) vs (buf + 560 + 56) 1
  have bg : CpiScratchBudget s 632 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have h7 : (7 : Nat) ≤ 255 := by decide
  have fits : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632) h7 h7
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, _, metas, infos, hdr, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward
      amount bg fits mems rfl rfl rfl (by decide)
      (by change 40 + 16 * 7 ≤ 544
          decide)
      (by change 152 + 56 * 7 ≤ 544
          decide) (by decide)
  have marshal : claimMarshal buf prog dex mkt auth mint vault dest tok amount
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  unfold claimBody at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((632 : UInt64) + 7) &&& 0xfffffffffffffff8) = 632 by decide] at hb
  subst b
  obtain ⟨_, actual, prep, run⟩ := (bind_ok_iff ..).mp run
  cases prep.symm.trans marshal
  obtain ⟨groups, z, seeds, run⟩ := (bind_ok_iff ..).mp run
  have seedEnd : (buf + 560).toNat + 72 ≤ 2 ^ 64 := by
    have := bg.fit0 (by decide : 632 ≤ 632)
    svm_frame_arith
  obtain ⟨groupsEq, spZ, handZ, _, _, _, _, outZ, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z groups seedEnd seeds
  subst groups
  have signed : SignedCpiCallSpec L.call z t := signedCall_of_checked run
  have hBufFit := bg.fit0 (by decide : 632 ≤ 632)
  have hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by
    have := room.2
    svm_frame_arith
  have hAccZ (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : z.mem x = s.mem x := by
    have h1 : z.mem x = u.mem x := outZ x (by unfold inSpanNat
                                              svm_frame_arith)
    have h2 : u.mem x = s.mem x := scratch.outside x (Or.inr (by
      have := room.2
      omega))
    exact h1.trans h2
  have hHdrZ := hdr.preserve outZ (fun x hx => by
    change inSpanNat buf 40 x at hx
    unfold inSpanNat at hx ⊢
    svm_frame_arith)
  have hMetasZ := metas.preserve outZ (fun x hx => by
    change inSpanNat (buf + 40) (16 * 7) x at hx
    unfold inSpanNat at hx ⊢
    svm_frame_arith)
  have hInfosZ := infos.preserve outZ (fun x hx => by
    change inSpanNat (buf + 152) (56 * 7) x at hx
    unfold inSpanNat at hx ⊢
    svm_frame_arith)
  have hTag : z.mem (L.call.inv z).dataPtr = IxOp.claimReward := by
    change z.mem (z.readU64 (buf + 24)) = _
    rw [hHdrZ.2.2.2.2.1]
    exact (outZ _ (by unfold inSpanNat
                      svm_frame_arith)).trans (List.cons.inj bytes.2).1
  have hDl9 : (L.call.inv z).dataLen = 9 := hHdrZ.2.2.2.2.2
  have hMp : (L.call.inv z).metasPtr = buf + 40 := hHdrZ.2.2.1
  have hMl : (L.call.inv z).metasLen = 7 := hHdrZ.2.2.2.1
  have hOk := signed.success
  rw [handZ, wire.handler, hd] at hOk
  have hIsCore : isProgInv coreProgId z.mem (L.call.inv z) :=
    Classical.byContradiction fun hNot => by
      unfold rewardLinkedCpi calleeLinkedProgramCpiHandler at hOk
      rw [calleeLinkedCpiHandler_fallback _ _ _ _ _ hNot, noPull _ _ hTag] at hOk
      cases hOk
  obtain ⟨cs, cs', hMCs, hvCs, hDispCs, hProp⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok coreProgId Percolator.Core.dispatch defaultCpiHandler
      z.mem _ (L.call.inv z) hIsCore hOk
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) + 8) =
      IxOp.claimReward := by
    have h0 := marshalCpiCalleeState_ix_byte hMCs (off := 0) (by
      rw [hDl9]
      decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
    exact h0.trans hTag
  have hFlds := marshalCpiCalleeState_fields hMCs
  obtain ⟨_, hNd7, hO0, hO1, hO4, hO5, hNe54, hL4, hL5, hHdrC, hD5C, hD4C⟩ :=
    handleClaimReward_vm_post (hDl9 ▸ hvCs) hFlds.2.2.1 hFlds.2.2.2.2.2
      (dispatch_claimReward (hDl9 ▸ hvCs) hIx0 hDispCs)
  have hRead80 (a : AccountView) (ha : a ∈ vs) :
      s.readU64 (a + 80) = { SvmState.empty with mem := z.mem }.readU64 (a + 80) := by
    have hm := mems a ha
    have h80 : (a + 80).toNat = a.toNat + 80 := add_nat 80 rfl (by
      have := hm.2
      omega)
    exact (readU64_eq_of_mem_agree (by
      have := hm.2
      omega) fun x hx =>
      hAccZ x (by
        unfold inSpanNat at hx
        have := hm.1
        omega)).symm
  have hInfosEq : (L.call.inv z).infos =
      expectedCpiInfosList { SvmState.empty with mem := z.mem } (buf + 152) vs :=
    hInfosZ.2.trans (expectedInfos_congr s { SvmState.empty with mem := z.mem } (buf + 152) vs
      (fun x hx => (hAccZ x hx).symm) mems)
  have hKeyZ (a : AccountView) (ha : a ∈ vs) : memReadPubkey z.mem a.keyPtr = accKey s a := by
    have hm := mems a ha
    have hK : a.keyPtr.toNat = a.toNat + 8 := add_nat 8 rfl (by
      have := hm.2
      omega)
    exact readPubkey_eq_of_mem_agree (by
      have := hm.2
      omega) fun x hx =>
      hAccZ x (by
        unfold inSpanNat at hx
        have := hm.1
        omega)
  have hNdZ : (vs.map (fun a => memReadPubkey z.mem a.keyPtr)).Nodup := by
    have hMap : vs.map (fun a => memReadPubkey z.mem a.keyPtr) = vs.map (accKey s) :=
      List.map_congr_left fun a ha => hKeyZ a ha
    rwa [hMap]
  obtain ⟨hRes, hRo⟩ := resolve_seven hMp hMl hMetasZ.2 hInfosEq hNdZ
  have hOwnZ (a : AccountView) (ha : a ∈ vs) : memReadPubkey z.mem a.ownerPtr = accOwner s a := by
    have hm := mems a ha
    have hO : a.ownerPtr.toNat = a.toNat + 40 := add_nat 40 rfl (by
      have := hm.2
      omega)
    exact readPubkey_eq_of_mem_agree (by
      have := hm.2
      omega) fun x hx =>
      hAccZ x (by
        unfold inSpanNat at hx
        have := hm.1
        omega)
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) + 8 + 9) =
      coreProgId := by
    simpa only [hDl9] using marshalCpiCalleeState_progId hMCs
  have hInfosLen : (L.call.inv z).infos.length = 7 := by
    rw [hInfosEq]
    rfl
  have hOwn0 : accOwner s dex = coreProgId := by
    have h1 := marshal_owner_eq hMCs hRes (k := 0) (by rw [hInfosLen]
                                                       decide) (hNd7 ⟨0, by decide⟩)
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero] at h1
    exact (hOwnZ dex (by simp [vs])).symm.trans (h1.symm.trans (hO0.trans hPidEq))
  have hOwn1 : accOwner s mkt = coreProgId := by
    have h1 := marshal_owner_eq hMCs hRes (k := 1) (by rw [hInfosLen]
                                                       decide) (hNd7 ⟨1, by decide⟩)
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h1
    exact (hOwnZ mkt (by simp [vs])).symm.trans (h1.symm.trans (hO1.trans hPidEq))
  have hOwn4 : accOwner s vault = splTokenProgId := by
    have h1 := marshal_owner_eq hMCs hRes (k := 4) (by rw [hInfosLen]
                                                       decide) (hNd7 ⟨4, by decide⟩)
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h1
    exact (hOwnZ vault (by simp [vs])).symm.trans (h1.symm.trans hO4)
  have hOwn5 : accOwner s dest = splTokenProgId := by
    have h1 := marshal_owner_eq hMCs hRes (k := 5) (by rw [hInfosLen]
                                                       decide) (hNd7 ⟨5, by decide⟩)
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h1
    exact (hOwnZ dest (by simp [vs])).symm.trans (h1.symm.trans hO5)
  have hNe54S : accKey s dest ≠ accKey s vault := by
    have h4 := marshal_key_eq hMCs hRes (k := 4) (by rw [hInfosLen]
                                                     decide) (hNd7 ⟨4, by decide⟩)
    have h5 := marshal_key_eq hMCs hRes (k := 5) (by rw [hInfosLen]
                                                     decide) (hNd7 ⟨5, by decide⟩)
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h4 h5
    rw [← hKeyZ dest (by simp [vs]), ← hKeyZ vault (by simp [vs]), ← h4, ← h5]
    exact hNe54
  have hDl4 : s.readU64 (vault + 80) = 165 := by
    have h1 := marshal_dataLen_eq hMCs hRes (k := 4) (by rw [hInfosLen]
                                                         decide) (hNd7 ⟨4, by decide⟩)
    have hv4 := (slot_in_bounds (hDl9 ▸ hvCs) (k := 4) (by omega) (hNd7 ⟨4, by decide⟩)).2.2.1
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h1
    rw [hRead80 vault (by simp [vs])]
    exact h1.symm.trans (hv4.trans hL4)
  have hDl5 : s.readU64 (dest + 80) = 165 := by
    have h1 := marshal_dataLen_eq hMCs hRes (k := 5) (by rw [hInfosLen]
                                                         decide) (hNd7 ⟨5, by decide⟩)
    have hv5 := (slot_in_bounds (hDl9 ▸ hvCs) (k := 5) (by omega) (hNd7 ⟨5, by decide⟩)).2.2.1
    simp only [hInfosEq, vs, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at h1
    rw [hRead80 dest (by simp [vs])]
    exact h1.symm.trans (hv5.trans hL5)
  have hPrivZ : (L.call.inv z).callerSlotPrivileges = s.callerSlotPrivileges :=
    (writePdaSigner3_priv seeds).trans scratch.privileges
  have hDestW : SplTokenSpecs.accCallerWritable s dest = true :=
    dest_writable_of_priv signed.privileges hMp hMl hMetasZ.2 hInfosEq hPrivZ hNdZ hAccZ
      (mems dest (by simp))
  refine ⟨hOwn0, hOwn1, hOwn4, hOwn5, hNe54S, hDl4, hDl5, hDestW, ?_, ?_⟩
  · have hSpT : t.stackSp.toNat = buf.toNat := by
      have h1 := signed.frame.stack.1
      have h2 := signed.frame.stack.2
      rw [spZ, scratch.sp] at h1 h2
      omega
    have hBufNat : buf.toNat = s.stackSp.toNat - 632 := by
      have h1 : 632 ≤ s.stackSp.toNat := by
        have := room.1
        omega
      have hSub : (s.stackSp - 632).toNat = s.stackSp.toNat - 632 := by
        rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
          change (632 : UInt64).toNat ≤ s.stackSp.toNat
          exact h1))]
        rfl
      exact hSub
    exact ⟨by omega, by omega⟩
  · intro x hxLo hNoLam hNoDex hNoMkt hNoDest hNoVault
    have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hZx : z.mem x = s.mem x := hAccZ x (by omega)
    have hBufU64 : buf.toNat + 632 ≤ 2 ^ 64 := by
      have := hBufFit.2
      have := s.stackSp.toNat_lt
      omega
    rw [signed.writeback x, hProp,
      commit_claim_writable_eq hMCs hInfosEq hRes hRo hNd7 hBufU64 hBufHi mems hRead80 hAccZ
        hVaultEnd hDl4 hDl5 hHdrC hD5C hD4C hxLo hNoLam hNoDex hNoMkt hNoDest hNoVault,
      ite_self]
    exact hZx

end Percolator.Verify.TypedRewardLinkedCpiFrame

#print axioms Percolator.Verify.TypedRewardLinkedCpiFrame.claimBody_linked_frame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCpiFrame."
