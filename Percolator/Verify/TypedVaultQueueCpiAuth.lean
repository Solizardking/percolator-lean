import Percolator.Verify.TypedVaultQueueCpiWdVm
import Percolator.Verify.TypedVaultQueueCpiGeom
import LeanSVM.Verify.Hygiene

/-!
Universal `AuthenticCpi` (`hCpi = calleeLinkedProgramCpiHandler percProgId Core.dispatch
defaultCpiHandler`) collateral CPI postcondition on `proposedMem` for BOTH Core Op 6
(`DepositCollateral`) and Core Op 7 (`WithdrawCollateral`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiAuth

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolVm
open Percolator.Verify.TypedVaultQueueCpiDepVm Percolator.Verify.TypedVaultQueueCpiWdVm
open Percolator.Verify.TypedVaultQueueCpiGeom

private theorem commitOne_at_owner {mem cur : UInt64 → UInt8} {inv : CpiInvocation}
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
  simp only [inSpanNat] at hND hNL hNI
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8] at hNL hNI
  have hSub : (mi.ownerPtr + UInt64.ofNat k).toNat - mi.ownerPtr.toNat = k := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hInO : mi.ownerPtr.toNat ≤ (mi.ownerPtr + UInt64.ofNat k).toNat ∧
      (mi.ownerPtr + UInt64.ofNat k).toNat < mi.ownerPtr.toNat + 32 := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  simp only [hND, hNL, hNI, hInO.1, hInO.2, and_self, ↓reduceIte, hSub]

private theorem commitOne_at_len {mem cur : UInt64 → UInt8} {inv : CpiInvocation}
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

/-- Universal `AuthenticCpi` postcondition on `proposedMem` for Core Op 6 (`isWithdraw = false`)
and Core Op 7 (`isWithdraw = true`) on slot-1 portfolio `mi`. -/
theorem authenticCpi_coreCollateral_prop {percProgId : Pubkey} {hCpi : VerifyCpiHandler}
    (hAuth : hCpi = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    {mem prop : UInt64 → UInt8} {inv : CpiInvocation} {mi : CpiAccountInfo}
    (hWf : WellFormedCorePflCpi mem inv) (isWithdraw : Bool) (hCall : hCpi mem inv = (0, prop))
    (hProg : isProgInv percProgId mem inv) (hDl : inv.dataLen = 9)
    (hOp : mem inv.dataPtr = if isWithdraw then IxOp.withdrawCollateral else IxOp.depositCollateral)
    (hMi : cpiMetaInfo mem inv 1 = some mi) :
    mi.dataLen = PflOff.size ∧ cpiMetaAllowsWrite mem inv mi = true ∧
    memEq32 mem mi.ownerPtr inv.progKeyPtr = true ∧
    (let amt := memReadU64 mem (inv.dataPtr + 1)
     let cap := memReadU64 mem (mi.dataPtr + PflOff.capital)
     if isWithdraw then amt.toNat ≤ cap.toNat ∧ memReadU64 prop (mi.dataPtr + PflOff.capital) = cap - amt
     else cap.toNat + amt.toNat < 2 ^ 64 ∧ memReadU64 prop (mi.dataPtr + PflOff.capital) = cap + amt) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      prop (mi.dataPtr + UInt64.ofNat off) = mem (mi.dataPtr + UInt64.ofNat off)) ∧
    memReadPubkey prop mi.ownerPtr = percProgId ∧
    memReadU64 prop (mi.lamportsPtr + 8) = PflOff.size := by
  rw [hAuth] at hCall
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ := calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCall
  obtain ⟨-, resolved, hRes, -, -⟩ := calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCall
  have hDlPos : 0 < inv.dataLen.toNat := by
    rw [hDl]
    decide
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = mem inv.dataPtr := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using marshalCpiCalleeState_ix_byte hM hDlPos
  have hAmt := marshal_ix_u64_at1 hM hDl hWf.1.1
  have hVm : ∃ (hLen : 7 ≤ (cpiCalleeAccSpecs mem inv).length),
      ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isDup = false ∧
      ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isWritable ≠ 0 ∧
      ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).owner =
        readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 9) ∧
      ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).dataLen = PflOff.size ∧
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)
      let cap := cs.readU64 (fData + PflOff.capital)
      (if isWithdraw then amt.toNat ≤ cap.toNat ∧ cs'.readU64 (fData + PflOff.capital) = cap - amt
       else cap.toNat + amt.toNat < 2 ^ 64 ∧ cs'.readU64 (fData + PflOff.capital) = cap + amt) ∧
      ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
          ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).stride.toNat x →
        ¬ inSpan (fData + PflOff.capital) 8 x → cs'.mem x = cs.mem x := by
    cases isWithdraw
    · simp only [Bool.false_eq_true, ↓reduceIte] at hOp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := core_depositCollateral_vm_post (hDl ▸ hv)
        (marshalCpiCalleeState_fields hM).2.2.1 ((dispatch_collateral_op (hDl ▸ hv) hDisp).1 (hIx0.trans hOp))
      exact ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩
    · simp only [↓reduceIte] at hOp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := core_withdrawCollateral_vm_post (hDl ▸ hv)
        (marshalCpiCalleeState_fields hM).2.2.1 ((dispatch_collateral_op (hDl ▸ hv) hDisp).2 (hIx0.trans hOp))
      exact ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩
  obtain ⟨hLen, hNd1, hW1, hO1, hSz1, hCapOp, hSlot1Keep⟩ := hVm
  have hResLen : 7 ≤ resolved.length := (cpiCalleeAccSpecs_length hRes) ▸ hLen
  have hR1 : resolved[1]'(by omega) = mi := resolved_at_1 hRes (by omega) hMi
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpec1 : (cpiCalleeAccSpecs mem inv)[1]'(by omega) = cpiCalleeAccSpec mem inv mi := by
    rw [← hR1]
    simp only [hSpecOf] at hNd1 ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved (by omega) hNd1
  have hMiLen : mi.dataLen = PflOff.size := by
    rw [hSpec1] at hSz1
    exact hSz1
  have hAllowW : cpiMetaAllowsWrite mem inv mi = true := by
    rw [hSpec1] at hW1
    unfold cpiCalleeAccSpec at hW1
    cases h : cpiMetaAllowsWrite mem inv mi with
    | false => simp [h] at hW1
    | true => rfl
  have hProgEq : memReadPubkey mem inv.progKeyPtr = percProgId := by
    rcases percProgId with ⟨w0, w1, w2, w3⟩
    rcases hProg with ⟨e0, e1, e2, e3⟩
    unfold memReadPubkey
    simp [e0, e1, e2, e3]
  have hP := marshalCpiCalleeState_progId hM
  rw [hDl] at hP
  have hOwnEq : memEq32 mem mi.ownerPtr inv.progKeyPtr = true := by
    rw [hSpec1, hP] at hO1
    exact (memEq32_iff_memReadPubkey mem mi.ownerPtr inv.progKeyPtr).mpr (hO1.trans hProgEq.symm)
  obtain ⟨hMiNW, hSelfLam, hOtherD⟩ := hWf.1.2 mi hMi
  obtain ⟨hOwnNW, hLenNW, hOL, hOL8, hOI, hOD, hL8L, _, hL8D, hOtherH⟩ := hWf.2 mi hMi
  have h1b := nonDup_slot_bounds (hDl ▸ hv) (k := 1) (by omega) hNd1
  dsimp only at h1b
  rw [h1b.2.2.1, hSz1] at h1b
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hCapO : PflOff.capital.toNat = 88 := rfl
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hFC : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + PflOff.capital).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by omega), hD1, hCapO]
  have hNe1 (j : Nat) (hj : j < resolved.length) (hne1 : j ≠ 1)
      (hndj : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                  exact hj)).isDup = false) : resolved[j]'hj ≠ mi := by
    rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
    · have hj0 : j = 0 := by omega
      subst hj0
      exact fun heq => resolved_ne_of_nonDup_gt hRes (i := 0) (j := 1) (by omega) (by decide) hNd1
        (hR1.trans heq.symm)
    · exact fun heq => resolved_ne_of_nonDup_gt hRes hj hgt hndj (heq.trans hR1.symm)
  have hLat (k : Nat) (hk : k < mi.dataLen.toNat) (j : Nat) (hj : j < resolved.length) (h1j : 1 < j)
      (hNdj : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                  exact hj)).isDup = false) :
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8 (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat (mi.dataPtr + UInt64.ofNat k) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8 (mi.dataPtr + UInt64.ofNat k) := by
    obtain ⟨hdD, hdO, hdL, hdL8, hdI⟩ := hOtherD (resolved[j]'hj)
      (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe1 j hj (by omega) hNdj)
    exact ⟨span_not_nat hdO hk hMiNW, span_not_nat hdI hk hMiNW, span_not_nat hdL8 hk hMiNW,
      span_not_nat hdD hk hMiNW, span_not_in8 hdL hk hMiNW⟩
  have hCapFit : PflOff.capital.toNat + 8 ≤ mi.dataLen.toNat := by
    rw [hMiLen]
    decide
  have hCapNW : mi.dataPtr.toNat + PflOff.capital.toNat + 8 ≤ 2 ^ 64 := by omega
  have hPreCap := marshalCpiCalleeState_data_u64 hM hRes (k := 1) (by omega) hNd1
    (off := PflOff.capital.toNat) (hR1.symm ▸ hCapFit) (hR1.symm ▸ hCapNW)
  have hPostCap := commitCpiCalleeWritable_data_u64 mem inv cs' hRes (i := 1) (by omega) hNd1
    (off := PflOff.capital.toNat) (hR1.symm ▸ hAllowW) (hR1.symm ▸ hOwnEq) (hR1.symm ▸ hMiNW)
    (by omega) (hR1.symm ▸ hCapFit)
    (fun k hk => hR1.symm ▸ span_not_in8 hSelfLam (by omega) hMiNW)
    (fun j hj h1j hNdj _ k hk => hR1.symm ▸ hLat (PflOff.capital.toNat + k) (by omega) j hj h1j hNdj)
  rw [hR1, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hPreCap hPostCap
  have hSl1 := (hDl ▸ hv).slotsValid 1 (by omega)
  simp only [ValidAccSlot, hNd1, Bool.false_eq_true, ↓reduceIte] at hSl1
  refine ⟨hMiLen, hAllowW, hOwnEq, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [← hAmt, ← hPreCap, hPostCap]
    exact hCapOp
  · intro off hOff hOut
    have hOffMi : off < mi.dataLen.toNat := by
      rw [hMiLen]
      exact hOff
    have hPreB := marshalCpiCalleeState_data_byte hM hRes (k := 1) (by omega) hNd1 (off := off) (hR1.symm ▸ hOffMi)
    have hPostB := commitCpiCalleeWritable_data_byte mem inv cs' hRes (i := 1) (by omega) hNd1 (off := off)
      (hR1.symm ▸ hAllowW) (hR1.symm ▸ hOwnEq) (hR1.symm ▸ hMiNW) (hR1.symm ▸ hOffMi)
      (hR1.symm ▸ span_not_in8 hSelfLam hOffMi hMiNW)
      (fun j hj h1j hNdj _ => hR1.symm ▸ hLat off hOffMi j hj h1j hNdj)
    rw [hR1] at hPreB hPostB
    have hAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD1]
    exact hPostB.trans ((hSlot1Keep _ (by unfold inSpanNat
                                          rw [hAddr]
                                          omega) (by unfold inSpan
                                                     rw [hFC, hAddr]
                                                     have : (8 : UInt64).toNat = 8 := rfl
                                                     omega)).trans hPreB)
  · have hOwnRead : readPubkey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accOwnerOffset) =
        percProgId := hSl1.2.2.2.2.2.1.trans (hO1.trans hP)
    rw [← hOwnRead]
    refine memReadPubkey_eq_readPubkey_of_bytes (fun k hk => ?_)
    refine commit_slot1_hdr_byte hRes (by omega) hR1 hNd1 (fun j hj hne1 hndj c' => ?_) (fun c' => ?_)
    · obtain ⟨hdD, hdO, hdL, hdL8, hdI, _⟩ := hOtherH (resolved[j]'hj)
        (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe1 j hj hne1 hndj)
      exact commitOne_outside (span_not_in8 hdL hk hOwnNW) (span_not_nat hdD hk hOwnNW)
        (span_not_nat hdI hk hOwnNW) (span_not_nat hdL8 hk hOwnNW) (span_not_nat hdO hk hOwnNW)
    · rw [commitOne_at_owner hAllowW hk hOwnNW hOL hOL8 hOI hOD]
      have hA : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accOwnerOffset + UInt64.ofNat k).toNat =
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 40 + k := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h40]
                                           omega), u64_add_toNat_noWrap (by omega), h40]
      exact hSlot1Keep _ (by unfold inSpanNat
                             rw [hA]
                             omega) (by unfold inSpan
                                        rw [hFC, hA]
                                        have : (8 : UInt64).toNat = 8 := rfl
                                        omega)
  · have hLenRead : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset) =
        PflOff.size := hSl1.2.2.2.2.2.2.2.1.trans hSz1
    rw [← hLenRead]
    refine memReadU64_eq_readU64_of_bytes (fun k hk => ?_)
    refine commit_slot1_hdr_byte hRes (by omega) hR1 hNd1 (fun j hj hne1 hndj c' => ?_) (fun c' => ?_)
    · obtain ⟨_, _, _, _, _, hdD, hdO, hdL, hdL8, hdI⟩ := hOtherH (resolved[j]'hj)
        (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)) (hNe1 j hj hne1 hndj)
      exact commitOne_outside (span_not_in8 hdL hk hLenNW) (span_not_nat hdD hk hLenNW)
        (span_not_nat hdI hk hLenNW) (span_not_nat hdL8 hk hLenNW) (span_not_nat hdO hk hLenNW)
    · rw [commitOne_at_len hAllowW hk hLenNW hL8L hL8D]
      have hA : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 80 + k := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                           omega), u64_add_toNat_noWrap (by omega), h80]
      exact hSlot1Keep _ (by unfold inSpanNat
                             rw [hA]
                             omega) (by unfold inSpan
                                        rw [hFC, hA]
                                        have : (8 : UInt64).toNat = 8 := rfl
                                        omega)

#print axioms authenticCpi_coreCollateral_prop

end Percolator.Verify.TypedVaultQueueCpiAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiAuth."
