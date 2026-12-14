import Percolator.Verify.TypedVaultQueueCpiTakeoverLensHelpers
import LeanSVM.Verify.Hygiene

/-!
Lifts `core_liquidate_all_lens_pres` through `sysInvokeSignedC` + `commitCpiCalleeWritable`
for `OriginalSlotLayout`: every slot `i : ι` keeps its `accDataLenOffset` (`L.lamportsPtr i + 8`)
and `keyPtr` unchanged across the Op 4 Core Op 12 takeover CPI.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverLens

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticCorePoolVm
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiSys
open Percolator.Verify.TypedVaultQueueCpiBind Percolator.Verify.TypedVaultQueueCpiLiqAllPost
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
open Percolator.Verify.TypedVaultQueueCpiTakeoverLensHelpers

/-- Universal `OriginalSlotLayout` data-length & key preservation across Core Op 12 takeover CPI. -/
theorem authenticCpi_sysInvoke_takeover_lens_keys {ι : Type} [DecidableEq ι]
    {L : OriginalSlotLayout ι} {percProgId : Pubkey}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hProg : isProgInv percProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (hDl : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataLen = 10)
    (hOp : s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataPtr = IxOp.liquidate)
    (hLen9 : 9 ≤ (decodeCpiMetas s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).metasPtr
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).metasLen.toNat).length)
    (hNd7 : ∀ resolved, resolveCpiInfos s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) = some resolved →
      ∀ h7 : 7 < (cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)).length,
      ((cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))[7]'h7).isDup = false)
    (hSz7 : ∀ resolved, resolveCpiInfos s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) = some resolved →
      ∀ h7 : 7 < (cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)).length,
      ((cpiCalleeAccSpecs s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))[7]'h7).dataLen = PflOff.size)
    (hBindAll : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k)
    (hLensPre : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      memReadU64 s.mem (info.lamportsPtr + 8) = info.dataLen) :
    (∀ i : ι, t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8)) ∧
    (∀ i : ι, readPubkey t (AccountView.keyPtr (L.slotPtr i)) =
      readPubkey s (AccountView.keyPtr (L.slotPtr i))) := by
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  obtain ⟨_, hRc0, _, hWb⟩ := sysInvokeSignedC_ok0 hCall
  let res := s.cpiHandler s.mem inv
  have hCallPair : s.cpiHandler s.mem inv = (0, res.2) := Prod.ext hRc0 rfl
  rw [hAuth] at hCallPair
  obtain ⟨cs, cs', hM, hv, hDisp, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCallPair
  obtain ⟨_, resolved, hRes, _, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCallPair
  change resolveCpiInfos s.mem inv = some resolved at hRes
  have hResLen : 9 ≤ resolved.length := by
    have h1 := resolveCpiInfos_length hRes
    have h2 := decodeCpiMetas_length s.mem inv.metasPtr inv.metasLen.toNat
    have h3 : 9 ≤ (decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat).length := hLen9
    omega
  have hSpecsLen : 9 ≤ (cpiCalleeAccSpecs s.mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hResLen
  have hNd7' : ((cpiCalleeAccSpecs s.mem inv)[7]'(by omega)).isDup = false :=
    hNd7 resolved hRes (by change 7 < (cpiCalleeAccSpecs s.mem inv).length
                           omega)
  have hSz7' : ((cpiCalleeAccSpecs s.mem inv)[7]'(by omega)).dataLen = PflOff.size :=
    hSz7 resolved hRes (by change 7 < (cpiCalleeAccSpecs s.mem inv).length
                           omega)
  have hv10 : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) 10 := hDl ▸ hv
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) + 8) = IxOp.liquidate := by
    have h := marshalCpiCalleeState_ix_byte hM (by rw [hDl]
                                                   decide : 0 < inv.dataLen.toNat)
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] using h
  have hFields := marshalCpiCalleeState_fields hM
  have hAllLens := core_liquidate_all_lens_pres hv10 hFields.2.2.1 hFields.2.2.2.2.2
    hIx0 hSpecsLen hNd7' hSz7' hDisp
  have hLenAt : ∀ (k : Nat) (hk : k < (cpiCalleeAccSpecs s.mem inv).length) (info : CpiAccountInfo),
      info ∈ inv.infos → ((cpiCalleeAccSpecs s.mem inv)[k]'hk).isDup = false →
      ((cpiCalleeAccSpecs s.mem inv)[k]'hk).dataLen = info.dataLen →
      ∀ off < 8, cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) k + ABI.accDataLenOffset + UInt64.ofNat off) =
        s.mem (info.lamportsPtr + 8 + UInt64.ofNat off) := by
    intro k hk info hIn hNdK hDlEq off hOff
    have hSl := hv10.slotsValid k hk
    simp only [ValidAccSlot, hNdK, Bool.false_eq_true, ↓reduceIte] at hSl
    have hU64 : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) k + ABI.accDataLenOffset) =
        s.readU64 (info.lamportsPtr + 8) := by
      rw [hSl.2.2.2.2.2.2.2.1, hDlEq, ← memReadU64_eq_readU64]
      exact (hLensPre info hIn).symm
    exact u8_of_readU64_eq hU64 hOff
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hFi := L.fits i
    have hLi := L.lamportsPtr_toNat i
    refine readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), h8]
                                        omega) fun x hx => ?_
    unfold inSpan at hx
    have hL8 : (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h8]
      omega
    let off := x.toNat - (L.lamportsPtr i + 8).toNat
    have hOff : off < 8 := by omega
    have hxEq : x = L.lamportsPtr i + 8 + UInt64.ofNat off := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq, hWb _]
    have hResEq : res.2 (L.lamportsPtr i + 8 + UInt64.ofNat off) = s.mem (L.lamportsPtr i + 8 + UInt64.ofNat off) := by
      rw [hPropEq]
      change commitCpiCalleeWritable s.mem inv cs' (L.lamportsPtr i + 8 + UInt64.ofNat off) = _
      unfold commitCpiCalleeWritable
      simp only [hRes]
      have hSpecOf : cpiCalleeAccSpecsOf s.mem inv resolved = cpiCalleeAccSpecs s.mem inv := by
        unfold cpiCalleeAccSpecs
        rw [hRes]
      rw [hSpecOf]
      exact commitGo_preserves_len_of_layout hv10 hAllLens hLenAt i off hOff 0 resolved
        (cpiCalleeAccSpecs s.mem inv) s.mem (fun j hj hjs => by
          have hIn := resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj)
          obtain ⟨k, hBk, hLe⟩ := hBindAll _ hIn
          refine ⟨hIn, by omega, by simp, k, hBk, hLe, fun hNdJ => ?_⟩
          have hSpJ : (cpiCalleeAccSpecs s.mem inv)[0 + j]'(by omega) =
              cpiCalleeAccSpec s.mem inv (resolved[j]'hj) := by
            simp only [Nat.zero_add, ← hSpecOf] at hNdJ ⊢
            exact cpiCalleeAccSpecsOf_nonDup_eq s.mem inv resolved hj hNdJ
          rw [hSpJ]
          rfl) rfl
    change (if cpiAddrWritable s.mem res.2 inv _ (cpiModeOf s inv) then res.2 _ else s.mem _) = s.mem _
    rw [hResEq]
    split
    · rfl
    · rfl
  · have hFi := L.fits i
    have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 := by
      change (L.slotPtr i + ABI.accKeyOffset).toNat = _
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [hWb x]
    have hNotWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = false := by
      apply Bool.eq_false_iff.mpr
      intro hTrue
      obtain ⟨info, hIn, hAcc⟩ := List.any_eq_true.mp hTrue
      obtain ⟨k, ⟨_, hBkOwn, hBkLam, hBkData, hBkInfEnd⟩, hLe⟩ := hBindAll info hIn
      have hFk := L.fits k
      have hLk := L.lamportsPtr_toNat k
      have hOk := L.ownerPtr_toNat k
      have hDk := L.dataPtr_toNat k
      have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hAbvI := L.above i
      unfold cpiAccountWritable cpiWriteWindowOf at hAcc
      cases hAw : cpiMetaAllowsWrite s.mem inv info
      · simp [hAw] at hAcc
      · simp only [hAw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAcc
        have hSubGe (p w : UInt64) (hp : p.toNat + w.toNat ≤ 2 ^ 64)
            (hOut : x.toNat < p.toNat ∨ p.toNat + w.toNat ≤ x.toNat) : ¬ (x - p < w) := fun hlt => by
          have hltN := UInt64.lt_iff_toNat_lt.mp hlt
          have hxlt := x.toNat_lt
          by_cases hle : p.toNat ≤ x.toNat
          · have hsub := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hle)
            omega
          · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
              rw [UInt64.toNat_sub]
              have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
              omega
            omega
        have hDisj : k = i ∨ ((L.slotPtr k).toNat + 88 + L.origLen k + 10240 ≤ (L.slotPtr i).toNat ∨
            (L.slotPtr i).toNat + 88 + L.origLen i + 10240 ≤ (L.slotPtr k).toNat) :=
          if hEq : k = i then Or.inl hEq else Or.inr (L.disjoint k i hEq)
        have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        have hL8 : (info.lamportsPtr + 8).toNat = (L.slotPtr k).toNat + 80 := by
          rw [hBkLam, u64_add_toNat_noWrap (by omega), h8]
          omega
        rcases hAcc with ⟨_, h1⟩ | ⟨_, ((h2 | h3) | h4) | h5⟩
        · exact hSubGe info.lamportsPtr 8 (by rw [hBkLam]
                                              omega) (by rw [hBkLam]
                                                         rcases hDisj with rfl | hD
                                                         · omega
                                                         · omega) h1
        · exact hSubGe info.ownerPtr 32 (by rw [hBkOwn]
                                            omega) (by rw [hBkOwn]
                                                       rcases hDisj with rfl | hD
                                                       · omega
                                                       · omega) h2
        · exact hSubGe (info.infoPtr + 16) 8 (by omega) (by omega) h3
        · exact hSubGe (info.lamportsPtr + 8) 8 (by omega) (by rcases hDisj with rfl | hD
                                                               · omega
                                                               · omega) h4
        · split at h5
          · have hCap := cpiWritebackDataLen_le_add_max info.dataLen (memReadU64 res.2 (info.infoPtr + 16))
              (by omega)
            exact hSubGe info.dataPtr _ (by rw [hBkData]
                                            omega) (by rw [hBkData]
                                                       rcases hDisj with rfl | hD
                                                       · omega
                                                       · omega) h5
          · have := UInt64.lt_iff_toNat_lt.mp h5
            have : (0 : UInt64).toNat = 0 := rfl
            omega
    rw [hNotWr]
    rfl

#print axioms authenticCpi_sysInvoke_takeover_lens_keys

end Percolator.Verify.TypedVaultQueueCpiTakeoverLens

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverLens."
