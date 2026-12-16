import Percolator.Verify.AbstractLinkedCpiListCommit
import Percolator.Verify.AbstractLinkedCpiListReplay
import LeanSVM.Verify.Hygiene

/-!
Transaction data-allocation counter across a linked CPI (Issue #176).

`sys_fields` reads the fields a successful `sysInvokeSignedC` leaves or updates: the allocation counter
grows by `cpiTotalDataIncrease` of the handler's proposal, and the linked-callee list and the caller slot
privileges are unchanged. `growth_zero` shows the growth is zero when no writable info's proposed length
exceeds its entry length. `list_alloc` combines them with the list-generic writeback: a linked CPI whose
callee keeps the data length of every writable CPI account leaves `txDataAllocated` unchanged, so the next
linked CPI of the same transaction again starts from the counter value the replay needs.
-/
namespace Percolator.Verify.AbstractLinkedCpiListAlloc

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListWriteback

theorem sys_fields {ix infos n seeds ns rc : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc s') :
    let inv := decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId s.txDataAllocated
      s.callerSlotPrivileges
    s'.txDataAllocated = s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv inv.infos ∧
    s'.linkedCalleeProgs = s.linkedCalleeProgs ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  intro inv
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h
       exact ⟨rfl, rfl, rfl⟩)
    | cases h

theorem growth_zero (o pm : UInt64 → UInt8) (inv : CpiInvocation) : ∀ infos : List CpiAccountInfo,
    (∀ info ∈ infos, cpiMetaAllowsWrite o inv info = true → memReadU64 pm (info.infoPtr + 16) ≤ info.dataLen) →
    cpiTotalDataIncrease o pm inv infos = 0
  | [], _ => rfl
  | info :: rest, h => by
    unfold cpiTotalDataIncrease
    rw [growth_zero o pm inv rest fun i hi => h i (List.mem_cons_of_mem info hi)]
    cases hW : cpiMetaAllowsWrite o inv info with
    | false => simp
    | true =>
      have hLe := h info List.mem_cons_self hW
      have hNot : ¬ memReadU64 pm (info.infoPtr + 16) > info.dataLen := UInt64.not_lt.mpr hLe
      simp [hNot]

/-- The proposal of the linked handler at the syscall state is the committed writeback of the callee run
    exported by `AbstractLinkedCpiListReplay.list_replay`. -/
theorem list_proposal {coreId : Pubkey} {prog : SvmProgram} {sP u cpiEnd cs cs' : SvmState}
    {call : CpiCallArgs} {pp : AccountView} {ix : LeanSVM.ByteSlice} {es : List MetaEntry}
    {vs : List AccountView}
    (hProgWin : LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem pp 88) (hProgKey : accKey sP pp = coreId)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hWire : CpiInvokeSpec sP u call pp ix es vs)
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler coreId prog defaultCpiHandler)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hM : marshalCpiCalleeState coreId u.mem (call.inv u) = some cs)
    (hDisp : prog ACC_MEM_LO cs = .ok () cs') :
    u.cpiHandler u.mem (call.inv u) = (0, commitCpiCalleeWritable u.mem (call.inv u) cs') := by
  obtain ⟨_, _, _, propMem, hCallU, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u cpiEnd hSys
  have hProg : isProgInv coreId u.mem (call.inv u) :=
    (isProgInv_iff_readPubkey coreId u (call.inv u)).mpr ((hWire.programKey_inAccMem hProgWin hHi).trans hProgKey)
  have hCall : u.cpiHandler u.mem (call.inv u) = (0, propMem) := hCallU
  rw [hUCpi] at hCall
  obtain ⟨cs2, cs2', hM2, _, hDisp2, hPropEq⟩ := calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCall
  cases Option.some.inj (hM2.symm.trans hM)
  cases (SvmStep.ok.inj (hDisp2.symm.trans hDisp)).2
  rw [hUCpi, hCall, hPropEq]

/-- **A length-preserving linked CPI keeps the allocation counter.** -/
theorem list_alloc {sP u cs' t cpiEnd : SvmState} {call : CpiCallArgs} {acs : List CpiAcc}
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hInfosEq : (call.inv u).infos = expectedCpiInfosList sP call.infosPtr (viewsOf acs))
    (hEnd : call.infosPtr.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = (acs[k]'hk).w)
    (hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length),
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk).isDup = false)
    (geo : Geo sP acs) (hMem2 : t.mem = cs'.mem)
    (hProp : u.cpiHandler u.mem (call.inv u) = (0, commitCpiCalleeWritable u.mem (call.inv u) cs'))
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hLens : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + ABI.accDataLenOffset) =
        lenAt sP (acs[k]'hk) ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 < 2 ^ 64) :
    cpiEnd.txDataAllocated = u.txDataAllocated := by
  have hF := (sys_fields hSys).1
  have hInv : decodeCpiInvocation u.mem call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges = call.inv u := rfl
  rw [hInv, hProp] at hF
  rw [hF, growth_zero, UInt64.add_zero]
  intro info hi hWi
  obtain ⟨k, hkI, rfl⟩ := List.getElem_of_mem hi
  have hLenI : (call.inv u).infos.length = acs.length := by
    rw [hInfosEq, infosList_length]
    simp [viewsOf]
  have hk : k < acs.length := hLenI ▸ hkI
  have hwk : (acs[k]'hk).w = true := (hW k hk hkI).symm.trans hWi
  have hElAt (j : Nat) (hj : j < acs.length) : ∃ pJ, (call.inv u).infos[j]'(hLenI ▸ hj) =
      expectedCpiInfo sP pJ (acs[j]'hj).view := by
    obtain ⟨pJ, h⟩ := infosList_getElem sP call.infosPtr (viewsOf acs) j (by simpa [viewsOf] using hj)
    refine ⟨pJ, ?_⟩
    simp only [hInfosEq]
    rw [h]
    simp [viewsOf]
  obtain ⟨pI, hStack, hIn, _, _, _, _, r4, _⟩ :=
    (list_writeback (cs' := cs') hRes hInfosEq hEnd hW hNd geo).1 k hk hwk
  obtain ⟨k', hk'I, hEq'⟩ := List.getElem_of_mem hIn
  have hk' : k' < acs.length := hLenI ▸ hk'I
  obtain ⟨pJ', hE'⟩ := hElAt k' hk'
  obtain ⟨pJ, hE⟩ := hElAt k hk
  have hExp : expectedCpiInfo sP pJ' (acs[k']'hk').view = expectedCpiInfo sP pI (acs[k]'hk).view :=
    hE'.symm.trans hEq'
  have hView : (acs[k']'hk').view = (acs[k]'hk).view := by
    have h := congrArg CpiAccountInfo.keyPtr hExp
    dsimp only [expectedCpiInfo, AccountView.keyPtr] at h
    have h2 := congrArg (fun z => z - ABI.accKeyOffset) h
    simp only [UInt64.add_sub_cancel] at h2
    exact h2
  have hkk : k' = k := by
    by_cases h : k' = k
    · exact h
    · have hA := geo.apart k' k hk' hk h
      rw [hView] at hA
      omega
  subst hkk
  have hpI : pJ = pI := congrArg CpiAccountInfo.infoPtr (hE.symm.trans hEq')
  rw [hE, hpI]
  obtain ⟨hLn, hCB⟩ := hLens k' hk hwk
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hA1 : (pI + 16).toNat = pI.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hA2 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k' + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k').toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hRd : memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (pI + 16) =
      lenAt sP (acs[k']'hk) := by
    refine (readU64_eq_of_bytes_ptrs (by omega) (by omega) r4).trans ?_
    rw [← hLn]
    unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
    rw [hMem2]
  exact UInt64.le_of_eq hRd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListAlloc."
end Percolator.Verify.AbstractLinkedCpiListAlloc
