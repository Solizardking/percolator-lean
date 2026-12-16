import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.Hygiene
/-!
Fast flat-callee bridge for concrete linked-CPI execution witnesses (Issue #150):
equates `marshalCpiCalleeState progId u.mem inv` with a flat `serializeTx` state `flatS`,
enabling O(1)-memory kernel evaluation of `calleeProg` and `cpiDirectDiffValid` while
discharging `sysInvokeSignedC` in `.committed` mode via `CpiCommitAuto.agave_commit_checks_ok`.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpFlatCpiBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto
/-- Flat `serializeTx` state augmented with CPI baseline fields matching `marshalCpiCalleeState`. -/
def flatCalleeState (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) : SvmState :=
  let s := serializeTx c metas signers ix progId
  { s with cpiBaselineMem := some s.mem
           cpiBaselineSlots := cpiBaselineSlotsOf (txAccSpecs c metas signers) }
private theorem cpiSlotByte_eq_slotByte {mem : UInt64 → UInt8} {spec : SerializedAccSpec}
    {info : CpiAccountInfo} {data : ByteArray} {off : Nat}
    (hLen : info.dataLen.toNat = data.size)
    (hBytes : ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k) :
    cpiSlotByte mem spec info off = slotByte spec data off := by
  unfold cpiSlotByte slotByte
  rw [hLen]
  repeat' first
    | rfl
    | exact hBytes _ (by omega)
    | refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)

private theorem readCpiAccsMem_eq_readAccsMem {mem : UInt64 → UInt8} {c : Chain} :
    ∀ {resolved : List CpiAccountInfo} {metas : List TxAccMeta} {specs : List SerializedAccSpec}
      (rel : Nat) (hL : resolved.length = metas.length),
      (∀ i (hi : i < resolved.length),
        let info := resolved[i]'hi
        let data := (c.acctOrEmpty (metas[i]'(hL ▸ hi)).key).data
        info.dataLen.toNat = data.size ∧
        ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k) →
      readCpiAccsMem mem rel (resolved.zip specs) = readAccsMem c rel (metas.zip specs)
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], _, _, hL, _ => by cases hL
  | [], _ :: _, _, _, hL, _ => by cases hL
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | info :: rs, m :: ms, spec :: ss, rel, hL, hAll => by
    simp only [List.zip_cons_cons, readCpiAccsMem, readAccsMem]
    have h0 := hAll 0 (Nat.zero_lt_succ _)
    split
    · exact cpiSlotByte_eq_slotByte h0.1 h0.2
    · exact readCpiAccsMem_eq_readAccsMem (rel - spec.stride.toNat) (Nat.succ.inj hL)
        fun i hi => hAll (i + 1) (Nat.succ_lt_succ hi)

/-- Pointwise equality between `marshalCpiCalleeMem` and flat `serializeMem`. -/
theorem marshalCpiCalleeMem_eq_serializeMem {progId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs c metas signers)
    (hLenM : resolved.length = metas.length)
    (hAccs : ∀ i (hi : i < resolved.length),
      let info := resolved[i]'hi
      let data := (c.acctOrEmpty (metas[i]'(hLenM ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧
      ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k)
    (hIxLen : inv.dataLen.toNat = ix.size)
    (hIxBytes : ∀ k, k < ix.size → mem (inv.dataPtr + UInt64.ofNat k) = byteArrayRead ix k) :
    marshalCpiCalleeMem progId mem inv = serializeMem c metas signers ix progId := by
  funext addr
  unfold marshalCpiCalleeMem serializeMem
  rw [hRes, hSpecs]
  simp only [Option.getD_some]
  split
  · rfl
  · split
    · rfl
    · split
      · exact readCpiAccsMem_eq_readAccsMem _ hLenM hAccs
      · split
        · rw [show inv.dataLen = UInt64.ofNat ix.size from by
            apply UInt64.toNat_inj.mp
            rw [hIxLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hIxLen ▸ inv.dataLen.toNat_lt)]]
        · rw [hIxLen]
          split
          · exact hIxBytes _ (by omega)
          · rfl

/-- Exact `SvmState` equality between `marshalCpiCalleeState` and `flatCalleeState`. -/
theorem marshalCpiCalleeState_eq_flat {progId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hBounds : cpiCalleeMarshalBoundsBool mem inv = true)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs c metas signers)
    (hLenM : resolved.length = metas.length)
    (hAccs : ∀ i (hi : i < resolved.length),
      let info := resolved[i]'hi
      let data := (c.acctOrEmpty (metas[i]'(hLenM ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧
      ∀ k, k < data.size → mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k)
    (hIxLen : inv.dataLen.toNat = ix.size)
    (hIxBytes : ∀ k, k < ix.size → mem (inv.dataPtr + UInt64.ofNat k) = byteArrayRead ix k)
    (hAlloc : inv.txDataAllocated = 0)
    (hSlot : c.slot = 0) (hTs : c.unixTimestamp = 0) (hEs : c.epochStartTimestamp = 0)
    (hEp : c.epoch = 0) (hLs : c.leaderScheduleEpoch = 0) (hRent : c.rent = ({} : RentSysvar)) :
    marshalCpiCalleeState progId mem inv = some (flatCalleeState c metas signers ix progId) := by
  have hMem := marshalCpiCalleeMem_eq_serializeMem (progId := progId) hRes hSpecs hLenM hAccs hIxLen hIxBytes
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith flatCalleeState serializeTx
  simp only [hBounds, ↓reduceIte, hMem, hSpecs, hAlloc, hSlot, hTs, hEs, hEp, hLs, hRent]
  rfl
/-- Decidable byte-range check helper: `all` over `List.range n` implies pointwise equality. -/
theorem range_all_mem_eq {mem : UInt64 → UInt8} {ptr : UInt64} {data : ByteArray}
    (h : (List.range data.size).all
      (fun k => mem (ptr + UInt64.ofNat k) == byteArrayRead data k) = true) :
    ∀ k, k < data.size → mem (ptr + UInt64.ofNat k) = byteArrayRead data k := fun k hk =>
  beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))
private theorem committed_writeback_mem_eq {u : SvmState} {prop : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hInvInfos : inv.infos = resolved) (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true)
    (hMode : cpiModeOf u inv = .committed)
    (hLenMax : (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    {off : UInt64} (hOff : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) (k : Nat) (hk : k < 8) :
    (if (inv.infos.filterMap
        (cpiWriteWindowOf u.mem prop inv · (cpiModeOf u inv))).any
        (·.contains ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)) then
      prop ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)
    else u.mem ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k)) =
    prop ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) := by
  have hAcc := (geom.shape i hi).accNW
  have hDp : (resolved[i]'hi).dataPtr.toNat = (views[i]'(geom.lenEq ▸ hi)).toNat + 88 :=
    (geom.shape i hi).ptrs.2.2.2.1
  have hAdd1 : ((resolved[i]'hi).dataPtr + off).toNat =
      (resolved[i]'hi).dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hAdd : ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k).toNat =
      (resolved[i]'hi).dataPtr.toNat + off.toNat + k := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hAdd1]
  have hSub : (((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) -
      (resolved[i]'hi).dataPtr).toNat = off.toNat + k := by
    rw [u64_sub_toNat_noWrap (by omega), hAdd]
    omega
  rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf u inv), hMode]
  exact ite_eq_left (CpiCommitted.committed_addr_writable (hInvInfos ▸ List.getElem_mem hi) hW hLenMax
    (UInt64.lt_iff_toNat_lt.mpr (by omega)))
/-- One-shot `.committed`-mode linked-CPI discharge via `flatCalleeState`. -/
theorem sysInvokeSignedC_linked_of_flat {progId : Pubkey} {calleeProg : SvmProgram}
    {fallback : VerifyCpiHandler}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {views : List AccountView}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {flatPost : SvmState}
    (hInv : inv = decodeCpiInvocation u.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges)
    (hHdl : u.cpiHandler = calleeLinkedProgramCpiHandler progId calleeProg fallback)
    (hBaseNone : u.cpiBaselineMem = none) (hAlloc0 : u.txDataAllocated = 0)
    (hPtrOk : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = false)
    (hPriv : cpiPrivilegesValid u.mem inv = true)
    (hInfosV : cpiAccountInfosValid inv = true)
    (hIsProg : isProgInvBool progId u.mem inv = true)
    (hRes : resolveCpiInfos u.mem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hNd : (resolved.map (cpiInfoKey u.mem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 u.mem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hMarshal : marshalCpiCalleeState progId u.mem inv =
      some (flatCalleeState c metas signers ix progId))
    (hSpecs : cpiCalleeAccSpecs u.mem inv = txAccSpecs c metas signers)
    (hCalleeRun : calleeProg ACC_MEM_LO (flatCalleeState c metas signers ix progId) = .ok () flatPost)
    (hDiff : cpiDirectDiffValid
      (flatPost.cpiBaselineMem.getD (flatCalleeState c metas signers ix progId).mem)
      flatPost.mem (pubkeyToBytes progId)
      (cpiBaselineSlotsOf (txAccSpecs c metas signers)) = true)
    (hUnch : ∀ i (hi : i < resolved.length),
      cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i
      flatPost.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (resolved[i]'hi).lamportsPtr ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        u.mem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    ∃ uPost,
      sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 uPost ∧
      uPost.stackSp = u.stackSp ∧ uPost.cpiHandler = u.cpiHandler ∧
      uPost.linkedCalleeProgs = u.linkedCalleeProgs ∧
      uPost.txDataAllocated = 0 ∧ uPost.cpiBaselineMem = none ∧
      (∀ i (hi : i < resolved.length),
        cpiMetaAllowsWrite u.mem inv (resolved[i]'hi) = true →
        cpiModeOf u inv = .committed →
        ∀ off : UInt64, off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat →
          uPost.readU64 ((resolved[i]'hi).dataPtr + off) =
            flatPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c metas signers) i) + off)) := by
  let prop := commitCpiCalleeWritable u.mem inv flatPost
  have hHandlerEq : u.cpiHandler u.mem inv = (0, prop) := by
    rw [hHdl]
    exact calleeLinkedCpiHandler_callee_succeeds progId (calleeEntryOfProgram calleeProg) fallback
      u.mem inv (flatCalleeState c metas signers ix progId) flatPost
      ((isProgInvBool_eq_true_iff progId u.mem inv).mp hIsProg) hPriv hMarshal
      ((calleeEntryOfProgram_ok0_iff calleeProg _ flatPost).mpr hCalleeRun) hDiff
  have hChecks := agave_commit_checks_ok hRes hInvInfos hNd geom hOrigLen
    (fun i hi hW => hSpecs.symm ▸ hUnch i hi hW)
  have hTx : u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos = 0 := by
    rw [hAlloc0, hChecks.2.2]
    rfl
  simp only [gt_iff_lt, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_imp, bne_iff_ne,
    decide_eq_false_iff_not, UInt64.not_lt] at hPtrOk
  refine ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds ixPtr infosPtr infosLen seedsPtr seedsLen u inv prop
      hPtrOk.1.1 (Decidable.or_iff_not_imp_left.mpr hPtrOk.1.2) hPtrOk.2 hInv hPriv hInfosV
      (fun h => by simp [hBaseNone] at h) hHandlerEq (fun _ => hChecks.2.1) hChecks.1
      (by simp [hAlloc0]) (by simp [hTx, MAX_TX_DATA_ALLOC]),
    rfl, rfl, rfl, hTx, by simp [hBaseNone], ?_⟩
  intro i hi hW hMode off hOff
  rw [← memReadU64_eq_readU64, memReadU64_eq_of_8bytes
    (committed_writeback_mem_eq hInvInfos geom hi hW hMode (hOrigLen i hi).2 hOff)]
  have hU64 := commitCpiCalleeWritable_slot_data_u64 hRes hNd geom (cs' := flatPost) hi hW hOff
  rw [hSpecs] at hU64
  exact hU64

end Percolator.Verify.AbstractVaultLpFlatCpiBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpFlatCpiBridge."
