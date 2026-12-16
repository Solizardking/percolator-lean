import Percolator.Verify.AbstractLinkedCpi7Bridge
import Percolator.Verify.AbstractAuthenticLinkedCpiReplay

/-!
Slot-generic 7-account linked Core CPI: marshal replay (Issue #176).

`gen7_replay` is `AbstractAuthenticLinkedCpiReplay.committed_cpi7_replay` for seven pairwise distinct outer
slots, any 9-byte instruction `op ++ amount` at any stack address `dp`, and any Core opcode `coreOp`. It stops
before the opcode-specific step: the marshaled callee state `cs` is state-equivalent to the top-level
`serializeTx` state on the pre-CPI commit `cMid`, is a valid serialized input carrying `coreOp`, and the real
`Core.dispatch` run on it produced the memory committed back to the caller.
-/
namespace Percolator.Verify.AbstractLinkedCpi7Replay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers
open Percolator.Verify.AbstractAuthenticCorePoolVm Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticCoreReplay Percolator.Verify.AbstractAuthenticLinkedMarshal
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
open Percolator.Verify.AbstractLinkedCpi7Bridge

theorem gen7_replay {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd : SvmState} {call : CpiCallArgs} {dp amt : Ptr} {coreOp : UInt8} {j0 j1 j2 j3 j4 j5 j6 : Fin 10}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hD : Distinct7 j0 j1 j2 j3 j4 j5 j6)
    (hCoreKey : (metas[9]'(by omega)).key = coreId)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDp : dp.toNat + 9 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨dp, 9⟩
        [(accPtr ACC_MEM_LO specs j0.val, 1, 0), (accPtr ACC_MEM_LO specs j1.val, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs j3.val, 1, 0),
         (accPtr ACC_MEM_LO specs j4.val, 0, 0), (accPtr ACC_MEM_LO specs j5.val, 1, 0),
         (accPtr ACC_MEM_LO specs j6.val, 0, 0)]
        [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
         accPtr ACC_MEM_LO specs j6.val])
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hOp : u.mem (call.inv u).dataPtr = coreOp)
    (hAmt : memReadU64 u.mem ((call.inv u).dataPtr + 1) = amt)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd) :
    let cMid := commitTx c metas sg cpiStart
    let specs := txAccSpecs c metas sg
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
    let cpiSg : List Pubkey := [k j2]
    let cpiIx : ByteArray := ByteArray.mk (#[coreOp] ++ (u64ToLeBytes amt).toArray)
    let inv := call.inv u
    AgaveTxBounds cMid cpiMetas cpiSg cpiIx ∧ cpiModeOf u inv = .committed ∧
    resolveCpiInfos u.mem inv = some inv.infos ∧ inv.infos.length = 7 ∧
    inv.infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
       accPtr ACC_MEM_LO specs j6.val] ∧
    (∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5)) ∧
    ∃ cs cs',
      marshalCpiCalleeState coreId u.mem inv = some cs ∧
      cpiCalleeAccSpecs u.mem inv = txAccSpecs cMid cpiMetas cpiSg ∧
      CoreVaultStateEq cs (serializeTx cMid cpiMetas cpiSg cpiIx coreId) ∧
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 9 ∧
      cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8) = coreOp ∧
      Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      (∀ a : UInt64, cpiEnd.mem a =
        if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
          commitCpiCalleeWritable u.mem inv cs' a
        else u.mem a) := by
  intro cMid specs k cpiMetas cpiSg cpiIx inv
  have hSL : 10 ≤ specs.length := by
    rw [txAccSpecs_length]
    exact hLen
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hAgree (j : Fin 10) := cMid_slot_agree bounds hLen hNd hW0 hW1 hFr j
  obtain ⟨_, _, hPriv, propMem, hCallU, _, _, _, _, hEndMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u cpiEnd hSys
  obtain ⟨hNodupK, hRes, hLenI, hInfosEq, hSpecsEq, hWrIdx⟩ :=
    gen7_specs_bridge bounds hLen hNd hW0 hW1 hD hFr hHi hWire hPriv
  have hLenI' : inv.infos.length = 7 := hLenI
  have hCM : cpiMetas.length = 7 := rfl
  have hProg : isProgInv coreId u.mem inv :=
    (isProgInv_iff_readPubkey coreId u inv).mpr ((hWire.programKey_inAccMem
      (by
        obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 9 < 10) hSL) (hNd 9)
        rw [h3] at h5
        dsimp only [specs] at h2 h5 h6
        exact ⟨by omega, by omega⟩) hHi).trans ((hAgree 9).2.2.2.2.2.2.2.2.1.trans hCoreKey))
  have hMode : cpiModeOf u inv = .committed := by
    unfold cpiModeOf
    rw [hULk]
    have hPk : readPubkey u inv.progKeyPtr = coreId := (isProgInv_iff_readPubkey coreId u inv).mp hProg
    have hBytes : memReadBytes u.mem inv.progKeyPtr 32 = pubkeyToBytes coreId := by
      rw [← hPk]
      exact memReadBytes_32_eq_pubkeyToBytes u inv.progKeyPtr
    simp [hBytes]
  rw [hUCpi] at hCallU
  obtain ⟨cs, cs', hM, hvCs, hDisp, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCallU
  obtain ⟨hMB, hCsMem, hCsSp, hCsPid, hCsAlloc, hCsCpi⟩ := marshalCpiCalleeState_fields hM
  unfold CpiCalleeMarshalBounds at hMB
  rw [hRes] at hMB
  have hDLen : inv.dataLen = 9 := hWire.dataLen
  have hDPtr : inv.dataPtr = dp := hWire.dataPtr
  have hIxSz : cpiIx.size = 9 := by
    simp [cpiIx, ByteArray.size, u64ToLeBytes]
  have hAgB : AgaveTxBounds cMid cpiMetas cpiSg cpiIx := by
    refine ⟨by omega, ?_, ?_⟩
    · intro m hm
      have hInfoLen (j : Fin 10) (idx : Fin 7) (pI : Ptr)
          (hEl : (expectedCpiInfosList cpiStart call.infosPtr
            [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
             accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
             accPtr ACC_MEM_LO specs j6.val])[idx.val]'(by
               rw [← hInfosEq]
               omega) =
            expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) :
          (cMid.acctOrEmpty (k j)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
        have hMemI := hMB.2.1 (inv.infos[idx.val]'(by omega)) (List.getElem_mem _)
        have hEl' : inv.infos[idx.val]'(by omega) = expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val) := by
          simp only [inv, hInfosEq]
          exact hEl
        rw [hEl'] at hMemI
        have hSz : (cMid.acctOrEmpty (k j)).data.size =
            (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen.toNat := (hAgree j).2.2.2.1
        have hDl : cpiStart.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
            (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen := (hAgree j).2.2.2.2.1
        dsimp only [expectedCpiInfo] at hMemI
        rw [hDl] at hMemI
        omega
      simp only [cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hInfoLen j0 0 call.infosPtr rfl
      · exact hInfoLen j1 1 (call.infosPtr + 56) rfl
      · exact hInfoLen j2 2 (call.infosPtr + 56 + 56) rfl
      · exact hInfoLen j3 3 (call.infosPtr + 56 + 56 + 56) rfl
      · exact hInfoLen j4 4 (call.infosPtr + 56 + 56 + 56 + 56) rfl
      · exact hInfoLen j5 5 (call.infosPtr + 56 + 56 + 56 + 56 + 56) rfl
      · exact hInfoLen j6 6 (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) rfl
    · have hB3 := hMB.2.2
      rw [hSpecsEq, hDLen] at hB3
      simpa [hIxSz] using hB3
  have hMemEq : cs.mem = (serializeTx cMid cpiMetas cpiSg cpiIx coreId).mem := by
    rw [hCsMem]
    apply marshalCpiCalleeMem_eq_serializeMem hRes hSpecsEq (by omega) hDLen
      (by
        rw [hDPtr]
        have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        omega) hOp hAmt
    intro i hi
    have hSlot (i : Nat) (j : Fin 10) (pI : Ptr) (hi' : i < inv.infos.length)
        (hEl : inv.infos[i]'hi' = expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val))
        (hKeyM : (cpiMetas[i]'(by omega)).key = k j) :
        ((txAccSpecs cMid cpiMetas cpiSg)[i]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false ∧
        (inv.infos[i]'hi').dataLen.toNat = (cMid.acctOrEmpty (cpiMetas[i]'(by omega)).key).data.size ∧
        ∀ d, d < (inv.infos[i]'hi').dataLen.toNat →
          u.mem ((inv.infos[i]'hi').dataPtr + UInt64.ofNat d) =
            byteArrayRead (cMid.acctOrEmpty (cpiMetas[i]'(by omega)).key).data d := by
      have hNdI : ((txAccSpecs cMid cpiMetas cpiSg)[i]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false := by
        unfold txAccSpecs
        simp only [txAccSpecs_of_nodup cMid cpiMetas cpiSg [] cpiMetas hNodupK, List.getElem_map]
      obtain ⟨_, _, _, hSz, hDl, _, _, _, _, hDat⟩ := hAgree j
      obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le j.isLt hSL) (hNd j)
      rw [h3] at h5
      rw [hEl, hKeyM]
      dsimp only [expectedCpiInfo]
      refine ⟨hNdI, by rw [hDl, hSz], fun d hd => ?_⟩
      rw [hDl] at hd
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hd' : d < (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen.toNat := hd
      have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + UInt64.ofNat d).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 88 + d := by
        rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega)]
          omega), u64_add_toNat_noWrap (by omega), h88]
      exact (hWire.above _ (Nat.le_trans hHi (by
        rw [hD]
        omega))).trans (hDat d hd).symm
    have hEl (n : Nat) (hn : n < inv.infos.length) (pI : Ptr) (v : AccountView)
        (h : (expectedCpiInfosList cpiStart call.infosPtr
          [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
           accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
           accPtr ACC_MEM_LO specs j6.val])[n]'(by
          rw [← hInfosEq]
          exact hn) = expectedCpiInfo cpiStart pI v) :
        inv.infos[n]'hn = expectedCpiInfo cpiStart pI v := by
      simp only [inv, hInfosEq]
      exact h
    match i, hi with
    | 0, hi => exact hSlot 0 j0 call.infosPtr hi (hEl 0 hi _ _ rfl) rfl
    | 1, hi => exact hSlot 1 j1 (call.infosPtr + 56) hi (hEl 1 hi _ _ rfl) rfl
    | 2, hi => exact hSlot 2 j2 (call.infosPtr + 56 + 56) hi (hEl 2 hi _ _ rfl) rfl
    | 3, hi => exact hSlot 3 j3 (call.infosPtr + 56 + 56 + 56) hi (hEl 3 hi _ _ rfl) rfl
    | 4, hi => exact hSlot 4 j4 (call.infosPtr + 56 + 56 + 56 + 56) hi (hEl 4 hi _ _ rfl) rfl
    | 5, hi => exact hSlot 5 j5 (call.infosPtr + 56 + 56 + 56 + 56 + 56) hi (hEl 5 hi _ _ rfl) rfl
    | 6, hi => exact hSlot 6 j6 (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) hi (hEl 6 hi _ _ rfl) rfl
    | _ + 7, hi => omega
  have hStateEq : CoreVaultStateEq cs (serializeTx cMid cpiMetas cpiSg cpiIx coreId) := by
    have hM' := hM
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM'
    cases hb : cpiCalleeMarshalBoundsBool u.mem inv with
    | false => simp [hb] at hM'
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at hM'
      refine ⟨hMemEq, hCsSp, hCsPid, ?_, hCsCpi, ?_, hCsAlloc.trans hUAlloc, rfl⟩
      · rw [← hM']
        dsimp only [serializeTx]
        congr 1
        funext p
        dsimp only [inv]
        rw [show cpiCalleeAccSpecs u.mem (call.inv u) = txAccSpecs cMid cpiMetas cpiSg from hSpecsEq]
        rfl
      · rw [← hM']
        rfl
  have hOpCs : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8) = coreOp := by
    have hIx0 := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hDLen]
      decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at hIx0
    exact hIx0.trans hOp
  refine ⟨hAgB, hMode, hRes, hLenI, hInfosEq, hWrIdx, cs, cs', hM, hSpecsEq, hStateEq, hDLen ▸ hvCs, hOpCs, hDisp, ?_⟩
  intro a
  have hMa : cpiEnd.mem a = if cpiAddrWritable u.mem propMem inv a (cpiModeOf u inv) then propMem a else u.mem a :=
    hEndMem a
  rw [hPropEq, hMode] at hMa
  exact hMa

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpi7Replay."
end Percolator.Verify.AbstractLinkedCpi7Replay
