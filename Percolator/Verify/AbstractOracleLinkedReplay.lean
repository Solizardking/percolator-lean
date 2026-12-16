import Percolator.Verify.AbstractOracleLinkedMarshal
import LeanSVM.Verify.Hygiene

/-!
Marshal replay of the 2-account Core `UpdateOracle` CPI (Issue #176).

`orc_marshal`: the syscall of the staged CPI under `linkedCoreClock coreId c` marshals a callee state that is
`CoreVaultStateEq` to the top-level `serializeTx c [mkt (writable), auth] [auth] cpiIx coreId` state, where
`cpiIx` is the 18-byte instruction read back from the caller's memory. It exports the resolved infos, the
write privileges of both infos, the callee spec list, the callee run of `coreDispatchClock c`, and the
memory committed back to the caller.
-/
namespace Percolator.Verify.AbstractOracleLinkedReplay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractOracleLinkedPriv
open Percolator.Verify.AbstractOracleLinkedSlots Percolator.Verify.AbstractOracleLinkedMem
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractOracleLinkedMarshal

theorem orc_marshal {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {sP v vEnd : SvmState} {call : CpiCallArgs} {dp : Ptr}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 5 ≤ metas.length)
    (hNd : ∀ k : Fin 5, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hClean : CleanAbove c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) sP)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hDp : dp.toNat + 18 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec sP v call (accPtr ACC_MEM_LO specs 4) ⟨dp, 18⟩
        [(accPtr ACC_MEM_LO specs 1, 1, 0), (accPtr ACC_MEM_LO specs 3, 0, 1)]
        [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3])
    (hCoreKey : (metas[4]'(by omega)).key = coreId)
    (hVCpi : v.cpiHandler = linkedCoreClock coreId c)
    (hVLk : v.linkedCalleeProgs = [pubkeyToBytes coreId]) (hVAlloc : v.txDataAllocated = 0)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen v = .ok 0 vEnd) :
    let specs := txAccSpecs c metas sg
    let k (j : Fin 5) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta := [⟨k 1, true⟩, ⟨k 3, false⟩]
    let cpiSg : List Pubkey := [k 3]
    let cpiIx := ixOf v.mem dp 18
    let inv := call.inv v
    k 1 ≠ k 3 ∧ AgaveTxBounds c cpiMetas cpiSg cpiIx ∧
    resolveCpiInfos v.mem inv = some inv.infos ∧
    inv.infos = expectedCpiInfosList sP call.infosPtr [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3] ∧
    cpiMetaAllowsWrite v.mem inv (expectedCpiInfo sP call.infosPtr (accPtr ACC_MEM_LO specs 1)) = true ∧
    cpiMetaAllowsWrite v.mem inv (expectedCpiInfo sP (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 3)) = false ∧
    cpiCalleeAccSpecs v.mem inv = txAccSpecs c cpiMetas cpiSg ∧
    ∃ cs cs', CoreVaultStateEq cs (serializeTx c cpiMetas cpiSg cpiIx coreId) ∧
      ValidSerializedInput cs ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 18 ∧
      cs.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) + 8) = v.mem dp ∧
      coreDispatchClock c ACC_MEM_LO cs = .ok () cs' ∧
      (∀ a : UInt64, vEnd.mem a =
        if cpiAddrWritable v.mem (commitCpiCalleeWritable v.mem inv cs') inv a .committed then
          commitCpiCalleeWritable v.mem inv cs' a
        else v.mem a) := by
  intro specs k cpiMetas cpiSg cpiIx inv
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hAg (j : Fin 5) (hj0 : j.val ≠ 0) :=
    clean_slot bounds hClean (j := j.val) (by omega) hj0 (hNd j) (hNd 0)
  have hBd (j : Fin 5) (hj0 : j.val ≠ 0) : STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO specs j.val).toNat ∧
      (accPtr ACC_MEM_LO specs j.val).toNat + 88 < 2 ^ 64 :=
    have h := (hAg j hj0).2.2.2.2.2.2.2.2.2.1
    ⟨h.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.2⟩
  have hWin (j : Fin 5) (hj0 : j.val ≠ 0) : AccWindow (accPtr ACC_MEM_LO specs j.val) := by
    obtain ⟨h1, h2⟩ := hBd j hj0
    have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    obtain ⟨_, hLo, _⟩ := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
    exact AccWindow.of_inAccMem88 ⟨by omega, by omega⟩
  have hWins : ∀ a ∈ [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3], AccWindow a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hWin 1 (by decide)
    · exact hWin 3 (by decide)
  have hNe13 : k 1 ≠ k 3 :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) (by decide) (hNd 1) (hNd 3)
  have hKey (j : Fin 5) (hj0 : j.val ≠ 0) :
      readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = k j :=
    (hAg j hj0).2.2.2.2.2.2.2.1
  have hNodupV : ([accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3].map (accKey sP)).Nodup := by
    simp only [List.map_cons, List.map_nil, accKey]
    rw [show readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = k 1 from hKey 1 (by decide),
      show readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = k 3 from hKey 3 (by decide)]
    simp [hNe13]
  obtain ⟨_, _, hPriv, propMem, hCallU, _, _, _, _, hEndMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen v vEnd hSys
  obtain ⟨hRes, hSpecsMap, _, hInfosEq0⟩ := resolve_positional hWire hHi rfl hWins hNodupV
  have hInfosEq : inv.infos = expectedCpiInfosList sP call.infosPtr
      [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3] := hInfosEq0
  have hLenI : inv.infos.length = 2 := by
    rw [hInfosEq]
    rfl
  have hUKey (j : Fin 5) (hj0 : j.val ≠ 0) :
      memReadPubkey v.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = k j := by
    obtain ⟨h1, h2⟩ := hBd j hj0
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hA : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
        (accPtr ACC_MEM_LO specs j.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact (readPubkey_eq_of_memEqRange (s1 := v) (s2 := sP) (by omega) fun x hx =>
      hWire.above x (Nat.le_trans hHi (by
        unfold inSpan at hx
        omega))).trans (hKey j hj0)
  have hEl0 : inv.infos[0]'(by omega) = expectedCpiInfo sP call.infosPtr (accPtr ACC_MEM_LO specs 1) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl1 : inv.infos[1]'(by omega) =
      expectedCpiInfo sP (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 3) := by
    simp only [inv, hInfosEq]
    rfl
  have hWr0 : cpiMetaAllowsWrite v.mem inv (expectedCpiInfo sP call.infosPtr (accPtr ACC_MEM_LO specs 1)) = true :=
    hEl0 ▸ allows_write0 hWire hRes hInfosEq hPriv (hLenI ▸ (by decide : 0 < 2))
  have hSg1 : cpiMetaAllowsSign v.mem inv
      (expectedCpiInfo sP (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 3)) = true :=
    hEl1 ▸ allows_sign1 hWire hRes hInfosEq hPriv (hLenI ▸ (by decide : 1 < 2))
  have hNeU : memReadPubkey v.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) ≠
      memReadPubkey v.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) := by
    intro h
    exact hNe13 ((hUKey 1 (by decide)).symm.trans (h.trans (hUKey 3 (by decide))))
  have hWr1 : cpiMetaAllowsWrite v.mem inv
      (expectedCpiInfo sP (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 3)) = false :=
    disallows_write hWire (Ne.symm hNeU)
  have hSg0 : cpiMetaAllowsSign v.mem inv (expectedCpiInfo sP call.infosPtr (accPtr ACC_MEM_LO specs 1)) = false :=
    disallows_sign hWire hNeU
  have hNodupK : ([k 1, k 3]).Nodup := by simp [hNe13]
  have hSpecsEq : cpiCalleeAccSpecs v.mem inv = txAccSpecs c cpiMetas cpiSg := by
    rw [hSpecsMap, hInfosEq]
    unfold txAccSpecs
    rw [txAccSpecs_of_nodup c cpiMetas cpiSg [] cpiMetas hNodupK]
    simp only [expectedCpiInfosList, cpiMetas, List.map_cons, List.map_nil]
    have one (j : Fin 5) (hj0 : j.val ≠ 0) := @orc_spec c metas sg ix modId coreId hCpi sP v call _ _ _ _
      bounds hClean hHi hWire cpiMetas cpiSg j.val (by omega) hj0 (hNd j) (hNd 0)
    have hB13 : (k 1 == k 3) = false := beq_false_of_ne hNe13
    have hB31 : (k 3 == k 1) = false := beq_false_of_ne (Ne.symm hNe13)
    have hMW1 : metaIsWritable cpiMetas (k 1) = true := by simp [cpiMetas, metaIsWritable]
    have hMW3 : metaIsWritable cpiMetas (k 3) = false := by simp [cpiMetas, metaIsWritable, hB13]
    have hS1 : cpiSg.contains (k 1) = false := by simp [cpiSg, hNe13]
    have hS3 : cpiSg.contains (k 3) = true := by simp [cpiSg]
    exact List.cons.injEq .. |>.mpr ⟨one 1 (by decide) _ true false hWr0 hSg0 hMW1 hS1,
      List.cons.injEq .. |>.mpr ⟨one 3 (by decide) _ false true hWr1 hSg1 hMW3 hS3, rfl⟩⟩
  have hProg : isProgInv coreId v.mem inv :=
    (isProgInv_iff_readPubkey coreId v inv).mpr ((hWire.programKey_inAccMem
      (by
        have h : STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO specs 4).toNat ∧
            (accPtr ACC_MEM_LO specs 4).toNat + 88 < 2 ^ 64 := hBd 4 (by decide)
        exact ⟨Nat.le_of_lt h.1, h.2⟩) hHi).trans ((hKey 4 (by decide)).trans hCoreKey))
  have hMode : cpiModeOf v inv = .committed := by
    unfold cpiModeOf
    rw [hVLk]
    have hPk : readPubkey v inv.progKeyPtr = coreId := (isProgInv_iff_readPubkey coreId v inv).mp hProg
    have hBytes : memReadBytes v.mem inv.progKeyPtr 32 = pubkeyToBytes coreId := by
      rw [← hPk]
      exact memReadBytes_32_eq_pubkeyToBytes v inv.progKeyPtr
    simp [hBytes]
  rw [hVCpi] at hCallU
  obtain ⟨cs, cs', hM, hvCs, hDisp, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCallU
  obtain ⟨hMB, hCsMem, hCsSp, hCsPid, hCsAlloc, hCsCpi⟩ := marshalCpiCalleeState_fields hM
  unfold CpiCalleeMarshalBounds at hMB
  rw [hRes] at hMB
  have hDLen : inv.dataLen = 18 := hWire.dataLen
  have hDPtr : inv.dataPtr = dp := hWire.dataPtr
  have hIxSz : cpiIx.size = 18 := ixOf_size _ _ _
  have hAgB : AgaveTxBounds c cpiMetas cpiSg cpiIx := by
    refine ⟨(by decide : 2 ≤ 255), ?_, ?_⟩
    · intro m hm
      simp only [cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact bounds.2.1 (metas[1]'(by omega)) (List.getElem_mem _)
      · exact bounds.2.1 (metas[3]'(by omega)) (List.getElem_mem _)
    · have hB3 := hMB.2.2
      rw [hSpecsEq, hDLen] at hB3
      simpa [hIxSz] using hB3
  have hCM : cpiMetas.length = 2 := rfl
  have hMemEq : cs.mem = (serializeTx c cpiMetas cpiSg cpiIx coreId).mem := by
    rw [hCsMem]
    apply marshalMem_eq hRes hSpecsEq (hLenI.trans hCM.symm) (by rw [hDLen, hIxSz]
                                                                 rfl) (by rw [hIxSz]
                                                                          decide)
      (fun i hi => by
        rw [hDPtr]
        exact (ixOf_read v.mem dp 18 i (hIxSz ▸ hi)).symm)
    intro i hi
    have hSlot (i : Nat) (j : Fin 5) (hj0 : j.val ≠ 0) (pI : Ptr) (hi' : i < inv.infos.length)
        (hEl : inv.infos[i]'hi' = expectedCpiInfo sP pI (accPtr ACC_MEM_LO specs j.val))
        (hKeyM : (cpiMetas[i]'(by omega)).key = k j) :
        ((txAccSpecs c cpiMetas cpiSg)[i]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false ∧
        (inv.infos[i]'hi').dataLen.toNat = (c.acctOrEmpty (cpiMetas[i]'(by omega)).key).data.size ∧
        ∀ d, d < (inv.infos[i]'hi').dataLen.toNat →
          v.mem ((inv.infos[i]'hi').dataPtr + UInt64.ofNat d) =
            byteArrayRead (c.acctOrEmpty (cpiMetas[i]'(by omega)).key).data d := by
      have hNdI : ((txAccSpecs c cpiMetas cpiSg)[i]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false := by
        unfold txAccSpecs
        simp only [txAccSpecs_of_nodup c cpiMetas cpiSg [] cpiMetas hNodupK, List.getElem_map]
      obtain ⟨_, _, _, hSz, hDl, _, _, _, hDat, ⟨hb1, hb2⟩, _⟩ := hAg j hj0
      rw [hEl, hKeyM]
      dsimp only [expectedCpiInfo]
      refine ⟨hNdI, by rw [hDl, hSz], fun d hd => ?_⟩
      rw [hDl] at hd
      have hSJ : j.val < specs.length := by omega
      have hb1' : STACK_MEM_HI.toNat < (accPtr ACC_MEM_LO specs j.val).toNat := hb1
      have hb2' : (accPtr ACC_MEM_LO specs j.val).toNat + 88 + (specs[j.val]'hSJ).dataLen.toNat < 2 ^ 64 := hb2
      have hd' : d < (specs[j.val]'hSJ).dataLen.toNat := hd
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + UInt64.ofNat d).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 88 + d := by
        rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega)]
          omega), u64_add_toNat_noWrap (by omega), h88]
      have hGe : STACK_MEM_HI.toNat ≤
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + UInt64.ofNat d).toNat := by
        rw [hD]
        omega
      exact (hWire.above _ (Nat.le_trans hHi hGe)).trans (hDat d hd).symm
    have hEl (n : Nat) (hn : n < inv.infos.length) (pI : Ptr) (a : AccountView)
        (h : (expectedCpiInfosList sP call.infosPtr
          [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3])[n]'(by
          rw [← hInfosEq]
          exact hn) = expectedCpiInfo sP pI a) :
        inv.infos[n]'hn = expectedCpiInfo sP pI a := by
      simp only [inv, hInfosEq]
      exact h
    match i, hi with
    | 0, hi => exact hSlot 0 1 (by decide) call.infosPtr hi (hEl 0 hi _ _ rfl) rfl
    | 1, hi => exact hSlot 1 3 (by decide) (call.infosPtr + 56) hi (hEl 1 hi _ _ rfl) rfl
    | n + 2, hi => exact absurd (show n + 2 < 2 from hLenI ▸ hi) (by omega)
  have hStateEq : CoreVaultStateEq cs (serializeTx c cpiMetas cpiSg cpiIx coreId) := by
    have hM' := hM
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM'
    cases hb : cpiCalleeMarshalBoundsBool v.mem inv with
    | false => simp [hb] at hM'
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at hM'
      refine ⟨hMemEq, hCsSp, hCsPid, ?_, hCsCpi, ?_, hCsAlloc.trans hVAlloc, rfl⟩
      · rw [← hM']
        dsimp only [serializeTx]
        congr 1
        funext p
        dsimp only [inv]
        rw [show cpiCalleeAccSpecs v.mem (call.inv v) = txAccSpecs c cpiMetas cpiSg from hSpecsEq]
        rfl
      · rw [← hM']
        rfl
  have hOpCs : cs.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) + 8) = v.mem dp := by
    have hIx0 := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hDLen]
      decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0, hDPtr, hSpecsEq] at hIx0
    exact hIx0
  refine ⟨hNe13, hAgB, hRes, hInfosEq, hWr0, hWr1, hSpecsEq, cs, cs', hStateEq, ?_, hOpCs, hDisp, ?_⟩
  · have h := hvCs
    rw [hSpecsEq, hDLen] at h
    exact h
  · intro a
    have hMa : vEnd.mem a = if cpiAddrWritable v.mem propMem inv a (cpiModeOf v inv) then propMem a else v.mem a :=
      hEndMem a
    rw [hPropEq, hMode] at hMa
    exact hMa

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedReplay."
end Percolator.Verify.AbstractOracleLinkedReplay
