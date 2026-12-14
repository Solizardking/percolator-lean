import Percolator.Verify.TypedAuthenticLinkedCpiBridge

/-!
Exact `.committed`-mode 7-account Core CPI marshaling and top-level `Core.VaultOps` replay:
extracts an identical `Core.VaultOps` execution on `serializeTx cMid cpiMetas [kAuth] cpiIx coreId`
with `cs2'.mem = cs'.mem` and `.committed` writeback semantics on `cpiEnd.mem`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedCpiReplay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedAuthenticCorePoolVm Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticCoreReplay Percolator.Verify.TypedAuthenticLinkedMarshal
open Percolator.Verify.TypedAuthenticLinkedMemEq Percolator.Verify.TypedAuthenticLinkedCpiSpecs
open Percolator.Verify.TypedAuthenticLinkedCpiBridge

/-- Exact `.committed`-mode 7-account Core CPI marshaling & replay theorem:
extracts the inner `Core.VaultOps` execution on `serializeTx cMid cpiMetas [kAuth] cpiIx coreId`
with identical post-memory (`cs2'.mem = cs'.mem`) and `.committed` writeback semantics on `cpiEnd.mem`. -/
theorem committed_cpi7_replay {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd : SvmState} {call : CpiCallArgs} {buf amt : Ptr} {j2 : Fin 10}
    (isWithdraw isBuf : Bool) (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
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
    (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8])
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hOp : u.mem (call.inv u).dataPtr =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hAmt : memReadU64 u.mem ((call.inv u).dataPtr + 1) = amt)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd) :
    let cMid := commitTx c metas sg cpiStart
    let specs := txAccSpecs c metas sg
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    let cpiSg : List Pubkey := [k j2]
    let coreOp : UInt8 := if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance)
    let cpiIx : ByteArray := ByteArray.mk (#[coreOp] ++ (u64ToLeBytes amt).toArray)
    let inv := call.inv u
    AgaveTxBounds cMid cpiMetas cpiSg cpiIx ∧ cpiModeOf u inv = .committed ∧
    resolveCpiInfos u.mem inv = some inv.infos ∧ inv.infos.length = 7 ∧
    inv.infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
       accPtr ACC_MEM_LO specs 8] ∧
    (∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5)) ∧
    ∃ cs cs' cs2',
      marshalCpiCalleeState coreId u.mem inv = some cs ∧
      cpiCalleeAccSpecs u.mem inv = txAccSpecs cMid cpiMetas cpiSg ∧
      (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
        else (if isBuf then handleDepositBuffer else handleDepositInsurance))
        ACC_MEM_LO (serializeTx cMid cpiMetas cpiSg cpiIx coreId) = .ok () cs2' ∧
      cs2'.mem = cs'.mem ∧
      (∀ a : UInt64, cpiEnd.mem a =
        if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
          commitCpiCalleeWritable u.mem inv cs' a
        else u.mem a) := by
  intro cMid specs k cpiMetas cpiSg coreOp cpiIx inv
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
    cpi7_specs_bridge bounds hLen hNd hW0 hW1 hJ2 hFr hHi hWire hPriv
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
  have hDPtr : inv.dataPtr = buf + 544 := hWire.dataPtr
  have hIxSz : cpiIx.size = 9 := by
    simp [cpiIx, ByteArray.size, u64ToLeBytes]
  have hAgB : AgaveTxBounds cMid cpiMetas cpiSg cpiIx := by
    refine ⟨by omega, ?_, ?_⟩
    · intro m hm
      have hInfoLen (j : Fin 10) (idx : Fin 7) (pI : Ptr) (hEl : inv.infos[idx.val]'(by omega) =
          expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) :
          (cMid.acctOrEmpty (k j)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
        have hMemI := hMB.2.1 (inv.infos[idx.val]'(by omega)) (List.getElem_mem _)
        rw [hEl] at hMemI
        have hSz : (cMid.acctOrEmpty (k j)).data.size =
            (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen.toNat := (hAgree j).2.2.2.1
        have hDl : cpiStart.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
            (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hSL)).dataLen := (hAgree j).2.2.2.2.1
        dsimp only [expectedCpiInfo] at hMemI
        rw [hDl] at hMemI
        omega
      simp only [cpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hInfoLen 3 0 call.infosPtr (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen 4 1 (call.infosPtr + 56) (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen j2 2 (call.infosPtr + 56 + 56) (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen 5 3 (call.infosPtr + 56 + 56 + 56) (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen 6 4 (call.infosPtr + 56 + 56 + 56 + 56) (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen 7 5 (call.infosPtr + 56 + 56 + 56 + 56 + 56) (by
          simp only [inv, hInfosEq]
          rfl)
      · exact hInfoLen 8 6 (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) (by
          simp only [inv, hInfosEq]
          rfl)
    · have hB3 := hMB.2.2
      rw [hSpecsEq, hDLen] at hB3
      simpa [hIxSz] using hB3
  have hMemEq : cs.mem = (serializeTx cMid cpiMetas cpiSg cpiIx coreId).mem := by
    rw [hCsMem]
    apply marshalCpiCalleeMem_eq_serializeMem hRes hSpecsEq (by omega) hDLen
      (by
        rw [hDPtr]
        have h544 : (544 : UInt64).toNat = 544 := rfl
        have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        have hA : (buf + 544).toNat = buf.toNat + 544 := u64_add_toNat_noWrap (by omega)
        omega) hOp hAmt
    intro i hi
    have hSlot (j : Fin 10) (pI : Ptr) (hi' : i < inv.infos.length)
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
          [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
           accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
           accPtr ACC_MEM_LO specs 8])[n]'(by
          rw [← hInfosEq]
          exact hn) = expectedCpiInfo cpiStart pI v) :
        inv.infos[n]'hn = expectedCpiInfo cpiStart pI v := by
      simp only [inv, hInfosEq]
      exact h
    cases i with
    | zero => exact hSlot 3 call.infosPtr hi (hEl 0 hi _ _ rfl) rfl
    | succ i1 =>
      cases i1 with
      | zero => exact hSlot 4 (call.infosPtr + 56) hi (hEl 1 hi _ _ rfl) rfl
      | succ i2 =>
        cases i2 with
        | zero => exact hSlot j2 (call.infosPtr + 56 + 56) hi (hEl 2 hi _ _ rfl) rfl
        | succ i3 =>
          cases i3 with
          | zero => exact hSlot 5 (call.infosPtr + 56 + 56 + 56) hi (hEl 3 hi _ _ rfl) rfl
          | succ i4 =>
            cases i4 with
            | zero => exact hSlot 6 (call.infosPtr + 56 + 56 + 56 + 56) hi (hEl 4 hi _ _ rfl) rfl
            | succ i5 =>
              cases i5 with
              | zero => exact hSlot 7 (call.infosPtr + 56 + 56 + 56 + 56 + 56) hi (hEl 5 hi _ _ rfl) rfl
              | succ i6 =>
                cases i6 with
                | zero => exact hSlot 8 (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) hi (hEl 6 hi _ _ rfl) rfl
                | succ _ => omega
  have hStateEq : CoreVaultStateEq cs (serializeTx cMid cpiMetas cpiSg cpiIx coreId) := by
    refine ⟨hMemEq, hCsSp, hCsPid, ?_, hCsCpi, ?_, ?_, rfl⟩
    · unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
      cases hb : cpiCalleeMarshalBoundsBool u.mem inv with
      | false => simp [hb] at hM
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq] at hM
        rw [← hM]
        dsimp only [serializeTx]
        congr 1
        funext p
        dsimp only [inv]
        rw [show cpiCalleeAccSpecs u.mem (call.inv u) = txAccSpecs cMid cpiMetas cpiSg from hSpecsEq]
        rfl
    · unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
      cases hb : cpiCalleeMarshalBoundsBool u.mem inv with
      | false => simp [hb] at hM
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq] at hM
        rw [← hM]
        rfl
    · rw [hCsAlloc]
      exact hUAlloc
  have hOpCs : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8) = coreOp := by
    have hIx0 := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hDLen]
      decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at hIx0
    exact hIx0.trans hOp
  have hPoolCs := dispatch_pool_handler isWithdraw isBuf (hDLen ▸ hvCs) hOpCs hDisp
  obtain ⟨cs2', hPool2, hEq2⟩ := replay_core_pool_handler isWithdraw isBuf hStateEq hPoolCs
  refine ⟨hAgB, hMode, hRes, hLenI, hInfosEq, hWrIdx, cs, cs', cs2', hM, hSpecsEq, hPool2, hEq2, ?_⟩
  intro a
  have hMa : cpiEnd.mem a = if cpiAddrWritable u.mem propMem inv a (cpiModeOf u inv) then propMem a else u.mem a :=
    hEndMem a
  rw [hPropEq, hMode] at hMa
  exact hMa

#print axioms committed_cpi7_replay
end Percolator.Verify.TypedAuthenticLinkedCpiReplay
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCpiReplay."
