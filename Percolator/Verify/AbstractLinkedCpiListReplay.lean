import Percolator.Verify.AbstractLinkedCpiListSpec
import Percolator.Verify.AbstractOracleLinkedReplay
import LeanSVM.Verify.Hygiene

/-!
List-generic marshal replay of a linked CPI (Issue #176).

`list_replay` is the replay of one committed-mode linked CPI for an arbitrary CPI account list `acs`
(any length, any write / sign flags), any callee program `prog`, any invoked program account `pp` whose key
is `coreId`, and an instruction of any length. Its hypothesis on the caller is `SlotAgree cM sP a.view a.key`
for every CPI account: the caller's serialized slots show the accounts of a chain `cM` at the staging state.
It concludes that the marshaled callee state is `CoreVaultStateEq` to the top-level
`serializeTx cM (metasOf acs) (signersOf acs) cpiIx coreId` state, where `cpiIx` is the instruction read
back from the caller's memory, that the callee specs are the top-level specs, that each info is writable for
the callee exactly when its write flag is set, and it exports the callee run and the committed writeback.
-/
namespace Percolator.Verify.AbstractLinkedCpiListReplay

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractOracleLinkedPriv
open Percolator.Verify.AbstractOracleLinkedMem
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec

private theorem flag_ne (b : Bool) : ((if b then (1 : UInt8) else 0) != 0) = b := by
  cases b
  all_goals rfl

theorem list_replay {cM : Chain} {coreId : Pubkey} {prog : SvmProgram} {sP u cpiEnd : SvmState}
    {call : CpiCallArgs} {pp : AccountView} {dp n : UInt64} {acs : List CpiAcc}
    (hAg : ∀ a ∈ acs, SlotAgree cM sP a.view a.key) (hKeys : (acs.map (·.key)).Nodup)
    (hProgWin : LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem pp 88) (hProgKey : accKey sP pp = coreId)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec sP u call pp ⟨dp, n⟩ (entriesOf acs) (viewsOf acs))
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler coreId prog defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd) :
    let cpiMetas := metasOf acs
    let cpiSg := signersOf acs
    let cpiIx := ixOf u.mem dp n.toNat
    let inv := call.inv u
    AgaveTxBounds cM cpiMetas cpiSg cpiIx ∧ resolveCpiInfos u.mem inv = some inv.infos ∧
    inv.infos = expectedCpiInfosList sP call.infosPtr (viewsOf acs) ∧
    (∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w) ∧
    cpiCalleeAccSpecs u.mem inv = txAccSpecs cM cpiMetas cpiSg ∧ cpiModeOf u inv = .committed ∧
    ∃ cs cs', marshalCpiCalleeState coreId u.mem inv = some cs ∧
      CoreVaultStateEq cs (serializeTx cM cpiMetas cpiSg cpiIx coreId) ∧
      ValidSerializedInput cs ACC_MEM_LO (txAccSpecs cM cpiMetas cpiSg) n ∧
      prog ACC_MEM_LO cs = .ok () cs' ∧
      (∀ a : UInt64, cpiEnd.mem a =
        if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
          commitCpiCalleeWritable u.mem inv cs' a
        else u.mem a) := by
  intro cpiMetas cpiSg cpiIx inv
  have wire' : CpiInvokeSpec sP u call pp ⟨dp, n⟩ (entriesOf acs) ((entriesOf acs).map (·.1)) :=
    viewsOf_eq acs ▸ hWire
  have hEL : (entriesOf acs).length = acs.length := by simp [entriesOf]
  have hML : cpiMetas.length = acs.length := by simp [cpiMetas, metasOf]
  have hWins : ∀ a ∈ viewsOf acs, AccWindow a := fun a ha => by
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp ha
    exact (hAg ac hac).window
  have hMapK : (viewsOf acs).map (accKey sP) = acs.map (·.key) := by
    unfold viewsOf
    rw [List.map_map]
    exact List.map_congr_left fun ac hac => (hAg ac hac).keyEq
  have hMapU : (entriesOf acs).map (fun e => keyAt u e.1) = acs.map (·.key) := by
    unfold entriesOf
    rw [List.map_map]
    exact List.map_congr_left fun ac hac => (hAg ac hac).keyAt hWire hHi
  obtain ⟨_, _, hPriv, propMem, hCallU, _, _, _, _, hEndMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u cpiEnd hSys
  obtain ⟨hRes, hSpecsMap, _, hInfosEq0⟩ :=
    resolve_positional hWire hHi (viewsOf_eq acs).symm hWins (hMapK ▸ hKeys)
  have hInfosEq : inv.infos = expectedCpiInfosList sP call.infosPtr (viewsOf acs) := hInfosEq0
  have hLenI : inv.infos.length = acs.length := by
    rw [hInfosEq, infosList_length]
    simp [viewsOf]
  have hEl (k : Nat) (hk : k < acs.length) (hkI : k < inv.infos.length) :
      ∃ pI, inv.infos[k]'hkI = expectedCpiInfo sP pI (acs[k]'hk).view := by
    obtain ⟨pI, h⟩ := infosList_getElem sP call.infosPtr (viewsOf acs) k (by simpa [viewsOf] using hk)
    refine ⟨pI, ?_⟩
    simp only [inv, hInfosEq]
    rw [h]
    simp [viewsOf]
  have hAllow (k : Nat) (hk : k < acs.length) (hkI : k < inv.infos.length) :
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w ∧
      cpiMetaAllowsSign u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).sg := by
    have h := list_allows wire' hRes hPriv (hMapU ▸ hKeys) (hEL ▸ hk) hkI
    simp only [entriesOf, List.getElem_map, flag_ne] at h
    exact h
  have hNdM : (([] : List Pubkey).reverse ++ cpiMetas.map TxAccMeta.key).Nodup := by
    simpa [cpiMetas, metasOf, List.map_map, Function.comp_def] using hKeys
  have hTx : txAccSpecs cM cpiMetas cpiSg = cpiMetas.map fun m =>
      let a := cM.acctOrEmpty m.key
      { isDup := false, dupIdx := ABI.nonDupMarker,
        isSigner := if cpiSg.contains m.key then 1 else 0,
        isWritable := if metaIsWritable cpiMetas m.key then 1 else 0,
        isExecutable := if a.executable then 1 else 0,
        key := m.key, owner := a.owner, lamports := a.lamports,
        dataLen := UInt64.ofNat a.data.size } := txAccSpecs_of_nodup cM cpiMetas cpiSg [] cpiMetas hNdM
  have hSpecsEq : cpiCalleeAccSpecs u.mem inv = txAccSpecs cM cpiMetas cpiSg := by
    rw [hSpecsMap, hTx]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hLenI, hML])
    intro i h1 h2
    have hi : i < acs.length := by
      rw [List.length_map, hLenI] at h1
      exact h1
    have hiI : i < inv.infos.length := hLenI ▸ hi
    obtain ⟨pI, hE⟩ := hEl i hi hiI
    obtain ⟨hW, hS⟩ := hAllow i hi hiI
    have hMem : acs[i]'hi ∈ acs := List.getElem_mem hi
    rw [List.getElem_map, List.getElem_map]
    rw [hE] at hW hS ⊢
    rw [list_spec (hAg _ hMem) hHi hWire pI _ _ hW hS]
    simp only [cpiMetas, metasOf, List.getElem_map]
    have hMW := metaIsWritable_metasOf hKeys hMem
    simp only [metasOf] at hMW
    rw [contains_signersOf hKeys hMem, hMW]
  have hProg : isProgInv coreId u.mem inv :=
    (isProgInv_iff_readPubkey coreId u inv).mpr ((hWire.programKey_inAccMem hProgWin hHi).trans hProgKey)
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
  have hDLen : inv.dataLen = n := hWire.dataLen
  have hDPtr : inv.dataPtr = dp := hWire.dataPtr
  have hIxSz : cpiIx.size = n.toNat := ixOf_size _ _ _
  have hSzOf (k : Nat) (hk : k < acs.length) (hkI : k < inv.infos.length) :
      (inv.infos[k]'hkI).dataLen.toNat = (cM.acctOrEmpty (acs[k]'hk).key).data.size := by
    obtain ⟨pI, hE⟩ := hEl k hk hkI
    have hA := hAg _ (List.getElem_mem hk)
    rw [hE]
    dsimp only [expectedCpiInfo]
    rw [hA.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hA.hi
                                                              omega)]
  have hAgB : AgaveTxBounds cM cpiMetas cpiSg cpiIx := by
    refine ⟨by rw [hML, ← hLenI]
               exact hMB.1, ?_, ?_⟩
    · intro m hm
      obtain ⟨k, hkL, rfl⟩ := List.getElem_of_mem hm
      have hk : k < acs.length := hML ▸ hkL
      have hB := hMB.2.1 (inv.infos[k]'(hLenI ▸ hk)) (List.getElem_mem _)
      rw [hSzOf k hk (hLenI ▸ hk)] at hB
      simpa [cpiMetas, metasOf] using hB
    · have hB3 := hMB.2.2
      rw [hSpecsEq, hDLen] at hB3
      simpa [hIxSz] using hB3
  have hMemEq : cs.mem = (serializeTx cM cpiMetas cpiSg cpiIx coreId).mem := by
    rw [hCsMem]
    apply marshalMem_eq hRes hSpecsEq (hLenI.trans hML.symm) (by rw [hDLen, hIxSz, UInt64.ofNat_toNat])
      (by rw [hIxSz]
          exact n.toNat_lt)
      (fun i hi => by
        rw [hDPtr]
        exact (ixOf_read u.mem dp n.toNat i (hIxSz ▸ hi)).symm)
    intro i hi
    have hk : i < acs.length := hLenI ▸ hi
    have hA := hAg _ (List.getElem_mem hk)
    obtain ⟨pI, hE⟩ := hEl i hk hi
    have hKeyM : (cpiMetas[i]'(hML ▸ hk)).key = (acs[i]'hk).key := by simp [cpiMetas, metasOf]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem_of_eq hTx, List.getElem_map]
    · rw [hKeyM]
      exact hSzOf i hk hi
    · intro d hd
      rw [hKeyM]
      rw [hSzOf i hk hi] at hd
      rw [hE]
      dsimp only [expectedCpiInfo]
      have hLo := hA.lo
      have hHiP := hA.hi
      have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hD : (AccountView.dataPtr (acs[i]'hk).view + UInt64.ofNat d).toNat =
          (acs[i]'hk).view.toNat + 88 + d := by
        rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega)]
          omega), u64_add_toNat_noWrap (by omega), h88]
      exact (hWire.above _ (Nat.le_trans hHi (by rw [hD]
                                                 omega))).trans (hA.data d hd).symm
  have hStateEq : CoreVaultStateEq cs (serializeTx cM cpiMetas cpiSg cpiIx coreId) := by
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
        rw [show cpiCalleeAccSpecs u.mem (call.inv u) = txAccSpecs cM cpiMetas cpiSg from hSpecsEq]
        rfl
      · rw [← hM']
        rfl
  refine ⟨hAgB, hRes, hInfosEq, fun k hk hkI => (hAllow k hk hkI).1, hSpecsEq, hMode, cs, cs', hM, hStateEq,
    ?_, hDisp, ?_⟩
  · have h := hvCs
    rw [hSpecsEq, hDLen] at h
    exact h
  · intro a
    have hMa : cpiEnd.mem a =
        if cpiAddrWritable u.mem propMem inv a (cpiModeOf u inv) then propMem a else u.mem a := hEndMem a
    rw [hPropEq, hMode] at hMa
    exact hMa

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListReplay."
end Percolator.Verify.AbstractLinkedCpiListReplay
