import Percolator.Verify.TypedAuthenticLinkedMemEq
import Percolator.Verify.TypedCoreCpiDischarge

/-!
Privilege-check (`cpiMetaAllowsWrite` / `cpiMetaAllowsSign`) and per-slot `cpiCalleeAccSpec`
equivalence lemmas for 7-account `.committed`-mode Core pool CPIs.
-/
namespace Percolator.Verify.TypedAuthenticLinkedCpiSpecs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticLinkedMarshal
open Percolator.Verify.TypedAuthenticLinkedMemEq Percolator.Verify.TypedCoreCpiDischarge

theorem cpi7_slot_allows_sign2 {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(a0, 1, 0), (a1, 1, 0), (a2, 0, 1), (a3, 1, 0), (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)]
      [a0, a1, a2, a3, a4, a5, a6])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], AccWindow a)
    (nodup : ([a0, a1, a2, a3, a4, a5, a6].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    ∀ (h2 : 2 < (call.inv u).infos.length),
      cpiMetaAllowsSign u.mem (call.inv u) ((call.inv u).infos[2]'h2) = true := by
  intro h2
  obtain ⟨hRes, _, _, _, hInfosEq⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  have hResEq : resP = (call.inv u).infos := Option.some.inj (hResP.symm.trans hRes)
  subst hResEq
  have hMLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    rw [wire.metas]
    rfl
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    omega
  have hMPne : (call.inv u).metasPtr ≠ 0 := hMLZ hMLne
  have hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[2]? =
      some (expectedCpiMeta a2 0 1) := by
    rw [wire.metas]
    rfl
  obtain ⟨hkM, hmEl⟩ := List.getElem_of_getElem? hMk
  have hc := (hCheck 2 hkM h2).2
  rw [hmEl] at hc
  have hAuth : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[2]'h2)).1 ||
      cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[2]'h2).keyPtr
        (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
    simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with (hF | hA) | hB
    · exact absurd hF (by decide)
    · exact (Bool.or_eq_true _ _).mpr (Or.inl hA)
    · exact (Bool.or_eq_true _ _).mpr (Or.inr hB)
  have hKeyEq : ((call.inv u).infos[2]'h2).keyPtr = (expectedCpiMeta a2 0 1).pubkeyPtr := by
    simp only [hInfosEq, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero]
    rfl
  apply cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 2 ((call.inv u).infos[2]'h2)
  unfold cpiCalleeIsSigner
  have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
    simp [hMLne, hMPne]
  have hEq32 : memEq32 u.mem ((call.inv u).infos[2]'h2).keyPtr (expectedCpiMeta a2 0 1).pubkeyPtr = true :=
    (memEq32_iff_memReadPubkey u.mem _ _).mpr (by rw [hKeyEq])
  simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hAuth, hEq32]
  rfl

theorem cpi7_meta_disallows_write {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {info : CpiAccountInfo}
    (wire : CpiInvokeSpec s u call program ix
      [(a0, 1, 0), (a1, 1, 0), (a2, 0, 1), (a3, 1, 0), (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)]
      [a0, a1, a2, a3, a4, a5, a6])
    (hNe0 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a0))
    (hNe1 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a1))
    (hNe3 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a3))
    (hNe5 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a5)) :
    cpiMetaAllowsWrite u.mem (call.inv u) info = false := by
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [wire.metas]
    have hF (a : AccountView) (hne : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a)) :
        memEq32 u.mem info.keyPtr (AccountView.keyPtr a) = false := by
      cases h : memEq32 u.mem info.keyPtr (AccountView.keyPtr a)
      · rfl
      · exact absurd ((memEq32_iff_memReadPubkey u.mem _ _).mp h) hne
    simp [expectedCpiMetasList, expectedCpiMeta, hF a0 hNe0, hF a1 hNe1, hF a3 hNe3, hF a5 hNe5]

theorem cpi7_meta_disallows_sign {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {info : CpiAccountInfo}
    (wire : CpiInvokeSpec s u call program ix
      [(a0, 1, 0), (a1, 1, 0), (a2, 0, 1), (a3, 1, 0), (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)]
      [a0, a1, a2, a3, a4, a5, a6])
    (hNe2 : memReadPubkey u.mem info.keyPtr ≠ memReadPubkey u.mem (AccountView.keyPtr a2)) :
    cpiMetaAllowsSign u.mem (call.inv u) info = false := by
  unfold cpiMetaAllowsSign
  split
  · rfl
  · rw [wire.metas]
    have hF : memEq32 u.mem info.keyPtr (AccountView.keyPtr a2) = false := by
      cases h : memEq32 u.mem info.keyPtr (AccountView.keyPtr a2)
      · rfl
      · exact absurd ((memEq32_iff_memReadPubkey u.mem _ _).mp h) hNe2
    simp [expectedCpiMetasList, expectedCpiMeta, hF]

theorem cpi7_one_spec_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u : SvmState} {call : CpiCallArgs} {program : AccountView} {cIx : LeanSVM.ByteSlice}
    {cMetas : List (AccountView × UInt8 × UInt8)} {cInfos : List AccountView}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec cpiStart u call program cIx cMetas cInfos)
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} (j : Fin 10) (pI : Ptr) (isW isS : Bool)
    (hW : cpiMetaAllowsWrite u.mem (call.inv u)
      (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val)) = isW)
    (hS : cpiMetaAllowsSign u.mem (call.inv u)
      (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val)) = isS)
    (hMW : metaIsWritable cpiMetas (metas[j.val]'(by omega)).key = isW)
    (hMS : cpiSg.contains (metas[j.val]'(by omega)).key = isS) :
    let cMid := commitTx c metas sg cpiStart
    let kj := (metas[j.val]'(by omega)).key
    cpiCalleeAccSpec u.mem (call.inv u)
      (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val)) =
      { isDup := false, dupIdx := ABI.nonDupMarker,
        isSigner := if cpiSg.contains kj then 1 else 0,
        isWritable := if metaIsWritable cpiMetas kj then 1 else 0,
        isExecutable := if (cMid.acctOrEmpty kj).executable then 1 else 0,
        key := kj, owner := (cMid.acctOrEmpty kj).owner,
        lamports := (cMid.acctOrEmpty kj).lamports,
        dataLen := UInt64.ofNat (cMid.acctOrEmpty kj).data.size } := by
  intro cMid kj
  let specs := txAccSpecs c metas sg
  have hSL : 10 ≤ specs.length := by
    rw [txAccSpecs_length]
    exact hLen
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  obtain ⟨_, hOwn, hLam, hSz, hDl, _, hNdM, hExB, hKey, _⟩ := cMid_slot_agree bounds hLen hNd hW0 hW1 hFr j
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le j.isLt hSL) (hNd j)
  rw [h3] at h5
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hE3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) - ABI.accKeyOffset =
      accPtr ACC_MEM_LO specs j.val := by
    apply UInt64.toNat_inj.mp
    have hAdd : (accPtr ACC_MEM_LO specs j.val + ABI.accKeyOffset).toNat =
        (accPtr ACC_MEM_LO specs j.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
    rw [AccountView.keyPtr, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAdd, hK8]
    omega
  have hAbv (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = cpiStart.mem x :=
    hWire.above x (Nat.le_trans hHi hx)
  have hGe8 : accPtr ACC_MEM_LO specs j.val ≥ ACC_MEM_LO + 8 := by
    have hP := hv.accPtr_toNat (Nat.le_of_lt (Nat.lt_of_lt_of_le j.isLt hSL))
    have hNoW := hv.noWrap
    have hA8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have hU0 : u.mem (accPtr ACC_MEM_LO specs j.val) = ABI.nonDupMarker := (hAbv _ (by omega)).trans hNdM
  have hUEx : u.mem (accPtr ACC_MEM_LO specs j.val + ABI.accIsExecutableOffset) =
      cpiStart.mem (accPtr ACC_MEM_LO specs j.val + ABI.accIsExecutableOffset) :=
    hAbv _ (by
      have : (accPtr ACC_MEM_LO specs j.val + ABI.accIsExecutableOffset).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 3 := u64_add_toNat_noWrap (by omega)
      omega)
  have hUKey : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = kj :=
    (readPubkey_eq_of_memEqRange (s1 := u) (s2 := cpiStart) (by
      have : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
      omega) fun x hx => hAbv x (by
      have : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
      unfold inSpan at hx
      omega)).trans hKey
  have hUOwn : memReadPubkey u.mem (AccountView.ownerPtr (accPtr ACC_MEM_LO specs j.val)) =
      (cMid.acctOrEmpty kj).owner :=
    (readPubkey_eq_of_memEqRange (s1 := u) (s2 := cpiStart) (by
      have : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
      omega) fun x hx => hAbv x (by
      have : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
          (accPtr ACC_MEM_LO specs j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
      unfold inSpan at hx
      omega)).trans hOwn.symm
  have hULam : memReadU64 u.mem (accPtr ACC_MEM_LO specs j.val + ABI.accLamportsOffset) =
      (cMid.acctOrEmpty kj).lamports := by
    have hA : (accPtr ACC_MEM_LO specs j.val + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs j.val).toNat + 72 := u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_memEqRange (s1 := { u with mem := u.mem }) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hLam.symm
  have hUDl : cpiStart.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (cMid.acctOrEmpty kj).data.size := by
    rw [hDl, hSz, UInt64.ofNat_toNat]
  unfold cpiCalleeAccSpec
  rw [hW, hS, hMW, hMS]
  dsimp only [expectedCpiInfo]
  rw [hSub, hU0, hUEx, hUKey, hUOwn, hULam, hUDl]
  congr 1
  simp only [specs, AccountView.ownerPtr, hGe8, hExB, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
  cases (cMid.acctOrEmpty kj).executable
  · rfl
  · rfl

theorem dispatch_pool_handler {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (isWithdraw isBuf : Bool) (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
      else (if isBuf then handleDepositBuffer else handleDepositInsurance))
      ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hDisp
  obtain ⟨⟨n, first, ixS, pid⟩, s1, hP, hRest⟩ := (bind_ok_iff ..).mp hDisp
  rw [hv.parseIxOnly_valid] at hP
  cases hP
  obtain ⟨_, s2, hReq, hRest2⟩ := (bind_ok_iff ..).mp hRest
  cases hReq
  obtain ⟨op, s3, hLd, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  unfold loadU8 rawLoadU8 SvmState.readU8 at hLd
  rw [u64_add_0] at hLd
  cases hLd
  rw [hOp] at hRest3
  cases isWithdraw with
  | false =>
    cases isBuf with
    | false => exact by simpa [IxOp.depositInsurance, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
        IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral] using hRest3
    | true => exact by simpa [IxOp.depositBuffer, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
        IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance,
        IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg,
        IxOp.startWindDown, IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount,
        IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using hRest3
  | true =>
    cases isBuf with
    | false => exact by simpa [IxOp.withdrawInsurance, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
        IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance] using hRest3
    | true => exact by simpa [IxOp.withdrawBuffer, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
        IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance,
        IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg,
        IxOp.startWindDown, IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount,
        IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher, IxOp.depositBuffer] using hRest3

#print axioms cpi7_one_spec_eq
#print axioms dispatch_pool_handler
end Percolator.Verify.TypedAuthenticLinkedCpiSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCpiSpecs."
