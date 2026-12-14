import Percolator.Verify.TypedVaultLpOracleAmmCpiAux

/-!
Phase 2 (`sysInvokeSignedC` + `oracleAmmCpiHandler` + compiled `OracleAmmMatcher.handleOracleAmmQuote`)
of the closed compiled `VaultLpStep.coreOracleAmmFill` witness (Issues #131, #150, Astra 6.3 P0 fix):
executes compiled `handleOracleAmmQuote` on the Agave-marshaled callee state and extracts `sC`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmStep2

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFront Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpOracleAmmFixture
open Percolator.Verify.TypedVaultLpOracleAmmFast Percolator.Verify.TypedVaultLpOracleAmmFastMem
open Percolator.Verify.TypedVaultLpOracleAmmStep1 Percolator.Verify.TypedVaultLpOracleAmmCpiCongr
open Percolator.Verify.TypedVaultLpOracleAmmCpiAux

def quoteCheckOk (step : SvmStep Unit) : Bool :=
  match step with
  | .err _ _ => false
  | .ok () tQ =>
    (tQ.readU64 (ammSlot0 + ABI.accLamportsOffset) == 1000000) &&
    (tQ.readU32 ammDp0 == MAGIC_MRET) && (tQ.readU32 (ammDp0 + 4) == 0) &&
    (tQ.readU64 (ammDp0 + 8) == 1) && (tQ.readU64 (ammDp0 + 16) == 1000000) &&
    (tQ.readU64 (ammDp0 + 24) == 100000)

private theorem ammQuote_dec :
    quoteCheckOk (handleOracleAmmQuote ACC_MEM_LO
      { ammCalleeState ammSMFastMem ammInv with slot := 10, unixTimestamp := 1000 }) = true := by
  decide +kernel

theorem amm_cpi_ok :
    ∃ sM sC,
      matcherFront ACC_MEM_LO ammS0 = .ok ammF sM ∧
      sysInvokeSignedC ammF.wire.1 ammF.wire.2.1 ammF.wire.2.2 0 0 sM = .ok 0 sC ∧
      sC.stackSp = 12884901056 ∧ sC.slot = 10 ∧
      sC.readU32 ammF.mcData = MAGIC_MRET ∧ sC.readU32 (ammF.mcData + 4) = 0 ∧
      sC.readU64 (ammF.mcData + 8) = 1 ∧ sC.readU64 (ammF.mcData + 16) = 1000000 ∧
      sC.readU64 (ammF.mcData + 24) = 100000 ∧ sC.readU64 ammF.mktArr = 17179935152 ∧
      ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ammWin0.contains x = false →
        sC.mem x = ammS0Fast.mem x := by
  obtain ⟨sM, hFr, hCpi, hFacts, hEqMem⟩ := amm_front_ok
  have hGuards := ammCpiGuards_dec
  unfold ammCpiGuardsOk at hGuards
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hGuards
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIsP, hResB⟩, hSpOfEq⟩, hW0⟩, hW1⟩, hW2⟩, hO0⟩, hO1⟩, hO2⟩,
    hAP1⟩, hAP2⟩, hAP3⟩, hSlotLen⟩, hK00⟩, hK01⟩, hK11⟩, hK02⟩, hK12⟩, hK22⟩ := hGuards
  have hF2 := hFacts
  obtain ⟨hStk, hSl, hTx, hBs, hLk, _, hMkt, hLen0, hPk, hMp, hMl, _, hDl, hInfos,
    hP0, hP1, hP2, hP3⟩ := hF2
  have hMetas : decodeCpiMetas sM.mem (smInv sM).metasPtr (smInv sM).metasLen.toNat =
      decodeCpiMetas ammSMFastMem 12884901096 3 := by
    rw [hMp, hMl]
    exact decodeCpiMetas_eq hEqMem
  have hK0 := hi_good 17179922968 17179922968 32 (by decide) (by decide) (by decide)
  have hK1 := hi_good 17179945960 17179945960 32 (by decide) (by decide) (by decide)
  have hK2 := hi_good 17179901320 17179901320 32 (by decide) (by decide) (by decide)
  have hO0g := hi_good ammInfo0.ownerPtr 17179923000 32 (by decide) (by decide) (by decide)
  have hO1g := hi_good ammInfo1.ownerPtr 17179945992 32 (by decide) (by decide) (by decide)
  have hO2g := hi_good ammInfo2.ownerPtr 17179901352 32 (by decide) (by decide) (by decide)
  have hPkg := hi_good 17179912632 17179912632 32 (by decide) (by decide) (by decide)
  have hCP (info : CpiAccountInfo) (p : Bool × Bool)
      (h1 : sM.callerSlotPrivileges info.lamportsPtr = some p)
      (h2 : ammCallerPrivs info.lamportsPtr = some p) :
      cpiCallerPrivileges (smInv sM).callerSlotPrivileges sM.mem info =
      cpiCallerPrivileges ammInv.callerSlotPrivileges ammSMFastMem info := by
    unfold cpiCallerPrivileges
    rw [show (smInv sM).callerSlotPrivileges = sM.callerSlotPrivileges from rfl, h1,
      show ammInv.callerSlotPrivileges = ammCallerPrivs from rfl, h2]
  have hCP0 := hCP ammInfo0 (false, true) hP1 hAP1
  have hCP1 := hCP ammInfo1 (false, false) hP2 hAP2
  have hCP2 := hCP ammInfo2 (false, true) hP3 hAP3
  have hEq32K (p q : Ptr) (hp : ∀ j < 32, ammGoodAddr (p + UInt64.ofNat j))
      (hq : ∀ j < 32, ammGoodAddr (q + UInt64.ofNat j)) :
      memEq32 sM.mem p q = memEq32 ammSMFastMem p q :=
    memEq32_congr (fun j hj => hEqMem _ (hp j hj)) (fun j hj => hEqMem _ (hq j hj))
  have hMW (info : CpiAccountInfo)
      (hC : cpiCallerPrivileges (smInv sM).callerSlotPrivileges sM.mem info =
        cpiCallerPrivileges ammInv.callerSlotPrivileges ammSMFastMem info)
      (hK : ∀ j < 32, ammGoodAddr (info.keyPtr + UInt64.ofNat j)) :
      cpiMetaAllowsWrite sM.mem (smInv sM) info = cpiMetaAllowsWrite ammSMFastMem ammInv info := by
    unfold cpiMetaAllowsWrite
    rw [hMetas, hC, hMl, hMp, show ammInv.metasLen = 3 from rfl,
      show ammInv.metasPtr = 12884901096 from rfl, show (3 : UInt64).toNat = 3 from rfl, ammMetas_dec]
    simp only [List.any_cons, List.any_nil, hEq32K _ 17179922968 hK hK0,
      hEq32K _ 17179945960 hK hK1, hEq32K _ 17179901320 hK hK2]
  have hMW0 := (hMW _ hCP0 hK0).trans hW0
  have hMW1 := (hMW _ hCP1 hK1).trans hW1
  have hMW2 := (hMW _ hCP2 hK2).trans hW2
  have hOE0 : memEq32 sM.mem ammInfo0.ownerPtr (smInv sM).progKeyPtr = true :=
    hPk.symm ▸ (hEq32K _ _ hO0g hPkg).trans hO0
  have hOE1 : memEq32 sM.mem ammInfo1.ownerPtr (smInv sM).progKeyPtr = false :=
    hPk.symm ▸ (hEq32K _ _ hO1g hPkg).trans hO1
  have hOE2 : memEq32 sM.mem ammInfo2.ownerPtr (smInv sM).progKeyPtr = false :=
    hPk.symm ▸ (hEq32K _ _ hO2g hPkg).trans hO2
  have hMS (info : CpiAccountInfo)
      (hC : cpiCallerPrivileges (smInv sM).callerSlotPrivileges sM.mem info =
        cpiCallerPrivileges ammInv.callerSlotPrivileges ammSMFastMem info) :
      cpiMetaAllowsSign sM.mem (smInv sM) info = cpiMetaAllowsSign ammSMFastMem ammInv info := by
    unfold cpiMetaAllowsSign
    rw [hMetas, hC, hMl, hMp, show ammInv.metasLen = 3 from rfl,
      show ammInv.metasPtr = 12884901096 from rfl, show (3 : UInt64).toNat = 3 from rfl,
      show cpiSignedBySeeds sM.mem (smInv sM).callerProgramId info.keyPtr
        (smInv sM).seedsPtr (smInv sM).seedsLen = false from rfl,
      show cpiSignedBySeeds ammSMFastMem ammInv.callerProgramId info.keyPtr
        ammInv.seedsPtr ammInv.seedsLen = false from rfl, ammMetas_dec]
    simp only [List.any_cons, List.any_nil, Bool.false_and, Bool.or_self]
  have hPK0 := memReadPubkey_congr (fun j hj => hEqMem _ (hK0 j hj))
  have hPK1 := memReadPubkey_congr (fun j hj => hEqMem _ (hK1 j hj))
  have hPK2 := memReadPubkey_congr (fun j hj => hEqMem _ (hK2 j hj))
  have hResEq : resolveCpiInfos sM.mem (smInv sM) = some ammResolved := by
    have hEqRes : resolveCpiInfos sM.mem (smInv sM) = resolveCpiInfos ammSMFastMem ammInv := by
      unfold resolveCpiInfos
      rw [hMetas, hInfos, show ammInv.metasLen = 3 from rfl,
        show ammInv.metasPtr = 12884901096 from rfl, show (3 : UInt64).toNat = 3 from rfl,
        show ammInv.infos = ammResolved from rfl, ammMetas_dec]
      simp only [List.map_cons, List.map_nil, cpiMetaKey, cpiInfoKey, ammResolved, ammInfo0,
        ammInfo1, ammInfo2, resolveKeys, resolveKey, List.find?, hPK0, hPK1, hPK2]
    rw [hEqRes]
    cases hR : resolveCpiInfos ammSMFastMem ammInv with
    | none => rw [hR] at hResB
              cases hResB
    | some res => rw [hR] at hResB
                  exact congrArg some (cpiInfoListEq_eq hResB)
  have hSpOf : cpiCalleeAccSpecsOf sM.mem (smInv sM) ammResolved = ammSpecs := by
    refine Eq.trans ?_ hSpOfEq
    simp only [cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux, cpiInfoKey, ammResolved,
      show ammInfo0.keyPtr = 17179922968 from rfl, show ammInfo1.keyPtr = 17179945960 from rfl,
      show ammInfo2.keyPtr = 17179901320 from rfl, hPK0, hPK1, hPK2,
      cpiCalleeAccSpec_congr hEqMem (hMS _ hCP0) (hMW _ hCP0 hK0) hK0 hO0g
        (hi_good ammInfo0.lamportsPtr 17179923032 8 (by decide) (by decide) (by decide))
        (Or.inl (by decide)) (Or.inl (by decide)),
      cpiCalleeAccSpec_congr hEqMem (hMS _ hCP1) (hMW _ hCP1 hK1) hK1 hO1g
        (hi_good ammInfo1.lamportsPtr 17179946024 8 (by decide) (by decide) (by decide))
        (Or.inl (by decide)) (Or.inl (by decide)),
      cpiCalleeAccSpec_congr hEqMem (hMS _ hCP2) (hMW _ hCP2 hK2) hK2 hO2g
        (hi_good ammInfo2.lamportsPtr 17179901384 8 (by decide) (by decide) (by decide))
        (Or.inl (by decide)) (Or.inl (by decide))]
  have hSp : cpiCalleeAccSpecs sM.mem (smInv sM) = ammSpecs := by
    unfold cpiCalleeAccSpecs
    rw [hResEq]
    exact hSpOf
  have hIsP' : isProgInvBool sampleMatcherProgId sM.mem (smInv sM) = true := by
    have hP := memReadPubkey_congr (fun j hj => hEqMem _ (hPkg j hj))
    have w0 : memReadU64 sM.mem 17179912632 = memReadU64 ammSMFastMem 17179912632 := congrArg Pubkey.w0 hP
    have w1 : memReadU64 sM.mem (17179912632 + 8) = memReadU64 ammSMFastMem (17179912632 + 8) := congrArg Pubkey.w1 hP
    have w2 : memReadU64 sM.mem (17179912632 + 16) = memReadU64 ammSMFastMem (17179912632 + 16) := congrArg Pubkey.w2 hP
    have w3 : memReadU64 sM.mem (17179912632 + 24) = memReadU64 ammSMFastMem (17179912632 + 24) := congrArg Pubkey.w3 hP
    refine Eq.trans ?_ hIsP
    unfold isProgInvBool
    rw [hPk, show ammInv.progKeyPtr = 17179912632 from rfl, w0, w1, w2, w3]
  have hBnd' : cpiCalleeMarshalBoundsBool sM.mem (smInv sM) = true := by
    unfold cpiCalleeMarshalBoundsBool
    rw [hResEq, hSp, hDl]
    decide +kernel
  have hPriv' : cpiPrivilegesValid sM.mem (smInv sM) = true := by
    unfold cpiPrivilegesValid
    rw [hMetas, hMl, hMp, hInfos, ammMetas_dec,
      show (smInv sM).seedsLen = 0 from rfl, show (smInv sM).seedsPtr = 0 from rfl]
    simp only [List.all_cons, List.all_nil, List.find?, ammResolved,
      show ammInfo0.keyPtr = 17179922968 from rfl, show ammInfo1.keyPtr = 17179945960 from rfl,
      show ammInfo2.keyPtr = 17179901320 from rfl,
      hEq32K 17179922968 17179922968 hK0 hK0, hEq32K 17179922968 17179945960 hK0 hK1,
      hEq32K 17179945960 17179945960 hK1 hK1, hEq32K 17179922968 17179901320 hK0 hK2,
      hEq32K 17179945960 17179901320 hK1 hK2, hEq32K 17179901320 17179901320 hK2 hK2,
      hK00, hK01, hK11, hK02, hK12, hK22, hCP0, hCP1, hCP2, Bool.not_false, Bool.true_or]
    decide +kernel
  have hInfV' : cpiAccountInfosValid (smInv sM) = true := by
    unfold cpiAccountInfosValid
    rw [hInfos]
    change ammResolved.all cpiAccountInfoPinned && ammResolved.all (fun info =>
      !(sM.callerSlotPrivileges 0).isSome || (sM.callerSlotPrivileges info.lamportsPtr).isSome) = true
    simp only [ammResolved, ammInfo0, ammInfo1, ammInfo2, List.all_cons, List.all_nil, hP0, hP1, hP2, hP3]
    decide +kernel
  have hQDec := ammQuote_dec
  unfold quoteCheckOk at hQDec
  cases hQ : handleOracleAmmQuote ACC_MEM_LO
      { ammCalleeState ammSMFastMem ammInv with slot := 10, unixTimestamp := 1000 } with
  | err _ _ => rw [hQ] at hQDec
               cases hQDec
  | ok u tQ =>
    cases u
    rw [hQ] at hQDec
    simp only [Bool.and_eq_true, beq_iff_eq] at hQDec
    obtain ⟨⟨⟨⟨⟨hQLam, hQMag⟩, hQSt⟩, hQSeq⟩, hQPx⟩, hQFq⟩ := hQDec
    have hQ' : handleOracleAmmQuote ACC_MEM_LO
        { ammCalleeState sM.mem (smInv sM) with slot := 10, unixTimestamp := 1000 } = .ok () tQ :=
      (ammCalleeState_congr hFacts hEqMem).symm ▸ hQ
    let propMem : Ptr → UInt8 := fun x =>
      if decide (inSpanNat ammInfo0.dataPtr
          (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) then
        fastCommitOneAccount 1000000 tQ.mem ammSlot0 ammInfo0 sM.mem x
      else sM.mem x
    have hCall : fastOracleAmmCall sM.mem (smInv sM) = some propMem := by
      unfold fastOracleAmmCall
      rw [hIsP', hBnd', hResEq, hSp, hSpOf, hInfos, hMW0, hMW1, hMW2, hOE0, hOE1, hOE2]
      unfold ammSlot0 at hQLam
      simp only [show cpiInfoListEq ammResolved ammResolved = true from by decide +kernel,
        beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hQ', hQLam]
      rfl
    have hPropOut (p : Ptr) (pNat : Nat) (hE : p.toNat = pNat) (hOut : pNat + 8 ≤ 17179923048) :
        memReadU64 propMem p = memReadU64 sM.mem p :=
      memReadU64_congr fun j hj => by
        change (if decide _ then _ else _) = _
        simp only [out_ctx_data p pNat hE hOut j hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hPropInfoLen := (hPropOut (ammInfo0.infoPtr + 16) 12884901160 (by decide) (by decide)).trans hLen0
    have hOrigSlotLen : memReadU64 sM.mem (ammInfo0.lamportsPtr + 8) = 1856 :=
      (memReadU64_congr fun j hj => hEqMem _ (hi_good (ammInfo0.lamportsPtr + 8) 17179923040 8
        (by decide) (by decide) (by decide) j hj)).trans hSlotLen
    have hPropSlotLen := (hPropOut (ammInfo0.lamportsPtr + 8) 17179923040 (by decide) (by decide)).trans hOrigSlotLen
    have hGrow : cpiTotalDataIncrease sM.mem propMem (smInv sM) ammResolved = 0 := by
      simp only [cpiTotalDataIncrease, ammResolved, hMW0, hMW1, hMW2, hOE0, hOE1, hOE2, hPropInfoLen,
        Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      decide
    have hLens : cpiDataLensValid sM.mem propMem (smInv sM) ammResolved = true := by
      simp only [cpiDataLensValid, ammResolved, List.all_cons, List.all_nil, hMW0, hMW1, hMW2,
        hOE0, hOE1, hOE2, hPropInfoLen, hPropSlotLen, hOrigSlotLen,
        Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      decide
    have hWins : ammResolved.filterMap (cpiWriteWindowOf sM.mem propMem (smInv sM) · .direct) =
        [ammWin0] := by
      simp only [ammResolved, cpiWriteWindowOf, List.filterMap_cons, List.filterMap_nil,
        hMW0, hMW1, hMW2, hOE0, hPropInfoLen, Bool.not_true, Bool.not_false, Bool.or_true,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        show cpiWritebackDataLen ammInfo0.dataLen 1856 = 1856 from by decide]
      rfl
    obtain ⟨sC, hFast, hCSp, hCSl, hCMem⟩ := fastInvoke_step_eq sM propMem hPriv' hInfV' hBs hLk
      hTx hInfos hCall hGrow hLens hWins
    have hU32 (off : Nat) (ho : off + 4 ≤ 32) :
        sC.readU32 (ammF.mcData + UInt64.ofNat off) = tQ.readU32 (ammDp0 + UInt64.ofNat off) :=
      readU32_shift fun j hj => by
        rw [hCMem, u64_add_assoc, u64_add_assoc, ← UInt64.ofNat_add]
        exact prop_data_read (off + j) (by omega)
    have hU64 (off : Nat) (ho : off + 8 ≤ 32) :
        sC.readU64 (ammF.mcData + UInt64.ofNat off) = tQ.readU64 (ammDp0 + UInt64.ofNat off) :=
      readU64_shift fun j hj => by
        rw [hCMem, u64_add_assoc, u64_add_assoc, ← UInt64.ofNat_add]
        exact prop_data_read (off + j) (by omega)
    have hR0 := hU32 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at hR0
    have hMktC : sC.readU64 ammF.mktArr = 17179935152 :=
      (readU64_shift fun j hj => by
        have hD : (List.range 8).all (fun i => !ammWin0.contains (ammF.mktArr + UInt64.ofNat i)) = true := by
          decide
        have hNo : ammWin0.contains (ammF.mktArr + UInt64.ofNat j) = false := by
          simpa using List.all_eq_true.mp hD j (List.mem_range.mpr hj)
        rw [hCMem]
        simp only [hNo, Bool.false_eq_true, ↓reduceIte]).trans hMkt
    refine ⟨sM, sC, hFr, fastInvokeOracleAmm_eq hCpi hFast, hCSp.trans hStk, hCSl.trans hSl,
      hR0.trans hQMag, (hU32 4 (by decide)).trans hQSt, (hU64 8 (by decide)).trans hQSeq,
      (hU64 16 (by decide)).trans hQPx, (hU64 24 (by decide)).trans hQFq, hMktC,
      fun x hHi hNW => ?_⟩
    rw [hCMem]
    simp only [hNW, Bool.false_eq_true, ↓reduceIte]
    exact (hEqMem x (Or.inl hHi)).trans (by
      unfold ammSMFastMem
      simp only [hHi, ↓reduceIte])

#print axioms amm_cpi_ok

end Percolator.Verify.TypedVaultLpOracleAmmStep2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmStep2."
