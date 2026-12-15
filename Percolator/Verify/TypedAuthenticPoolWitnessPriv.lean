import Percolator.Verify.TypedAuthenticPoolWitnessCpi

/-!
Account-info resolution, `cpiPrivilegesValid`, and per-slot `cpiMetaAllowsWrite`/
`cpiMetaAllowsSign` verification for the concrete 7-account Core CPI in the funded deposit witness.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessPriv

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre Percolator.Verify.TypedAuthenticPoolWitnessWrites
open Percolator.Verify.TypedAuthenticPoolWitnessCpi
open ConstructiveAuto TxForward SymExec FrameAuto

theorem wit_resolve_priv_wr {sW sPre : SvmState}
    (hMPre : MemStackOr witFlatInit sPre witPreWrite)
    (hWire : CpiInvokeSpec sW sPre witCpiLayout.call (witA 9) ⟨witBuf + 544, 9⟩
      witCpiEntries witCpiViews)
    (hInvEq : witCpiLayout.call.inv sPre = witInv) :
    resolveCpiInfos sPre.mem witInv = some witInvInfos ∧
    cpiPrivilegesValid sPre.mem witInv = true ∧
    (cpiMetaAllowsWrite sPre.mem witInv (mkInfo witInfos (witA 3) 136 false true) = true ∧
     cpiMetaAllowsWrite sPre.mem witInv (mkInfo (witInfos + 56) (witA 4) 464 false true) = true ∧
     cpiMetaAllowsWrite sPre.mem witInv (mkInfo (witInfos + 56 + 56) (witA 2) 0 true false) = false ∧
     cpiMetaAllowsWrite sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56) (witA 5) 165 false true) = true ∧
     cpiMetaAllowsWrite sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56 + 56) (witA 6) 82 false false) = false ∧
     cpiMetaAllowsWrite sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56) (witA 7) 165 false true) = true ∧
     cpiMetaAllowsWrite sPre.mem witInv
       (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56 + 56) (witA 8) 0 false false) = false) ∧
    (cpiMetaAllowsSign sPre.mem witInv (mkInfo witInfos (witA 3) 136 false true) = false ∧
     cpiMetaAllowsSign sPre.mem witInv (mkInfo (witInfos + 56) (witA 4) 464 false true) = false ∧
     cpiMetaAllowsSign sPre.mem witInv (mkInfo (witInfos + 56 + 56) (witA 2) 0 true false) = true ∧
     cpiMetaAllowsSign sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56) (witA 5) 165 false true) = false ∧
     cpiMetaAllowsSign sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56 + 56) (witA 6) 82 false false) = false ∧
     cpiMetaAllowsSign sPre.mem witInv (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56) (witA 7) 165 false true) = false ∧
     cpiMetaAllowsSign sPre.mem witInv
       (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56 + 56) (witA 8) 0 false false) = false) := by
  have hMetas : decodeCpiMetas sPre.mem (witBuf + 40) (7 : UInt64).toNat =
      expectedCpiMetasList witCpiEntries := by
    have h := hWire.metas
    rw [hInvEq] at h
    exact h
  obtain ⟨hK2, hK3, hK4, hK5, hK6, hK7, hK8⟩ := wit_keys hMPre
  have hO8 : ABI.accKeyOffset = 8 := rfl
  have hP2 := witPrv_at 2 true false (by decide) (by decide)
  have hP3 := witPrv_at 3 false true (by decide) (by decide)
  have hP4 := witPrv_at 4 false true (by decide) (by decide)
  have hP5 := witPrv_at 5 false true (by decide) (by decide)
  have hP6 := witPrv_at 6 false false (by decide) (by decide)
  have hP7 := witPrv_at 7 false true (by decide) (by decide)
  have hP8 := witPrv_at 8 false false (by decide) (by decide)
  have hRes : resolveCpiInfos sPre.mem witInv = some witInvInfos := by
    unfold resolveCpiInfos
    dsimp only [witInv]
    rw [hMetas]
    dsimp only [witInvInfos, witCpiEntries, expectedCpiMetasList, expectedCpiMeta, mkInfo, keyPtr]
    simp only [resolveKeys, resolveKey, cpiInfoKey, cpiMetaKey, List.map_cons, List.map_nil,
      List.find?, hO8, hK2, hK3, hK4, hK5, hK6, hK7, hK8]
    decide
  have hPriv : cpiPrivilegesValid sPre.mem witInv = true := by
    have hNoS (p : Ptr) : cpiSignedBySeeds sPre.mem (pubkeyToBytes witModId) p 0 0 = false := rfl
    have hFind (p : Ptr) (pk : Pubkey) (hKp : memReadPubkey sPre.mem p = pk) :
        witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr p) =
          match concreteTypedWorld.dexKey == pk with
          | true => some (mkInfo witInfos (witA 3) 136 false true)
          | false => match witMktKey == pk with
            | true => some (mkInfo (witInfos + 56) (witA 4) 464 false true)
            | false => match witUserKey == pk with
              | true => some (mkInfo (witInfos + 56 + 56) (witA 2) 0 true false)
              | false => match witUserTokKey == pk with
                | true => some (mkInfo (witInfos + 56 + 56 + 56) (witA 5) 165 false true)
                | false => match witMintKey == pk with
                  | true => some (mkInfo (witInfos + 56 + 56 + 56 + 56) (witA 6) 82 false false)
                  | false => match concreteTypedWorld.vaultKey == pk with
                    | true => some (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56) (witA 7) 165 false true)
                    | false => match splTokenProgId == pk with
                      | true => some (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56 + 56) (witA 8) 0 false false)
                      | false => none := by
      dsimp only [witInvInfos, mkInfo, List.find?]
      simp only [memEq32_eq_decide_pk, hO8, hKp, hK2, hK3, hK4, hK5, hK6, hK7, hK8]
      have hBeq (a b : Pubkey) : decide (a = b) = (a == b) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, beq_iff_eq]
      simp only [hBeq]
      rfl
    have hF3 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 3 + 8)) =
        some (mkInfo witInfos (witA 3) 136 false true) := by
      rw [hFind _ _ hK3, show (concreteTypedWorld.dexKey == concreteTypedWorld.dexKey) = true by decide]
    have hF4 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 4 + 8)) =
        some (mkInfo (witInfos + 56) (witA 4) 464 false true) := by
      rw [hFind _ _ hK4, show (concreteTypedWorld.dexKey == witMktKey) = false by decide,
        show (witMktKey == witMktKey) = true by decide]
    have hF2 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 2 + 8)) =
        some (mkInfo (witInfos + 56 + 56) (witA 2) 0 true false) := by
      rw [hFind _ _ hK2, show (concreteTypedWorld.dexKey == witUserKey) = false by decide,
        show (witMktKey == witUserKey) = false by decide,
        show (witUserKey == witUserKey) = true by decide]
    have hF5 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 5 + 8)) =
        some (mkInfo (witInfos + 56 + 56 + 56) (witA 5) 165 false true) := by
      rw [hFind _ _ hK5, show (concreteTypedWorld.dexKey == witUserTokKey) = false by decide,
        show (witMktKey == witUserTokKey) = false by decide,
        show (witUserKey == witUserTokKey) = false by decide,
        show (witUserTokKey == witUserTokKey) = true by decide]
    have hF6 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 6 + 8)) =
        some (mkInfo (witInfos + 56 + 56 + 56 + 56) (witA 6) 82 false false) := by
      rw [hFind _ _ hK6, show (concreteTypedWorld.dexKey == witMintKey) = false by decide,
        show (witMktKey == witMintKey) = false by decide,
        show (witUserKey == witMintKey) = false by decide,
        show (witUserTokKey == witMintKey) = false by decide,
        show (witMintKey == witMintKey) = true by decide]
    have hF7 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 7 + 8)) =
        some (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56) (witA 7) 165 false true) := by
      rw [hFind _ _ hK7, show (concreteTypedWorld.dexKey == concreteTypedWorld.vaultKey) = false by decide,
        show (witMktKey == concreteTypedWorld.vaultKey) = false by decide,
        show (witUserKey == concreteTypedWorld.vaultKey) = false by decide,
        show (witUserTokKey == concreteTypedWorld.vaultKey) = false by decide,
        show (witMintKey == concreteTypedWorld.vaultKey) = false by decide,
        show (concreteTypedWorld.vaultKey == concreteTypedWorld.vaultKey) = true by decide]
    have hF8 : witInvInfos.find? (fun i => memEq32 sPre.mem i.keyPtr (witA 8 + 8)) =
        some (mkInfo (witInfos + 56 + 56 + 56 + 56 + 56 + 56) (witA 8) 0 false false) := by
      rw [hFind _ _ hK8, show (concreteTypedWorld.dexKey == splTokenProgId) = false by decide,
        show (witMktKey == splTokenProgId) = false by decide,
        show (witUserKey == splTokenProgId) = false by decide,
        show (witUserTokKey == splTokenProgId) = false by decide,
        show (witMintKey == splTokenProgId) = false by decide,
        show (concreteTypedWorld.vaultKey == splTokenProgId) = false by decide,
        show (splTokenProgId == splTokenProgId) = true by decide]
    unfold cpiPrivilegesValid
    have hML : (witInv.metasLen > 255 || (witInv.metasLen != 0 && witInv.metasPtr == 0)) = false := by decide
    have hZ : (witInv.metasLen == 0) = false := rfl
    have hSL : (witInv.seedsLen > MAX_CPI_SIGNERS || (witInv.seedsLen != 0 && witInv.seedsPtr == 0)) = false := rfl
    simp only [hSL, hML, hZ, Bool.false_eq_true, ↓reduceIte]
    dsimp only [witInv]
    rw [hMetas]
    dsimp only [witCpiEntries, expectedCpiMetasList, expectedCpiMeta, keyPtr, List.all_cons, List.all_nil]
    simp only [hO8, hF3, hF4, hF2, hF5, hF6, hF7, hF8]
    dsimp only [cpiCallerPrivileges, mkInfo]
    simp only [hP3, hP4, hP2, hP5, hP6, hP7, hP8, hNoS]
    rfl
  have hWr (pI aV l : Ptr) (bs bw : Bool) (pk : Pubkey) (bS bW : Bool)
      (hK : memReadPubkey sPre.mem (aV + 8) = pk)
      (hPr : witFlatInit.callerSlotPrivileges (aV + ABI.accLamportsOffset) = some (bS, bW)) :
      cpiMetaAllowsWrite sPre.mem witInv (mkInfo pI aV l bs bw) =
        (bW && (pk == concreteTypedWorld.dexKey || pk == witMktKey ||
          pk == witUserTokKey || pk == concreteTypedWorld.vaultKey)) := by
    unfold cpiMetaAllowsWrite
    dsimp only [mkInfo]
    simp only [cpiCallerPrivileges, witInv, hPr]
    cases bW
    · rfl
    · have hNeg : ((!true || (7 : UInt64) == 0 || witBuf + 40 == 0) : Bool) = false := by decide
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMetas]
      dsimp only [witCpiEntries, expectedCpiMetasList, expectedCpiMeta, keyPtr,
        List.any_cons, List.any_nil]
      simp only [memEq32_eq_decide_pk, hO8, hK, hK2, hK3, hK4, hK5, hK6, hK7, hK8]
      by_cases h3 : pk = concreteTypedWorld.dexKey
      · subst h3
        decide
      · by_cases h4 : pk = witMktKey
        · subst h4
          decide
        · by_cases h5 : pk = witUserTokKey
          · subst h5
            decide
          · by_cases h7 : pk = concreteTypedWorld.vaultKey
            · subst h7
              decide
            · simp [h3, h4, h5, h7]
  have hSg (pI aV l : Ptr) (bs bw : Bool) (pk : Pubkey) (bS bW : Bool)
      (hK : memReadPubkey sPre.mem (aV + 8) = pk)
      (hPr : witFlatInit.callerSlotPrivileges (aV + ABI.accLamportsOffset) = some (bS, bW)) :
      cpiMetaAllowsSign sPre.mem witInv (mkInfo pI aV l bs bw) = (bS && (pk == witUserKey)) := by
    unfold cpiMetaAllowsSign
    dsimp only [mkInfo]
    have hNeg : (((7 : UInt64) == 0 || witBuf + 40 == 0) : Bool) = false := by decide
    have hNoS : cpiSignedBySeeds sPre.mem (pubkeyToBytes witModId) (aV + ABI.accKeyOffset) 0 0 = false := rfl
    simp only [witInv, hNeg, Bool.false_eq_true, ↓reduceIte, cpiCallerPrivileges, hMetas, hPr, hNoS]
    dsimp only [witCpiEntries, expectedCpiMetasList, expectedCpiMeta, keyPtr,
      List.any_cons, List.any_nil]
    simp only [memEq32_eq_decide_pk, hO8, hK, hK2, hK3, hK4, hK5, hK6, hK7, hK8]
    cases bS
    · simp
    · by_cases h : pk = witUserKey
      · subst h
        decide
      · simp [h]
  exact ⟨hRes, hPriv,
    ⟨(hWr _ _ _ _ _ _ _ _ hK3 hP3).trans (by decide), (hWr _ _ _ _ _ _ _ _ hK4 hP4).trans (by decide),
     (hWr _ _ _ _ _ _ _ _ hK2 hP2).trans (by decide), (hWr _ _ _ _ _ _ _ _ hK5 hP5).trans (by decide),
     (hWr _ _ _ _ _ _ _ _ hK6 hP6).trans (by decide), (hWr _ _ _ _ _ _ _ _ hK7 hP7).trans (by decide),
     (hWr _ _ _ _ _ _ _ _ hK8 hP8).trans (by decide)⟩,
    ⟨(hSg _ _ _ _ _ _ _ _ hK3 hP3).trans (by decide), (hSg _ _ _ _ _ _ _ _ hK4 hP4).trans (by decide),
     (hSg _ _ _ _ _ _ _ _ hK2 hP2).trans (by decide), (hSg _ _ _ _ _ _ _ _ hK5 hP5).trans (by decide),
     (hSg _ _ _ _ _ _ _ _ hK6 hP6).trans (by decide), (hSg _ _ _ _ _ _ _ _ hK7 hP7).trans (by decide),
     (hSg _ _ _ _ _ _ _ _ hK8 hP8).trans (by decide)⟩⟩

theorem u64_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h : ∀ d, d < 8 → m1 (p1 + UInt64.ofNat d) = m2 (p2 + UInt64.ofNat d)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have hAt (k : Nat) (hk : k < 8) (a b : Ptr)
      (ha : a = p1 + UInt64.ofNat k) (hb : b = p2 + UInt64.ofNat k) : m1 a = m2 b := by
    rw [ha, hb]
    exact h k hk
  have h0 (p : Ptr) : p = p + UInt64.ofNat 0 := by simp
  have h1 (p : Ptr) : p + 1 = p + UInt64.ofNat 1 := rfl
  have h2 (p : Ptr) : p + 2 = p + UInt64.ofNat 2 := rfl
  have h3 (p : Ptr) : p + 3 = p + UInt64.ofNat 3 := rfl
  have h4 (p : Ptr) : p + 4 = p + UInt64.ofNat 4 := rfl
  have h5 (p : Ptr) : p + 4 + 1 = p + UInt64.ofNat 5 := u64_add_assoc p 4 1
  have h6 (p : Ptr) : p + 4 + 2 = p + UInt64.ofNat 6 := u64_add_assoc p 4 2
  have h7 (p : Ptr) : p + 4 + 3 = p + UInt64.ofNat 7 := u64_add_assoc p 4 3
  unfold memReadU64 memReadU32
  rw [hAt 0 (by decide) _ _ (h0 p1) (h0 p2), hAt 1 (by decide) _ _ (h1 p1) (h1 p2),
    hAt 2 (by decide) _ _ (h2 p1) (h2 p2), hAt 3 (by decide) _ _ (h3 p1) (h3 p2),
    hAt 4 (by decide) _ _ (h4 p1) (h4 p2), hAt 5 (by decide) _ _ (h5 p1) (h5 p2),
    hAt 6 (by decide) _ _ (h6 p1) (h6 p2), hAt 7 (by decide) _ _ (h7 p1) (h7 p2)]

theorem eq32Across_of_bytes {m1 m2 : UInt64 → UInt8} {p : Ptr}
    (h : ∀ d, d < 32 → m1 (p + UInt64.ofNat d) = m2 (p + UInt64.ofNat d)) :
    memEq32Across m1 m2 p p = true := by
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      memReadU64 m1 (p + UInt64.ofNat k) = memReadU64 m2 (p + UInt64.ofNat k) :=
    u64_of_bytes fun d hd => by
      have hA : p + UInt64.ofNat k + UInt64.ofNat d = p + UInt64.ofNat (k + d) := by
        rw [u64_add_assoc]
        congr 1
        exact (UInt64.ofNat_add k d).symm
      rw [hA]
      exact h (k + d) (by omega)
  have h0 := hW 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
  unfold memEq32Across
  rw [h0, show (8 : Ptr) = UInt64.ofNat 8 from rfl, hW 8 (by decide),
    show (16 : Ptr) = UInt64.ofNat 16 from rfl, hW 16 (by decide),
    show (24 : Ptr) = UInt64.ofNat 24 from rfl, hW 24 (by decide)]
  simp

theorem cpiAddrWritable_data {origMem prop : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hMem : info ∈ inv.infos)
    (hW : cpiMetaAllowsWrite origMem inv info = true)
    (hLen : memReadU64 prop (info.infoPtr + 16) = info.dataLen)
    (hMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (a : Ptr) (hCont : a - info.dataPtr < info.dataLen) :
    cpiAddrWritable origMem prop inv a .committed = true := by
  have hCm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  have hWl : cpiWritebackDataLen info.dataLen info.dataLen = info.dataLen := by
    unfold cpiWritebackDataLen cpiCappedDataLen
    simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, hMax]
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
  simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCm, hLen, hWl,
    Bool.true_or, Bool.or_true, Bool.true_and, decide_eq_true hCont]

theorem cpiAddrWritable_dlen {origMem prop : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hMem : info ∈ inv.infos)
    (hW : cpiMetaAllowsWrite origMem inv info = true)
    (a : Ptr) (hCont : a - (info.lamportsPtr + 8) < 8) :
    cpiAddrWritable origMem prop inv a .committed = true := by
  have hCm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
  simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCm,
    Bool.true_or, Bool.or_true, Bool.true_and, decide_eq_true hCont]

end Percolator.Verify.TypedAuthenticPoolWitnessPriv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessPriv."
