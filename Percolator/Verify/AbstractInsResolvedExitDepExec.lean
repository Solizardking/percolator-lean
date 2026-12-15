import Percolator.Verify.AbstractInsResolvedExitDepCpi
import Percolator.Verify.AbstractInsResolvedExitDepCore
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2c: Linked CPI Execution & Core Slot Checks for LP B `Deposit(1000)` (Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepExec
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs AccountView
open LeanSVM.Verify.WitnessAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto Percolator Percolator.Core
open LeanSVM.Verify.ConstructiveCpiFwd Percolator.InsuranceModule TypedChainComposition TypedInsDelayedExitFixture
open TypedInsDelayedExitBridge TypedAuthenticLinkedMarshal TypedAuthenticModuleDepositStage
open AbstractInsResolvedExitFixture AbstractInsResolvedExitSteps AbstractInsResolvedExitDepPre
open AbstractInsResolvedExitDepCpi AbstractInsResolvedExitDepCore
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))
theorem s2CheckSlot {u : SvmState} (hM : MemStackOr s2CoreCs u s2CoreWrite) (j : Nat) (own : Pubkey)
    (pcs : List BufPiece) (n : Nat) (o1 o2 v1 v2 : UInt64)
    (h1 : u.readU64 (dataPtr (s2cA j) + o1) = v1) (h2 : u.readU64 (dataPtr (s2cA j) + o2) = v2)
    (hHd : SpanValid (s2cA j + accOwnerOffset) 32 ∧ s2CoreOff (s2cA j + accOwnerOffset) 32 = true ∧
      SpanValid (s2cA j + accLamportsOffset) 8 ∧ s2CoreOff (s2cA j + accLamportsOffset) 8 = true ∧
      SpanValid (s2cA j + accDataLenOffset) 8 ∧ s2CoreOff (s2cA j + accDataLenOffset) 8 = true ∧
      readPubkey s2CoreCs (ownerPtr (s2cA j)) = own ∧ s2CoreCs.readU64 (s2cA j + accLamportsOffset) = 10000000 ∧
      s2CoreCs.readU64 (s2cA j + accDataLenOffset) = UInt64.ofNat n := by decide +kernel)
    (hB : ((List.range 8).all fun k => (u64ToLeBytes v1)[k]? == some (readPieces pcs (o1.toNat + k))) &&
      ((List.range 8).all fun k => (u64ToLeBytes v2)[k]? == some (readPieces pcs (o2.toNat + k))) = true := by decide)
    (hRest : (List.range n).all (fun d => decide (o1.toNat ≤ d ∧ d < o1.toNat + 8) || decide (o2.toNat ≤ d ∧ d <
      o2.toNat + 8) || (decide (SpanValid (dataPtr (s2cA j) + UInt64.ofNat d) 1) && s2CoreOff (dataPtr (s2cA j) +
      UInt64.ofNat d) 1 && (s2CoreCs.mem (dataPtr (s2cA j) + UInt64.ofNat d) == readPieces pcs d))) = true := by
      decide +kernel) : checkSlot u (s2cA j) own 10000000 pcs n = true := by
  obtain ⟨ho1, ho2, hl1, hl2, hd1, hd2, eO, eL, eD⟩ := hHd
  simp only [checkSlot, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨(hM.readPubkey_disjoint ho1 (s2Core_av ho2)).trans eO, (hM.readU64_disjoint hl1
    (s2Core_av hl2)).trans eL⟩, (hM.readU64_disjoint hd1 (s2Core_av hd2)).trans eD⟩, fun d hd => ?_⟩
  have rdB (o v : UInt64) (hr : u.readU64 (dataPtr (s2cA j) + o) = v) (hle : o.toNat ≤ d) (hlt : d < o.toNat + 8)
      (hB : (List.range 8).all (fun k => (u64ToLeBytes v)[k]? == some (readPieces pcs (o.toNat + k))) = true) :
      u.mem (dataPtr (s2cA j) + UInt64.ofNat d) = readPieces pcs d := by
    have hAt : some (u.mem (dataPtr (s2cA j) + UInt64.ofNat d)) = (u64ToLeBytes v)[d - o.toNat]? := by
      have hSum : o + UInt64.ofNat (d - o.toNat) = UInt64.ofNat d := (congrArg (· + _) UInt64.ofNat_toNat.symm).trans
        ((UInt64.ofNat_add o.toNat (d - o.toNat)).symm.trans (congrArg UInt64.ofNat (Nat.add_sub_of_le hle)))
      have h := (memReadBytes_at u.mem (dataPtr (s2cA j) + o) 8 (d - o.toNat) (by omega)).symm.trans
        (congrArg (·[d - o.toNat]?) ((memReadBytes_8_eq_u64ToLeBytes u.mem _).trans
          (congrArg u64ToLeBytes ((memReadU64_eq_readU64 u _).trans hr))))
      rwa [u64_add_assoc, hSum] at h
    exact Option.some.inj (hAt.trans ((eq_of_beq (List.all_eq_true.mp hB (d - o.toNat)
      (List.mem_range.mpr (by omega)))).trans (congrArg (some ∘ readPieces pcs) (Nat.add_sub_of_le hle))))
  rcases (by simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using
    List.all_eq_true.mp hRest d (List.mem_range.mpr hd)) with (⟨hle, hlt⟩ | ⟨hle, hlt⟩) | ⟨⟨hSv, hOff⟩, hEq⟩
  · exact rdB o1 v1 h1 hle hlt (Bool.and_eq_true_iff.mp hB).1
  · exact rdB o2 v2 h2 hle hlt (Bool.and_eq_true_iff.mp hB).2
  · exact (hM.accMemUnchanged hSv (s2Core_av hOff) _ ⟨Nat.le_refl _, Nat.lt_succ_of_le (Nat.le_refl _)⟩).symm.trans hEq
theorem s2_core_slots {u : SvmState} (hM : MemStackOr s2CoreCs u s2CoreWrite)
    (hV : u.readU64 s2cVlt = 5520) (hT : u.readU64 s2cTot = 4000) (hI : u.readU64 s2cIns = 4000)
    (hS : u.readU64 s2cSrc = 4000) (hD : u.readU64 s2cDst = 5520) :
    checkSlot u (s2cA 0) fCoreProg 10000000 (rDexPieces 5520 1520 4000) 136 = true ∧
    checkSlot u (s2cA 1) fCoreProg 10000000 rMkt2Pieces 464 = true ∧
    checkSlot u (s2cA 3) splTokenProgId 10000000 (rTokPieces fOwnerB 4000) 165 = true ∧
    checkSlot u (s2cA 5) splTokenProgId 10000000 (rTokPieces fVaultKey 5520) 165 = true :=
  ⟨s2CheckSlot hM 0 fCoreProg _ 136 Dex.vaultBalanceOff Dex.totalInsuranceOff 5520 4000 hV hT,
   s2CheckSlot hM 1 fCoreProg _ 464 Market.insuranceOff Market.insuranceOff 4000 4000 hI hI,
   s2CheckSlot hM 3 splTokenProgId _ 165 64 64 4000 4000 hS hS,
   s2CheckSlot hM 5 splTokenProgId _ 165 64 64 5520 5520 hD hD⟩
private theorem s2Unch {m wMem : Ptr → UInt8} (hm : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2PostPreMem a)
    (hw : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → wMem a = s2PostPreMem a) {sW u : SvmState} (hW : sW.mem = wMem)
    (hM : MemStackOr s2CoreCs u s2CoreWrite) (pI : Ptr) (j : Fin 7) (hj : j.1 ∈ [0, 1, 3, 5]) :
    u.readU64 (s2cA j.1 + ABI.accLamportsOffset) = memReadU64 m (expectedCpiInfo sW pI s2CpiViews[j.1]).lamportsPtr ∧
    u.readU64 (s2cA j.1 + ABI.accDataLenOffset) = (expectedCpiInfo sW pI s2CpiViews[j.1]).dataLen ∧
    (∀ d : Nat, d < 32 → u.mem (s2cA j.1 + ABI.accOwnerOffset + UInt64.ofNat d) =
      m ((expectedCpiInfo sW pI s2CpiViews[j.1]).ownerPtr + UInt64.ofNat d)) := by
  have hAll : ∀ x : Fin 7, x.1 ∈ [0, 1, 3, 5] → SpanValid (s2cA x.1 + accLamportsOffset) 8 ∧
      s2CoreOff (s2cA x.1 + accLamportsOffset) 8 = true ∧ SpanValid (s2cA x.1 + accDataLenOffset) 8 ∧
      s2CoreOff (s2cA x.1 + accDataLenOffset) 8 = true ∧ SpanValid (s2cA x.1 + accOwnerOffset) 32 ∧
      s2CoreOff (s2cA x.1 + accOwnerOffset) 32 = true ∧ ACC_MEM_LO.toNat ≤ (s2CpiViews[x.1] + accLamportsOffset).toNat ∧
      (s2CpiViews[x.1] + accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ (s2CpiViews[x.1] +
      accDataLenOffset).toNat ∧ (s2CpiViews[x.1] + accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤
      (s2CpiViews[x.1] + accOwnerOffset).toNat ∧ (s2CpiViews[x.1] + accOwnerOffset).toNat + 32 < 2 ^ 64 ∧
      s2CoreCs.readU64 (s2cA x.1 + accLamportsOffset) = memReadU64 s2PostPreMem (s2CpiViews[x.1] + accLamportsOffset) ∧
      s2CoreCs.readU64 (s2cA x.1 + accDataLenOffset) = memReadU64 s2PostPreMem (s2CpiViews[x.1] + accDataLenOffset) ∧
      (List.range 32).all (fun k => s2CoreCs.mem (s2cA x.1 + accOwnerOffset + UInt64.ofNat k) ==
        s2PostPreMem (s2CpiViews[x.1] + accOwnerOffset + UInt64.ofNat k)) = true := by decide +kernel
  obtain ⟨hl1, hl2, hd1, hd2, ho1, ho2, b1, b2, b3, b4, b5, b6, eL, eD, eO⟩ := hAll j hj
  refine ⟨(hM.readU64_disjoint hl1 (s2Core_av hl2)).trans (eL.trans (u64_eq hm b1 b2).symm), ?_, fun d hd => ?_⟩
  · simp only [expectedCpiInfo, ← memReadU64_eq_readU64, hW]
    exact (hM.readU64_disjoint hd1 (s2Core_av hd2)).trans (eD.trans (u64_eq hw b3 b4).symm)
  · have h32 : (32 : UInt64).toNat = 32 := rfl
    have hW1 := ho1.2
    have hNW : (s2cA j.1 + ABI.accOwnerOffset + UInt64.ofNat d).toNat = (s2cA j.1 + ABI.accOwnerOffset).toNat + d :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hOw : m ((expectedCpiInfo sW pI s2CpiViews[j.1]).ownerPtr + UInt64.ofNat d) = s2PostPreMem
        (ownerPtr s2CpiViews[j.1] + UInt64.ofNat d) := hm _ (by
      rw [show (expectedCpiInfo sW pI s2CpiViews[j.1]).ownerPtr = s2CpiViews[j.1] + accOwnerOffset from rfl,
        u64_add_ofNat_toNat_noWrap (by omega)]
      exact Nat.le_trans b5 (Nat.le_add_right _ _))
    exact (hM.accMemUnchanged ho1 (s2Core_av ho2) _ ⟨hNW ▸ Nat.le_add_right _ _, hNW ▸ by omega⟩).symm.trans
      ((eq_of_beq (List.all_eq_true.mp eO d (List.mem_range.mpr hd))).trans hOw.symm)
private theorem dispatch_eq_depositK0 {s : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hP : Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s)
    (hL1 : ix.len ≥ 1) (hOp1 : s.readU8 (ix.ptr + 0) = 1) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (dataPtr acc0 + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleDeposit peekPoolKind
  have hNe0 : ((1 : UInt8) == 0) = false := rfl
  have hEq1 : ((1 : UInt8) == 1) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp1, hNe0, hEq1, Bool.false_eq_true, AccountView.dataLen,
    rawLoadU64, decide_eq_true hGe1, decide_eq_true hSz0, Bool.and_self, hK0]
private theorem s2_val : ValidSerializedInput s2Fast ACC_MEM_LO s2Specs 17 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have hk10 : k < 10 := (show s2Specs.length = 10 from rfl) ▸ hk
  match k, hk10 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    refine ⟨by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel⟩
private theorem s2_disp_fast : InsuranceModule.dispatch ACC_MEM_LO s2Fast = handleDepositK 0 ACC_MEM_LO s2Fast := by
  have hF : s2Fast.readU8 (afterAccsPtr ACC_MEM_LO s2Specs + 8 + 0) = 1 ∧
      s2Fast.readU64 (s2A 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      s2Fast.readU8 (dataPtr (s2A 0) + InsPoolOff.poolKind) = 0 := by decide +kernel
  exact dispatch_eq_depositK0 s2_val.parseIxOnly_valid (by decide) hF.1 (by decide) hF.2.1 hF.2.2
private theorem s2_cpi_checks {sW sPre u : SvmState}
    (hWire : CpiInvokeSpec sW sPre s2CpiLayout.call (s2A 9) ⟨s2Buf + 544, 9⟩ s2CpiEntries s2CpiViews)
    (hAccPre : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2PostPreMem a)
    (hAccW : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2PostPreMem a)
    (hLnkPre : sPre.linkedCalleeProgs = [pubkeyToBytes fCoreProg])
    (hHndPre : sPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler)
    (hPrivW : sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges)
    (hPrivV : cpiPrivilegesValid sPre.mem (s2CpiLayout.call.inv sPre) = true)
    (hRes : resolveCpiInfos sPre.mem (s2CpiLayout.call.inv sPre) = some (s2CpiLayout.call.inv sPre).infos)
    (hLenI : (s2CpiLayout.call.inv sPre).infos.length = 7)
    (hInfosEq : (s2CpiLayout.call.inv sPre).infos = expectedCpiInfosList sW s2Infos s2CpiViews)
    (hNdInfo : (List.map (cpiInfoKey sPre.mem) (s2CpiLayout.call.inv sPre).infos).Nodup)
    (hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < (s2CpiLayout.call.inv sPre).infos.length),
      cpiMetaAllowsWrite sPre.mem (s2CpiLayout.call.inv sPre) ((s2CpiLayout.call.inv sPre).infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5))
    (hSpecsEq' : cpiCalleeAccSpecs sPre.mem (s2CpiLayout.call.inv sPre) =
      txAccSpecs (commitTx rChain1 rMetasDep rSgDep sW) [⟨(rMetasDep[3]'(by decide)).key, true⟩,
        ⟨(rMetasDep[4]'(by decide)).key, true⟩, ⟨(rMetasDep[2]'(by decide)).key, false⟩,
        ⟨(rMetasDep[5]'(by decide)).key, true⟩, ⟨(rMetasDep[6]'(by decide)).key, false⟩,
        ⟨(rMetasDep[7]'(by decide)).key, true⟩, ⟨(rMetasDep[8]'(by decide)).key, false⟩]
        [(rMetasDep[2]'(by decide)).key])
    (hTxCpiEq : txAccSpecs (commitTx rChain1 rMetasDep rSgDep sW) [⟨(rMetasDep[3]'(by decide)).key, true⟩,
        ⟨(rMetasDep[4]'(by decide)).key, true⟩, ⟨(rMetasDep[2]'(by decide)).key, false⟩,
        ⟨(rMetasDep[5]'(by decide)).key, true⟩, ⟨(rMetasDep[6]'(by decide)).key, false⟩,
        ⟨(rMetasDep[7]'(by decide)).key, true⟩, ⟨(rMetasDep[8]'(by decide)).key, false⟩]
        [(rMetasDep[2]'(by decide)).key] = s2cSpecs)
    (hMar : marshalCpiCalleeState fCoreProg sPre.mem (s2CpiLayout.call.inv sPre) = some s2CoreCs)
    (hV7 : ∀ a ∈ s2CpiViews, AccWindow a ∧ WireAuto.CpiBufAuto.inAccMem a 88 ∧
      (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true)
    (hCore : Core.dispatch ACC_MEM_LO s2CoreCs = .ok () u) (hM : MemStackOr s2CoreCs u s2CoreWrite)
    (hDiff : cpiDirectDiffValid (u.cpiBaselineMem.getD s2CoreCs.mem) u.mem (pubkeyToBytes fCoreProg)
      s2CoreCs.cpiBaselineSlots = true) :
    let inv := s2CpiLayout.call.inv sPre
    let prop := commitCpiCalleeWritable sPre.mem inv u
    cpiDataLensValid sPre.mem prop inv inv.infos = true ∧ cpiCommittedWritebackOk sPre.mem prop inv = true ∧
      cpiTotalDataIncrease sPre.mem prop inv inv.infos = 0 ∧ cpiAccountInfosValid inv = true ∧
      sPre.cpiHandler sPre.mem inv = (0, prop) ∧ cpiModeOf sPre inv = .committed := by
  let inv := s2CpiLayout.call.inv sPre
  have u7 {m : Ptr → UInt8} (hm : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2PostPreMem a) (j : Nat)
      (hj : j < s2CpiViews.length) (off : UInt64) (h : ∀ k : Fin 7, ACC_MEM_LO.toNat ≤ (s2CpiViews[k.1] + off).toNat
        ∧ (s2CpiViews[k.1] + off).toNat + 8 ≤ 2 ^ 64 := by decide) :
      memReadU64 m (s2CpiViews[j] + off) = memReadU64 s2PostPreMem (s2CpiViews[j] + off) :=
    u64_eq hm (h ⟨j, hj⟩).1 (h ⟨j, hj⟩).2
  have hGeom : CpiSlotsGeom inv.infos s2CpiViews := by
    rw [hInfosEq]
    refine CpiSlotsGeom.of_expected hWire.infosEnd (fun a ha => (hV7 a ha).2.1) (fun a ha => ?_)
      fun j1 j2 h1 h2 hne => ?_
    · simp only [s2CpiViews, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [← memReadU64_eq_readU64, u64_eq hAccW (by decide) (by decide)]
      all_goals decide
    · have hFin : ∀ a b : Fin 7, a ≠ b → (s2CpiViews[a.1]).toNat + 88 + (memReadU64 s2PostPreMem
          (s2CpiViews[a.1] + accDataLenOffset)).toNat ≤ (s2CpiViews[b.1]).toNat ∨ (s2CpiViews[b.1]).toNat + 88 +
          (memReadU64 s2PostPreMem (s2CpiViews[b.1] + accDataLenOffset)).toNat ≤ (s2CpiViews[a.1]).toNat := by decide
      simpa only [← memReadU64_eq_readU64, u7 hAccW j1 h1 ABI.accDataLenOffset,
        u7 hAccW j2 h2 ABI.accDataLenOffset] using hFin ⟨j1, h1⟩ ⟨j2, h2⟩ fun h => hne (Fin.mk.inj h)
  have hL7 : (expectedCpiInfosList sW s2Infos s2CpiViews).length = 7 := hInfosEq ▸ hLenI
  have hInfoAt {i : Nat} (hi : i < inv.infos.length) : inv.infos[i]'hi =
      (expectedCpiInfosList sW s2Infos s2CpiViews)[i]'(hL7 ▸ hLenI ▸ hi) := Option.some.inj
    ((List.getElem?_eq_getElem hi).symm.trans ((congrArg (·[i]?) hInfosEq).trans (List.getElem?_eq_getElem _)))
  have hOrigLen : ∀ i (hi : i < inv.infos.length), (inv.infos[i]'hi).dataLen =
      memReadU64 sPre.mem ((inv.infos[i]'hi).lamportsPtr + 8) ∧ (inv.infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro i hi
    have hi7 : i < 7 := hLenI ▸ hi
    rw [hInfoAt hi]
    have hE : ((expectedCpiInfosList sW s2Infos s2CpiViews)[i]'(hL7 ▸ hi7)).dataLen = memReadU64 sW.mem
        (s2CpiViews[i] + ABI.accDataLenOffset) ∧ ((expectedCpiInfosList sW s2Infos s2CpiViews)[i]'(hL7 ▸
        hi7)).lamportsPtr + 8 = s2CpiViews[i] + ABI.accLamportsOffset + 8 := by
      match i, hi7 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact ⟨(memReadU64_eq_readU64 sW _).symm, rfl⟩
    rw [hE.1, hE.2, u64_add_assoc, u7 hAccW i hi7 ABI.accDataLenOffset, u7 hAccPre i hi7 (ABI.accLamportsOffset + 8)]
    exact ⟨rfl, of_decide_eq_true (List.all_eq_true.mp s2_len_ok _ (List.getElem_mem _))⟩
  have hUnch : ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite sPre.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs sPre.mem inv) i
      u.readU64 (slot + ABI.accLamportsOffset) = memReadU64 sPre.mem (inv.infos[i]'hi).lamportsPtr ∧
      u.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ d : Nat, d < 32 → u.mem (slot + ABI.accOwnerOffset + UInt64.ofNat d) =
        sPre.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat d)) := by
    intro i hi hWrt
    have hi7 : i < 7 := hLenI ▸ hi
    have hW0 : cpiMetaAllowsWrite sPre.mem inv (inv.infos[i]'hi) = (i == 0 || i == 1 || i == 3 || i == 5) :=
      by exact hWrIdx ⟨i, hi7⟩ (by exact hi)
    rw [hInfoAt hi, show cpiCalleeAccSpecs sPre.mem inv = s2cSpecs from hSpecsEq'.trans hTxCpiEq]
    match i, hi7 with
    | 0, _ => exact s2Unch hAccPre hAccW rfl hM _ 0 (by decide)
    | 1, _ => exact s2Unch hAccPre hAccW rfl hM _ 1 (by decide)
    | 3, _ => exact s2Unch hAccPre hAccW rfl hM _ 3 (by decide)
    | 5, _ => exact s2Unch hAccPre hAccW rfl hM _ 5 (by decide)
    | 2, _ | 4, _ | 6, _ => exact absurd (hW0.symm.trans hWrt) Bool.false_ne_true
  have ⟨hLens_wb, hWb, hInc0⟩ := agave_commit_checks_ok hRes rfl hNdInfo hGeom hOrigLen hUnch
  have hAccsV : cpiAccountInfosValid inv = true := expectedCpiInfosList_valid sW inv s2Infos s2CpiViews hInfosEq
    hWire.privileges fun a ha => ⟨(hV7 a ha).2.2.2.1, Nat.le_of_lt (hV7 a ha).2.1.2, by
      simp only [hWire.privileges.symm.trans hPrivW, (hV7 a ha).2.2.2.2, Bool.or_true]⟩
  have hProgInv : isProgInv fCoreProg sPre.mem inv := by
    let hU {p v} (h1 := by decide) (h2 := by decide) (h3 := by decide +kernel) :
        memReadU64 sPre.mem p = v := (u64_eq hAccPre h1 h2).trans h3
    rw [isProgInv, hWire.programPtr]
    exact ⟨hU, hU, hU, hU⟩
  have hCall : sPre.cpiHandler sPre.mem inv = (0, commitCpiCalleeWritable sPre.mem inv u) := hHndPre ▸
    calleeLinkedCpiHandler_callee_succeeds fCoreProg (calleeEntryOfProgram Core.dispatch) defaultCpiHandler sPre.mem inv
      s2CoreCs u hProgInv hPrivV hMar ((calleeEntryOfProgram_ok0_iff Core.dispatch s2CoreCs u).mpr hCore) hDiff
  have hMode : cpiModeOf sPre inv = .committed := by
    rw [cpiModeOf, hLnkPre, hWire.programPtr, memReadBytes_32_eq_pubkeyToBytes_mem,
      pk_eq hAccPre (by decide) (by decide)]
    decide +kernel
  exact ⟨hLens_wb, hWb, hInc0, hAccsV, hCall, hMode⟩
private theorem s2_disp_from_pre {s sPre sAfter : SvmState}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s)
    (hK : handleDepositK 0 ACC_MEM_LO s = (s2PreProg >>= fun x =>
      sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ =>
        log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) s)
    (hPre : s2PreProg s = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre)
    (hSys : sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sAfter) :
    InsuranceModule.dispatch ACC_MEM_LO s = sysLog64 EVT_INS_DEPOSIT 1000 1000 4000 3000 sAfter := by
  rw [hOp, hK]
  simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte,
    SolanaM.pure, log64]
theorem s2_exec_cpi {sW sPre u : SvmState}
    (hProg : s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre)
    (hWire : CpiInvokeSpec sW sPre s2CpiLayout.call (s2A 9) ⟨s2Buf + 544, 9⟩ s2CpiEntries s2CpiViews)
    (hAccPre : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2PostPreMem a)
    (hAccW : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2PostPreMem a)
    (hBl : sPre.cpiBaselineMem = none) (hAllocPre : sPre.txDataAllocated = 0)
    (hLnkPre : sPre.linkedCalleeProgs = [pubkeyToBytes fCoreProg])
    (hHndPre : sPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler)
    (hPrivW : sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges)
    (hPrivV : cpiPrivilegesValid sPre.mem (s2CpiLayout.call.inv sPre) = true)
    (hRes : resolveCpiInfos sPre.mem (s2CpiLayout.call.inv sPre) = some (s2CpiLayout.call.inv sPre).infos)
    (hLenI : (s2CpiLayout.call.inv sPre).infos.length = 7)
    (hInfosEq : (s2CpiLayout.call.inv sPre).infos = expectedCpiInfosList sW s2Infos s2CpiViews)
    (hNdInfo : (List.map (cpiInfoKey sPre.mem) (s2CpiLayout.call.inv sPre).infos).Nodup)
    (hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < (s2CpiLayout.call.inv sPre).infos.length),
      cpiMetaAllowsWrite sPre.mem (s2CpiLayout.call.inv sPre) ((s2CpiLayout.call.inv sPre).infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5))
    (hSpecsEq' : cpiCalleeAccSpecs sPre.mem (s2CpiLayout.call.inv sPre) =
      txAccSpecs (commitTx rChain1 rMetasDep rSgDep sW) [⟨(rMetasDep[3]'(by decide)).key, true⟩,
        ⟨(rMetasDep[4]'(by decide)).key, true⟩, ⟨(rMetasDep[2]'(by decide)).key, false⟩,
        ⟨(rMetasDep[5]'(by decide)).key, true⟩, ⟨(rMetasDep[6]'(by decide)).key, false⟩,
        ⟨(rMetasDep[7]'(by decide)).key, true⟩, ⟨(rMetasDep[8]'(by decide)).key, false⟩]
        [(rMetasDep[2]'(by decide)).key])
    (hTxCpiEq : txAccSpecs (commitTx rChain1 rMetasDep rSgDep sW) [⟨(rMetasDep[3]'(by decide)).key, true⟩,
        ⟨(rMetasDep[4]'(by decide)).key, true⟩, ⟨(rMetasDep[2]'(by decide)).key, false⟩,
        ⟨(rMetasDep[5]'(by decide)).key, true⟩, ⟨(rMetasDep[6]'(by decide)).key, false⟩,
        ⟨(rMetasDep[7]'(by decide)).key, true⟩, ⟨(rMetasDep[8]'(by decide)).key, false⟩]
        [(rMetasDep[2]'(by decide)).key] = s2cSpecs)
    (hMar : marshalCpiCalleeState fCoreProg sPre.mem (s2CpiLayout.call.inv sPre) = some s2CoreCs)
    (hV7 : ∀ a ∈ s2CpiViews, AccWindow a ∧ WireAuto.CpiBufAuto.inAccMem a 88 ∧
      (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true)
    (hCore : Core.dispatch ACC_MEM_LO s2CoreCs = .ok () u) (hM : MemStackOr s2CoreCs u s2CoreWrite)
    (hDiff : cpiDirectDiffValid (u.cpiBaselineMem.getD s2CoreCs.mem) u.mem (pubkeyToBytes fCoreProg)
      s2CoreCs.cpiBaselineSlots = true) :
    ∃ s2, InsuranceModule.dispatch ACC_MEM_LO s2Fast = .ok () s2 ∧
      ∀ a, s2.mem a = if cpiAddrWritable sPre.mem (commitCpiCalleeWritable sPre.mem (s2CpiLayout.call.inv sPre) u)
          (s2CpiLayout.call.inv sPre) a .committed then
        commitCpiCalleeWritable sPre.mem (s2CpiLayout.call.inv sPre) u a else sPre.mem a := by
  let inv := s2CpiLayout.call.inv sPre
  obtain ⟨hLens_wb, hWb, hInc0, hAccsV, hCall, hMode⟩ := s2_cpi_checks hWire hAccPre hAccW hLnkPre hHndPre hPrivW
    hPrivV hRes hLenI hInfosEq hNdInfo hWrIdx hSpecsEq' hTxCpiEq hMar hV7 hCore hM hDiff
  have hI0 : cpiTotalDataIncrease sPre.mem (commitCpiCalleeWritable sPre.mem inv u) inv inv.infos = 0 := hInc0
  obtain ⟨sCpi, hSys, hCpiMem⟩ : ∃ sCpi, sysInvokeSignedC s2Buf s2Infos 7 0 0 sPre = .ok 0 sCpi ∧
      ∀ a, sCpi.mem a = if cpiAddrWritable sPre.mem (commitCpiCalleeWritable sPre.mem inv u) inv a .committed then
        commitCpiCalleeWritable sPre.mem inv u a else sPre.mem a :=
    ⟨_, hMode ▸ sysInvokeSignedC_succeeds s2Buf s2Infos 7 0 0 sPre inv (commitCpiCalleeWritable sPre.mem inv u)
      (by decide) (Or.inr (by decide)) (by decide) rfl hPrivV hAccsV (fun h => by simp [hBl] at h) hCall
      (fun _ => hWb) hLens_wb (by simpa only [hAllocPre, hI0] using (by decide : (0 : UInt64) ≤ 0 + 0))
      (by simpa only [hAllocPre, hI0] using (by decide : (0 : UInt64) + 0 ≤ MAX_TX_DATA_ALLOC)),
      fun a => congrArg (if · = true then _ else _) (filterMap_any_contains_eq_cpiAddrWritable _ _ _ _ a .committed)⟩
  have hD := s2_disp_from_pre s2_disp_fast s2_handleDepositK_eq hProg hSys
  unfold sysLog64 at hD
  exact ⟨_, hD, hCpiMem⟩
end Percolator.Verify.AbstractInsResolvedExitDepExec
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepExec."
