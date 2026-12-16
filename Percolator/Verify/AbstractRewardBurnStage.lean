import Percolator.Verify.AbstractRewardBurnLens
/-!
Privilege checks, `BurnCpiInput`, `SettlementCpiRuntimeInput`, and `BurnSyscallStage` assembly
for constructive SPL burn settlement.
-/
namespace Percolator.Verify.AbstractRewardBurnStage
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountCpiInputs (BurnCpiInput SettlementCpiRuntimeInput settlementBurnMem)
open Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardBurnFields
open Percolator.Verify.AbstractRewardBurnWire
open Percolator.Verify.AbstractRewardBurnLens
variable {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
  {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
theorem privBurn (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let A0 := expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au
    cpiPrivilegesValid u.mem I0 = true ∧
      cpiCalleeIsWritable u.mem I0 0 F0 = true ∧
      cpiCalleeIsWritable u.mem I0 1 M0 = true ∧
      cpiCalleeIsSigner u.mem I0 2 A0 = true ∧
      resolveDefaultCpiInfos u.mem I0 = some [F0, M0, A0] := by
  intro I0 F0 M0 A0
  have bg := burnScratchBudget hz
  have hMetasLen : I0.metasLen = 3 := hw.ixHdr.2.2.2.1
  have hMetas : decodeCpiMetas u.mem I0.metasPtr I0.metasLen.toNat =
      [⟨(v L.targetEscrowKey).keyPtr, true, false⟩, ⟨m.keyPtr, true, false⟩,
       ⟨au.keyPtr, false, true⟩] := hw.spec.metas
  have hInfos : I0.infos = [F0, M0, A0] := burnInfosEq hw
  have hW (x : AccountView) (hx : x ∈ [v L.targetEscrowKey, m]) (ip : Ptr) :
      (cpiCallerPrivileges I0.callerSlotPrivileges u.mem (expectedCpiInfo z ip x)).2 = true := by
    obtain ⟨b, hb⟩ := pre.privs x hx
    unfold cpiCallerPrivileges
    rw [show I0.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges from
      hw.frame.privileges.trans hz.tailMeta.2.2.2.1]
    change (match (t.serialize L c).callerSlotPrivileges (x + 72) with
      | some p => p | none => _).2 = true
    rw [hb]
  have hEscW : (cpiCallerPrivileges I0.callerSlotPrivileges u.mem F0).2 = true := hW _ (by simp) _
  have hMintW : (cpiCallerPrivileges I0.callerSlotPrivileges u.mem M0).2 = true := hW _ (by simp) _
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hSig : cpiSignedBySeeds u.mem I0.callerProgramId A0.keyPtr I0.seedsPtr I0.seedsLen = true := by
    change cpiSignedBySeeds u.mem u.callerProgramId au.keyPtr (burnBuf z + 272 + 56) 1 = true
    have hsb : (burnBuf z + 240).toNat = (burnBuf z).toNat + 240 := bg.off_toNat (by decide)
    have hseedSpan := accSpanOfBounds (acc := v L.cfgKey) (off := 8) (w := 32)
      (by omega) (by svm_frame_arith)
    have hcidL : (t.serialize L c).callerProgramId.length = 32 := by
      change (pubkeyToBytes L.progId).length = 32
      simp [pubkeyToBytes, u64ToLeBytes]
    have hpda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH
        (readPubkey (t.serialize L c) (v L.cfgKey).keyPtr)
        ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
        (t.serialize L c).callerProgramId =
        pubkeyToBytes (accKey (t.serialize L c) au) := by
      rw [show readPubkey (t.serialize L c) (v L.cfgKey).keyPtr = L.cfgKey from pre.cfgKey,
        pre.bumpEq, pre.auKey]
      exact inv.custody.derived
    have hres := ConstructiveAuto.pda3_signedBySeeds_ok (t.serialize L c) u u (v L.cfgKey).keyPtr
      au TAG_REW_AUTH ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))
      (burnBuf z + 240) hcidL (hw.frame.caller.trans hz.tailMeta.2.1) (by omega)
      (bg.hi (k := 240) (w := 104) (by decide)) hseedSpan.1 hseedSpan.2 (by omega) (by omega)
      (fun _ _ => rfl) (burnAccMem hz hw)
    have hb := hw.pdaBuf
    simp only [SplTokenSpecs.Pda3BufAt, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero]
      at hb hres ⊢
    obtain ⟨htag, hbmp, hs0, hs1, hs2, hs3, hs4, hs5, hsg0, hsg1⟩ := hb
    exact hres htag hbmp hs0 hs1 hs2 hs3 hs4 hs5 hsg0 hsg1 hpda (pre.auKey ▸ inv.custody.offCurve)
  have hsEsc := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hsM := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hsA := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hkEsc := burnReadPubkey_acc hz hw _ hsEsc.1 hsEsc.2
  have hkM := burnReadPubkey_acc hz hw _ hsM.1 hsM.2
  have hkA := (burnReadPubkey_acc hz hw _ hsA.1 hsA.2).trans pre.auKey
  have hNodup := pre.keysNodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  have ne {x y : Ptr} (h : readPubkey u x ≠ readPubkey u y) : memEq32 u.mem x y = false :=
    Bool.eq_false_iff.mpr fun h' => h ((memEq32_iff_readPubkey u _ _).mp h')
  have hNeEM : memEq32 u.mem F0.keyPtr m.keyPtr = false :=
    ne fun h => hNodup.1.1 (hkEsc.symm.trans (h.trans hkM))
  have hNeEA : memEq32 u.mem F0.keyPtr au.keyPtr = false :=
    ne fun h => hNodup.1.2 (hkEsc.symm.trans (h.trans hkA))
  have hNeMA : memEq32 u.mem M0.keyPtr au.keyPtr = false :=
    ne fun h => hNodup.2.1 (hkM.symm.trans (h.trans hkA))
  have hEqE : memEq32 u.mem F0.keyPtr (v L.targetEscrowKey).keyPtr = true := memEq32_self _ _
  have hEqM : memEq32 u.mem M0.keyPtr m.keyPtr = true := memEq32_self _ _
  have hEqA : memEq32 u.mem A0.keyPtr au.keyPtr = true := memEq32_self _ _
  have hMetasLen0 : (I0.metasLen == 0) = false := hMetasLen.symm ▸ rfl
  have hMetasPtr0 : (I0.metasPtr == 0) = false := beq_false_of_ne
    ((show I0.metasPtr = burnBuf z + 40 from hw.ixHdr.2.2.1) ▸ bg.off_ne_zero (by decide))
  have hM1 : decide (I0.metasLen > 255) = false := hMetasLen.symm ▸ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cpiPrivilegesValid
    have hS1 : decide (I0.seedsLen > MAX_CPI_SIGNERS) = false := rfl
    have hS2 : (I0.seedsPtr == 0) = false := beq_false_of_ne fun h =>
      bg.off_ne_zero (k := 328) (by decide) ((u64_add_assoc (burnBuf z) 272 56).symm.trans h)
    simp only [hS1, hS2, hM1, hMetasLen0, hMetasPtr0, hMetas, hInfos, Bool.and_false,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, List.find?,
      hEqE, hEqM, hEqA, hNeEM, hNeEA, hNeMA, Bool.not_true, Bool.not_false, Bool.false_or,
      Bool.true_or, Bool.or_true, Bool.and_true, hEscW, hMintW, hSig]
  · unfold cpiCalleeIsWritable
    simp only [hEscW, hMetasLen0, hMetasPtr0, hMetas, hEqE, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Bool.true_and]
  · unfold cpiCalleeIsWritable
    simp only [hMintW, hMetasLen0, hMetasPtr0, hMetas, hEqM, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.true_and]
  · unfold cpiCalleeIsSigner
    simp only [hMetasLen0, hMetasPtr0, hMetas, hEqA, hSig, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Bool.or_true, Bool.true_and]
  · unfold resolveDefaultCpiInfos
    simp only [hMetasPtr0, hM1, hMetas, hInfos, resolveCpiMetaInfos, List.find?,
      hEqE, hEqM, hEqA, hNeEM, hNeEA, hNeMA, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
theorem inputBurn (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    BurnCpiInput u.mem ((burnLayout z (v L.targetEscrowKey) m au).call.inv u)
      (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))
      (expectedCpiInfo z (burnBuf z + 88 + 56) m)
      (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au)
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)) := by
  obtain ⟨hLen, hOp, hAmt⟩ := burnOpcodeAndAmt hw
  obtain ⟨_, hW0, hW1, hS2, hRes⟩ := privBurn inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have ed (off : UInt64) (w : Nat) (h : off.toNat + w ≤ 165) :=
    accDataSpan (acc := v L.targetEscrowKey) (off := off) (w := w) (by omega) (by omega)
  have md (off : UInt64) (w : Nat) (h : off.toNat + w ≤ 82) :=
    accDataSpan (acc := m) (off := off) (w := w) (by omega) (by omega)
  have rk (q : Ptr) (h : STACK_MEM_HI.toNat ≤ q.toNat ∧ q.toNat + 32 ≤ 2 ^ 64) :=
    burnReadPubkey_acc hz hw q h.1 h.2
  have hE0 := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 88) (w := 32)
    (by omega) (by svm_frame_arith)
  have hM8 := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have hA8 := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  refine ⟨(isSplTokenV1Inv_iff_readPubkey u _).mpr (burn_progId pre hz hw), hLen, hOp,
    burnInfosEq hw, hAmt, hW0, hW1, hS2,
    burn_esc_owner inv pre hz hw, burn_mint_owner inv pre hz hw,
    burn_esc_len inv pre hz hw, burn_mint_len inv pre hz hw,
    (burnAccMem hz hw _ (md 45 1 (by decide)).1).trans pre.mintInit,
    (burnAccMem hz hw _ (ed 108 1 (by decide)).1).trans
      (pre.escInit.trans inv.custody.targetInitialized),
    (burnReadU32_acc hz hw _ (ed 109 4 (by decide)).1 (ed 109 4 (by decide)).2).trans
      pre.escNonNative,
    (memEq32_iff_readPubkey u _ _).mpr ((rk _ hE0).trans (pre.escMint.trans (rk _ hM8).symm)),
    (memEq32_iff_readPubkey u _ _).mpr ((rk _ (ed 32 32 (by decide))).trans
      ((pre.escAuth.trans inv.custody.targetAuthority).trans ((rk _ hA8).trans pre.auKey).symm)),
    ?_,
    Nat.le_trans (Nat.le_of_eq (congrArg (·.totalBids) (pre.reads.activeData e pre.active)))
      (Nat.le_trans (inv.accounting.targetBacking e pre.active) (Nat.le_of_eq (congrArg UInt64.toNat
        (pre.reads.target.symm.trans (burnReadU64_acc hz hw _ (ed 64 8 (by decide)).1
          (ed 64 8 (by decide)).2).symm)))),
    Nat.le_trans (UInt64.le_iff_toNat_le.mp pre.supplyGe) (Nat.le_of_eq (congrArg UInt64.toNat
      (burnReadU64_acc hz hw _ (md 36 8 (by decide)).1 (md 36 8 (by decide)).2).symm)), hRes⟩
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 72) == 1 && _) = false
  rw [burnReadU32_acc hz hw _ (ed 72 4 (by decide)).1 (ed 72 4 (by decide)).2, pre.escDelegate,
    inv.custody.targetDelegate]
  rfl
theorem runtimeBurn (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    SettlementCpiRuntimeInput u (burnBuf z) (burnBuf z + 88) 3 (burnBuf z + 272 + 56) 1
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u)
      (settlementBurnMem u.mem F0 M0 N0) := by
  intro F0 M0 N0
  have bg := burnScratchBudget hz
  have alloc : u.txDataAllocated = 0 := hw.frame.txAlloc.trans hz.tailMeta.2.2.1
  have base : u.cpiBaselineMem = none := hw.cfgKept.1.trans hz.tailMeta.2.2.2.2.1
  have direct : u.linkedCalleeProgs = [] := hw.cfgKept.2.2.trans hz.tailMeta.2.2.2.2.2
  have len := lens inv pre hz hw
  refine ⟨bg.nz0, Or.inr (bg.off_ne_zero (by decide)), by decide, rfl,
    (privBurn inv pre hz hw).1, ?_, ?_, ?_, len.1, ?_, ?_⟩
  · apply expectedCpiInfosList_valid z _ _ _ hw.spec.infos hw.frame.privileges
    intro x hx
    obtain ⟨lo, hi, slot⟩ := pre.callerAccs x hx
    refine ⟨lo, hi, ?_⟩
    rw [hz.tailMeta.2.2.2.1]
    exact slot
  · simp [base]
  · simp [cpiModeOf, direct]
  · rw [len.2, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [len.2, alloc]
    decide
theorem stageBurn (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z) :
    Nonempty (BurnSyscallStage z (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) := by
  obtain ⟨w, run, hw⟩ := marshalBurn pre hz
  have bg := burnScratchBudget hz
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  refine ⟨⟨_, w, _, _, _, _, run, ?_, ?_, ?_, ?_, (lens inv pre hz hw).2, rfl, rfl, ?_, ?_,
    inputBurn inv pre hz hw, runtimeBurn inv pre hz hw⟩⟩
  · exact fun x hx => hw.frame.agreeAccMem hz.room.2 x (Nat.le_of_not_gt hx)
  · exact ⟨hw.frame.handler, hw.frame.caller, hw.frame.txAlloc, hw.frame.privileges,
      hw.cfgKept.1, hw.cfgKept.2.2⟩
  · have h1 := hz.room.1
    have h2 := hz.room.2
    unfold StackRoom
    rw [hw.frame.sp, bg.bNat, show (344 : UInt64).toNat = 344 from rfl]
    omega
  · exact hw.cfgKept.1.trans hz.tailMeta.2.2.2.2.1
  · exact (accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
      (by omega) (by svm_frame_arith)).2
  · exact (accDataSpan (acc := m) (off := 36) (w := 8) (by omega) (by svm_frame_arith)).2
end Percolator.Verify.AbstractRewardBurnStage
#print axioms Percolator.Verify.AbstractRewardBurnStage.privBurn
#print axioms Percolator.Verify.AbstractRewardBurnStage.inputBurn
#print axioms Percolator.Verify.AbstractRewardBurnStage.runtimeBurn
#print axioms Percolator.Verify.AbstractRewardBurnStage.stageBurn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardBurnStage."
