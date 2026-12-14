import Percolator.Verify.TypedRewardLinkedCpiHelpers

/-!
Writeback preservation for the 7-account `cpiClaimReward` CPI: lifts `handleClaimReward_vm_post`
through `commitCpiCalleeWritable` into caller account memory.
-/
namespace Percolator.Verify.TypedRewardLinkedCpiWriteback

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.AccountView
open Percolator Percolator.RewardModule Percolator.Core
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardLinkedCoreHelpers
open Percolator.Verify.TypedRewardLinkedCommitFrame
open Percolator.Verify.TypedRewardLinkedCpiHelpers

private theorem marshal_readU32_72 {coreProgId : Pubkey} {s cs : SvmState}
    {zMem : UInt64 → UInt8} {inv : CpiInvocation} {buf : Ptr}
    {dex mkt auth mint vault dest tok : AccountView}
    (hMCs : marshalCpiCalleeState coreProgId zMem inv = some cs)
    (hInfosEq : inv.infos = expectedCpiInfosList { SvmState.empty with mem := zMem } (buf + 152)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hRes : resolveCpiInfos zMem inv = some inv.infos)
    (hNd4 : ((cpiCalleeAccSpecs zMem inv)[4]'(by rw [cpiCalleeAccSpecs_length hRes, hInfosEq]
                                                 exact Nat.lt_of_sub_eq_succ rfl)).isDup = false)
    (hRead80 : s.readU64 (vault + 80) = { SvmState.empty with mem := zMem }.readU64 (vault + 80))
    (hDl4 : s.readU64 (vault + 80) = 165)
    (hAccZ : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → zMem x = s.mem x)
    (hMemV : WireAuto.CpiBufAuto.inAccMem vault 88)
    (hVaultEnd : vault.toNat + 88 + (s.readU64 (vault + 80)).toNat < 2 ^ 64) :
    cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 4) + 72) =
      s.readU32 (vault.dataPtr + 72) := by
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hVEnd : vault.toNat + 88 + 165 < 2 ^ 64 := by
    rw [hDl4, h165] at hVaultEnd
    exact hVaultEnd
  have hB (k : Nat) (hk : k < 4) :
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 4) + 72 +
        UInt64.ofNat k) = s.mem (vault.dataPtr + 72 + UInt64.ofNat k) := by
    rw [u64_add_assoc, show (72 : UInt64) = UInt64.ofNat 72 from rfl, ← UInt64.ofNat_add]
    have hM := marshalCpiCalleeState_data_byte hMCs hRes (k := 4)
      (by rw [hInfosEq]
          exact Nat.lt_of_sub_eq_succ rfl) hNd4 (off := 72 + k)
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
            List.getElem_cons_zero, ← hRead80, hDl4]
          omega)
    simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] at hM
    rw [hM, show vault.dataPtr + UInt64.ofNat (72 + k) = vault.dataPtr + 72 + UInt64.ofNat k by
      rw [u64_add_assoc, show (72 : UInt64) = UInt64.ofNat 72 from rfl, ← UInt64.ofNat_add]]
    exact hAccZ _ (by
      have h88 : vault.dataPtr.toNat = vault.toNat + 88 := add_nat 88 rfl (by omega)
      have h72 : (vault.dataPtr + 72).toNat = vault.dataPtr.toNat + 72 := add_nat 72 rfl (by omega)
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      have := hMemV.1
      omega)
  unfold SvmState.readU32
  have b0 := hB 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at b0
  rw [b0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, hB 1 (by decide),
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, hB 2 (by decide),
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, hB 3 (by decide)]

/-- Caller-side `commitCpiCalleeWritable` preserves every account-memory byte `x` outside the
writable lamports spans, `dex`/`mkt` data, `dest[64..72)`, and (tightly when delegate = 0)
`vault[64..72)`. -/
theorem commit_claim_writable_eq {coreProgId : Pubkey} {s cs cs' : SvmState}
    {zMem : UInt64 → UInt8} {inv : CpiInvocation} {buf x : UInt64}
    {dex mkt auth mint vault dest tok : AccountView}
    (hMCs : marshalCpiCalleeState coreProgId zMem inv = some cs)
    (hInfosEq : inv.infos = expectedCpiInfosList { SvmState.empty with mem := zMem } (buf + 152)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hRes : resolveCpiInfos zMem inv = some inv.infos)
    (hRo : ∀ k ∈ [2, 3, 6], ∀ hk : k < inv.infos.length,
      cpiMetaAllowsWrite zMem inv (inv.infos[k]'hk) = false)
    (hNd7 : ∀ k : Fin 7, ((cpiCalleeAccSpecs zMem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hInfosEq]
      exact k.2)).isDup = false)
    (hBufFit : buf.toNat + 632 ≤ 2 ^ 64)
    (hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], WireAuto.CpiBufAuto.inAccMem a 88)
    (hRead80 : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      s.readU64 (a + 80) = { SvmState.empty with mem := zMem }.readU64 (a + 80))
    (hAccZ : ∀ y : UInt64, STACK_MEM_HI.toNat ≤ y.toNat → zMem y = s.mem y)
    (hVaultEnd : vault.toNat + 88 + (s.readU64 (vault + 80)).toNat < 2 ^ 64)
    (hDl4 : s.readU64 (vault + 80) = 165) (hDl5 : s.readU64 (dest + 80) = 165)
    (hHdrC : ∀ k ∈ [0, 1, 4, 5],
      (∀ i < 32, cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) k + 40 + UInt64.ofNat i) =
        cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) k + 40 + UInt64.ofNat i)) ∧
      (∀ i < 8, cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) k + 80 + UInt64.ofNat i) =
        cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) k + 80 + UInt64.ofNat i)))
    (hD5C : ∀ i < 165, (i < 64 ∨ 72 ≤ i) →
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 5) + UInt64.ofNat i) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 5) + UInt64.ofNat i))
    (hD4C : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 4) + 72) = 0 →
      ∀ i < 165, (i < 64 ∨ 72 ≤ i) →
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 4) + UInt64.ofNat i) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) 4) + UInt64.ofNat i))
    (hxLo : ACC_MEM_LO.toNat ≤ x.toNat)
    (hNoLam : ∀ v ∈ [dex, mkt, vault, dest], ¬ inSpan (v + ABI.accLamportsOffset) 8 x)
    (hNoDex : ¬ inSpanNat dex.dataPtr (s.readU64 (dex + 80)).toNat x)
    (hNoMkt : ¬ inSpanNat mkt.dataPtr (s.readU64 (mkt + 80)).toNat x)
    (hNoDest : ¬ inSpanNat (dest.dataPtr + 64) 8 x)
    (hNoVault : if s.readU32 (vault.dataPtr + 72) = 0 then ¬ inSpanNat (vault.dataPtr + 64) 8 x
      else ¬ inSpanNat vault.dataPtr 165 x) :
    commitCpiCalleeWritable zMem inv cs' x = zMem x := by
  have hSpEq : cpiCalleeAccSpecsOf zMem inv inv.infos = cpiCalleeAccSpecs zMem inv := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  rw [hSpEq]
  refine commitCpiCalleeWritableGo_preserves_eq zMem inv (cpiCalleeAccSpecs zMem inv) cs' x 0
    inv.infos (cpiCalleeAccSpecs zMem inv) zMem rfl ?_
  intro j hjI hjS hNdj
  have hj7 : j < 7 := by
    rw [hInfosEq] at hjI
    exact hjI
  have hInfoLt (k : Nat) (hk : k < 7) :
      (inv.infos[k]'(by rw [hInfosEq]
                        exact hk)).infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat := by
    have h1 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
        List.getElem_cons_zero]
      svm_frame_arith
  have hRoGoal {b : Bool} (hF : b = false) :
      (b = true → ¬ inSpan (inv.infos[j]'hjI).lamportsPtr 8 x) ∧
      (b = true → inSpanNat (inv.infos[j]'hjI).ownerPtr 32 x →
        cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) j + ABI.accOwnerOffset +
          UInt64.ofNat (x.toNat - (inv.infos[j]'hjI).ownerPtr.toNat)) = zMem x) ∧
      (b = true → ¬ inSpanNat ((inv.infos[j]'hjI).infoPtr + 16) 8 x) ∧
      (b = true → inSpanNat ((inv.infos[j]'hjI).lamportsPtr + 8) 8 x →
        cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) j + ABI.accDataLenOffset +
          UInt64.ofNat (x.toNat - ((inv.infos[j]'hjI).lamportsPtr + 8).toNat)) = zMem x) ∧
      (b = true → inSpanNat (inv.infos[j]'hjI).dataPtr (inv.infos[j]'hjI).dataLen.toNat x →
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs zMem inv) j) +
          UInt64.ofNat (x.toNat - (inv.infos[j]'hjI).dataPtr.toNat)) = zMem x) := by
    have hN : b ≠ true := by
      rw [hF]
      decide
    exact ⟨fun h => False.elim (hN h), fun h _ => False.elim (hN h), fun h _ => False.elim (hN h),
      fun h _ => False.elim (hN h), fun h _ => False.elim (hN h)⟩
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hH := hdr_slot_preserves hMCs hRes hjI (hNd7 ⟨0, by decide⟩)
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero]
          rfl) (hInfoLt 0 (by decide)) (mems dex (by simp)) hxLo (hHdrC 0 (by simp)).1 (hHdrC 0 (by simp)).2
    refine ⟨fun _ => ?_, fun _ => hH.1, fun _ => hH.2.1, fun _ => hH.2.2,
      fun _ hIn => False.elim (hNoDex (by
        simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero,
          ← hRead80 dex (by simp)] using hIn))⟩
    simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_zero]
      using hNoLam dex (by simp)
  · have hH := hdr_slot_preserves hMCs hRes hjI (hNd7 ⟨1, by decide⟩)
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero]
          rfl) (hInfoLt 1 (by decide)) (mems mkt (by simp)) hxLo (hHdrC 1 (by simp)).1 (hHdrC 1 (by simp)).2
    refine ⟨fun _ => ?_, fun _ => hH.1, fun _ => hH.2.1, fun _ => hH.2.2,
      fun _ hIn => False.elim (hNoMkt (by
        simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
          List.getElem_cons_zero, ← hRead80 mkt (by simp)] using hIn))⟩
    simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] using hNoLam mkt (by simp)
  · exact hRoGoal (hRo 2 (by simp) hjI)
  · exact hRoGoal (hRo 3 (by simp) hjI)
  · have hH := hdr_slot_preserves hMCs hRes hjI (hNd7 ⟨4, by decide⟩)
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero]
          rfl) (hInfoLt 4 (by decide)) (mems vault (by simp)) hxLo (hHdrC 4 (by simp)).1 (hHdrC 4 (by simp)).2
    refine ⟨fun _ => ?_, fun _ => hH.1, fun _ => hH.2.1, fun _ => hH.2.2, fun _ hIn => ?_⟩
    · simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
        List.getElem_cons_zero] using hNoLam vault (by simp)
    · by_cases hDel : s.readU32 (vault.dataPtr + 72) = 0
      · simp only [hDel, ↓reduceIte] at hNoVault
        have hDelCs := (marshal_readU32_72 hMCs hInfosEq hRes (hNd7 ⟨4, by decide⟩)
          (hRead80 vault (by simp)) hDl4 hAccZ (mems vault (by simp)) hVaultEnd).trans hDel
        exact data_slot_preserves hMCs hRes hjI (hNd7 ⟨4, by decide⟩)
          (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo,
                List.getElem_cons_succ, List.getElem_cons_zero])
          (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo,
                List.getElem_cons_succ, List.getElem_cons_zero,
                ← hRead80 vault (by simp), hDl4]) (mems vault (by simp)) hIn hNoVault (hD4C hDelCs)
      · simp only [hDel, ↓reduceIte] at hNoVault
        exact False.elim (hNoVault (by
          simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
            List.getElem_cons_zero, ← hRead80 vault (by simp), hDl4,
            show (165 : UInt64).toNat = 165 from rfl] using hIn))
  · have hH := hdr_slot_preserves hMCs hRes hjI (hNd7 ⟨5, by decide⟩)
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
      (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero]
          rfl) (hInfoLt 5 (by decide)) (mems dest (by simp)) hxLo (hHdrC 5 (by simp)).1 (hHdrC 5 (by simp)).2
    refine ⟨fun _ => ?_, fun _ => hH.1, fun _ => hH.2.1, fun _ => hH.2.2,
      fun _ hIn => data_slot_preserves hMCs hRes hjI (hNd7 ⟨5, by decide⟩)
        (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero])
        (by simp only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ, List.getElem_cons_zero,
              ← hRead80 dest (by simp), hDl5]) (mems dest (by simp)) hIn hNoDest hD5C⟩
    simpa only [hInfosEq, expectedCpiInfosList, expectedCpiInfo, List.getElem_cons_succ,
      List.getElem_cons_zero] using hNoLam dest (by simp)
  · exact hRoGoal (hRo 6 (by simp) hjI)

/-- From `cpiPrivilegesValid` on the 7-account `claimEntries` CPI, slot 5 (`dest`) satisfies
`SplTokenSpecs.accCallerWritable s dest = true`. -/
theorem dest_writable_of_priv {s : SvmState} {zMem : UInt64 → UInt8}
    {inv : CpiInvocation} {buf : Ptr}
    {dex mkt auth mint vault dest tok : AccountView}
    (hPriv : cpiPrivilegesValid zMem inv = true)
    (hMp : inv.metasPtr = buf + 40) (hMl : inv.metasLen = 7)
    (hMetas : decodeCpiMetas zMem (buf + 40) 7 =
      expectedCpiMetasList (claimEntries dex mkt auth mint vault dest tok))
    (hInfos : inv.infos =
      expectedCpiInfosList { SvmState.empty with mem := zMem } (buf + 152)
        [dex, mkt, auth, mint, vault, dest, tok])
    (hPrivEq : inv.callerSlotPrivileges = s.callerSlotPrivileges)
    (hNd : ([dex, mkt, auth, mint, vault, dest, tok].map (fun a => memReadPubkey zMem a.keyPtr)).Nodup)
    (hAccZ : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → zMem x = s.mem x)
    (hMemD : WireAuto.CpiBufAuto.inAccMem dest 88) :
    SplTokenSpecs.accCallerWritable s dest = true := by
  have hNe {p q : Ptr} (h : memReadPubkey zMem p ≠ memReadPubkey zMem q) :
      memEq32 zMem p q = false := by
    cases heq : memEq32 zMem p q with
    | false => rfl
    | true => exact False.elim (h ((memEq32_iff_memReadPubkey zMem p q).mp heq))
  have hRefl (p : Ptr) : memEq32 zMem p p = true :=
    (memEq32_iff_memReadPubkey zMem p p).mpr rfl
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hNd
  obtain ⟨⟨_, _, _, _, n05, _⟩, ⟨_, _, _, n15, _⟩, ⟨_, _, n25, _⟩, ⟨_, n35, _⟩, ⟨n45, _⟩, _⟩ := hNd
  unfold cpiPrivilegesValid at hPriv
  rw [hMp, hMl] at hPriv
  have hAll : (decodeCpiMetas zMem (buf + 40) 7).all (fun m =>
      match inv.infos.find? (fun info => memEq32 zMem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        let (origSigner, origWritable) := cpiCallerPrivileges inv.callerSlotPrivileges zMem info
        (!m.isWritable || origWritable) &&
        (!m.isSigner || origSigner ||
          cpiSignedBySeeds zMem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) = true := by
    split at hPriv
    · cases hPriv
    · split at hPriv
      · cases hPriv
      · split at hPriv
        · next h70 => cases h70
        · exact hPriv
  rw [hMetas] at hAll
  have hElem := List.all_eq_true.mp hAll (expectedCpiMeta dest 1 0) (by
    simp [claimEntries, expectedCpiMetasList])
  simp only [hInfos, expectedCpiInfosList, expectedCpiMeta, List.find?_cons,
    show ∀ p a, (expectedCpiInfo { SvmState.empty with mem := zMem } p a).keyPtr = a.keyPtr from
      fun _ _ => rfl,
    hNe n05, hNe n15, hNe n25, hNe n35, hNe n45, hRefl dest.keyPtr,
    show ((1 : UInt8) != 0) = true from rfl, show ((0 : UInt8) != 0) = false from rfl,
    Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.and_true] at hElem
  have h72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 :=
    add_nat 72 rfl (by have := hMemD.2
                       omega)
  have h2 : (dest + ABI.accIsWritableOffset).toNat = dest.toNat + 2 :=
    add_nat 2 rfl (by have := hMemD.2
                      omega)
  have hSub2 : dest + ABI.accLamportsOffset - 70 = dest + ABI.accIsWritableOffset :=
    UInt64.toNat_inj.mp (by
      rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
        have : (70 : UInt64).toNat = 70 := rfl
        omega)), h72, h2]
      rfl)
  have hSnd : (cpiCallerPrivileges inv.callerSlotPrivileges zMem
      (expectedCpiInfo { SvmState.empty with mem := zMem }
        (buf + 152 + 56 + 56 + 56 + 56 + 56) dest)).2 =
      SplTokenSpecs.accCallerWritable s dest := by
    have hMemW : zMem (dest + ABI.accIsWritableOffset) = s.mem (dest + ABI.accIsWritableOffset) :=
      hAccZ _ (by
        have := hMemD.1
        omega)
    unfold cpiCallerPrivileges SplTokenSpecs.accCallerWritable expectedCpiInfo
    dsimp only
    rw [hPrivEq, hSub2, hMemW]
    cases s.callerSlotPrivileges (dest + ABI.accLamportsOffset)
    · cases s.callerSlotPrivileges dest.keyPtr
      · rfl
      · rfl
    · rfl
  exact hSnd.symm.trans hElem

end Percolator.Verify.TypedRewardLinkedCpiWriteback

#print axioms Percolator.Verify.TypedRewardLinkedCpiWriteback.commit_claim_writable_eq
#print axioms Percolator.Verify.TypedRewardLinkedCpiWriteback.dest_writable_of_priv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCpiWriteback."
