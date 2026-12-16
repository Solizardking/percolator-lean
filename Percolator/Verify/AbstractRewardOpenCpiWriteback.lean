import Percolator.Verify.AbstractRewardDbStartSkip
import Percolator.Verify.AbstractRewardOpenCoreVm

/-!
`CalleeLink` writeback helpers (`expectedInfos_congr`, `resolve_seven`, `hdr_slot_preserves`,
`data_slot_preserves`, `commitCpiCalleeWritableGo_preserves_eq`) for `cpiClaimReward`.
-/
namespace Percolator.Verify.AbstractRewardOpenCpiWriteback

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.AccountView
open Percolator Percolator.RewardModule Percolator.Core
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardDbStartSkip
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenCpiEq
open Percolator.Verify.AbstractRewardOpenKeySafe
open Percolator.Verify.AbstractRewardOpenCoreHelpers

private theorem memEq32_ne_false {m : UInt64 → UInt8} {p q : Ptr}
    (hne : memReadPubkey m p ≠ memReadPubkey m q) : memEq32 m p q = false := by
  cases h : memEq32 m p q with
  | false => rfl
  | true => exact False.elim (hne ((memEq32_iff_memReadPubkey m p q).mp h))

theorem resolve_seven {m : UInt64 → UInt8} {inv : CpiInvocation}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {buf : Ptr}
    (hMp : inv.metasPtr = buf + 40) (hMl : inv.metasLen = 7)
    (hMetas : decodeCpiMetas m (buf + 40) 7 =
      expectedCpiMetasList (claimEntries a0 a1 a2 a3 a4 a5 a6))
    (hInfos : inv.infos =
      expectedCpiInfosList { SvmState.empty with mem := m } (buf + 152) [a0, a1, a2, a3, a4, a5, a6])
    (hNd : ([a0, a1, a2, a3, a4, a5, a6].map (fun a => memReadPubkey m a.keyPtr)).Nodup) :
    resolveCpiInfos m inv = some inv.infos ∧
    (∀ k ∈ [2, 3, 6], ∀ hk : k < inv.infos.length,
      cpiMetaAllowsWrite m inv (inv.infos[k]'hk) = false) := by
  have hNdI : (inv.infos.map (cpiInfoKey m)).Nodup := by
    rw [hInfos]
    exact hNd
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hNd
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩,
    ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hNd
  have hNe {p q : Ptr} (h : memReadPubkey m p ≠ memReadPubkey m q) : memEq32 m p q = false :=
    memEq32_ne_false h
  have hNe' {p q : Ptr} (h : memReadPubkey m p ≠ memReadPubkey m q) : memEq32 m q p = false :=
    memEq32_ne_false h.symm
  constructor
  · unfold resolveCpiInfos
    rw [hMp, hMl, show (7 : UInt64).toNat = 7 from rfl, hMetas]
    have hKeys : (expectedCpiMetasList (claimEntries a0 a1 a2 a3 a4 a5 a6)).map (cpiMetaKey m) =
        inv.infos.map (cpiInfoKey m) := by
      rw [hInfos]
      rfl
    rw [hKeys]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey m) inv.infos hNdI
  · intro k hk hLt
    unfold cpiMetaAllowsWrite
    rw [hMp, hMl, show (7 : UInt64).toNat = 7 from rfl, hMetas]
    split
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · simp only [hInfos, claimEntries, expectedCpiMetasList, expectedCpiMeta,
          expectedCpiInfosList, expectedCpiInfo,
          List.getElem_cons_succ, List.getElem_cons_zero, List.any_cons, List.any_nil,
          hNe' n02, hNe' n12, hNe n24, hNe n25, Bool.and_false, Bool.or_false,
          show ((0 : UInt8) != 0) = false from rfl, Bool.false_and]
      · simp only [hInfos, claimEntries, expectedCpiMetasList, expectedCpiMeta,
          expectedCpiInfosList, expectedCpiInfo,
          List.getElem_cons_succ, List.getElem_cons_zero, List.any_cons, List.any_nil,
          hNe' n03, hNe' n13, hNe n34, hNe n35, Bool.and_false, Bool.or_false,
          show ((0 : UInt8) != 0) = false from rfl, Bool.false_and]
      · simp only [hInfos, claimEntries, expectedCpiMetasList, expectedCpiMeta,
          expectedCpiInfosList, expectedCpiInfo,
          List.getElem_cons_succ, List.getElem_cons_zero, List.any_cons, List.any_nil,
          hNe' n06, hNe' n16, hNe' n46, hNe' n56, Bool.and_false, Bool.or_false,
          show ((0 : UInt8) != 0) = false from rfl, Bool.false_and]

theorem hdr_slot_preserves {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo}
    {k : Nat} {v : AccountView} {x : UInt64}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    (hInfoOwn : (resolved[k]'hk).ownerPtr = v.ownerPtr)
    (hInfoLam : (resolved[k]'hk).lamportsPtr = v + ABI.accLamportsOffset)
    (hInfoDl : (resolved[k]'hk).dataLen = memReadU64 mem (v + 80))
    (hInfoPtr : (resolved[k]'hk).infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat)
    (hMemV : WireAuto.CpiBufAuto.inAccMem v 88)
    (hxLo : ACC_MEM_LO.toNat ≤ x.toNat)
    (hOwnC : ∀ i < 32, cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 40 + UInt64.ofNat i) =
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 40 + UInt64.ofNat i))
    (hLenC : ∀ i < 8, cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80 + UInt64.ofNat i) =
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80 + UInt64.ofNat i)) :
    (inSpanNat (resolved[k]'hk).ownerPtr 32 x →
      cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accOwnerOffset +
        UInt64.ofNat (x.toNat - (resolved[k]'hk).ownerPtr.toNat)) = mem x) ∧
    ¬ inSpanNat ((resolved[k]'hk).infoPtr + 16) 8 x ∧
    (inSpanNat ((resolved[k]'hk).lamportsPtr + 8) 8 x →
      cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset +
        UInt64.ofNat (x.toNat - ((resolved[k]'hk).lamportsPtr + 8).toNat)) = mem x) := by
  have hAccV : v.toNat + 88 < 2 ^ 64 := hMemV.2
  refine ⟨?_, ?_, ?_⟩
  · intro hIn
    have hOff : x.toNat - (resolved[k]'hk).ownerPtr.toNat < 32 := by
      unfold inSpanNat at hIn
      omega
    rw [show ABI.accOwnerOffset = 40 from rfl, hOwnC _ hOff, marshal_owner_byte hM hRes hk hNd hOff]
    congr 1
    apply UInt64.toNat_inj.mp
    have hO : (resolved[k]'hk).ownerPtr.toNat = v.toNat + 40 := by
      rw [hInfoOwn]
      exact add_nat_of 40 (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    unfold inSpanNat at hIn
    omega
  · intro hIn
    unfold inSpanNat at hIn
    have h16 : ((resolved[k]'hk).infoPtr + 16).toNat = (resolved[k]'hk).infoPtr.toNat + 16 :=
      add_nat_of 16 (by
        have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
        omega)
    omega
  · intro hIn
    have hOff : x.toNat - ((resolved[k]'hk).lamportsPtr + 8).toNat < 8 := by
      unfold inSpanNat at hIn
      omega
    have hLam8 : (resolved[k]'hk).lamportsPtr + 8 = v + 80 := by
      rw [hInfoLam, ABI.accLamportsOffset, u64_add_assoc]
      rfl
    rw [show ABI.accDataLenOffset = 80 from rfl, hLenC _ hOff,
      marshal_dataLen_byte hM hRes hk hNd (hLam8 ▸ hInfoDl) hOff]
    congr 1
    apply UInt64.toNat_inj.mp
    have h80 : ((resolved[k]'hk).lamportsPtr + 8).toNat = v.toNat + 80 := by
      rw [hLam8]
      exact add_nat_of 80 (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    unfold inSpanNat at hIn
    omega

theorem data_slot_preserves {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo}
    {k : Nat} {v : AccountView} {x : UInt64}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    (hInfoD : (resolved[k]'hk).dataPtr = v.dataPtr)
    (hInfoL : (resolved[k]'hk).dataLen = 165)
    (hMemV : WireAuto.CpiBufAuto.inAccMem v 88)
    (hIn : inSpanNat (resolved[k]'hk).dataPtr (resolved[k]'hk).dataLen.toNat x)
    (hNo64 : ¬ inSpanNat (v.dataPtr + 64) 8 x)
    (hC : ∀ i < 165, (i < 64 ∨ 72 ≤ i) →
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat i) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat i)) :
    cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) +
      UInt64.ofNat (x.toNat - (resolved[k]'hk).dataPtr.toNat)) = mem x := by
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hOffLt : x.toNat - (resolved[k]'hk).dataPtr.toNat < 165 := by
    unfold inSpanNat at hIn
    rw [hInfoL, h165] at hIn
    omega
  have hOut : x.toNat - (resolved[k]'hk).dataPtr.toNat < 64 ∨
      72 ≤ x.toNat - (resolved[k]'hk).dataPtr.toNat := by
    by_cases hMid : x.toNat - (resolved[k]'hk).dataPtr.toNat < 64 ∨
        72 ≤ x.toNat - (resolved[k]'hk).dataPtr.toNat
    · exact hMid
    · exfalso
      apply hNo64
      unfold inSpanNat at hIn ⊢
      rw [hInfoD, hInfoL, h165] at hIn
      rw [hInfoD] at hMid
      have h88 : v.dataPtr.toNat = v.toNat + 88 := add_nat_of 88 (by
        have := hMemV.2
        omega)
      have h64 : (v.dataPtr + 64).toNat = v.dataPtr.toNat + 64 := add_nat_of 64 (by
        have := x.toNat_lt
        omega)
      omega
  rw [hC _ hOffLt hOut, marshalCpiCalleeState_data_byte hM hRes hk hNd (by
    rw [hInfoL, h165]
    exact hOffLt)]
  congr 1
  apply UInt64.toNat_inj.mp
  unfold inSpanNat at hIn
  rw [hInfoL, h165] at hIn
  have hNw : (resolved[k]'hk).dataPtr.toNat + (x.toNat - (resolved[k]'hk).dataPtr.toNat) < 2 ^ 64 := by
    have := x.toNat_lt
    omega
  rw [u64_add_ofNat_toNat_noWrap hNw]
  omega

private theorem commitOneCpiAccount_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hCur : curMem x = origMem x)
    (hLam : cpiMetaAllowsWrite origMem inv info = true → ¬ inSpan info.lamportsPtr 8 x)
    (hOwn : cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.ownerPtr 32 x →
      cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) =
        origMem x)
    (hInfoLen : cpiMetaAllowsWrite origMem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (hLamLen : cpiMetaAllowsWrite origMem inv info = true → inSpanNat (info.lamportsPtr + 8) 8 x →
      cs'.mem (slotPtr + ABI.accDataLenOffset + UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) =
        origMem x)
    (hData : cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.dataPtr info.dataLen.toNat x →
      cs'.mem (AccountView.dataPtr slotPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat)) =
        origMem x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = origMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact hCur
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hStep :
        memPatchRange
          (memPatchRange
            (memPatchRange
              (memPatchRange curMem cs'.mem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32)
              cs'.mem (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8)
            cs'.mem (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8)
          cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat x = origMem x := by
      unfold memPatchRange
      split
      · exact hData hW ‹_›
      · split
        · exact hLamLen hW ‹_›
        · split
          · exact False.elim (hInfoLen hW ‹_›)
          · split
            · exact hOwn hW ‹_›
            · exact hCur
    split
    · rename_i hNW
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) (hLam hW)]
      exact hStep
    · exact hStep

theorem commitCpiCalleeWritableGo_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) (x : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8),
      curMem x = origMem x →
      (∀ (j : Nat) (hjI : j < infos.length) (hjS : j < specsTail.length),
        (specsTail[j]'hjS).isDup = false →
        let info := infos[j]'hjI
        let slotPtr := accPtr ACC_MEM_LO allSpecs (idx + j)
        (cpiMetaAllowsWrite origMem inv info = true → ¬ inSpan info.lamportsPtr 8 x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.ownerPtr 32 x →
          cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) =
            origMem x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat (info.lamportsPtr + 8) 8 x →
          cs'.mem (slotPtr + ABI.accDataLenOffset +
            UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) = origMem x) ∧
        (cpiMetaAllowsWrite origMem inv info = true → inSpanNat info.dataPtr info.dataLen.toNat x →
          cs'.mem (AccountView.dataPtr slotPtr + UInt64.ofNat (x.toNat - info.dataPtr.toNat)) =
            origMem x)) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem x = origMem x
  | _, [], _, curMem, hCur, _ => hCur
  | _, _ :: _, [], curMem, hCur, _ => hCur
  | idx, info :: restI, spec :: restS, curMem, hCur, hAll => by
    unfold commitCpiCalleeWritableGo
    have hNext : (if spec.isDup then curMem
        else commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs idx) info curMem) x =
        origMem x := by
      cases hD : spec.isDup with
      | true => exact hCur
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 := hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hD
        dsimp only [Nat.add_zero, List.getElem_cons_zero] at h0
        exact commitOneCpiAccount_preserves_eq origMem inv cs' (accPtr ACC_MEM_LO allSpecs idx)
          info curMem x hCur h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
    refine commitCpiCalleeWritableGo_preserves_eq origMem inv allSpecs cs' x
      (idx + 1) restI restS _ hNext fun j hjI hjS hNd => ?_
    have hj := hAll (j + 1) (Nat.succ_lt_succ hjI) (Nat.succ_lt_succ hjS) hNd
    simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using hj

end Percolator.Verify.AbstractRewardOpenCpiWriteback

#print axioms Percolator.Verify.AbstractRewardOpenCpiWriteback.resolve_seven
#print axioms Percolator.Verify.AbstractRewardOpenCpiWriteback.hdr_slot_preserves
#print axioms Percolator.Verify.AbstractRewardOpenCpiWriteback.commitCpiCalleeWritableGo_preserves_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenCpiWriteback."
