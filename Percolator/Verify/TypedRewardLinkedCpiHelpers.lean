import Percolator.Verify.TypedRewardDbStartSkip
import Percolator.Verify.TypedRewardLinkedDefs
import Percolator.Verify.TypedRewardLinkedCommitFrame

/-!
Helper lemmas lifting `CalleeLink` resolution (`resolve_seven`), header preservation
(`hdr_slot_preserves`), and token-data preservation (`data_slot_preserves`) for the 7-account
`cpiClaimReward` CPI.
-/
namespace Percolator.Verify.TypedRewardLinkedCpiHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.AccountView
open Percolator Percolator.RewardModule Percolator.Core
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbStartSkip
open Percolator.Verify.TypedRewardLinkedCoreHelpers
open Percolator.Verify.TypedRewardLinkedCommitFrame

private theorem memEq32_ne_false {m : UInt64 → UInt8} {p q : Ptr}
    (hne : memReadPubkey m p ≠ memReadPubkey m q) : memEq32 m p q = false := by
  cases h : memEq32 m p q with
  | false => rfl
  | true => exact False.elim (hne ((memEq32_iff_memReadPubkey m p q).mp h))

/-- When the 7 `cpiClaimReward` accounts have pairwise distinct keys, Agave key resolution
returns `inv.infos` in exact order and slots `2, 3, 6` (`rewAuth`, `quoteMint`, `quoteTokProg`)
are read-only. -/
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

theorem expectedInfos_congr (s1 s2 : SvmState) (p : Ptr) (vs : List AccountView)
    (hMem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hMems : ∀ a ∈ vs, WireAuto.CpiBufAuto.inAccMem a 88) :
    expectedCpiInfosList s1 p vs = expectedCpiInfosList s2 p vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons a rest ih =>
    have ⟨ha1, ha2⟩ := hMems a List.mem_cons_self
    have h1 : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := add_nat 1 rfl (by omega)
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := add_nat 2 rfl (by omega)
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := add_nat 80 rfl (by omega)
    have hDl : s1.readU64 (a + ABI.accDataLenOffset) = s2.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        hMem x (by
          unfold inSpanNat at hx
          omega)
    have hSig : s1.mem (a + ABI.accIsSignerOffset) = s2.mem (a + ABI.accIsSignerOffset) :=
      hMem _ (by omega)
    have hWrt : s1.mem (a + ABI.accIsWritableOffset) = s2.mem (a + ABI.accIsWritableOffset) :=
      hMem _ (by omega)
    simp only [expectedCpiInfosList, expectedCpiInfo, hDl, hSig, hWrt]
    congr 1
    exact ih (p + 56) fun b hb => hMems b (List.mem_cons_of_mem a hb)

/-- Preserves `owner`, avoids stack `infoPtr + 16`, and preserves `dataLen` during writeback. -/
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
      exact add_nat 40 rfl (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    unfold inSpanNat at hIn
    omega
  · intro hIn
    unfold inSpanNat at hIn
    have h16 : ((resolved[k]'hk).infoPtr + 16).toNat = (resolved[k]'hk).infoPtr.toNat + 16 :=
      add_nat 16 rfl (by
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
      exact add_nat 80 rfl (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    unfold inSpanNat at hIn
    omega

/-- Preserves token account data outside `[64, 72)` during writeback. -/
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
      have h88 : v.dataPtr.toNat = v.toNat + 88 := add_nat 88 rfl (by
        have := hMemV.2
        omega)
      have h64 : (v.dataPtr + 64).toNat = v.dataPtr.toNat + 64 := add_nat 64 rfl (by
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

end Percolator.Verify.TypedRewardLinkedCpiHelpers

#print axioms Percolator.Verify.TypedRewardLinkedCpiHelpers.resolve_seven
#print axioms Percolator.Verify.TypedRewardLinkedCpiHelpers.hdr_slot_preserves
#print axioms Percolator.Verify.TypedRewardLinkedCpiHelpers.data_slot_preserves
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCpiHelpers."
