import Percolator.Verify.TypedLiqPrefix
import Percolator.Verify.TypedLiqMode1Headline
import Percolator.Verify.TypedAuthenticCorePoolHelpers
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.Hygiene

/-!
Header-span disjointness, `defaultCpiHandler` SPL transfer header preservation, and `mode1Rest`
write-footprint frame for compiled `Core.dispatch` Op 12 (`mode = 1`) (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqMode1Exact Percolator.Verify.TypedLiqMode1Headline
open Percolator.Verify.TypedLiqMode1Helpers2 Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers

/-- Dup-marker (`+0`), owner (`+40..+72`), and dataLen (`+80..+88`) header bytes of slot `k`. -/
def hdrSpan (specs : List SerializedAccSpec) (k : Nat) (x : Ptr) : Prop :=
  inSpan (accPtr ACC_MEM_LO specs k) 1 x ∨
  inSpan (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset) 32 x ∨
  inSpan (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) 8 x

theorem hdrSpan_ge_accLo {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {k : Nat} (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false)
    {x : Ptr} (hx : hdrSpan specs k x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  have hbK := nonDup_slot_bounds hv hk hNdK
  dsimp only at hbK
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  rcases hx with h0 | hO | hL
  · unfold inSpan at h0
    omega
  · unfold inSpan at hO
    rw [u64_add_toNat_noWrap (by omega), h40] at hO
    omega
  · unfold inSpan at hL
    rw [u64_add_toNat_noWrap (by omega), h80] at hL
    omega

theorem hdrSpan_not_in_data {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {j k : Nat} (hj : j < specs.length) (hk : k < specs.length)
    (hNdJ : (specs[j]'hj).isDup = false) (hNdK : (specs[k]'hk).isDup = false)
    {off sz : UInt64} (hSz : off.toNat + sz.toNat ≤ (specs[j]'hj).dataLen.toNat + 10240)
    {x : Ptr} (hx : hdrSpan specs k x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) sz x := by
  have hbJ := nonDup_slot_bounds hv hj hNdJ
  have hbK := nonDup_slot_bounds hv hk hNdK
  dsimp only at hbJ hbK
  rw [hbJ.2.2.1] at hbJ
  rw [hbK.2.2.1] at hbK
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hMpi : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hDJ : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat =
      (accPtr ACC_MEM_LO specs j).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hDJO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off).toNat =
      (accPtr ACC_MEM_LO specs j).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDJ]
  have hxB : (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO specs k).toNat + 88 := by
    rcases hx with h0 | hO | hL
    · unfold inSpan at h0
      change _ ≤ _ ∧ _ < _ + (1 : Nat) at h0
      omega
    · unfold inSpan at hO
      rw [u64_add_toNat_noWrap (by omega), h40] at hO
      change _ ≤ _ ∧ _ < _ + (32 : Nat) at hO
      omega
    · unfold inSpan at hL
      rw [u64_add_toNat_noWrap (by omega), h80] at hL
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hL
      omega
  intro hIn
  unfold inSpan at hIn
  rw [hDJO] at hIn
  by_cases hEq : j = k
  · subst hEq
    omega
  · rcases slot_disj_other hv hj hk hEq with h1 | h2
    · omega
    · omega

theorem hdrSpan_not_in_lamports {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {j k : Nat} (hj : j < specs.length) (hk : k < specs.length)
    (hNdJ : (specs[j]'hj).isDup = false) (hNdK : (specs[k]'hk).isDup = false)
    {x : Ptr} (hx : hdrSpan specs k x) :
    ¬ inSpan (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) 8 x := by
  have hbJ := nonDup_slot_bounds hv hj hNdJ
  have hbK := nonDup_slot_bounds hv hk hNdK
  dsimp only at hbJ hbK
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  intro hIn
  unfold inSpan at hIn
  rw [u64_add_toNat_noWrap (by omega), h72] at hIn
  change _ ≤ _ ∧ _ < _ + (8 : Nat) at hIn
  by_cases hEq : j = k
  · subst hEq
    rcases hx with h0 | hO | hL
    · unfold inSpan at h0
      change _ ≤ _ ∧ _ < _ + (1 : Nat) at h0
      omega
    · unfold inSpan at hO
      rw [u64_add_toNat_noWrap (by omega), h40] at hO
      change _ ≤ _ ∧ _ < _ + (32 : Nat) at hO
      omega
    · unfold inSpan at hL
      rw [u64_add_toNat_noWrap (by omega), h80] at hL
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hL
      omega
  · have hxB : (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO specs k).toNat + 88 := by
      rcases hx with h0 | hO | hL
      · unfold inSpan at h0
        change _ ≤ _ ∧ _ < _ + (1 : Nat) at h0
        omega
      · unfold inSpan at hO
        rw [u64_add_toNat_noWrap (by omega), h40] at hO
        change _ ≤ _ ∧ _ < _ + (32 : Nat) at hO
        omega
      · unfold inSpan at hL
        rw [u64_add_toNat_noWrap (by omega), h80] at hL
        change _ ≤ _ ∧ _ < _ + (8 : Nat) at hL
        omega
    rcases slot_disj_other hv hj hk hEq with h1 | h2
    · omega
    · omega

theorem hdrSpan_not_in_pflFoot {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {jD jM jP k : Nat} (hjD : jD < specs.length) (hjM : jM < specs.length)
    (hjP : jP < specs.length) (hk : k < specs.length)
    (hNdD : (specs[jD]'hjD).isDup = false) (hNdM : (specs[jM]'hjM).isDup = false)
    (hNdP : (specs[jP]'hjP).isDup = false) (hNdK : (specs[k]'hk).isDup = false)
    (hSzD : Dex.size.toNat ≤ (specs[jD]'hjD).dataLen.toNat)
    (hSzM : Market.size.toNat ≤ (specs[jM]'hjM).dataLen.toNat)
    (hSzP : PflOff.size.toNat ≤ (specs[jP]'hjP).dataLen.toNat)
    (pf : PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)))
    {x : Ptr} (hx : hdrSpan specs k x) :
    ¬ PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)) x := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rintro (hD | hM | hP)
  · have h := hdrSpan_not_in_data hv hjD hk hNdD hNdK (off := 0) (sz := Dex.size) (by omega) hx
    rw [u64_add_0] at h
    exact h (inFieldSpans_inSpan pf.vd (by decide) hD)
  · have h := hdrSpan_not_in_data hv hjM hk hNdM hNdK (off := 0) (sz := Market.size) (by omega) hx
    rw [u64_add_0] at h
    exact h (inFieldSpans_inSpan pf.vm (by decide) hM)
  · have h := hdrSpan_not_in_data hv hjP hk hNdP hNdK (off := 0) (sz := PflOff.size) (by omega) hx
    rw [u64_add_0] at h
    exact h hP

theorem pframe_of_slots {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {jD jM jP : Nat} (hjD : jD < specs.length) (hjM : jM < specs.length) (hjP : jP < specs.length)
    (hNdD : (specs[jD]'hjD).isDup = false) (hNdM : (specs[jM]'hjM).isDup = false)
    (hNdP : (specs[jP]'hjP).isDup = false)
    (hNeDM : jD ≠ jM) (hNeDP : jD ≠ jP) (hNeMP : jM ≠ jP)
    (hSzD : Dex.size.toNat ≤ (specs[jD]'hjD).dataLen.toNat)
    (hSzM : Market.size.toNat ≤ (specs[jM]'hjM).dataLen.toNat)
    (hSzP : PflOff.size.toNat ≤ (specs[jP]'hjP).dataLen.toNat) :
    PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs jD))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jM))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)) := by
  have hSV {j : Nat} (hj : j < specs.length) (hNd : (specs[j]'hj).isDup = false)
      {sz : UInt64} (hSz : sz.toNat ≤ (specs[j]'hj).dataLen.toNat) :
      SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sz := by
    have hb := nonDup_slot_bounds hv hj hNd
    dsimp only at hb
    rw [hb.2.2.1] at hb
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    exact ⟨by omega, by omega⟩
  have hDisj {i j : Nat} (hi : i < specs.length) (hj : j < specs.length)
      (hNdI : (specs[i]'hi).isDup = false) (hNdJ : (specs[j]'hj).isDup = false)
      (hNe : i ≠ j) {sI sJ : UInt64}
      (hSI : sI.toNat ≤ (specs[i]'hi).dataLen.toNat)
      (hSJ : sJ.toNat ≤ (specs[j]'hj).dataLen.toNat) :
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sI
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sJ := by
    have hbI := nonDup_slot_bounds hv hi hNdI
    have hbJ := nonDup_slot_bounds hv hj hNdJ
    dsimp only at hbI hbJ
    rw [hbI.2.2.1] at hbI
    rw [hbJ.2.2.1] at hbJ
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hDI : (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)).toNat =
        (accPtr ACC_MEM_LO specs i).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    have hDJ : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    unfold spansDisjoint
    rw [hDI, hDJ]
    rcases slot_disj_other hv hi hj hNe with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact ⟨hSV hjD hNdD hSzD, hSV hjM hNdM hSzM, hSV hjP hNdP hSzP,
    hDisj hjD hjM hNdD hNdM hNeDM hSzD hSzM,
    hDisj hjD hjP hNdD hNdP hNeDP hSzD hSzP,
    hDisj hjM hjP hNdM hNdP hNeMP hSzM hSzP⟩

theorem mode1Rest_frame {dex mkt victim keeper : AccountView} {side : UInt8}
    {rawClose curSlot mid freshCtx slotIdx oiSide : UInt64} {sFee sPost : SvmState}
    (fr : Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr keeper))
    (hiV : slotIdx.toNat < 8) (hRoom : StackRoom sFee 600)
    (hRun : mode1Rest dex mkt victim keeper side rawClose curSlot mid freshCtx slotIdx oiSide sFee =
      .ok () sPost) :
    MemStackOr sFee sPost (fun x =>
      PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) x ∨
      PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr keeper) x) := by
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  let k := AccountView.dataPtr keeper
  unfold mode1Rest at hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨liqSlot, sAlloc, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hiK, _, _, _, _, hKMemA, hKSpA, _, _, _⟩ := findOrAllocLegSlot_equity fr.pfK hAlloc
  have hF1 : MemStackOr sFee sAlloc (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    fun x hx => hKMemA x fun hw => hx (Or.inr (Or.inr (Or.inr (Or.inr hw))))
  replace hRun := SvmPeel.bind_loadU8_ok hRun
  obtain ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨kSf, sKSet, hKSet, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmAlloc : StackRoom sAlloc 600 := StackRoom.of_sp_eq hRoom hKSpA
  obtain ⟨_, _, hKSetAb, _, _, _, _, _⟩ :=
    settleAndRefreshLeg_equity fr.pfK hiK (hRmAlloc.mono (by omega)) hKSet
  have hKSfZero : kSf = 0 := by
    by_cases hz : kSf = 0
    · exact hz
    · exact Bool.noConfusion (hKSetAb hz)
  subst hKSfZero
  obtain ⟨_, hKSetSp⟩ := settle_keeps fr.pfK hiK curSlot false (hRmAlloc.mono (by omega)) hKSet
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m k liqSlot false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxK, _⟩, _⟩ :=
    settleAndRefreshLeg_spec fr.pfK hiK curSlot false sAlloc sKSet 0 rfl rfl rfl rfl
      (hRmAlloc.mono (by omega)) hSF hRW hKSet
  have hF2 : MemStackOr sAlloc sKSet (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    MemStackOr.weaken (fun _ hw => Or.inr (wall_pflFoot fr.pfK hiK hw)) ctxK.w
  obtain ⟨_, sKCred, hKCred, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmKSet : StackRoom sKSet 544 := hKSetSp.room_after (hRmAlloc.mono (by omega))
  have hF3 : MemStackOr sKSet sKCred (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    MemStackOr.weaken (fun _ hw => Or.inr hw)
      (creditLegRaw_preserves_inv fr.pfK hiK sKSet sKCred (hRmKSet.mono (by omega)) hKCred).2.2.2
  have hCredSp : StackStep sKSet sKCred 40 :=
    creditLegRaw_stack fr.pfK hiK sKSet sKCred (hRmKSet.mono (by omega)) hKCred
  obtain ⟨_, sIm, hIm, hDebitFree⟩ := (bind_ok_iff ..).mp hRun
  have hRmCred : StackRoom sKCred 504 := hCredSp.room_after (hRmKSet.mono (by omega))
  obtain ⟨hImMem, hImSp⟩ := requirePortfolioIm_stack k freshCtx curSlot (hRmCred.mono (by omega)) hIm
  have hF4 : MemStackOr sKCred sIm (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    MemStackOr.weaken (fun _ h => h.elim) hImMem
  unfold debitFreeK at hDebitFree
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDebitFree
  have hRmIm : StackRoom sIm 184 := hImSp.room_after (hRmCred.mono (by omega))
  have hF5 : MemStackOr sIm sDeb (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    MemStackOr.weaken (fun _ hw => Or.inl hw)
      (debitLegRaw_preserves_inv fr.pfV hiV sIm sDeb (hRmIm.mono (by omega)) hDeb).2.2.2
  have hFreeW := (freeLegIfEmpty_spec fr.pfV slotIdx hiV sDeb sPost hFree).1
  have hF6 : MemStackOr sDeb sPost (fun x => PflFoot d m v x ∨ PflFoot d m k x) :=
    MemStackOr.weaken (fun x hw => by
      rcases hw with ⟨_, hg, hIn⟩
      have hLeg : inSpan (legPtrAt v slotIdx) Leg.size x := by
        have hg' := List.mem_singleton.mp hg
        subst hg'
        simpa [inFieldSpan] using hIn
      exact Or.inl (Or.inr (Or.inr (Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hiV
        ((legLayout_ptr v slotIdx).symm ▸ hLeg))))) hFreeW
  exact hF1.trans_same (hF2.trans_same (hF3.trans_same (hF4.trans_same (hF5.trans_same hF6))))

#print axioms hdrSpan_not_in_pflFoot
#print axioms mode1Rest_frame

end Percolator.Verify.TypedVaultLpTakeoverLiqAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqAux."
