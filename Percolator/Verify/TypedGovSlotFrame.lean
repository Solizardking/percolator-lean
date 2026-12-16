import Percolator.Verify.TypedGovSafetyDefs

/-!
# General `SlotBody` Frame Helpers (`SymFrame` and `drainClosedAccount`)

Polymorphic preservation lemmas over arbitrary `pid : Pubkey`, slot index `j`, and account size `sz`:
1. `field_wspan_disj_slotBody`: field writes inside slot `i ≠ j` miss `SlotBody (slotOf j) szJ`.
2. `slotBody_eq_of_frame`: any `SymFrame` disjoint from `SlotBody` preserves it byte-for-byte.
3. `lamports_disj_slotBody`: lamports writes on any slot miss `SlotBody`.
4. `drainClosed_preserves_slotBody`: `drainClosedAccount acc dest` preserves `SlotBody` of every
   slot `j ≠ accSlot` (even when `dest = slotOf j`).
-/

namespace Percolator.Verify.TypedGovSlotFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs

theorem field_wspan_disj_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {szI off : UInt64} {w : Nat}
    (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = szI.toNat)
    (hFit : off.toNat + w ≤ szI.toNat)
    {x : Ptr} (hx : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (hW : SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg i) + off) w x) : False := by
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHiI : (slotOf c metas sg i).toNat + 88 + szI.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzI ▸ hInfoI.2.1
  have hInI := field_wspan_in_data hHiI hFit hW
  have hPDi := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  have hFullI : inSlotFull (slotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
    unfold inSpan at hInI
    rw [hPDi] at hInI
    unfold inSlotFull inSpanNat
    omega
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hne hndi hndj
    (slotBody_sub_inSlotFull hx) hFullI

theorem slotBody_eq_of_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {P : Ptr → Prop} (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) sPost)
    (hDisj : ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ P x) :
    ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x := by
  intro x hx
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hSt := slotBody_ge_stackHi hInfo.1 hx
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  exact hFr.mem x fun hBad => hBad.elim (by
    rw [hSp]
    omega) (hDisj x hx)

theorem lamports_disj_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr} (hx : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (hL : inSpan (slotOf c metas sg i + ABI.accLamportsOffset) 8 x) : False := by
  by_cases hEq : i = j
  · subst hEq
    exact hx.2.2 hL
  · have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
    have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hL
    rw [u64_add_toNat_noWrap (by omega), h72] at hL
    have hIn : inSlotFull (slotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
      ⟨by omega, by omega⟩
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hEq hndi hndj
      (slotBody_sub_inSlotFull hx) hIn

private theorem wspan_lamports_to_inSpan {a x : Ptr} {sz : Nat}
    (hHi : a.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hW : SymExec.WSpan (a + ABI.accLamportsOffset) 8 x) :
    inSpan (a + ABI.accLamportsOffset) 8 x := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hW
  unfold inSpan
  rw [hL] at hW ⊢
  by_cases hGe : a.toNat + 72 ≤ x.toNat
  · have h1 : x.toNat + (2 ^ 64 - (a.toNat + 72)) = 2 ^ 64 + (x.toNat - (a.toNat + 72)) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hW
    omega

theorem drainClosed_preserves_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d j : Nat} (ha : a < metas.length) (hd : d < metas.length) (hj : j < metas.length)
    (hnda : ((txAccSpecs c metas sg)[a]'((txAccSpecs_length c metas sg).symm ▸ ha)).isDup = false)
    (hndd : ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hNe : a ≠ j) (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDr : drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = sPre.mem x := by
  have hInfoA := serializeTx_slot_info c metas sg ix pid hB ha hnda
  have hInfoD := serializeTx_slot_info c metas sg ix pid hB hd hndd
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  unfold drainClosedAccount AccountView.requireNonDup AccountView.setLamports at hDr
  simp only [bind_assoc] at hDr
  svm_symexec hDr
  intro x hx
  have hSt := slotBody_ge_stackHi hInfoJ.1 hx
  refine hframe.mem x fun hBad => hBad.elim (by omega) fun hW => ?_
  have hHiA : (slotOf c metas sg a).toNat + 88 + (c.acctOrEmpty (metas[a]'ha).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoA.2.1
  have hHiD : (slotOf c metas sg d).toNat + 88 + (c.acctOrEmpty (metas[d]'hd).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoD.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDa := dataPtr_toNat_of_lt (a := slotOf c metas sg a) (by omega)
  rcases hW with (wD | wA) | wM
  · exact lamports_disj_slotBody (pid := pid) hB hd hj hndd hndj hx (wspan_lamports_to_inSpan hHiD wD)
  · exact lamports_disj_slotBody (pid := pid) hB ha hj hnda hndj hx (wspan_lamports_to_inSpan hHiA wA)
  · unfold SymExec.WSpan at wM
    rw [u64_add_0, hPDa] at wM
    have hXlt := x.toNat_lt
    have hInA : inSlotFull (slotOf c metas sg a) (c.acctOrEmpty (metas[a]'ha).key).data.size x := by
      by_cases hGe : (slotOf c metas sg a).toNat + 88 ≤ x.toNat
      · have h1 : x.toNat + (2 ^ 64 - ((slotOf c metas sg a).toNat + 88)) =
            2 ^ 64 + (x.toNat - ((slotOf c metas sg a).toNat + 88)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at wM
        exact ⟨by omega, by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at wM
        omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB ha hj hNe hnda hndj
      (slotBody_sub_inSlotFull hx) hInA

theorem drainClosed_nonDup_dest {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d : Nat} (hd : d < metas.length)
    (hDmk : sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false := by
  unfold drainClosedAccount AccountView.requireNonDup at hDr
  simp only [bind_assoc] at hDr
  svm_symexec hDr
  have hMk : (serializeTx c metas sg ix pid).readU8 (slotOf c metas sg d) = ABI.nonDupMarker := by
    simpa [SvmState.readU8, hDmk] using hreq
  exact nonDup_of_mem_marker hB hd hMk

theorem drainClosed_self_dead {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d : Nat} (ha : a < metas.length) (hd : d < metas.length)
    (hnda : ((txAccSpecs c metas sg)[a]'((txAccSpecs_length c metas sg).symm ▸ ha)).isDup = false)
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDmk : sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    sPost.readU64 (slotOf c metas sg a + ABI.accDataLenOffset) =
      sPre.readU64 (slotOf c metas sg a + ABI.accDataLenOffset) ∧
    sPost.readU32 (AccountView.dataPtr (slotOf c metas sg a)) = DEAD_MAGIC := by
  have hndd := drainClosed_nonDup_dest hB hd hDmk hDr
  have hInfoA := serializeTx_slot_info c metas sg ix pid hB ha hnda
  have hInfoD := serializeTx_slot_info c metas sg ix pid hB hd hndd
  have hLoA : ACC_MEM_LO.toNat ≤ (slotOf c metas sg a).toNat := hInfoA.1
  have hHiA : (slotOf c metas sg a).toNat + 88 + (c.acctOrEmpty (metas[a]'ha).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoA.2.1
  have hHiD : (slotOf c metas sg d).toNat + 88 + (c.acctOrEmpty (metas[d]'hd).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoD.2.1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPDa := dataPtr_toNat_of_lt (a := slotOf c metas sg a) (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLenNW : (slotOf c metas sg a + ABI.accDataLenOffset).toNat = (slotOf c metas sg a).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  unfold drainClosedAccount AccountView.requireNonDup AccountView.setLamports at hDr
  simp only [bind_assoc] at hDr
  svm_symexec hDr
  refine ⟨?_, ?_⟩
  · refine slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hframe.mem x fun hBad =>
      hBad.elim (by omega) fun hW => ?_
    have hBodyA : SlotBody (slotOf c metas sg a) (c.acctOrEmpty (metas[a]'ha).key).data.size x := by
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have hL : (slotOf c metas sg a + ABI.accLamportsOffset).toNat = (slotOf c metas sg a).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      refine ⟨by omega, by omega, fun hIn => ?_⟩
      unfold inSpan at hIn
      rw [hL] at hIn
      omega
    rcases hW with (wD | wA) | wM
    · exact lamports_disj_slotBody (pid := pid) hB hd ha hndd hnda hBodyA (wspan_lamports_to_inSpan hHiD wD)
    · exact lamports_disj_slotBody (pid := pid) hB ha ha hnda hnda hBodyA (wspan_lamports_to_inSpan hHiA wA)
    · unfold SymExec.WSpan at wM
      rw [u64_add_0, hPDa] at wM
      have hXlt := x.toNat_lt
      rw [Nat.mod_eq_of_lt (by omega)] at wM
      omega
  · rw [hsPre₃, u64_add_0]
    exact readU32_writeU32_same sPre₂ (AccountView.dataPtr (slotOf c metas sg a)) DEAD_MAGIC

end Percolator.Verify.TypedGovSlotFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSlotFrame."
