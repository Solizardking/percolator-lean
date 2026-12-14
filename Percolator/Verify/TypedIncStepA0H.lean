import Percolator.Verify.TypedIncDrainFrame

/-! # Helpers for Incentives Op `0` (`InitWithGenesisTargets`) Bound-15 Loop Preservation -/

namespace Percolator.Verify.TypedIncStepA0H

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

def Non144Preserved (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (s : SvmState) : Prop :=
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
  (∀ d, d < metas.length →
    s.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d)) ∧
  (∀ d (hd : d < metas.length),
    ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false →
    ∀ x, (slotOf c metas sg d).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg d).toNat + 88 →
      s.mem x = (serializeTx c metas sg ix pid).mem x) ∧
  (∀ j (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
    0 ≠ j → (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 144 →
    ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      s.mem x = (serializeTx c metas sg ix pid).mem x)

theorem nextCursor_of_nonDup_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} {i : Nat}
    (hB : AgaveTxBounds c metas sg ix) (hi : i < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hHdr : ∀ x, (slotOf c metas sg i).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg i).toNat + 88 →
      s.mem x = (serializeTx c metas sg ix pid).mem x) :
    AccountView.nextCursor (slotOf c metas sg i) s = .ok (slotOf c metas sg (i + 1)) s := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHi : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hMk : s.mem (slotOf c metas sg i) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg i) :=
    hHdr _ (Nat.le_refl _) (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL : (slotOf c metas sg i + ABI.accDataLenOffset).toNat = (slotOf c metas sg i).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hLen : s.readU64 (slotOf c metas sg i + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg i + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hHdr x (by omega) (by omega)
  have hV := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hNC0 := hV.nextCursor_at (k := i) ((txAccSpecs_length c metas sg).symm ▸ hi)
  have hSame : AccountView.nextCursor (slotOf c metas sg i) s =
      match AccountView.nextCursor (slotOf c metas sg i) (serializeTx c metas sg ix pid) with
      | .ok p _ => .ok p s
      | .err e _ => .err e s := by
    unfold AccountView.nextCursor rawLoadU8 rawLoadU64
    by_cases hC : ((serializeTx c metas sg ix pid).mem (slotOf c metas sg i) == ABI.nonDupMarker) = true
    · simp only [bind, pure, SolanaM.bind, SolanaM.pure, SvmState.readU8, hMk, hC, ↓reduceIte, hLen]
    · simp only [bind, pure, SolanaM.bind, SolanaM.pure, SvmState.readU8, hMk, hC, Bool.false_eq_true, ↓reduceIte]
  rw [hSame, hNC0]

theorem non144_step_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState} {k : Nat}
    (hB : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hKkind : k = 0 ∨ (c.acctOrEmpty (metas[k]'hk).key).data.size = 144)
    (hPre : Non144Preserved c metas sg ix pid s)
    (hSp : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (slotOf c metas sg k))
        (UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size) x →
      sPost.mem x = s.mem x) :
    Non144Preserved c metas sg ix pid sPost := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSmall := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSzK : (c.acctOrEmpty (metas[k]'hk).key).data.size =
      (UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  refine ⟨hSp, fun d hd => ?_, fun d hd hndd x hx1 hx2 => ?_, fun j hj hndj h0j hNe144 x hx => ?_⟩
  · have hd' : d < (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      exact hd
    have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
      rw [hv.accPtr_toNat (Nat.le_of_lt hd')]
      omega
    exact (hMem _ (by omega) (slot_marker_outside_data (pid := pid) hB hk hd hndk hSzK)).trans
      (hPre.2.1 d hd)
  · have hInfoD := serializeTx_slot_info c metas sg ix pid hB hd hndd
    have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := hInfoD.1
    exact (hMem x (by omega) (dataSpan_disj_slotHdr (pid := pid) hB hk hd hndk hndd hSzK hx1 hx2)).trans
      (hPre.2.2.1 d hd hndd x hx1 hx2)
  · have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
    have hkj : k ≠ j := fun e => by
      subst e
      rcases hKkind with rfl | h144
      · exact h0j rfl
      · exact hNe144 h144
    exact (hMem x (slotBody_ge_stackHi hInfoJ.1 hx)
      (dataSpan_disj_slotBody (pid := pid) hB hk hj hkj hndk hndj hSzK hx)).trans
      (hPre.2.2.2 j hj hndj h0j hNe144 x hx)

private theorem initGenesisDone_pres {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState} {idx wSum : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (h0 : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 208)
    (hPre : Non144Preserved c metas sg ix pid s)
    (hOk : initGenesisDone (slotOf c metas sg 0) idx wSum s = .ok () sPost) :
    Non144Preserved c metas sg ix pid sPost := by
  unfold initGenesisDone at hOk
  svm_symexec hOk
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0 hnd0
  have hHi0' : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have : IncentiveConfig.size.toNat = 208 := rfl
    omega
  have hSp : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    have := hPre.1
    omega
  refine non144_step_data hB h0 hnd0 (Or.inl rfl) hPre hSp fun x hx hOut => by
    have h208 : UInt64.ofNat (c.acctOrEmpty (metas[0]'h0).key).data.size = IncentiveConfig.size := by
      rw [hSz0]
      rfl
    rw [h208] at hOut
    refine hframe.mem x fun hBad => hBad.elim (by
      have := hPre.1
      omega) fun hW => ?_
    rcases hW with w | w
    all_goals exact hOut (field_wspan_in_data hHi0 (by decide) w)

private theorem initGenesisTarget_pres {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState} {progId ixE idx maxT wSum newS : UInt64}
    {k : Nat} (hB : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hSpLo : 112 ≤ s.stackSp.toNat) (hPre : Non144Preserved c metas sg ix pid s)
    (hOk : initGenesisTarget (slotOf c metas sg 0) (slotOf c metas sg k) progId ixE idx maxT wSum s =
      .ok newS sPost) :
    ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false ∧
    s.stackSp.toNat - 112 ≤ sPost.stackSp.toNat ∧
    Non144Preserved c metas sg ix pid sPost := by
  unfold initGenesisTarget checkSized checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  · have hMkEq : (serializeTx c metas sg ix pid).mem (slotOf c metas sg k) = 0xFF :=
      (hPre.2.1 k hk).symm.trans hreq
    have hndk := nonDup_of_mem_marker (pid := pid) hB hk hMkEq
    have hHdrK := hPre.2.2.1 k hk hndk
    have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
    have hHiK0 : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLK : (slotOf c metas sg k + ABI.accDataLenOffset).toNat = (slotOf c metas sg k).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hRdK : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
        IncentiveTarget.size := by
      rw [← readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdrK x (by omega) (by omega)]
      exact hreq_3
    have hSzK : (c.acctOrEmpty (metas[k]'hk).key).data.size = 144 := slot_size_of_read hB hk hndk hRdK
    have hHiK : (slotOf c metas sg k).toNat + 88 + IncentiveTarget.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have : IncentiveTarget.size.toNat = 144 := rfl
      omega
    have hSpGe : s.stackSp.toNat - 112 ≤ sPost.stackSp.toNat := hstack.1
    have hSp : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := hstack.2
      have := hPre.1
      omega
    refine ⟨hndk, hSpGe, non144_step_data hB hk hndk (Or.inr hSzK) hPre hSp fun x hx hOut => by
      have h144 : UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size = IncentiveTarget.size := by
        rw [hSzK]
        rfl
      rw [h144] at hOut
      refine hframe.mem x fun hBad => hBad.elim (by
        have := hPre.1
        omega) fun hW => ?_
      rcases hW with ((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w
      all_goals exact hOut (field_wspan_in_data hHiK (by decide) w)⟩
  · exact ⟨by omega, hPre.1⟩

private theorem initGenesisStep_pres {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState}
    {progId ixB count maxT wSum : UInt64} (idx : UInt64)
    {next : AccountView → UInt64 → UInt64 → SolanaM Unit}
    (hB : AgaveTxBounds c metas sg ix) (h0 : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 208)
    (hIdx : idx.toNat < 15)
    (hNext : ∀ {s1 : SvmState} {w1 : UInt64}, (15 - (idx + 1).toNat) * 112 ≤ s1.stackSp.toNat →
      Non144Preserved c metas sg ix pid s1 →
      next (slotOf c metas sg (3 + (idx + 1).toNat)) (idx + 1) w1 s1 = .ok () sPost →
      Non144Preserved c metas sg ix pid sPost)
    (hSpLo : (15 - idx.toNat) * 112 ≤ s.stackSp.toNat)
    (hPre : Non144Preserved c metas sg ix pid s)
    (hOk : initGenesisStep (UInt64.ofNat metas.length) (slotOf c metas sg 0) progId ixB
      (slotOf c metas sg (3 + idx.toNat)) idx count maxT wSum next s = .ok () sPost) :
    Non144Preserved c metas sg ix pid sPost := by
  unfold initGenesisStep at hOk
  split at hOk
  · obtain ⟨⟨⟩, sR, hReq, hOk1⟩ := (bind_ok_iff ..).mp hOk
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hCond
      cases hReq
      have hGe : UInt64.ofNat metas.length ≥ idx + 4 := by
        simpa using hCond
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hIdx4 : (idx + 4).toNat = idx.toNat + 4 := u64_add_toNat_noWrap (by omega)
      have hKlt : 3 + idx.toNat < metas.length := by
        have := metas_len_ge hB rfl hGe (m := idx.toNat + 4) (by omega)
        omega
      obtain ⟨newS, sMid, hT, hOk2⟩ := (bind_ok_iff ..).mp hOk1
      obtain ⟨hndk, hSpMid, hMid⟩ := initGenesisTarget_pres hB hKlt (by omega) hPre hT
      split at hOk2
      · obtain ⟨nxt, sN, hNC, hOk3⟩ := (bind_ok_iff ..).mp hOk2
        have hEqN := (nextCursor_of_nonDup_hdr hB hKlt hndk (hMid.2.2.1 _ hKlt hndk)).symm.trans hNC
        cases hEqN
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hIdxN : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
        have hIdx1 : 3 + (idx + 1).toNat = 3 + idx.toNat + 1 := by omega
        rw [← hIdx1] at hOk3
        exact hNext (by omega) hMid hOk3
      · exact initGenesisDone_pres hB h0 hnd0 hSz0 hMid hOk2
    · cases hReq
  · exact initGenesisDone_pres hB h0 hnd0 hSz0 hPre hOk

theorem initGenesisBound15_pres {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s sPost : SvmState} {progId ixB count maxT : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (h0 : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 208)
    (hSpLo : 1680 ≤ s.stackSp.toNat)
    (hPre : Non144Preserved c metas sg ix pid s)
    (hOk : initGenesisBound15 (UInt64.ofNat metas.length) (slotOf c metas sg 0) progId ixB
      (slotOf c metas sg 3) count maxT s = .ok () sPost) :
    Non144Preserved c metas sg ix pid sPost := by
  unfold initGenesisBound15 at hOk
  have h15 : ∀ {s1 : SvmState} {w1 : UInt64}, (15 - (14 + 1 : UInt64).toNat) * 112 ≤ s1.stackSp.toNat →
      Non144Preserved c metas sg ix pid s1 →
      initGenesisDone (slotOf c metas sg 0) (14 + 1) w1 s1 = .ok () sPost →
      Non144Preserved c metas sg ix pid sPost := fun _ hP hD =>
    initGenesisDone_pres hB h0 hnd0 hSz0 hP hD
  exact initGenesisStep_pres 0 hB h0 hnd0 hSz0 (by decide) (fun hS1 h1 hOk1 =>
    initGenesisStep_pres 1 hB h0 hnd0 hSz0 (by decide) (fun hS2 h2 hOk2 =>
    initGenesisStep_pres 2 hB h0 hnd0 hSz0 (by decide) (fun hS3 h3 hOk3 =>
    initGenesisStep_pres 3 hB h0 hnd0 hSz0 (by decide) (fun hS4 h4 hOk4 =>
    initGenesisStep_pres 4 hB h0 hnd0 hSz0 (by decide) (fun hS5 h5 hOk5 =>
    initGenesisStep_pres 5 hB h0 hnd0 hSz0 (by decide) (fun hS6 h6 hOk6 =>
    initGenesisStep_pres 6 hB h0 hnd0 hSz0 (by decide) (fun hS7 h7 hOk7 =>
    initGenesisStep_pres 7 hB h0 hnd0 hSz0 (by decide) (fun hS8 h8 hOk8 =>
    initGenesisStep_pres 8 hB h0 hnd0 hSz0 (by decide) (fun hS9 h9 hOk9 =>
    initGenesisStep_pres 9 hB h0 hnd0 hSz0 (by decide) (fun hS10 h10 hOk10 =>
    initGenesisStep_pres 10 hB h0 hnd0 hSz0 (by decide) (fun hS11 h11 hOk11 =>
    initGenesisStep_pres 11 hB h0 hnd0 hSz0 (by decide) (fun hS12 h12 hOk12 =>
    initGenesisStep_pres 12 hB h0 hnd0 hSz0 (by decide) (fun hS13 h13 hOk13 =>
    initGenesisStep_pres 13 hB h0 hnd0 hSz0 (by decide) (fun hS14 h14 hOk14 =>
    initGenesisStep_pres 14 hB h0 hnd0 hSz0 (by decide) h15 hS14 h14 hOk14)
    hS13 h13 hOk13) hS12 h12 hOk12) hS11 h11 hOk11) hS10 h10 hOk10) hS9 h9 hOk9)
    hS8 h8 hOk8) hS7 h7 hOk7) hS6 h6 hOk6) hS5 h5 hOk5) hS4 h4 hOk4) hS3 h3 hOk3)
    hS2 h2 hOk2) hS1 h1 hOk1) hSpLo hPre hOk

end Percolator.Verify.TypedIncStepA0H

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepA0H."
