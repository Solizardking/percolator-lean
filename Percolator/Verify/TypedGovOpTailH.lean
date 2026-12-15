import Percolator.Verify.TypedGovOpTailG

/-!
# `AllocVoteRecord` (Op 6) Escrow Tail Preservation

Proves that the full compiled `handleAllocVoteRecord` (prefix + conditional `systemTransfer` +
`systemAllocateWithSeeds` + `systemAssignWithSeeds`) leaves `EscrowTail slotJ` byte-for-byte
unchanged for any live governance-owned escrow at non-duplicate slot `j`.
-/

namespace Percolator.Verify.TypedGovOpTailH

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovOpTailD
open Percolator.Verify.TypedGovOpTailE Percolator.Verify.TypedGovOpTailF
open Percolator.Verify.TypedGovOpTailG

private theorem lamports_in_slotFull {a : Ptr} {sz : Nat} {x : Ptr}
    (hHi : a.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hIn : inSpan (a + ABI.accLamportsOffset) 8 x) : inSlotFull a sz x := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hIn
  rw [u64_add_toNat_noWrap (by omega), h72] at hIn
  exact ⟨by omega, by omega⟩

theorem op6_allocVoteRecord_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleAllocVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  obtain ⟨⟨payer, voteRec, sysProg, progId, lamports, seedBuf⟩, mid, hPre, hTail⟩ :=
    (bind_ok_iff ..).mp hOk
  have hPreOrig := hPre
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovCpiDisjoint.gov_dispatch_cpi_exhaustive ACC_MEM_LO).2.2.2.2.2.2.2.2.2.2.1 hPreOrig
  have hLo : 616 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocVotePrefix allocPrefix AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  cases hret
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hTail
  have ha1 : voteRec = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) id
  have hMidSpLo : 512 ≤ mid.stackSp.toNat := by
    have := hstack.1
    have hBig : 616 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    exact (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hsysProg
  have hMidJLen : mid.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 := by
    have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
    have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
    have hL80 : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    exact (slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans
      (escrow_slot_magic hB hE hj hkj hndj).1
  let seedBuf := (serializeTx c metas sg ix cfg.govProg).stackSp - 104
  have hPostTransfer : ∃ s1,
      s1.cpiHandler = defaultCpiHandler ∧
      312 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      accKey s1 (slotOf c metas sg 2) = systemProgId ∧
      s1.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (∀ x, EscrowTail (slotOf c metas sg j) x → s1.mem x = mid.mem x) ∧
      (Token2022.systemAllocateWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
          VoteRecord.size (seedBuf + 8) 4 >>= fun _ =>
        Token2022.systemAssignWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
          v.2.2.snd (seedBuf + 8) 4) s1 = .ok () sPost := by
    unfold allocTail at hTail
    dsimp only at hTail
    by_cases hLam : (serializeTx c metas sg ix cfg.govProg).readU64 (v.2.2.fst.ptr + 1) > 0
    · simp only [hLam, ↓reduceIte] at hTail
      obtain ⟨_, s1, hTr, hRest⟩ := (bind_ok_iff ..).mp hTail
      have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
      have hHi1 : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
      have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
      have hD01 : spansDisjoint (slotOf c metas sg 0 + ABI.accLamportsOffset) 8
          (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 := by
        have hD : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 1).toNat ∨
          (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hL0 : (slotOf c metas sg 0 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 0).toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        have hL1 : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 := by
          rw [u64_add_toNat_noWrap (by omega), h72]
        unfold spansDisjoint
        rw [hL0, hL1]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      have hKey01 : accKey mid (slotOf c metas sg 0) ≠ accKey mid (slotOf c metas sg 1) := by
        have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
        have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hK0 : (AccountView.keyPtr (slotOf c metas sg 0)).toNat = (slotOf c metas sg 0).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hK1 : (AccountView.keyPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hEq0 : accKey mid (slotOf c metas sg 0) = (metas[0]'h0lt).key :=
          (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hInfo0.2.2.2.1
        have hEq1 : accKey mid (slotOf c metas sg 1) = (metas[1]'h1lt).key :=
          (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hInfo1.2.2.2.1
        rw [hEq0, hEq1]
        exact txAccSpecs_nonDup_key_ne c metas sg h0lt h1lt (by decide) hnd0 hnd1
      have hTrOk := systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg)
        hMidHand (by omega) hMidSpHi hInfo2.1 (by omega) hMidSys
        hInfo0.1 (by omega) hInfo1.1 (by omega) hD01 hKey01 hTr
      have hFr1 := hTrOk.2.2.2.2.2.2.2.2.2.2.2
      have hTail1 : ∀ x, EscrowTail (slotOf c metas sg j) x → s1.mem x = mid.mem x := fun x hx =>
        hFr1 x fun hBad => hBad.elim (by
          have := escrowTail_ge_stackHi hInfoJ.1 hx
          omega) fun hL => hL.elim
            (nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h0lt hj hnd0 hndj
              (hkj.symm ▸ hE.size) (by decide) hx)
            (nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h1lt hj hnd1 hndj
              (hkj.symm ▸ hE.size) (by decide) hx)
      have h200 : (200 : UInt64).toNat = 200 := rfl
      refine ⟨s1, hTrOk.2.1.trans hMidHand, ?_, ?_, ?_, ?_, hTail1, hRest⟩
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
        have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
        exact (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hFr1 x fun hBad =>
          hBad.elim (by omega) fun hL => by
            have hIn2 : inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
              ⟨by omega, by omega⟩
            exact hL.elim
              (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h0lt h2lt (by decide) hnd0 hnd2
                hIn2 (lamports_in_slotFull hHi0 hIn))
              (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
                hIn2 (lamports_in_slotFull hHi1 hIn))).trans hMidSys
      · have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
        have hL80 : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
          have : ABI.accDataLenOffset.toNat = 80 := rfl
          rw [u64_add_toNat_noWrap (by omega), this]
        exact (slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hTail1 x ⟨by omega, by omega⟩).trans hMidJLen
    · simp only [hLam, ↓reduceIte] at hTail
      exact ⟨mid, hMidHand, by omega, hMidSpHi, hMidSys, hMidJLen, fun _ _ => rfl, hTail⟩
  obtain ⟨s1, hH1, hLo1, hHi1, hSys1, hLen1, hTail1, hRest⟩ := hPostTransfer
  obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hH2, ⟨hLo2, hHi2⟩, hSys2, hTail2⟩ :=
    allocWithSeeds_preserves_tail hB hE hj hkj hndj hLen3 hnd1 hnd2 hH1 (by omega) hHi1 hSys1 hLen1 hAlloc
  have hTail3 := assignWithSeeds_preserves_tail hB hE hj hkj hndj hLen3 hnd1 hnd2 hH2 (by omega) hHi2
    hSys2 hAssign
  intro x hx
  exact (hTail3 x hx).trans ((hTail2 x hx).trans ((hTail1 x hx).trans (hMidAbv x (escrowTail_ge_stackHi hInfoJ.1 hx))))

end Percolator.Verify.TypedGovOpTailH

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailH."
