import Percolator.Verify.AbstractGovOpTailG
/-! Compiled `AllocVoteRecord` (op 6: optional `systemTransfer`, allocate, assign) preserves every live escrow tail. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailH
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs Percolator GovernanceModule
open AbstractGovUnlockLayout TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB
open AbstractGovOpTailC TypedGovSplTailHelpers AbstractGovOpTailD AbstractGovOpTailE AbstractGovOpTailF
open AbstractGovOpTailG
private theorem lamports_in_slotFull {a : Ptr} {sz : Nat} {x : Ptr} (hHi : a.toNat + 88 + sz + 10240 < 2 ^ 64)
    (hIn : inSpan (a + ABI.accLamportsOffset) 8 x) : inSlotFull a sz x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 :=
    u64_add_toNat_noWrap (show a.toNat + 72 < 2 ^ 64 by omega)
  unfold inSpan at hIn
  exact ⟨by omega, show x.toNat < a.toNat + (88 + sz + 10240) by omega⟩
/-- Op 6 leaves the tail of a live escrow at non-dup slot `j` unchanged. -/
theorem op6_allocVoteRecord_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleAllocVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  obtain ⟨⟨payer, voteRec, sysProg, progId, lamports, seedBuf⟩, mid, hPre, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hMidHand : mid.cpiHandler = defaultCpiHandler := cpiHandlerFree_preserves_cpiHandler
    (TypedGovCpiDisjoint.gov_dispatch_cpi_exhaustive ACC_MEM_LO).2.2.2.2.2.2.2.2.2.2.1 hPre
  have hLo : 616 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := show 616 ≤ STACK_MEM_HI.toNat by decide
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
  obtain ⟨hSt0, hLo0, hHi0⟩ := govSlot_bounds hB h0lt hnd0
  obtain ⟨hSt1, hLo1, hHi1⟩ := govSlot_bounds hB h1lt hnd1
  obtain ⟨hSt2, hLo2, hHi2⟩ := govSlot_bounds hB h2lt hnd2
  obtain ⟨hStJ, hLoJ, hHiJ⟩ := govSlot_bounds hB hj hndj
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSp0 : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) id
  have hS1 := hstack.1
  have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hstack.2 hHi
  have hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId :=
    (govKey_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hsysProg
  have hMidJLen : mid.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 :=
    (govLen_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans (escrow_slot_magic hB hE hj hkj hndj).1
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
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h200 : (200 : UInt64).toNat = 200 := rfl
      have hL : ∀ a : Ptr, a.toNat + 88 < 2 ^ 64 → (a + ABI.accLamportsOffset).toNat = a.toNat + 72 :=
        fun a h => u64_add_toNat_noWrap (show a.toNat + 72 < 2 ^ 64 by omega)
      have hD01 : spansDisjoint (slotOf c metas sg 0 + ABI.accLamportsOffset) 8
          (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 := by
        have hD : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size + 10240 ≤
            (slotOf c metas sg 1).toNat ∨ (slotOf c metas sg 1).toNat + 88 +
              (c.acctOrEmpty (metas[1]'h1lt).key).data.size + 10240 ≤ (slotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
        unfold spansDisjoint
        rw [hL _ (by omega), hL _ (by omega)]
        omega
      have hKey : ∀ k (hk : k < metas.length)
          (hnd : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false),
          accKey mid (slotOf c metas sg k) = (metas[k]'hk).key := fun k hk hnd =>
        (govKey_agree (by
          have := (govSlot_bounds hB hk hnd).2.2
          omega) fun x h1 h2 => hMidAbv x (Nat.le_trans (govSlot_bounds hB hk hnd).1 (by omega))).trans
          (serializeTx_slot_info c metas sg ix cfg.govProg hB hk hnd).2.2.2.1
      have hKey01 : accKey mid (slotOf c metas sg 0) ≠ accKey mid (slotOf c metas sg 1) := by
        rw [hKey 0 h0lt hnd0, hKey 1 h1lt hnd1]
        exact txAccSpecs_nonDup_key_ne c metas sg h0lt h1lt (by decide) hnd0 hnd1
      have hTrOk := systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg)
        hMidHand (by omega) hMidSpHi hLo2 (by omega) hMidSys hLo0 (by omega) hLo1 (by omega) hD01 hKey01 hTr
      have hFr1 := hTrOk.2.2.2.2.2.2.2.2.2.2.2
      have hTail1 : ∀ x, EscrowTail (slotOf c metas sg j) x → s1.mem x = mid.mem x := fun x hx =>
        hFr1 x fun hBad => hBad.elim (by
          have := escrowTail_ge_stackHi hLoJ hx
          omega) fun hL => hL.elim
            (nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h0lt hj hnd0 hndj
              (hkj.symm ▸ hE.size) (by decide) hx)
            (nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h1lt hj hnd1 hndj
              (hkj.symm ▸ hE.size) (by decide) hx)
      have hSp1 : s1.stackSp.toNat = mid.stackSp.toNat - (200 : UInt64).toNat := by
        rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
      refine ⟨s1, hTrOk.2.1.trans hMidHand, by omega, by omega, ?_,
        (govLen_agree (by omega) fun x h1 h2 => hTail1 x ⟨h1, by omega⟩).trans hMidJLen, hTail1, hRest⟩
      exact (govKey_agree (by omega) fun x h1 h2 => hFr1 x fun hBad => hBad.elim (by omega) fun hL => by
        have hIn2 : inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact hL.elim
          (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h0lt h2lt (by decide) hnd0 hnd2
            hIn2 (lamports_in_slotFull hHi0 hIn))
          (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
            hIn2 (lamports_in_slotFull hHi1 hIn))).trans hMidSys
    · simp only [hLam, ↓reduceIte] at hTail
      exact ⟨mid, hMidHand, by omega, hMidSpHi, hMidSys, hMidJLen, fun _ _ => rfl, hTail⟩
  obtain ⟨s1, hH1, hLo1', hHi1', hSys1, hLen1, hTail1, hRest⟩ := hPostTransfer
  obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hH2, ⟨hLo2', hHi2'⟩, hSys2, hTail2⟩ :=
    allocWithSeeds_preserves_tail hB hE hj hkj hndj hLen3 hnd1 hnd2 hH1 (by omega) hHi1' hSys1 hLen1 hAlloc
  have hTail3 := assignWithSeeds_preserves_tail hB hE hj hkj hndj hLen3 hnd1 hnd2 hH2 (by omega) hHi2' hSys2 hAssign
  exact fun x hx => (hTail3 x hx).trans ((hTail2 x hx).trans ((hTail1 x hx).trans
    (hMidAbv x (escrowTail_ge_stackHi hLoJ hx))))
end Percolator.Verify.AbstractGovOpTailH
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailH."
