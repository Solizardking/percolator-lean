import Percolator.Verify.TypedGovDrainFrame

/-!
# Escrow Tail Transitions for `CastVote` (4), `CloseVoteEscrow` (7), `CloseVoteRecord` (8)

Proves exact `EscrowTail` and `unlockSlot` transitions for:
* Op `4` (`CastVote`): either `EscrowTail slotJ` is unchanged, or `ownerKey ∈ signers`, `dataLen = 88`,
  and `unlockSlot` becomes `max(unlockSlot, prop.votingEndSlot)` for a live proposal `prop`.
* Op `7` (`CloseVoteEscrow`): either `EscrowTail slotJ` is unchanged, or `ownerKey ∈ signers`,
  `dataLen = 88`, and `unlockSlot` becomes `0`.
* Op `8` (`CloseVoteRecord`): `EscrowTail slotJ` is unchanged.
-/

namespace Percolator.Verify.TypedGovOpTailB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame

theorem slot_len_eq_of_data_only {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88)
    {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) sPost)
    (hNoLen : ∀ x, (slotOf c metas sg j).toNat + 80 ≤ x.toNat →
      x.toNat < (slotOf c metas sg j).toNat + 88 → ¬ P x) :
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 := by
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNW : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hSame := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix pid)
    (a := slotOf c metas sg j + ABI.accDataLenOffset) (by omega) fun x hx => by
      rcases hx with ⟨hx1, hx2⟩
      exact hFr.mem x fun hBad => hBad.elim (by
        rw [hSp]
        omega) (hNoLen x (by omega) (by omega))
  exact hSame.trans (hInfoJ.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSzJ))

theorem op7_closeEscrow_step_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCloseVoteEscrow ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧
      sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot = 0) := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteEscrow checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hkey hs₂ hs₃ hframe hOk
  have ha1 : owner = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSpPre : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hDmk : ∀ d, d < metas.length →
      s₃.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d) := by
    intro d hd
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
    have hDle : d ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
      rw [hv.accPtr_toNat hDle]
      omega
    refine hframe.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
    have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size (slotOf c metas sg d) := by
      rcases hW with w | w
      all_goals exact field_wspan_in_data hHi0 (by decide) w
    exact slot_marker_outside_data (pid := cfg.govProg) hB h0lt hd hnd0 hSz0 hIn
  have hFinish : ∀ d (hd : d < metas.length),
      drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) s₃ = .ok () sPost →
      (∀ x, EscrowTail (slotOf c metas sg j) x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
      (ownerKey ∈ sg ∧
        sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
        (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot = 0) := by
    intro d hd hDr
    by_cases h0j : 0 = j
    · subst h0j
      right
      have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
      have hOwnerKey : (metas[1]'h1lt).key = ownerKey := by
        have hEsc := (escrow_slot_magic hB hE hj hkj hndj).2.2
        have hEo : (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 0))).owner = ownerKey := by
          rw [hEsc]
          exact hE.owner
        exact hInfo1.2.2.2.1.symm.trans (hkey.symm.trans hEo)
      have hSig : ownerKey ∈ sg := hOwnerKey ▸ hInfo1.2.2.2.2.2.2.2.1.mp hreq_7
      have hDrEq := drain_preserves_self_len_unlock hB hE hd hj hkj hndj hSpPre (hDmk d hd) hDr
      have hLenPre : s₃.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
        refine slot_len_eq_of_data_only hB hj hndj (hkj.symm ▸ hE.size) hframe fun x hx1 hx2 hW => ?_
        have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := by
          rcases hW with w | w
          all_goals exact field_wspan_in_data hHi0 (by decide) w
        have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
        unfold inSpan at hIn
        rw [hPD0] at hIn
        omega
      have hUlPre : (VoteEscrow.read s₃ (AccountView.dataPtr (slotOf c metas sg 0))).unlockSlot = 0 := by
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
        have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
        have h88 : VoteEscrow.size.toNat = 88 := rfl
        have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size :=
          ⟨by omega, by omega⟩
        have hs3' : VoteEscrow.set_unlockSlot (AccountView.dataPtr (slotOf c metas sg 0)) 0 s₂ = .ok () s₃ := by
          simpa [VoteEscrow.set_unlockSlot] using hs₃
        simpa using congrArg VoteEscrow.unlockSlot (VoteEscrow.set_unlockSlot_read _ 0 hSp0 hs3')
      exact ⟨hSig, hDrEq.1.trans hLenPre, hDrEq.2.trans hUlPre⟩
    · left
      intro x hx
      have hMid := escrow_slot_tail_eq_of_frame hB hE hj hndj hframe (fun y hy hW => by
        rcases hW with w | w
        all_goals exact field_wspan_disj_tail hB hE h0lt hj h0j hkj hnd0 hndj hSz0 (by decide) hy w) x hx
      have h88 : VoteEscrow.size.toNat = 88 := rfl
      exact (drain_preserves_tail_of_ne hB hE h0lt hd hj h0j hkj hnd0 hndj (by omega) hSpPre
        (hDmk d hd) hDr x hx).trans hMid
  unfold resolveDrainDest at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · exact hFinish 2 h2lt hOk
  · exact hFinish 1 h1lt hOk

theorem op8_closeVoteRec_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCloseVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteRecord checkRec checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  have hClose : ∀ {sPre : SvmState} (n : UInt64) (a0 prop voter dest : AccountView)
      (ixS : LeanSVM.ByteSlice) (pidPtr : Ptr),
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) =
        .ok (n, a0, ixS, pidPtr) (serializeTx c metas sg ix cfg.govProg) →
      n ≥ 4 →
      AccountView.nextCursor a0 (serializeTx c metas sg ix cfg.govProg) =
        .ok prop (serializeTx c metas sg ix cfg.govProg) →
      AccountView.nextCursor prop (serializeTx c metas sg ix cfg.govProg) =
        .ok voter (serializeTx c metas sg ix cfg.govProg) →
      AccountView.nextCursor voter (serializeTx c metas sg ix cfg.govProg) =
        .ok dest (serializeTx c metas sg ix cfg.govProg) →
      (serializeTx c metas sg ix cfg.govProg).readU8 a0 = ABI.nonDupMarker →
      (serializeTx c metas sg ix cfg.govProg).readU64 (a0 + ABI.accDataLenOffset) = VoteRecord.size →
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      SymExec.SymFrame (SymExec.WSpan (AccountView.dataPtr a0 + VoteRecord.votedOff) 1)
        (serializeTx c metas sg ix cfg.govProg) sPre →
      (resolveDrainDest voter dest 2 GErr.aliased >>= fun target =>
        drainClosedAccount a0 target) sPre = .ok () sPost →
      ∀ x, EscrowTail (slotOf c metas sg j) x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
    intro sPre n a0 prop voter dest ixS pidPtr hp hn4 hc0 hc1 hc2 hmk0 hlen0 hSpP hFrP hRun
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
    subst ha0
    have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hn4 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0
    subst ha1
    have ha2 : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1
    subst ha2
    have ha3 : dest = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hc2
    subst ha3
    have hnd0 := nonDup_of_mem_marker hB h0lt hmk0
    have hSz0 := slot_size_of_read hB h0lt hnd0 hlen0
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
    have h80 : VoteRecord.size.toNat = 80 := rfl
    have h0ne : 0 ≠ j := by
      intro hEq
      subst hEq
      omega
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + VoteRecord.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    have hDmk : ∀ d, d < metas.length →
        sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d) := by
      intro d hd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
      have hDle : d ≤ (txAccSpecs c metas sg).length := by
        rw [txAccSpecs_length]
        omega
      have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
        rw [hv.accPtr_toNat hDle]
        omega
      refine hFrP.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
      exact slot_marker_outside_data (pid := cfg.govProg) hB h0lt hd hnd0 hSz0
        (field_wspan_in_data hHi0 (by decide) hW)
    have hTailMid : ∀ x, EscrowTail (slotOf c metas sg j) x →
        sPre.mem x = (serializeTx c metas sg ix cfg.govProg).mem x :=
      escrow_slot_tail_eq_of_frame hB hE hj hndj hFrP fun x hx hW =>
        field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx hW
    unfold resolveDrainDest at hRun
    simp only [bind_assoc] at hRun
    svm_symexec +split hRun
    · intro x hx
      exact (drain_preserves_tail_of_ne hB hE h0lt h3lt hj h0ne hkj hnd0 hndj (by omega) hSpP
        (hDmk 3 h3lt) hRun x hx).trans (hTailMid x hx)
    · intro x hx
      exact (drain_preserves_tail_of_ne hB hE h0lt h2lt hj h0ne hkj hnd0 hndj (by omega) hSpP
        (hDmk 2 h2lt) hRun x hx).trans (hTailMid x hx)
  svm_symexec +split hOk
  all_goals try exact hLo
  all_goals try exact hHi
  · exact hClose v.1 v.2.1 prop voter dest v.2.2.1 v.2.2.2 hparse hreq hcursor hcursor_1 hcursor_2
      hreq_1 hreq_3 (by
        have := hstack.2
        omega) hframe hOk
  · exact hClose v.1 v.2.1 prop voter dest v.2.2.1 v.2.2.2 hparse hreq hcursor hcursor_1 hcursor_2
      hreq_1 hreq_3 (by
        have := hstack.2
        omega) hframe hOk
  · exact hClose v.1 v.2.1 prop voter dest v.2.2.1 v.2.2.2 hparse hreq hcursor hcursor_1 hcursor_2
      hreq_1 hreq_3 (by
        have := hstack.2
        omega) hframe hOk

end Percolator.Verify.TypedGovOpTailB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailB."
