import Percolator.Verify.TypedIncDrainFrame

/-! # Incentives Safety Step for Op `7` (`CloseAppliedProposal`) -/

namespace Percolator.Verify.TypedIncStepA2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

private theorem wspan_to_inSpan {a x : Ptr} {w : Nat} (hNW : a.toNat + w < 2 ^ 64)
    (hW : SymExec.WSpan a w x) : inSpan a (UInt64.ofNat w) x := by
  have hwN : (UInt64.ofNat w).toNat = w := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hW
  have hSub := UInt64.toNat_sub x a
  unfold inSpan
  omega

theorem op7_closeApplied_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  have hFinish : ∀ {sPre : SvmState} (n : UInt64) (a0 prop applied dest : AccountView)
      (ixS : LeanSVM.ByteSlice) (pidPtr : Ptr),
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) =
        .ok (n, a0, ixS, pidPtr) (serializeTx c metas sg ix cfg.incProg) →
      n ≥ 4 →
      AccountView.nextCursor a0 (serializeTx c metas sg ix cfg.incProg) =
        .ok prop (serializeTx c metas sg ix cfg.incProg) →
      AccountView.nextCursor prop (serializeTx c metas sg ix cfg.incProg) =
        .ok applied (serializeTx c metas sg ix cfg.incProg) →
      AccountView.nextCursor applied (serializeTx c metas sg ix cfg.incProg) =
        .ok dest (serializeTx c metas sg ix cfg.incProg) →
      (serializeTx c metas sg ix cfg.incProg).readU8 applied = ABI.nonDupMarker →
      (serializeTx c metas sg ix cfg.incProg).readU64 (applied + ABI.accDataLenOffset) = AppliedProposal.size →
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      SymExec.SymFrame (SymExec.WSpan (AccountView.dataPtr applied + AppliedProposal.appliedOff) 1)
        (serializeTx c metas sg ix cfg.incProg) sPre →
      IncentivesModule.drainClosedAccount applied dest sPre = .ok () sPost →
      let c' := commitTx c metas sg sPost
      IncCfgLive cfg c' ∧
      splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
      IncPoolsSafe cfg c' ∧
      (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
      (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
      IncPoolFrozen cfg c c' := by
    intro sPre n a0 prop applied dest ixS pidPtr hp hn4 hc0 hc1 hc2 hmk2 hlen2 hSpP hFrP hDr
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
    subst ha0
    have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hn4 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have ha1 := nextCursor_eq_slot hB h0lt hc0
    subst ha1
    have ha2 := nextCursor_eq_slot hB h1lt hc1
    subst ha2
    have ha3 := nextCursor_eq_slot hB h2lt hc2
    subst ha3
    have hnd2 := nonDup_of_mem_marker hB h2lt hmk2
    have hSz2 := slot_size_of_read hB h2lt hnd2 hlen2
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
    have hHi2' : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + AppliedProposal.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have : AppliedProposal.size.toNat = 80 := rfl
      omega
    have hMk3 : sPre.mem (slotOf c metas sg 3) =
        (serializeTx c metas sg ix cfg.incProg).mem (slotOf c metas sg 3) := by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have h3le : 3 ≤ (txAccSpecs c metas sg).length := by
        rw [txAccSpecs_length]
        omega
      have hLo3 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 3).toNat := by
        rw [hv.accPtr_toNat h3le]
        omega
      have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
      exact hFrP.mem _ fun hBad => hBad.elim (by
        rw [hSp0]
        omega) fun hW =>
        TypedGovDrainFrame.slot_marker_outside_data (pid := cfg.incProg) hB h2lt h3lt hnd2 hSz2
          (field_wspan_in_data hHi2 (by decide) hW)
    have hnd3 := incDrainClosed_nonDup_dest (pid := cfg.incProg) hB h3lt hMk3 hDr
    have hSameOf : ∀ k, (metas[2]'h2lt).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h2k =>
      commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj => fun x hx => by
        have hne : 2 ≠ j := fun e => h2k (by simp only [e, hkj])
        have hMid := slotBody_eq_of_frame hB hj hndj hFrP
          (fun y hy hW => field_wspan_disj_slotBody (pid := cfg.incProg) hB h2lt hj hne hnd2 hndj hSz2
            (by decide) hy hW) x (hkj ▸ hx)
        exact (incDrainClosed_preserves_slotBody (pid := cfg.incProg) hB h2lt h3lt hj hnd2 hnd3 hndj hne
          hSpP hDr x (hkj ▸ hx)).trans hMid
    have hC' := hSameOf cfg.cfgKey fun e => by
      have := e ▸ hSz2
      rw [hC.cfgSize] at this
      cases this
    have hM' := hSameOf cfg.mintKey fun e => by
      have := e ▸ hSz2
      rw [hC.mintSize] at this
      cases this
    have hLen2P : sPost.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) = 80 := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL2 : (slotOf c metas sg 2 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 2).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hDrG := incDrainClosed_to_gov hDr
      unfold GovernanceModule.drainClosedAccount at hDrG
      svm_symexec hDrG
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
      have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
      have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
      have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
      have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
      have hAg : sPost.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) =
          (serializeTx c metas sg ix cfg.incProg).readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          have hM1 : sPost.mem x = sPre.mem x := hframe.mem x fun hBad => hBad.elim (by omega) fun hW => by
            rcases hW with (w | w) | w
            · have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have hO3 : (slotOf c metas sg 3 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 3).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by omega), h72]
              have hIn := wspan_to_inSpan (w := 8) (by
                dsimp only [slotOf] at hO3 ⊢
                omega) w
              exact lamports_disj_slotBody (pid := cfg.incProg) hB h3lt h2lt hnd3 hnd2
                (x := x) ⟨by omega, by omega, fun hL => by
                  have hO2 : (slotOf c metas sg 2 + ABI.accLamportsOffset).toNat =
                      (slotOf c metas sg 2).toNat + 72 := by
                    rw [u64_add_toNat_noWrap (by omega), h72]
                  unfold inSpan at hL
                  omega⟩ hIn
            · have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have hO : (slotOf c metas sg 2 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 2).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by omega), h72]
              have hIn := wspan_to_inSpan (w := 8) (by
                dsimp only [slotOf] at hO ⊢
                omega) w
              have h8o : (UInt64.ofNat 8).toNat = 8 := rfl
              dsimp only [slotOf] at hx hL2 hO hIn
              unfold inSpan at hIn
              omega
            · rw [u64_add_0] at w
              have hIn := wspan_to_inSpan (w := 4) (by
                dsimp only [slotOf] at hPD2 ⊢
                have : AppliedProposal.size.toNat = 80 := rfl
                omega) w
              have h4o : (UInt64.ofNat 4).toNat = 4 := rfl
              dsimp only [slotOf] at hx hL2 hPD2 hIn
              unfold inSpan at hIn
              omega
          have hM2 : sPre.mem x = (serializeTx c metas sg ix cfg.incProg).mem x :=
            hFrP.mem x fun hBad => hBad.elim (by
              rw [hSp0]
              omega) fun hW => by
              have hIn := field_wspan_in_data hHi2 (by decide) hW
              unfold inSpan at hIn
              rw [hPD2] at hIn
              omega
          exact hM1.trans hM2
      exact hAg.trans hlen2
    have hSz2Post : ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data.size = 80 := by
      rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have h80 : AppliedProposal.size.toNat = 80 := rfl
        simpa [Chain.acctOrEmpty, hEq, h80] using hSz2
      · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
        subst hj2
        unfold Chain.acctOrEmpty
        rw [hSlot]
        dsimp only
        dsimp only [slotOf] at hLen2P
        rw [readChainAcctFromSlot_size, hLen2P]
        rfl
    refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hC'.1 hC'.2
        (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2, by
        unfold splMintSupply
        rw [hM'.2], fun k hL => ?_, fun k => ?_, fun k hk => ?_, fun k hL => ?_⟩
    · have h2k : (metas[2]'h2lt).key ≠ k := fun e => by
        subst e
        have h104 := hL.size
        omega
      have hEq := hSameOf k h2k
      have hL0 := incPoolLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
        unfold incPoolRecord
        rw [hEq.2]
      rw [hR]
      exact hPS k hL0
    · by_cases h2k : (metas[2]'h2lt).key = k
      · subst h2k
        have h80 : AppliedProposal.size.toNat = 80 := rfl
        have hPre0 : livePoolMinted cfg c (metas[2]'h2lt).key = 0 := by
          simp only [livePoolMinted]
          split
          · rename_i hBad
            have h104 := hBad.2.1
            omega
          · rfl
        have hPost0 : livePoolMinted cfg (commitTx c metas sg sPost) (metas[2]'h2lt).key = 0 := by
          simp only [livePoolMinted]
          split
          · rename_i hBad
            have h104 := hBad.2.1
            omega
          · rfl
        rw [hPre0, hPost0]
      · have hEq := hSameOf k h2k
        have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
          unfold incPoolRecord
          rw [hEq.2]
        simp only [livePoolMinted, hEq.1, hEq.2, hR]
    · have h2k : (metas[2]'h2lt).key ≠ k := fun e => by
        subst e
        have h80 : AppliedProposal.size.toNat = 80 := rfl
        omega
      exact hSameOf k h2k
    · have h2k : (metas[2]'h2lt).key ≠ k := fun e => by
        subst e
        have h80 : AppliedProposal.size.toNat = 80 := rfl
        have h104 := hL.size
        omega
      have hEq := hSameOf k h2k
      exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2
  have hLo : 200 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 200 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseAppliedProposal applyDeadlineSlot checkRec checkPdaKey
    AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  exact hFinish _ _ _ _ _ _ _ hparse hreq hcursor hcursor_1 hcursor_2 hreq_6 hreq_8
    (by
      have h2 := hstack.2
      have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
      rw [hSp0] at h2
      exact h2) hframe hOk

end Percolator.Verify.TypedIncStepA2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepA2."
