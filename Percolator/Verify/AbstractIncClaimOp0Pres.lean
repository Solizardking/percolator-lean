import Percolator.Verify.AbstractIncClaimCfgFrame
import Percolator.Verify.AbstractIncStepOp0Loop

/-!
# Invariant Preservation for Op 0 (`InitWithGenesisTargets`)

Proves `op0_initWithGenesis_preserves_inv`: any successful compiled execution of
`handleInitWithGenesisTargets` writes only `slot 0` (208B, pre-`magic = 0`, so `≠ cfg.cfgKey`)
and fresh genesis target accounts (144B), preserving `IncPoolLedgerInv cfg keys cs`.
-/

namespace Percolator.Verify.AbstractIncClaimOp0Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractIncClaimOp4Aux
open Percolator.Verify.AbstractIncStepOp0Loop

private theorem initIncentives_frame {s s1 : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleInitIncentives ACC_MEM_LO s = .ok () s1) :
    ∃ n cfgA ixS pidPtr mintA tokA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok mintA s ∧
      AccountView.nextCursor mintA s = .ok tokA s ∧
      n ≥ 3 ∧ s.mem cfgA = ABI.nonDupMarker ∧ s.mem mintA = ABI.nonDupMarker ∧
      s.mem tokA = ABI.nonDupMarker ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      (IncentiveConfig.read s (AccountView.dataPtr cfgA)).magic = 0 ∧
      s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 144 ≤ s1.stackSp.toNat ∧
      ∀ (_hCfgHi : (AccountView.dataPtr cfgA).toNat + 208 < 2 ^ 64) (x : Ptr),
        STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr cfgA) IncentiveConfig.size x →
        s1.mem x = s.mem x := by
  unfold handleInitIncentives GovernanceModule.checkRec checkTokenProg
    GovernanceModule.checkSplMint AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, tokProg, hparse, hcursor, hcursor_1,
    hreq.1, hreq_1, hreq_9, hreq_7, hreq_3, hreq_4,
    Nat.le_trans hstack.2 hHi, by
      have := hstack.1
      omega, fun hCfgHi x hx hNC => hframe.mem x fun bad => ?_⟩
  rcases bad with low |
    ((((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · omega
  all_goals exact AbstractIncClaimCfgFrame.wspan_sub0 hCfgHi (by decide) hNC w

theorem op0_initWithGenesis_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  obtain ⟨_, s1, hI0, hOk1⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨n0, cfgA0, ixS0, pid0, mintA0, tokA0, hp0, hC01, hC02, hnGe, hMk0, hMk1, hMk2, hL0, hMag0,
    hSp1Hi, hSp1Lo, hFr1⟩ :=
    initIncentives_frame (s := s0) (show 145 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hI0
  obtain ⟨hn0, ha0, -, -⟩ := parseIxOnly_slot0 hB hp0
  have hLen3 : 3 ≤ metas.length := AbstractGovOpTailA.metas_len_ge hB hn0 hnGe (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have ha0' : cfgA0 = incSlotOf c metas sg 0 := ha0
  subst ha0'
  have hnd0 := nonDup_of_mem_marker hB h0lt hMk0
  have hnd1 := nonDup_of_mem_marker hB h1lt (nextCursor_eq_slot hB h0lt hC01 ▸ hMk1)
  have hnd2 := nonDup_of_mem_marker hB h2lt
    (nextCursor_eq_slot hB h1lt (nextCursor_eq_slot hB h0lt hC01 ▸ hC02) ▸ hMk2)
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h0lt hnd0 hL0
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  have hP1 : Non144Preserved c metas sg ix cfg.incProg s1 :=
    non144_step_data hB h0lt hnd0 (Or.inl rfl)
      ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩ hSp1Hi
      fun x hx hOut => hFr1 (by omega) x hx fun hIn => hOut (by
        rw [hSz0]
        exact hIn)
  have hPPost : Non144Preserved c metas sg ix cfg.incProg sPost := by
    obtain ⟨⟨n2, a2, ix2, pid2⟩, s2, hP2, hTail2⟩ := (bind_ok_iff ..).mp hOk1
    obtain ⟨hn2, ha2, hs2⟩ := AbstractIncStepBase.parseIxOnly_n_a0 hP2
    subst hs2
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨hn0', ha0', -⟩ := AbstractIncStepBase.parseIxOnly_n_a0 hp0
    have hS0eq : (incSlotOf c metas sg 0).toNat = ACC_MEM_LO.toNat + 8 := by
      rw [ha0', u64_add_toNat_noWrap (by omega), h8]
    have hN2eq : n2 = UInt64.ofNat metas.length := by
      rw [hn2, readU64_eq_of_memEqRange (s2 := s0) (by omega) fun x hx => hFr1 (by omega) x (by
        unfold inSpan at hx
        omega) fun hIn => by
          unfold inSpan at hx hIn
          omega]
      exact hn0'.symm.trans hn0
    dsimp only at hTail2
    split at hTail2
    · svm_symexec hTail2
      rw [ha2, ← ha0'] at hcursor
      cases (nextCursor_of_nonDup_hdr hB h0lt hnd0 (hP1.2.2.1 0 h0lt hnd0)).symm.trans hcursor
      cases (nextCursor_of_nonDup_hdr hB h1lt hnd1 (hP1.2.2.1 1 h1lt hnd1)).symm.trans hcursor_1
      cases (nextCursor_of_nonDup_hdr hB h2lt hnd2 (hP1.2.2.1 2 h2lt hnd2)).symm.trans hcursor_2
      rw [hN2eq, ha2, ← ha0'] at hTail2
      exact initGenesisBound15_pres hB h0lt hnd0 hSz0 (by
        have hHiV : 1824 ≤ STACK_MEM_HI.toNat := by decide
        have hS0Sp : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        omega) hP1 hTail2
    · cases hTail2
      exact hP1
  let dirtyKey : Pubkey → Prop := fun k => k = (metas[0]'h0lt).key ∨ (c.acctOrEmpty k).data.size = 144
  have hClean : ∀ k, ¬ dirtyKey k →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNot =>
    ⟨TypedGovSafetyDefs.commitTx_isSome_of_isSome c metas sg sPost k,
      TypedGovSafetyDefs.commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj =>
        hkj ▸ hPPost.2.2.2 j hj hndj (fun e => hNot (Or.inl (by simp only [e, hkj])))
          fun h => hNot (Or.inr (hkj ▸ h))⟩
  have hCfgNe0 : cfg.cfgKey ≠ (metas[0]'h0lt).key := fun h => by
    have hM := TypedIncDrainFrame.incCfg_pre_read_from_slot (pid := cfg.incProg) hB h0lt hnd0 hSz0 ▸ hMag0
    rw [← h] at hM
    exact absurd (inv.cfgLive.magic.symm.trans hM) (by decide)
  have hCfgClean : ¬ dirtyKey cfg.cfgKey := fun hD =>
    hD.elim hCfgNe0 fun h144 => absurd (inv.cfgLive.size.symm.trans h144) (by decide)
  have hCfgS := hClean cfg.cfgKey hCfgClean
  refine inv_of_nonPoolChk_dirty inv (Nat.le_refl _)
    (cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2) dirtyKey (fun k hD => by
      have hS : ((commitTx c metas sg sPost).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
        by_cases hW : metaIsWritable metas k = true
        · obtain ⟨j, hj, hkj, hndj, -⟩ := commitTx_writable_slot c metas sg sPost hW
          refine hkj ▸ (acct_hdr_of_mem_agree (pid := cfg.incProg) hB hj hndj fun x hx => ?_).2
          have hH : (incSlotOf c metas sg j).toNat ≤ x.toNat → x.toNat < (incSlotOf c metas sg j).toNat + 88 →
              sPost.mem x = s0.mem x := hPPost.2.2.1 j hj hndj x
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals exact hH (by omega) (by omega)
        · simp [Chain.acctOrEmpty, commitTx_not_writable_eq c metas sg sPost (k := k) (Bool.eq_false_iff.mpr hW)]
      rw [hS]
      rcases hD with rfl | h144
      · rw [hSz0]
        decide
      · rw [h144]
        decide) hClean

end Percolator.Verify.AbstractIncClaimOp0Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp0Pres."
