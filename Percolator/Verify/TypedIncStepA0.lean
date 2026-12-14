import Percolator.Verify.TypedIncStepA0H

/-! # Incentives Safety Step for Op `0` (`InitWithGenesisTargets`) -/

namespace Percolator.Verify.TypedIncStepA0

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.TypedIncStepA0H

private theorem parseIxOnly_n_a0 {input : Ptr} {s s' : SvmState} {n : UInt64}
    {a0 : AccountView} {ix' : LeanSVM.ByteSlice} {pid' : Ptr}
    (h : parseIxOnly input s = .ok (n, a0, ix', pid') s') :
    n = s.readU64 input ∧ a0 = input + 8 ∧ s' = s := by
  unfold parseIxOnly numAccounts firstAccount at h
  obtain ⟨n', s1, hN, h1⟩ := (bind_ok_iff ..).mp h
  unfold rawLoadU64 at hN
  cases hN
  obtain ⟨aft, s2, hSk, h2⟩ := (bind_ok_iff ..).mp h1
  have hSq := PureM.skipAccounts _ _ s aft s2 hSk
  subst hSq
  obtain ⟨len, s3, hL, h3⟩ := (bind_ok_iff ..).mp h2
  unfold rawLoadU64 at hL
  cases hL
  cases h3
  exact ⟨rfl, rfl, rfl⟩

theorem op0_initWithGenesisTargets_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  unfold handleInitWithGenesisTargets at hOk
  obtain ⟨⟨⟩, s1, hInit, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hLo : 200 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 200 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitIncentives checkRec checkSplMint AccountView.requireNonDup at hInit
  simp only [bind_assoc] at hInit
  svm_symexec hInit
  rcases v with ⟨n0, a0, ix0, pid0⟩
  obtain ⟨hn0, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn0 hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  subst ha0
  have ha1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_7
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_8
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hHi0' : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have : IncentiveConfig.size.toNat = 208 := rfl
    omega
  have hPre0 := incCfg_pre_read_from_slot (pid := cfg.incProg) hB h0lt hnd0 hSz0
  have h0NeCfg : (metas[0]'h0lt).key ≠ cfg.cfgKey := fun e => by
    have hM : (incCfgRecord c cfg.cfgKey).magic = 0 := by
      rw [← e, ← hPre0]
      exact hreq_4
    rw [hC.cfgMagic] at hM
    cases hM
  have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
  have hSp1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h2 := hstack.2
    rw [hSp0] at h2
    exact h2
  have hFr1 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (slotOf c metas sg 0))
        (UInt64.ofNat (c.acctOrEmpty (metas[0]'h0lt).key).data.size) x →
      s1.mem x = (serializeTx c metas sg ix cfg.incProg).mem x := fun x hx hOut => by
    have h208 : UInt64.ofNat (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size := by
      rw [hSz0]
      rfl
    rw [h208] at hOut
    refine hframe.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) fun hW => ?_
    rcases hW with ((((((((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) |
      w) | w) | w) | w) | w) | w) | w)
    all_goals exact hOut (field_wspan_in_data hHi0 (by decide) w)
  have hBase : Non144Preserved c metas sg ix cfg.incProg (serializeTx c metas sg ix cfg.incProg) :=
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  have hP1 : Non144Preserved c metas sg ix cfg.incProg s1 :=
    non144_step_data hB h0lt hnd0 (Or.inl rfl) hBase hSp1 hFr1
  have hSp1Lo : 1680 ≤ s1.stackSp.toNat := by
    have h1 := hstack.1
    rw [hSp0] at h1
    have hBig : 1680 + 144 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hPPost : Non144Preserved c metas sg ix cfg.incProg sPost := by
    obtain ⟨⟨n2, a2, ix2, pid2⟩, s2, hP2, hTail2⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨hn2, ha2', hs2⟩ := parseIxOnly_n_a0 hP2
    subst hs2
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hS0eq : (slotOf c metas sg 0).toNat = ACC_MEM_LO.toNat + 8 := by
      have hEq : slotOf c metas sg 0 = ACC_MEM_LO + 8 := (parseIxOnly_n_a0 hparse).2.1
      rw [hEq, u64_add_toNat_noWrap (by
        have : ACC_MEM_LO.toNat = 0x400000000 := rfl
        omega), h8]
    have hN2eq : n2 = UInt64.ofNat metas.length := by
      rw [hn2, readU64_eq_of_memEqRange (s2 := serializeTx c metas sg ix cfg.incProg) (by
        have : ACC_MEM_LO.toNat = 0x400000000 := rfl
        omega) fun x hx => hFr1 x (by
        unfold inSpan at hx
        omega) fun hIn => by
          unfold inSpan at hx hIn
          rw [hPD0] at hIn
          omega]
      exact (parseIxOnly_n_a0 hparse).1.symm.trans hn0
    have hA2eq : a2 = slotOf c metas sg 0 := ha2'.trans (parseIxOnly_n_a0 hparse).2.1.symm
    dsimp only at hTail2
    by_cases hGt : ix2.len > 113
    · simp only [hGt, ↓reduceIte] at hTail2
      svm_symexec hTail2
      rw [hA2eq] at hcursor_2
      have hM1 := (nextCursor_of_nonDup_hdr hB h0lt hnd0 (hP1.2.2.1 0 h0lt hnd0)).symm.trans hcursor_2
      cases hM1
      have hM2 := (nextCursor_of_nonDup_hdr hB h1lt hnd1 (hP1.2.2.1 1 h1lt hnd1)).symm.trans hcursor_3
      cases hM2
      have hM3 := (nextCursor_of_nonDup_hdr hB h2lt hnd2 (hP1.2.2.1 2 h2lt hnd2)).symm.trans hcursor_4
      cases hM3
      rw [hN2eq, hA2eq] at hTail2
      exact initGenesisBound15_pres hB h0lt hnd0 hSz0 hSp1Lo hP1 hTail2
    · simp only [hGt, ↓reduceIte] at hTail2
      cases hTail2
      exact hP1
  have hPostSz : ∀ k, ((commitTx c metas sg sPost).acctOrEmpty k).data.size =
      (c.acctOrEmpty k).data.size := fun k => by
    rcases commitTx_accts_cases c metas sg sPost k with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp [Chain.acctOrEmpty, hEq]
    · have hHdrJ := hPPost.2.2.1 j hj hndj
      have hInfoJ := serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj
      have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLJ : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hLenJP : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        (readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hHdrJ x (by omega) (by omega)).trans hInfoJ.2.2.2.2.2.2.1
      have hSmall := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      unfold Chain.acctOrEmpty
      rw [hSlot]
      dsimp only
      dsimp only [slotOf] at hLenJP
      rw [readChainAcctFromSlot_size, hLenJP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hkj]
      rfl
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (c.acctOrEmpty k).data.size ≠ 144 →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k hNe144 =>
    commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj =>
      hkj ▸ hPPost.2.2.2 j hj hndj (fun e => h0k (by simp only [e, hkj])) (hkj.symm ▸ hNe144)
  have hC' := hSameOf cfg.cfgKey h0NeCfg (by
    rw [hC.cfgSize]
    decide)
  have hM' := hSameOf cfg.mintKey (fun e => by
    have := e ▸ hSz0
    rw [hC.mintSize] at this
    cases this) (by
    rw [hC.mintSize]
    decide)
  refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hC'.1 hC'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2, by
      unfold splMintSupply
      rw [hM'.2], fun k hL => ?_, fun k => ?_, fun k hk => ?_, fun k hL => ?_⟩
  · have h104 : (c.acctOrEmpty k).data.size = 104 := (hPostSz k).symm.trans hL.size
    have h0k : (metas[0]'h0lt).key ≠ k := fun e => by
      rw [← e, hSz0] at h104
      cases h104
    have hEq := hSameOf k h0k (by omega)
    have hL0 := incPoolLive_of_owner_data hL hEq.1.symm hEq.2.symm
    have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
      unfold incPoolRecord
      rw [hEq.2]
    rw [hR]
    exact hPS k hL0
  · by_cases h104 : (c.acctOrEmpty k).data.size = 104
    · have h0k : (metas[0]'h0lt).key ≠ k := fun e => by
        rw [← e, hSz0] at h104
        cases h104
      have hEq := hSameOf k h0k (by omega)
      have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
        unfold incPoolRecord
        rw [hEq.2]
      simp only [livePoolMinted, hEq.1, hEq.2, hR]
    · have hPre0 : livePoolMinted cfg c k = 0 := by
        simp only [livePoolMinted]
        split
        · rename_i hBad
          exact absurd hBad.2.1 h104
        · rfl
      rw [hPre0]
      simp only [livePoolMinted, hPostSz k]
      split
      · rename_i hBad
        exact absurd hBad.2.1 h104
      · rfl
  · have h160 : (c.acctOrEmpty k).data.size = 160 := by
      rcases hk with h | h
      · exact h
      · exact (hPostSz k).symm.trans h
    have h0k : (metas[0]'h0lt).key ≠ k := fun e => by
      rw [← e, hSz0] at h160
      cases h160
    exact hSameOf k h0k (by omega)
  · have h0k : (metas[0]'h0lt).key ≠ k := fun e => by
      have h104 := hL.size
      rw [← e, hSz0] at h104
      cases h104
    have hEq := hSameOf k h0k (by
      have := hL.size
      omega)
    exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2

end Percolator.Verify.TypedIncStepA0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepA0."
