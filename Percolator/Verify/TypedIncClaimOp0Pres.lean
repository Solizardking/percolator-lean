import Percolator.Verify.TypedIncClaimOp0Aux

/-!
# Invariant Preservation for Op 0 (`InitWithGenesisTargets`)

Proves `op0_initWithGenesis_preserves_inv`: any successful compiled execution of
`handleInitWithGenesisTargets` writes only `slot 0` (208B, pre-`magic = 0`, so `≠ cfg.cfgKey`)
and fresh genesis target accounts (144B), preserving `IncPoolLedgerInv cfg keys cs`.
-/

namespace Percolator.Verify.TypedIncClaimOp0Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncentivesGenesisSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp01Pres
open Percolator.Verify.TypedIncClaimOp0Aux

private theorem skipAccounts_state {k : Nat} : ∀ {cur out : Ptr} {rem : UInt64} {s s' : SvmState},
    rem.toNat = k → Input.skipAccounts cur rem s = .ok out s' → s' = s := by
  induction k with
  | zero =>
    intro cur out rem s s' hk h
    have h0 : rem = 0 := UInt64.toNat_inj.mp hk
    subst h0
    unfold Input.skipAccounts at h
    simp only [↓reduceDIte, pure, SolanaM.pure, SvmStep.ok.injEq] at h
    exact h.2.symm
  | succ k ih =>
    intro cur out rem s s' hk h
    have hne : rem ≠ 0 := fun h0 => by
      subst h0
      simp at hk
    unfold Input.skipAccounts at h
    simp only [hne, ↓reduceDIte, bind, SolanaM.bind] at h
    generalize hN : AccountView.nextCursor cur s = r at h
    cases r with
    | err e => simp at h
    | ok nxt s1 =>
      have hEq : s1 = s := by
        unfold AccountView.nextCursor at hN
        simp only [bind, SolanaM.bind, rawLoadU8] at hN
        split at hN
        all_goals simp only [SolanaM.bind, rawLoadU64, pure, SolanaM.pure, SvmStep.ok.injEq] at hN
        all_goals exact hN.2.symm
      subst hEq
      have hSub : (rem - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hLe : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [UInt64.toNat_sub_of_le rem 1 hLe, h1]
        omega
      exact ih hSub h

private theorem parseIxOnly_first_slot {s0 s1 s1' : SvmState} {n : UInt64} {cfgA pidPtr : Ptr}
    {ixS : LeanSVM.ByteSlice}
    (hAgree : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat + 8 → s1.mem x = s0.mem x)
    (hP1 : Input.parseIxOnly ACC_MEM_LO s1 = .ok (n, cfgA, ixS, pidPtr) s1') :
    n = s0.readU64 ACC_MEM_LO ∧ cfgA = ACC_MEM_LO + 8 ∧ s1' = s1 := by
  have hLo : ACC_MEM_LO.toNat + 8 < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hN := readU64_eq_of_memEqRange (a := ACC_MEM_LO) (by omega) fun x ⟨h1, h2⟩ => hAgree x h1 (by omega)
  unfold Input.parseIxOnly Input.numAccounts Input.firstAccount at hP1
  simp only [bind, SolanaM.bind, rawLoadU64] at hP1
  generalize hS : Input.skipAccounts (ACC_MEM_LO + 8) (s1.readU64 ACC_MEM_LO) s1 = r at hP1
  cases r with
  | err e => simp at hP1
  | ok cur s' =>
    have hEqS : s' = s1 := skipAccounts_state rfl hS
    subst hEqS
    simp only [pure, SolanaM.pure, SvmStep.ok.injEq, Prod.mk.injEq] at hP1
    exact ⟨hP1.1.1.symm.trans hN, hP1.1.2.1.symm, hP1.2.symm⟩

theorem op0_initWithGenesis_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleInitWithGenesisTargets ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 145 ≤ s0.stackSp.toNat := show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitWithGenesisTargets at hOk
  obtain ⟨_, s1, hI0, hOk1⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨n0, cfgA0, ixS0, pid0, mintA0, tokA0, hp0, hC01, hC02, hnGe, hMk0, hMk1, hMk2, hL0, hMag0,
    hSp1Hi, hSp1Lo, hFr1⟩ := initIncentives_frame hLo hHi hI0
  obtain ⟨hn0, ha0, -, -⟩ := parseIxOnly_slot0 hB hp0
  have hLen3 : 3 ≤ metas.length := by
    have h3 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn0, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h3
    exact h3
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
  have hFr1' := hFr1 (by omega)
  have hS1Pres : GenPreserves c metas sg s0 s1 :=
    ⟨fun j hj hndj hj0 _ x hx => hFr1' x (by
        have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
          (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (slot_miss_data (pid := cfg.incProg) hB h0lt hnd0 (by omega) hj hndj (Or.inl ⟨Ne.symm hj0, hx⟩)),
     fun j hj hndj x hx => hFr1' x (by
        have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
          (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
        unfold inSpanNat at hx
        omega) (by
        by_cases hj0 : j = 0
        · subst hj0
          unfold inSpanNat at hx
          omega
        · exact fun hIn => by
            have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
              unfold inSpanNat at hx
              unfold inSlotFull inSpanNat
              omega
            have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            exact inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h0lt hj (Ne.symm hj0) hnd0 hndj hFullJ (by
              unfold inSlotFull inSpanNat
              unfold incSlotOf at hPD0 hIn
              omega))⟩
  have hPres : GenPreserves c metas sg s0 sPost := by
    obtain ⟨⟨n1, cfg1, ix1, pid1⟩, s1', hP1, hOk2⟩ := (bind_ok_iff ..).mp hOk1
    have hOff0 : accOffsetNat (txAccSpecs c metas sg) 0 = 0 := by
      cases txAccSpecs c metas sg with
      | nil => rfl
      | cons _ _ => rfl
    have hSlot0 : (incSlotOf c metas sg 0).toNat = ACC_MEM_LO.toNat + 8 := by
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have hL := txAccSpecs_length c metas sg
      have h0 := hv.accPtr_toNat (k := 0) (by omega)
      rw [hOff0, Nat.add_zero] at h0
      exact h0
    obtain ⟨hn1, hcfg1, hs1eq⟩ := parseIxOnly_first_slot (fun x h1 h2 => hFr1' x h1 (by omega)) hP1
    rw [hs1eq] at hOk2
    have hn1' : n1 = UInt64.ofNat metas.length := by
      obtain ⟨hn0Eq, -, -⟩ := parseIxOnly_first_slot (fun _ _ _ => rfl) hp0
      exact hn1.trans (hn0Eq.symm.trans hn0)
    have hcfg1' : cfg1 = incSlotOf c metas sg 0 := by
      rw [hcfg1]
      unfold incSlotOf accPtr
      rw [hOff0]
      exact (u64_add_0 _).symm
    dsimp only at hOk2
    split at hOk2
    · rw [hcfg1'] at hOk2
      svm_symexec hOk2
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have hL := txAccSpecs_length c metas sg
      have hC1' := nextCursor_of_hdr_agree hInfo0.2.2.1 (by omega) (hS1Pres.2 0 h0lt hnd0)
        (hv.nextCursor_at (k := 0) (by omega))
      have hInfo1 := serializeTx_slot_info c metas sg ix cfg.incProg hB h1lt hnd1
      have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
      have hC2' := nextCursor_of_hdr_agree hInfo1.2.2.1 (by
          have := hInfo1.2.1
          omega) (hS1Pres.2 1 h1lt hnd1)
        (hv.nextCursor_at (k := 1) (by omega))
      have hC3' := nextCursor_of_hdr_agree hInfo2.2.2.1 (by
          have := hInfo2.2.1
          omega) (hS1Pres.2 2 h2lt hnd2)
        (hv.nextCursor_at (k := 2) (by omega))
      have hm1 : mint = incSlotOf c metas sg 1 := (SvmStep.ok.inj (hC1'.symm.trans hcursor)).1.symm
      subst hm1
      have hm2 : tokProg = incSlotOf c metas sg 2 := (SvmStep.ok.inj (hC2'.symm.trans hcursor_1)).1.symm
      subst hm2
      have hm3 : firstTarget = incSlotOf c metas sg 3 := (SvmStep.ok.inj (hC3'.symm.trans hcursor_2)).1.symm
      subst hm3
      have hInv3 : GenStepInv c metas sg ix cfg.incProg 3 s1 := by
        have hSpLo : 1680 ≤ s1.stackSp.toNat := by
          have hS0Sp : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
          have hHiV : 1824 ≤ STACK_MEM_HI.toNat := by decide
          omega
        refine ⟨hSp1Hi, hSpLo, hS1Pres.2, fun j hj hj3 => hFr1' _ (by
          have hBj := hv.accPtr_toNat (k := j) (by omega)
          unfold incSlotOf
          rw [hBj]
          omega) (by
          have hGe := slot_succ_ge_data (pid := cfg.incProg) hB h0lt hj (by omega) hnd0
          omega)⟩
      unfold initGenesisBound15 at hOk2
      have hLoop : GenPreserves c metas sg s1 sPost := by
        let p := cfg.incProg
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega)
          ?_ (by decide) hInv3 hOk2
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro idx sum sA sB hIdxA hInvA hRunA
        refine initGenesisStep_preserves (pid := p) hB h0lt hnd0 hSz0 hn1' (by omega) (by omega) ?_ hIdxA hInvA hRunA
        intro _ _ _ _ _ _ hDone
        exact initGenesisDone_preserves_hdr (pid := cfg.incProg) hB h0lt hnd0 hSz0 hDone
      exact ⟨fun j hj hndj hj0 hj144 x hx =>
          (hLoop.1 j hj hndj hj0 hj144 x hx).trans (hS1Pres.1 j hj hndj hj0 hj144 x hx),
        fun j hj hndj x hx => (hLoop.2 j hj hndj x hx).trans (hS1Pres.2 j hj hndj x hx)⟩
    · simp only [pure, SolanaM.pure, SvmStep.ok.injEq] at hOk2
      have hEqP : s1 = sPost := hOk2.2
      subst hEqP
      exact hS1Pres
  have hHdr : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false),
      ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).owner =
        (c.acctOrEmpty (metas[i]'hi).key).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).data.size =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := fun i hi hndi =>
    acct_hdr_of_mem_agree (pid := cfg.incProg) hB hi hndi fun x hx =>
      hPres.2 i hi hndi x (by
        unfold inSpanNat
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals omega)
  let dirtyKey : Pubkey → Prop := fun k => k = (metas[0]'h0lt).key ∨ (c.acctOrEmpty k).data.size = 144
  have hClean : ∀ k, ¬ dirtyKey k →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNot =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have hj0 : j ≠ 0 := fun h => by
        subst h
        exact hNot (Or.inl hkj.symm)
      have hj144 : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ 144 := fun h =>
        hNot (Or.inr (hkj ▸ h))
      exact hPres.1 j hj hndj hj0 hj144 x (hkj.symm ▸ hx)
  have hCfgNe0 : cfg.cfgKey ≠ (metas[0]'h0lt).key := fun h => by
    have hM := readU32_slot_eq_magic (pid := cfg.incProg) hB h0lt hnd0 (by omega)
    have h0 : byteArrayReadU32 (c.acctOrEmpty cfg.cfgKey).data 0 = 0 := by
      rw [h]
      exact hM.symm.trans hMag0
    have hNe : INC_CFG_MAGIC ≠ 0 := by decide
    exact hNe (inv.cfgLive.magic.symm.trans h0)
  have hCfgClean : ¬ dirtyKey cfg.cfgKey := fun hD =>
    hD.elim hCfgNe0 fun h144 => absurd (inv.cfgLive.size.symm.trans h144) (by decide)
  have hCfgS := hClean cfg.cfgKey hCfgClean
  refine inv_of_nonPoolChk_dirty inv (Nat.le_refl _)
    (cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2) dirtyKey (fun k hD => by
      rcases hD with rfl | h144
      · rw [(hHdr 0 h0lt hnd0).2, hSz0]
        exact ⟨by decide, by decide, by decide, by decide⟩
      · by_cases hW : metaIsWritable metas k = true
        · obtain ⟨j, hj, hkj, hndj, -⟩ := commitTx_writable_slot c metas sg sPost hW
          have hS := (hHdr j hj hndj).2
          rw [hkj] at hS
          rw [hS, h144]
          exact ⟨by decide, by decide, by decide, by decide⟩
        · have hEq := commitTx_not_writable_eq c metas sg sPost (k := k) (Bool.eq_false_iff.mpr hW)
          have hS : ((commitTx c metas sg sPost).acctOrEmpty k).data.size = 144 := by
            simpa [Chain.acctOrEmpty, hEq] using h144
          rw [hS, h144]
          exact ⟨by decide, by decide, by decide, by decide⟩) hClean

end Percolator.Verify.TypedIncClaimOp0Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp0Pres."
