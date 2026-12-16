import Percolator.Verify.AbstractIncStepOp1Frame

/-! # Incentives Safety Step for Op `1` (`InitEpochPool`) -/

namespace Percolator.Verify.AbstractIncStepOp1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.AbstractIncStepOp1Frame

theorem op1_initEpochPool_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleInitEpochPool ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  obtain ⟨_, ix', _, h0lt, h2lt, hp, hnd0, hnd2, hSz0, hSz2, hPreMag2, hLen2P, hSP2,
    hPostCfg2, hPostEp2, hSameOf⟩ := op1_frame (cfg := cfg) hB hOk
  have hLo : 161 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 161 ≤ STACK_MEM_HI.toNat by decide
  obtain ⟨_, c', ix'', _, t', p', hp', hc1', hc2', hOpened⟩ :=
    incentives_initEpochPool_cap_within_schedule ACC_MEM_LO _ sPost hLo (Nat.le_refl _) hOk
  cases hp'.symm.trans hp
  have h1lt : 1 < metas.length := by omega
  have ha1 : t' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc1'
  subst ha1
  have ha2 : p' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc2'
  subst ha2
  have hOpen2 := hOpened.2.2.2.2 hSP2
  have hPreCfg0 := incCfg_pre_read_from_slot (pid := cfg.incProg) hB h0lt hnd0 hSz0
  have hC' := hSameOf cfg.cfgKey fun e => by
    have := e ▸ hSz2
    rw [hC.cfgSize] at this
    cases this
  have hM' := hSameOf cfg.mintKey fun e => by
    have := e ▸ hSz2
    rw [hC.mintSize] at this
    cases this
  refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hC'.1 hC'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2, by
      unfold splMintSupply
      rw [hM'.2], fun k hL => ?_, fun k => ?_, fun k hk => ?_, fun k hL => ?_⟩
  · by_cases h2k : (metas[2]'h2lt).key = k
    · subst h2k
      rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hM : (incPoolRecord c (metas[2]'h2lt).key).magic = INC_POOL_MAGIC := by
          simpa [incPoolRecord, Chain.acctOrEmpty, hEq] using hL.magic
        rw [hPreMag2] at hM
        cases hM
      · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
        subst hj2
        have hRec : incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key =
            EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2)) := by
          unfold incPoolRecord Chain.acctOrEmpty
          rw [hSlot, incPool_read_from_slot (pid := cfg.incProg) hB h2lt hnd2 _ hLen2P]
        have hCfgEq : (metas[0]'h0lt).key = cfg.cfgKey := by
          have hLC := hL.cfgMatch
          rw [hRec, hPostCfg2] at hLC
          exact hLC
        have hC0 : IncentiveConfig.read (serializeTx c metas sg ix cfg.incProg)
            (AccountView.dataPtr (slotOf c metas sg 0)) = incCfgRecord c cfg.cfgKey := by
          rw [hPreCfg0, hCfgEq]
        rw [hRec]
        dsimp only
        rw [hOpen2.1, hPostEp2]
        have hCapLe := hOpen2.2.2.1
        have hBaseLe := hOpened.2.1
        rw [hC0, hC.cfgInitMint, hC.cfgRamp, hC.cfgTerminal] at hCapLe hBaseLe
        exact ⟨Nat.zero_le _, hCapLe, Nat.le_trans hCapLe hBaseLe⟩
    · have hEq := hSameOf k h2k
      have hL0 := incPoolLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
        unfold incPoolRecord
        rw [hEq.2]
      rw [hR]
      exact hPS k hL0
  · by_cases h2k : (metas[2]'h2lt).key = k
    · subst h2k
      have hPre0 : livePoolMinted cfg c (metas[2]'h2lt).key = 0 := by
        simp only [livePoolMinted, hPreMag2]
        split
        · rename_i hBad
          cases hBad.2.2.1
        · rfl
      rw [hPre0]
      rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · simp only [livePoolMinted, incPoolRecord, Chain.acctOrEmpty, hEq]
        exact hPre0
      · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
        subst hj2
        have hRec : incPoolRecord (commitTx c metas sg sPost) (metas[2]'h2lt).key =
            EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2)) := by
          unfold incPoolRecord Chain.acctOrEmpty
          rw [hSlot, incPool_read_from_slot (pid := cfg.incProg) hB h2lt hnd2 _ hLen2P]
        simp only [livePoolMinted, hRec, hOpen2.1]
        split
        · rfl
        · rfl
    · have hEq := hSameOf k h2k
      have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
        unfold incPoolRecord
        rw [hEq.2]
      simp only [livePoolMinted, hEq.1, hEq.2, hR]
  · by_cases h2k : (metas[2]'h2lt).key = k
    · subst h2k
      rcases hk with hPre | hPost
      · have : EpochPool.size.toNat = 104 := rfl
        omega
      · rcases commitTx_accts_cases c metas sg sPost (metas[2]'h2lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
        · have hPre : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160 := by
            simpa [Chain.acctOrEmpty, hEq] using hPost
          have : EpochPool.size.toNat = 104 := rfl
          omega
        · have hj2 : j = 2 := txAccSpecs_nonDup_unique c metas sg hj h2lt hndj hnd2 hkj
          subst hj2
          unfold Chain.acctOrEmpty at hPost
          rw [hSlot] at hPost
          dsimp only at hPost
          rw [readChainAcctFromSlot_size, hLen2P] at hPost
          cases hPost
    · exact hSameOf k h2k
  · have h2k : (metas[2]'h2lt).key ≠ k := fun e => by
      have hM := hL.magic
      rw [← e, hPreMag2] at hM
      cases hM
    have hEq := hSameOf k h2k
    exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2

end Percolator.Verify.AbstractIncStepOp1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp1."
