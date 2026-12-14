import Percolator.Verify.TypedIncWitnessFixture
import Percolator.Verify.TypedIncInitPoolExists
import Percolator.Verify.TypedIncSubmitExists
import Percolator.Verify.TypedIncSafetyClaimExists

/-!
# Concrete Step-Precondition Helpers for `TypedIncSafetyWitness`

Provides `step1_initPool`, `mk_submit_pre`, and `mk_claim_pre` for the 5-step nonzero-issuance
compiled incentives witness (`InitEpochPool → slotTick → SubmitReceipt → slotTick → ClaimEpoch`).
-/

namespace Percolator.Verify.TypedIncWitnessSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncWitnessFixture
open Percolator.Verify.TypedIncInitPoolRun Percolator.Verify.TypedIncInitPoolExists
open Percolator.Verify.TypedIncSubmitRun Percolator.Verify.TypedIncSubmitExists
open Percolator.Verify.TypedIncClaimCore Percolator.Verify.TypedIncClaimPre

theorem step1_initPool :
    let metas := initPoolMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0
    ∃ sPost,
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx witnessIncChain0 metas [] (initPoolIx 0) witnessIncCfg.incProg) = .ok () sPost ∧
      AgaveTxBounds witnessIncChain0 metas [] (initPoolIx 0) ∧
      let c1 := commitTx witnessIncChain0 metas [] sPost
      IncPoolLive witnessIncCfg witnessIncPool0 c1 ∧
      incPoolRecord c1 witnessIncPool0 =
        { magic := INC_POOL_MAGIC, cfg := witnessIncCfg.cfgKey, epoch := 0,
          epochMintCap := 500, totalScore := 0, totalMinted := 0, target := witnessIncTarget } ∧
      (∀ k, k ≠ witnessIncPool0 → c1.accts k = witnessIncChain0.accts k) := by
  have hPre : InitPoolPre witnessIncCfg witnessIncTarget witnessIncPool0 witnessIncChain0 0 255 := by
    refine ⟨?_, witnessIncCfg_live0, by decide +kernel, by decide +kernel,
      by rw [witnessIncTarget_rec],
      by
        rw [witnessIncTarget_rec]
        rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      witnessIncPool0_pda, by decide, by decide, by decide, by decide,
      by
        rw [witnessIncCfg_rec]
        decide,
      by
        rw [witnessIncTarget_rec]
        decide⟩
    unfold InitPoolKeysDistinct initPoolMetas mkMetas
    decide +kernel
  obtain ⟨sPool, -, hDisp, -, hLive, hRec, hClean⟩ := inc_dispatch_initEpochPool_exists hPre
  have hCap : UInt64.ofNat (initPoolCapNat witnessIncCfg witnessIncTarget witnessIncChain0 0) = 500 := by
    unfold initPoolCapNat
    rw [witnessIncCfg_rec, witnessIncTarget_rec]
    decide +kernel
  rw [hCap] at hRec
  exact ⟨sPool, hDisp, initPoolBounds hPre, hLive, hRec, hClean⟩

theorem mk_submit_pre {c2 : Chain} (hSlot : c2.slot = 200)
    (hPL : IncPoolLive witnessIncCfg witnessIncPool0 c2)
    (hPR : incPoolRecord c2 witnessIncPool0 =
      { magic := INC_POOL_MAGIC, cfg := witnessIncCfg.cfgKey, epoch := 0,
        epochMintCap := 500, totalScore := 0, totalMinted := 0, target := witnessIncTarget })
    (hCl : ∀ k, k ≠ witnessIncPool0 → c2.accts k = witnessIncChain0.accts k) :
    SubmitPre witnessIncCfg witnessIncTarget witnessIncPool0 witnessIncChk
      witnessIncReceipt witnessIncOwner c2 254 254 1000 := by
  have hA : ∀ k, k ≠ witnessIncPool0 → c2.acctOrEmpty k = witnessIncChain0.acctOrEmpty k := fun k hk => by
    unfold Chain.acctOrEmpty
    rw [hCl k hk]
  have hT2 := hA witnessIncTarget (by decide)
  have hK2 := hA witnessIncChk (by decide)
  have hR2 := hA witnessIncReceipt (by decide)
  have hO2 := hA witnessIncOwner (by decide)
  have hCfg2 := incCfgLive_of_accts (hCl witnessIncCfg.cfgKey (by decide))
    (hCl witnessIncCfg.mintKey (by decide)) witnessIncCfg_live0
  have hDist : ((submitMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0 witnessIncChk
      witnessIncReceipt witnessIncOwner).map TxAccMeta.key).Nodup := by
    unfold submitMetas mkMetas
    decide +kernel
  refine ⟨hDist, hCfg2, hT2.symm ▸ by decide +kernel, hT2.symm ▸ by decide +kernel,
    by rw [hT2, witnessIncTarget_rec],
    by
      rw [hT2, witnessIncTarget_rec]
      rfl,
    by rw [hT2, witnessIncTarget_rec],
    isSome_of_data_size_pos (by
      have := hPL.size
      omega),
    hPL, by rw [hPR], by
      rw [hPR]
      decide,
    (hCl witnessIncChk (by decide)).symm ▸ by decide +kernel,
    hK2.symm ▸ by decide +kernel, hK2.symm ▸ by decide +kernel,
    by
      unfold incChkRecord
      rw [hK2]
      decide +kernel,
    by
      rw [hR2, hT2, witnessIncTarget_rec]
      decide +kernel,
    hR2.symm ▸ by decide +kernel, hR2.symm ▸ by decide +kernel,
    by
      rw [hR2, hT2, witnessIncTarget_rec]
      decide +kernel,
    hR2.symm ▸ by decide +kernel, hO2.symm ▸ by decide +kernel,
    by
      rw [hT2, witnessIncTarget_rec]
      exact witnessIncTarget_pda,
    witnessIncChk_pda, by decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR, hSlot]
      decide,
    by
      rw [hPR, hR2, hSlot]
      decide +kernel,
    by
      rw [hPR]
      decide⟩

theorem mk_claim_pre {c4 : Chain} (hSlot : c4.slot = 260)
    (hPL : IncPoolLive witnessIncCfg witnessIncPool0 c4)
    (hKL : IncChkLive witnessIncCfg witnessIncChk witnessIncOwner c4)
    (hPR : incPoolRecord c4 witnessIncPool0 =
      { magic := INC_POOL_MAGIC, cfg := witnessIncCfg.cfgKey, epoch := 0,
        epochMintCap := 500, totalScore := 1000, totalMinted := 0, target := witnessIncTarget })
    (hKEp : (incChkRecord c4 witnessIncChk).lastEpoch = 0)
    (hKUn : (incChkRecord c4 witnessIncChk).hasClaimed = 0)
    (hKSc : (incChkRecord c4 witnessIncChk).epochScore = 1000)
    (hKTgt : (incChkRecord c4 witnessIncChk).target = witnessIncTarget)
    (hA4 : ∀ k, k ≠ witnessIncPool0 → k ≠ witnessIncChk → c4.accts k = witnessIncChain0.accts k) :
    ClaimPre witnessIncCfg witnessIncPool0 witnessIncChk witnessIncOwner witnessIncDestTok c4 500 := by
  have hD4 : c4.acctOrEmpty witnessIncDestTok = witnessIncChain0.acctOrEmpty witnessIncDestTok := by
    unfold Chain.acctOrEmpty
    rw [hA4 witnessIncDestTok (by decide) (by decide)]
  have hM4 : c4.acctOrEmpty witnessIncCfg.mintKey = witnessIncChain0.acctOrEmpty witnessIncCfg.mintKey := by
    unfold Chain.acctOrEmpty
    rw [hA4 witnessIncCfg.mintKey (by decide) (by decide)]
  have hCfg4 := incCfgLive_of_accts (hA4 witnessIncCfg.cfgKey (by decide) (by decide))
    (hA4 witnessIncCfg.mintKey (by decide) (by decide)) witnessIncCfg_live0
  have hC4 : incCfgRecord c4 witnessIncCfg.cfgKey = incCfgRecord witnessIncChain0 witnessIncCfg.cfgKey := by
    unfold incCfgRecord Chain.acctOrEmpty
    rw [hA4 witnessIncCfg.cfgKey (by decide) (by decide)]
  refine ⟨hCfg4, hPL, hKL, by rw [hPR, hKTgt], by rw [hKEp, hPR], hKUn,
    by
      rw [hKSc]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR, hC4, witnessIncCfg_rec]
      decide,
    by decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR, hSlot]
      decide,
    by
      rw [hKSc, hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      rw [hPR]
      decide,
    by
      unfold splMintSupply
      rw [hM4]
      decide +kernel,
    hD4.symm ▸ by decide +kernel, hD4.symm ▸ by decide +kernel,
    hD4.symm ▸ by decide +kernel, hD4.symm ▸ by decide +kernel, hD4.symm ▸ by decide +kernel,
    by decide +kernel, witnessIncCfg_wf.offCurve,
    isSome_of_data_size_pos (by
      have := hPL.size
      omega),
    isSome_of_data_size_pos (by
      have := hKL.size
      omega),
    (hA4 witnessIncOwner (by decide) (by decide)).symm ▸ by decide +kernel,
    (hA4 witnessIncDestTok (by decide) (by decide)).symm ▸ by decide +kernel,
    (hA4 witnessIncAuth (by decide) (by decide)).symm ▸ by decide +kernel,
    (hA4 splTokenProgId (by decide) (by decide)).symm ▸ by decide +kernel,
    by decide +kernel⟩

end Percolator.Verify.TypedIncWitnessSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncWitnessSteps."
