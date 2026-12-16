import Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov

/-!
Exact execution of `settleBurnProg` (`tokenBurnSigned` via `burn_syscall_exact_balances` followed
by `settleTail2_run`) on `wSettleS0`, proving exact escrow debit (`510 → 0`), target mint supply
burn (`1000 → 490`), and memory preservation outside the written spans.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeStage Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountCpiInputs (settlementBurnMem settlementCpiPost)
open Percolator.Verify.AbstractRewardBurnPre Percolator.Verify.AbstractRewardBurnFields
open Percolator.Verify.AbstractRewardBurnWire Percolator.Verify.AbstractRewardBurnLens
open Percolator.Verify.AbstractRewardBurnStage
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx Percolator.Verify.AbstractRewardOpenWitnessSettlePre
open Percolator.Verify.AbstractRewardOpenWitnessSettleGuards Percolator.Verify.AbstractRewardOpenWitnessPost5
open Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem burnTailDisj {cfg ep au esc tm tp sink : AccountView}
    (G : GeoS cfg ep au esc tm tp sink) :
    (∀ x, inSpanNat (esc.dataPtr + 64) 8 x → STACK_MEM_HI.toNat ≤ x.toNat ∧
      ¬ Sp (ep.dataPtr + EpochOff.settled) 1 x ∧ ¬ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x ∧
      ¬ Sp (cfg.dataPtr + 344) 56 x) ∧
    (∀ x, inSpanNat (tm.dataPtr + 36) 8 x → STACK_MEM_HI.toNat ≤ x.toNat ∧
      ¬ Sp (ep.dataPtr + EpochOff.settled) 1 x ∧ ¬ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x ∧
      ¬ Sp (cfg.dataPtr + 344) 56 x) := by
  have hdp := settleDpFacts _ _ _ _ _ _ _ G
  obtain ⟨_, hTmD, _, _⟩ := burnGeo G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dCfg := hdp.dCfg
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dEscB := hdp.dEscB
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have c344 : (344 : UInt64).toNat = 344 := rfl
  have h344 : (cfg.dataPtr + 344).toNat = cfg.toNat + 88 + 344 := by
    rw [u64_add_toNat_noWrap (by omega), dCfg, c344]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold inSpanNat at hx
    refine ⟨by omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega⟩
  · unfold inSpanNat at hx
    refine ⟨by omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega⟩

/-- Exact post-state memory of `settleBurnProg` on `wSettleS0` from a framed `BurnZone` state `z2`. -/
theorem wSettle_burnProg_exact {r : UInt64} {z2 : SvmState}
    (hCore : SettleCore wSettleS0 (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 3)
      (wSettleSlot 4) (wSettleSlot 5))
    (hFrW2 : FrW wSettleS0 z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta wSettleS0 z2) (hRoom2 : StackRoom z2 457)
    (hrNat : r.toNat = epochQuotePaidNat
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)).toNat
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 3) (wSettleSlot 4)
        (wSettleSlot 5) (wSettleSlot 2)
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.epochId))
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot))
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids))
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)) r
        (wSettleS0.readU8 ((wSettleSlot 0).dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      u.readU64 ((wSettleSlot 3).dataPtr + 64) = 0 ∧
      u.readU64 ((wSettleSlot 4).dataPtr + 36) = 490 ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.settled) 1 x →
        ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.quotePaid) 8 x →
        ¬ Sp ((wSettleSlot 0).dataPtr + 344) 56 x →
        ¬ Sp ((wSettleSlot 3).dataPtr + 64) 8 x →
        ¬ Sp ((wSettleSlot 4).dataPtr + 36) 8 x →
        u.mem x = wSettleS0.mem x) := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  have hGeo := wSettle_burnPre.geo
  rw [hVc, wSettleView_ep, hVe] at hGeo
  have hGeo0 := hGeo
  have hdp := settleDpFacts _ _ _ _ _ _ _ hGeo0
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := hGeo
  have hEsc0 : wSettleS0.readU64 ((wSettleSlot 3).dataPtr + 64) = 510 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
      64 (hFit (by decide) wSettle_S3)).trans wDb3_esc_amount
  have hTm0 : wSettleS0.readU64 ((wSettleSlot 4).dataPtr + 36) = 1000 := by
    rw [txSlot_u64 (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
      36 (hFit (by decide) wSettle_S4)]
    have hTmD : dbData wDb4 wTargetMint = wTargetMintData := by
      unfold dbData
      change (wDb3.acctOrEmpty wTargetMint).data = wTargetMintData
      rw [wDb3_tMint, wDb2_tMint]
      rfl
    change byteArrayReadU64 (dbData wDb4 wTargetMint) 36 = 1000
    rw [hTmD]
    unfold wTargetMintData
    rw [baOfFn_readU64 82 _ 36 (by decide)]
    decide
  have hTot0 : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) = 510 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
      EpochOff.totalBids (hFit (by decide) wSettle_S1)).trans wDb3_ep_totalBids
  unfold settleBurnProg
  have hz : BurnZone wLayout3 wDb4 wSettleTx z2 := ⟨hRoom2, fun x hx => hFrW2 x (by omega), hMetaT2⟩
  obtain ⟨uSt, hMarsh, hwSt⟩ := marshalBurn wSettle_burnPre hz
  obtain ⟨hEscFit, hTmD, hTmFit, hSep⟩ := burnGeo hGeo0
  have dEscB := hdp.dEscB
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have hBurn := burn_syscall_exact_balances (hwSt.frame.handler.trans (hMetaT2.1.trans rfl))
    (inputBurn wDb4_inv wSettle_burnPre hz hwSt) (runtimeBurn wDb4_inv wSettle_burnPre hz hwSt)
    (by
      rw [hVe]
      exact hEscFit)
    hTmFit
    (by
      rw [hVe]
      exact hSep)
    (burnCovered wDb4_inv wSettle_burnPre hz hwSt)
  let w := settlementCpiPost uSt
    ((burnLayout z2 (wSettleView wLayout3.targetEscrowKey) (wSettleSlot 4) (wSettleSlot 2)).call.inv uSt)
    (settlementBurnMem uSt.mem (expectedCpiInfo z2 (burnBuf z2 + 88) (wSettleView wLayout3.targetEscrowKey))
      (expectedCpiInfo z2 (burnBuf z2 + 88 + 56) (wSettleSlot 4))
      (wSettleS0.readU64 ((wSettleView wEpKey).dataPtr + EpochOff.totalBids)))
  have hTokRun : tokenBurnSigned (wSettleSlot 5) (wSettleSlot 3) (wSettleSlot 4) (wSettleSlot 2)
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)) (wSettleSlot 0).keyPtr
      (wSettleS0.readU8 ((wSettleSlot 0).dataPtr + RewOff.pdaBump)) z2 = .ok () w := by
    rw [settleBurn_split_w]
    have hM' := hMarsh
    rw [hVc, wSettleView_ep, hVe] at hM'
    simp only [Bind.bind, SolanaM.bind, hM']
    have hB1 := hBurn.1
    rw [hVe, wSettleView_ep] at hB1
    rw [hB1]
    rfl
  refine seq_u (Q := fun s => s = w) ⟨w, hTokRun, rfl⟩ fun _ hs => ?_
  subst hs
  have hFrSt : FrW z2 uSt (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => hwSt.frame.agreeAccMem hz.room.2 x (Nat.le_of_not_gt hx)
  have hFrW : FrW wSettleS0 w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      Sp ((wSettleSlot 3).dataPtr + 64) 8 x ∨ Sp ((wSettleSlot 4).dataPtr + 36) 8 x) := by
    intro x hx
    have hWst : w.mem x = uSt.mem x := by
      change (if _ then _ else _) = _
      split
      · unfold settlementBurnMem
        have hOutE : ¬ inSpan ((wSettleSlot 3).dataPtr + 64) 8 x :=
          not_inSpan_of_not_Sp fun h => hx (Or.inr (Or.inl h))
        have hOutM : ¬ inSpan ((wSettleSlot 4).dataPtr + 36) 8 x :=
          not_inSpan_of_not_Sp fun h => hx (Or.inr (Or.inr h))
        have hMp : (expectedCpiInfo z2 (burnBuf z2 + 88 + 56) (wSettleSlot 4)).dataPtr =
            (wSettleSlot 4).dataPtr := rfl
        have hEp' : (expectedCpiInfo z2 (burnBuf z2 + 88)
            (wSettleView wLayout3.targetEscrowKey)).dataPtr = (wSettleSlot 3).dataPtr := by
          change (wSettleView wLayout3.targetEscrowKey).dataPtr = _
          rw [hVe]
        change (memWriteU64 (memWriteU64 uSt.mem _ _) _ _) x = uSt.mem x
        rw [hMp, hEp', memWriteU64_outside _ _ _ _ hTmFit hOutM,
          memWriteU64_outside _ _ _ _ hEscFit hOutE]
      · rfl
    exact hWst.trans ((hFrSt x fun h => hx (Or.inl h)).trans (hFrW2 x fun h => hx (Or.inl h)))
  have hW_esc : w.readU64 ((wSettleSlot 3).dataPtr + 64) = 0 := by
    have hB := hBurn.2.1
    change w.readU64 ((wSettleView wLayout3.targetEscrowKey).dataPtr + 64) =
      memReadU64 uSt.mem ((wSettleView wLayout3.targetEscrowKey).dataPtr + 64) -
        wSettleS0.readU64 ((wSettleView wEpKey).dataPtr + EpochOff.totalBids) at hB
    rw [hVe, wSettleView_ep, hTot0] at hB
    have hEqU : memReadU64 uSt.mem ((wSettleSlot 3).dataPtr + 64) =
        wSettleS0.readU64 ((wSettleSlot 3).dataPtr + 64) :=
      (hFrW2.trans hFrSt).rd64 _ hEscFit (fun x hx hLt => by
        unfold Sp at hx
        omega)
    rw [hB, hEqU, hEsc0]
    decide
  have hW_tm : w.readU64 ((wSettleSlot 4).dataPtr + 36) = 490 := by
    have hB := hBurn.2.2
    change w.readU64 ((wSettleSlot 4).dataPtr + 36) =
      memReadU64 uSt.mem ((wSettleSlot 4).dataPtr + 36) -
        wSettleS0.readU64 ((wSettleView wEpKey).dataPtr + EpochOff.totalBids) at hB
    rw [wSettleView_ep, hTot0] at hB
    have hEqU : memReadU64 uSt.mem ((wSettleSlot 4).dataPtr + 36) =
        wSettleS0.readU64 ((wSettleSlot 4).dataPtr + 36) :=
      (hFrW2.trans hFrSt).rd64 _ hTmFit (fun x hx hLt => by
        unfold Sp at hx
        omega)
    rw [hB, hEqU, hTm0]
    decide
  have hW_ep (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      w.readU64 ((wSettleSlot 1).dataPtr + off) = wSettleS0.readU64 ((wSettleSlot 1).dataPtr + off) := by
    have hP : ((wSettleSlot 1).dataPtr + off).toNat = (wSettleSlot 1).toNat + 88 + off.toNat := by
      have := hdp.dEp
      rw [u64_add_toNat_noWrap (by omega), hdp.dEp]
    exact hFrW.rd64 _ (by omega) fun x hx hIn => by
      unfold Sp at hx
      rcases hIn with hS | hE | hM
      · omega
      · unfold Sp at hE
        omega
      · unfold Sp at hM
        omega
  have hW_cfg (off : UInt64) (ho : off.toNat + 8 ≤ 400) :
      w.readU64 ((wSettleSlot 0).dataPtr + off) = wSettleS0.readU64 ((wSettleSlot 0).dataPtr + off) := by
    have hP : ((wSettleSlot 0).dataPtr + off).toNat = (wSettleSlot 0).toNat + 88 + off.toNat := by
      have := hdp.dCfg
      rw [u64_add_toNat_noWrap (by omega), hdp.dCfg]
    exact hFrW.rd64 _ (by omega) fun x hx hIn => by
      unfold Sp at hx
      rcases hIn with hS | hE | hM
      · omega
      · unfold Sp at hE
        omega
      · unfold Sp at hM
        omega
  have hRoomW : StackRoom w 8 := by
    have bg := burnScratchBudget hz
    have h1 := hz.room.1
    have h2 := hz.room.2
    change StackRoom uSt 8
    unfold StackRoom
    rw [hwSt.frame.sp, bg.bNat, show (344 : UInt64).toNat = 344 from rfl]
    omega
  have hLe : r.toNat ≤ (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat := by
    rw [hrNat]
    exact (epochQuotePaid_le_pot _ _ _).1
  have hRf : (w.readU64 ((wSettleSlot 0).dataPtr + RewOff.rolloverQuote)).toNat +
      ((wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat - r.toNat) < 2 ^ 64 := by
    rw [hW_cfg RewOff.rolloverQuote (by decide), hrNat]
    exact hCore.rollFit
  have hPf : (w.readU64 ((wSettleSlot 0).dataPtr + RewOff.pendingClaims)).toNat + r.toNat < 2 ^ 64 := by
    rw [hW_cfg RewOff.pendingClaims (by decide), hrNat]
    exact hCore.pendFit
  obtain ⟨u, hRun2, rate, z3, hEqU, _, hFrZ3, _⟩ := settleTail2_run (wSettleSlot 0) (wSettleSlot 1)
    (wSettleSlot 3) (wSettleSlot 4) (wSettleSlot 5) (wSettleSlot 2) (wSettleSlot 6)
    _ _ _ _ _ w w (fun _ => False) hGeo0 (fun _ _ => rfl) (fun _ h => h.elim) (fun _ _ h => h)
    hRoomW (hW_ep EpochOff.quotePot (by decide)).symm (hW_ep EpochOff.totalBids (by decide)).symm
    (hW_ep EpochOff.virtBids (by decide)).symm (by
      rw [hW_ep EpochOff.quotePot (by decide), hW_ep EpochOff.totalBids (by decide),
        hW_ep EpochOff.virtBids (by decide)]
      exact hrNat) hLe hCore.virt3 hRf hPf
  have hMemU (x : Ptr) (hSt : STACK_MEM_HI.toNat ≤ x.toNat)
      (hS1 : ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.settled) 1 x)
      (hS2 : ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.quotePaid) 8 x)
      (hS3 : ¬ Sp ((wSettleSlot 0).dataPtr + 344) 56 x) : u.mem x = w.mem x := by
    rw [hEqU]
    change (settleWrites _ _ _ _ _ _ _ _).mem x = w.mem x
    rw [settleWrites_outside hGeo0 hS1 hS2 hS3]
    exact hFrZ3 x fun h => by
      rcases h with hF | hLt
      · exact hF
      · omega
  obtain ⟨hDE, hDM⟩ := burnTailDisj hGeo0
  refine ⟨u, hRun2, ?_, ?_, fun x hSt hS1 hS2 hS3 hS4 hS5 =>
    (hMemU x hSt hS1 hS2 hS3).trans (hFrW x fun h => by
      rcases h with hLt | hE | hM
      · omega
      · exact hS4 hE
      · exact hS5 hM)⟩
  · exact (readU64_eq_of_mem_agree hEscFit fun x hx => by
      obtain ⟨a, b, c, d⟩ := hDE x hx
      exact hMemU x a b c d).trans hW_esc
  · exact (readU64_eq_of_mem_agree hTmFit fun x hx => by
      obtain ⟨a, b, c, d⟩ := hDM x hx
      exact hMemU x a b c d).trans hW_tm

end Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep.wSettle_burnProg_exact
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep."
