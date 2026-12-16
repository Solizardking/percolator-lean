import Percolator.Verify.AbstractResolveDebtSteps

/-!
# Zero Saturation Excess Under `AllActiveNoSatLoss` (Issue #158)

Proves `debtChainStep_recSatDebt_zero`: on any compiled `DebtChainStep` whose pre-state
satisfies `AllActiveNoSatLoss w.progId r.pre`, the deterministic saturation-excess term
`recSatDebt r mk` is identically `0`.
-/

namespace Percolator.Verify.AbstractResolveDebtTraceNoSat

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractResolveFrontedDebt
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtT2C Percolator.Verify.AbstractResolveDebtLiqFeeStage
open Percolator.Verify.AbstractResolveDebtLiqFinish1 Percolator.Verify.AbstractResolveDebtMatcherPre
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractMarketSumsT3
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqEnv4 LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SymExec

private theorem natList_sum_eq_zero {xs : List Nat} (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.sum_cons, h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx), Nat.add_zero]

private theorem slotSatExcess_zero_of_noSat {pid mk pk : Pubkey} {c : AccountDb} {mA pA : ChainAcct}
    (noSat : AllActiveNoSatLoss pid c) (hM : c.accts mk = some mA) (hMI : IsMktAcct pid mA)
    (hP : c.accts pk = some pA) (hPI : IsPflAcct pid pA) :
    slotSatExcess mk mA pA = 0 := by
  unfold slotSatExcess
  cases hf : findLegIdx pA (mktOf mA).marketId with
  | none => rfl
  | some j =>
    dsimp only
    by_cases hMk : (legOf pA j).market = mk
    · simp only [hMk, beq_self_eq_true, ↓reduceIte]
      have hMem := List.mem_of_find?_eq_some hf
      have hPred := List.find?_some hf
      have hj : j < MAX_LEGS.toNat := List.mem_range.mp hMem
      have hAct : (legOf pA j).active ≠ 0 := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hPred
        exact hPred.1
      exact refreshSatExcess_noSat (noSat mk mA pk pA j hM hMI hP hPI hj hAct hMk)
    · have hF : ((legOf pA j).market == mk) = false := beq_false_of_ne hMk
      simp only [hF, Bool.false_eq_true, ↓reduceIte]

private theorem pflSatExcess_zero_of_noSat {pid mk pk : Pubkey} {c : AccountDb} {mA pA : ChainAcct}
    (noSat : AllActiveNoSatLoss pid c) (hM : c.accts mk = some mA) (hMI : IsMktAcct pid mA)
    (hP : c.accts pk = some pA) (hPI : IsPflAcct pid pA) :
    pflSatExcess mk mA pA = 0 := by
  unfold pflSatExcess
  apply natList_sum_eq_zero
  intro x hx
  obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hx
  have hj : j < MAX_LEGS.toNat := List.mem_range.mp hjR
  by_cases hCond : (legOf pA j).active != 0 && (legOf pA j).market == mk
  · simp only [hCond, ↓reduceIte]
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCond
    exact refreshSatExcess_noSat (noSat mk mA pk pA j hM hMI hP hPI hj hCond.1 hCond.2)
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte]

private theorem acctPair_zero_of_owned {mk pk : Pubkey} {c : AccountDb} {mA pA : ChainAcct}
    {f : Pubkey → ChainAcct → ChainAcct → Nat}
    (hM : c.accts mk = some mA) (hP : c.accts pk = some pA) (hf : f mk mA pA = 0) :
    acctPairDebt f c mk pk = 0 := by
  unfold acctPairDebt
  rw [hM, hP]
  exact hf

private theorem metaKeyAt_eq_bundle {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    (i : Fin n) : metaKeyAt metas i.val = some (b.key i) := by
  unfold metaKeyAt
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  simp [TxSlotBundle.key, TxSlotBundle.accMeta, hi]

/-- Under `AllActiveNoSatLoss` on the pre-state, EVERY compiled `DebtChainStep` incurs `recSatDebt = 0`. -/
theorem debtChainStep_recSatDebt_zero {w : TypedWorld} {r : DebtStepRec}
    (step : DebtChainStep w r) (hInvW : w.Inv r.pre) (noSat : AllActiveNoSatLoss w.progId r.pre) (mk : Pubkey) :
    recSatDebt r mk = 0 := by
  cases step with
  | tick _ | external _ _ _ | failed _ => rfl
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign _ _ hRun hScope =>
    cases o with
    | initDex | createMarket | updateOracle | initPortfolio | startWindDown | resolveMarket
    | closeAccount | setPortfolioMatcher | depositCollateral | withdrawCollateral
    | depositInsurance | withdrawInsurance | claimReward | depositBuffer | withdrawBuffer
    | claimResolved => rfl
    | refreshLeg =>
      obtain ⟨u, _⟩ := handleRefreshLeg_cert w hB hRun
      dsimp only [recSatDebt]
      have hM1 : metaKeyAt metas 1 = some (u.b.key 1) := metaKeyAt_eq_bundle u.b 1
      have hM2 : metaKeyAt metas 2 = some (u.b.key 2) := metaKeyAt_eq_bundle u.b 2
      rw [hM1, hM2]
      by_cases hEq : u.b.key 1 = mk
      · subst hEq
        simp only [beq_self_eq_true, Bool.and_true]
        by_cases hf : ((if 2 ≤ ix.size then byteArrayRead ix 1 else 0) == 0) = true
        · simp [hf]
          exact acctPair_zero_of_owned u.hM u.hP
            (slotSatExcess_zero_of_noSat noSat u.hM ⟨u.ownM, u.szM, u.magM⟩ u.hP ⟨u.ownP, u.szP, u.magP⟩)
        · simp [hf]
      · have hF : (some (u.b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e))
        simp [hF]
    | clearDeadLeg =>
      obtain ⟨u, _, _, _, _, _⟩ := handleClearDeadLeg_core_spec w hB hRun
      dsimp only [recSatDebt]
      have hM1 : metaKeyAt metas 1 = some (u.b.key 1) := metaKeyAt_eq_bundle u.b 1
      have hM2 : metaKeyAt metas 2 = some (u.b.key 2) := metaKeyAt_eq_bundle u.b 2
      rw [hM1, hM2]
      by_cases hEq : u.b.key 1 = mk
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact acctPair_zero_of_owned u.hM u.hP
          (slotSatExcess_zero_of_noSat noSat u.hM ⟨u.ownM, u.szM, u.magM⟩ u.hP ⟨u.ownP, u.szP, u.magP⟩)
      · have hF : (some (u.b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e))
        simp [hF]
    | trade =>
      obtain ⟨len, _, _, mkt, left, right, _, _⟩ := handleTrade_credit_spec w hB hRun
      let b := fullBundle hB w.progId
      dsimp only [recSatDebt]
      have hM1 : metaKeyAt metas 1 = some (b.key ⟨1, by omega⟩) := metaKeyAt_eq_bundle b ⟨1, by omega⟩
      have hM2 : metaKeyAt metas 2 = some (b.key ⟨2, by omega⟩) := metaKeyAt_eq_bundle b ⟨2, by omega⟩
      have hM4 : metaKeyAt metas 4 = some (b.key ⟨4, by omega⟩) := metaKeyAt_eq_bundle b ⟨4, by omega⟩
      rw [hM1, hM2, hM4]
      by_cases hEq : b.key ⟨1, by omega⟩ = mk
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [acctPair_zero_of_owned mkt.old left.old (pflSatExcess_zero_of_noSat noSat mkt.old mkt.is left.old left.is),
          acctPair_zero_of_owned mkt.old right.old (pflSatExcess_zero_of_noSat noSat mkt.old mkt.is right.old right.is)]
      · have hF : (some (b.key ⟨1, by omega⟩) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e))
        simp [hF]
    | tradeWithMatcher =>
      obtain ⟨p⟩ := op23_debt_prefix w hB hPol hRun
      let b := fullBundle hB w.progId
      have hMLen := p.hMLen
      dsimp only [recSatDebt]
      rw [← p.hK8Ix]
      apply natList_sum_eq_zero
      intro x hx
      obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hx
      have hj : j < p.k8.toUInt64.toNat := List.mem_range.mp hjR
      have hMJ : metaKeyAt metas (6 + j) = some (b.key ⟨6 + j, by omega⟩) := metaKeyAt_eq_bundle b ⟨6 + j, by omega⟩
      have hM1 : metaKeyAt metas 1 = some (b.key ⟨1, by omega⟩) := metaKeyAt_eq_bundle b ⟨1, by omega⟩
      have hM3 : metaKeyAt metas 3 = some (b.key ⟨3, by omega⟩) := metaKeyAt_eq_bundle b ⟨3, by omega⟩
      rw [hMJ, hM1, hM3]
      by_cases hEq : b.key ⟨6 + j, by omega⟩ = mk
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hm := p.mkts j hj
        rw [acctPair_zero_of_owned hm.old p.taker.old
            (pflSatExcess_zero_of_noSat noSat hm.old hm.is p.taker.old p.taker.is),
          acctPair_zero_of_owned hm.old p.lp.old
            (pflSatExcess_zero_of_noSat noSat hm.old hm.is p.lp.old p.lp.is)]
      · have hF : (some (b.key ⟨6 + j, by omega⟩) == some mk) = false :=
          beq_false_of_ne (fun e => hEq (Option.some.inj e))
        simp [hF]
    | liquidate =>
      have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
        (k := 2048) (by omega)
      obtain ⟨_, _, _, _, _, _, _, _, _, mode, _, _, _, _, i, _, _, _, _, sIn, sSettle, _, parsed,
          hModeLoad, _, _, _, _⟩ :=
        AbstractResolveDebtLiqPrefix.liq_prefix_debt room0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
          (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
      obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh,
        steps, _, _, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
      obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
        liquidation_accounts hB hCpi unpack checks md pd
      have hModeByte : mode = if 2 ≤ ix.size then byteArrayRead ix 1 else 0 :=
        loadOptU8_ix1 b (unpack_liq_slice hB b unpack ▸ hModeLoad)
      dsimp only [recSatDebt]
      have hM1 : metaKeyAt metas 1 = some (b.key 1) := metaKeyAt_eq_bundle b 1
      have hM2 : metaKeyAt metas 2 = some (b.key 2) := metaKeyAt_eq_bundle b 2
      rw [← hModeByte, hM1, hM2]
      by_cases hEq : b.key 1 = mk
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hV0 : acctPairDebt slotSatExcess c (b.key 1) (b.key 2) = 0 :=
          acctPair_zero_of_owned P.hM P.hP
            (slotSatExcess_zero_of_noSat noSat P.hM ⟨P.ownM, P.szM, P.magM⟩ P.hP ⟨P.ownP, P.szP, P.magP⟩)
        rw [hV0, Nat.zero_add]
        by_cases hm1 : mode = 1
        · subst hm1
          simp only [beq_self_eq_true, ↓reduceIte]
          have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
          obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi (input.2.room_after (need := 56) (room0.mono (by omega)))
            active settle
          have mem := MemStackOr.trans_same refresh.1 feeStep.2.1
          obtain ⟨header, legs⟩ := TypedLiqId.pfl_read_frame pf mem (fun _ _ bad => bad)
          have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
          have roomFee := (steps.trans feeStep.1).room_after (need := 904) (room0.mono (by omega))
          obtain ⟨_, _, FS⟩ := fee_stage P pf hnd hInvW hPol h22 hSign hScope hi roomFee cert
            ((legs i hi).symm ▸ act2 ▸ active) (congrArg PortfolioHeader.capital header)
            (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
          obtain ⟨_, _, _, FA⟩ := debt_fee_stage P pf hnd hPol h22 hi roomFee cert metadata vm feeRun
          obtain ⟨nine, _, _, cursor, _, guards, _, _⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
          have feeHdr0 : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
            (mem_clean FA.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
              (fun hit => by
                rcases FA.slots 0 hit with h | h
                all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
          obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
            (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 num nine pf
            (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
          obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
          have hM7 : metaKeyAt metas 7 = some (b8.key 7) := metaKeyAt_eq_bundle b8 7
          rw [hM7]
          exact acctPair_zero_of_owned P.hM oldQ
            (slotSatExcess_zero_of_noSat noSat P.hM ⟨P.ownM, P.szM, P.magM⟩ oldQ typedQ)
        · have hF : (mode == 1) = false := beq_false_of_ne hm1
          simp [hF]
      · have hF : (some (b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e))
        simp [hF]

section SweepInsNondec
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
private theorem bufProg_ins_nondec {d m p lp : Ptr} (f : Frame d m p lp) {s0 st t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 st d m p lp D M H L) (hasIns hasRew : Bool)
    (h : TypedDustRouting.bufProg d m hasIns hasRew st = .ok () t) :
    M.insurance.toNat ≤ (Market.read t m).insurance.toNat := by
  unfold TypedDustRouting.bufProg at h
  repeat' (first | ctx_peel_step h | split at h)
  all_goals
    fin
    rw [c.rm]
    simp_all
  all_goals omega
private theorem tailProg_ins_nondec {d m p lp : Ptr} (f : Frame d m p lp) {s0 st t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 st d m p lp D M H L) (hasIns hasRew : Bool)
    (hNoOrphan : hasIns = true ∨ hasRew = false)
    (h : TypedDustRouting.tailProg d m hasIns hasRew st = .ok () t) :
    M.insurance.toNat ≤ (Market.read t m).insurance.toNat := by
  unfold TypedDustRouting.tailProg at h
  repeat' (first | ctx_peel_step h | split at h)
  all_goals
    first
    | (exfalso
       rcases hNoOrphan with hI | hR
       · simp_all
       · simp_all)
    | (have hb := bufProg_ins_nondec f c hasIns hasRew h
       dsimp only at hb
       exact hb)
    | (fin
       rw [c.rm]
       exact Nat.le_refl _)
/-- `sweepResolvedDust` never decreases `Market.insurance` when `insuranceAuth ≠ 0 ∨ rewardRecipient = 0`. -/
theorem sweepResolvedDust_ins_nondec {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (hNoOrphan : (Market.read s m).insuranceAuth ≠ Pubkey.zero ∨
      (Market.read s m).rewardRecipient = Pubkey.zero)
    (h : sweepResolvedDust d m s = .ok () t) :
    (Market.read s m).insurance.toNat ≤ (Market.read t m).insurance.toNat := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  have eI : readPubkey s (Market.ptr_insuranceAuth m) = (Market.read s m).insuranceAuth := rfl
  have eR : readPubkey s (Market.ptr_rewardRecipient m) = (Market.read s m).rewardRecipient := rfl
  have hFlag : (!decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero)) = true ∨
      (!decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero)) = false := by
    rw [eI, eR]
    exact hNoOrphan.elim (fun hI => Or.inl (by simpa using hI)) (fun hR => Or.inr (by simpa using hR))
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have tailEq' : tail = TypedDustRouting.tailProg d m
        (!decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero))
        (!decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero)) := tailEq.symm.trans rfl
    subst tailEq'
    clear tailEq
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      have ht := tailProg_ins_nondec f c _ _ hFlag h
      simp_all
    all_goals omega
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact Nat.le_refl _
end SweepInsNondec

#print axioms debtChainStep_recSatDebt_zero
#print axioms sweepResolvedDust_ins_nondec

end Percolator.Verify.AbstractResolveDebtTraceNoSat

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTraceNoSat."
