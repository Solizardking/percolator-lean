import Percolator.Verify.TypedResolveDebtTraceNoSat
import Percolator.Verify.TypedQueueNiMath

/-!
# Genesis-Derived Fronted-Debt & Insurance LP Resolve Loss Bounds (Issue #158)
Derives `MarketDebtHistory` from clean `InitDex` genesis over compiled `Core.dispatch` Agave traces
with deterministic `traceTotalDebt` (`= traceUncoveredDebt` under `AllActiveNoSatLoss`), and composes
with `dispatch_resolveMarket_fronted_le_uncovered_debt` and `InsPoolTrace`/`proratedClaimPayout`.
-/

namespace Percolator.Verify.TypedResolveDebtTrace

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedComposition
open Percolator.Verify.TypedGenesisReachable Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedPnlSolvent Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTraceNoSat
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedAdlSafety

theorem traceUncoveredDebt_append (l1 l2 : List DebtStepRec) (mk : Pubkey) :
    traceUncoveredDebt (l1 ++ l2) mk = traceUncoveredDebt l1 mk + traceUncoveredDebt l2 mk := by
  simp [traceUncoveredDebt, List.map_append, List.sum_append]

theorem traceSatDebt_append (l1 l2 : List DebtStepRec) (mk : Pubkey) :
    traceSatDebt (l1 ++ l2) mk = traceSatDebt l1 mk + traceSatDebt l2 mk := by
  simp [traceSatDebt, List.map_append, List.sum_append]

theorem traceTotalDebt_append (l1 l2 : List DebtStepRec) (mk : Pubkey) :
    traceTotalDebt (l1 ++ l2) mk = traceTotalDebt l1 mk + traceTotalDebt l2 mk := by
  unfold traceTotalDebt
  rw [traceUncoveredDebt_append, traceSatDebt_append]
  omega

/-- Inductive preservation of `w.Inv`, `DebtChainInv`, and `traceSatDebt = 0` under `AllActiveNoSatLoss`. -/
theorem debtChainTrace_preserves_debtChainInv {w : TypedWorld} {log : List DebtStepRec}
    {c0 cN : AccountDb} {pKeys0 : List Pubkey} {U0 : Pubkey → Nat}
    (tr : DebtChainTrace w log c0 cN) (hInv0 : w.Inv c0)
    (inv0 : DebtChainInv w.progId c0 pKeys0 U0) :
    w.Inv cN ∧
    (∃ pKeys, DebtChainInv w.progId cN pKeys (fun mk => U0 mk + traceTotalDebt log mk)) ∧
    ((∀ r ∈ log, AllActiveNoSatLoss w.progId r.pre) → ∀ mk, traceSatDebt log mk = 0) := by
  induction tr with
  | refl c =>
    refine ⟨hInv0, ⟨pKeys0, ?_⟩, fun _ _ => rfl⟩
    have hEq : (fun mk => U0 mk + traceTotalDebt [] mk) = U0 := by
      funext mk
      simp [traceTotalDebt, traceUncoveredDebt, traceSatDebt]
    rwa [hEq]
  | @step log c0 c1 c2 r tr hrPre hrPost hStep ih =>
    obtain ⟨hInv1, ⟨pKeys1, hD1⟩, hSat1⟩ := ih hInv0 inv0
    have hInv1' : w.Inv r.pre := hrPre.symm ▸ hInv1
    have hInv2 : w.Inv c2 := hrPost ▸ hStep.preserves_globalInv hInv1'
    have hSatAll : (∀ r' ∈ log ++ [r], AllActiveNoSatLoss w.progId r'.pre) →
        ∀ mk, traceSatDebt (log ++ [r]) mk = 0 := by
      intro hNo mk
      rw [traceSatDebt_append]
      have h1 := hSat1 (fun r' hr' => hNo r' (List.mem_append_left _ hr')) mk
      have h2 : traceSatDebt [r] mk = recSatDebt r mk := by simp [traceSatDebt]
      rw [h1, h2, Nat.zero_add]
      exact debtChainStep_recSatDebt_zero hStep hInv1' (hNo r (List.mem_append_right _ (List.mem_singleton_self _))) mk
    have hFunEq : (fun mk => U0 mk + traceTotalDebt (log ++ [r]) mk) =
        (fun mk => (U0 mk + traceTotalDebt log mk) + recUncoveredDebt r mk + recSatDebt r mk) := by
      funext mk
      rw [traceTotalDebt_append]
      have hSingle : traceTotalDebt [r] mk = recUncoveredDebt r mk + recSatDebt r mk := by
        simp [traceTotalDebt, traceUncoveredDebt, traceSatDebt]
      rw [hSingle]
      omega
    have hIdle {cA cB : AccountDb} (hP : DebtChainInv w.progId cB pKeys1 (fun mk => U0 mk + traceTotalDebt log mk)) :
        ∃ pKeys', DebtChainInv w.progId cB pKeys'
          (fun mk => U0 mk + traceTotalDebt log mk +
            recUncoveredDebt ⟨.idle, cA, cB, [], ByteArray.empty⟩ mk +
            recSatDebt ⟨.idle, cA, cB, [], ByteArray.empty⟩ mk) := by
      refine ⟨pKeys1, ?_⟩
      have hZ : (fun mk => U0 mk + traceTotalDebt log mk +
          recUncoveredDebt ⟨.idle, cA, cB, [], ByteArray.empty⟩ mk +
          recSatDebt ⟨.idle, cA, cB, [], ByteArray.empty⟩ mk) = (fun mk => U0 mk + traceTotalDebt log mk) := by
        funext mk
        simp [recUncoveredDebt, recSatDebt]
      rwa [hZ]
    refine ⟨hInv2, ?_, hSatAll⟩
    rw [hFunEq]
    cases hStep with
    | tick hAccts =>
      dsimp only at hrPre hrPost
      subst hrPre
      subst hrPost
      exact hIdle (debtChainInv_of_accts_eq hAccts hD1)
    | external ext hNe hExt =>
      dsimp only at hrPre hrPost
      subst hrPre
      subst hrPost
      exact hIdle (debtChainInv_of_external hNe hExt hD1)
    | failed c =>
      dsimp only at hrPre hrPost
      subst hrPre
      subst hrPost
      exact hIdle hD1
    | live o c metas signers ix hCpi sPost hB hPol h22 hSign _ _ hRun hScope =>
      dsimp only at hrPre hrPost
      subst hrPre
      subst hrPost
      exact live_op_preserves_debtChainInv hB hInv1 hD1 hPol h22 hSign hScope hRun

/-- Headline #1a: Genesis + compiled `DebtChainTrace` establishes `MarketDebtHistory` for `traceTotalDebt log`. -/
theorem genesis_debtChainTrace_establishes_marketDebtHistory (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 signers mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN) :
    w.Inv cN ∧
    (∃ pKeys, DebtChainInv w.progId cN pKeys (traceTotalDebt log) ∧
      MarketDebtHistory cN w.progId (fun mk => progMarketLegs w.progId mk cN pKeys) (traceTotalDebt log)) ∧
    ((∀ r ∈ log, AllActiveNoSatLoss w.progId r.pre) →
      ∀ mk, traceSatDebt log mk = 0 ∧ traceTotalDebt log mk = traceUncoveredDebt log mk) := by
  have hInv1 := (genesis_initDex_establishes_globalInv w genesis initStep).1
  have hDebt1 := debtChainInv_of_initDex_genesis w genesis initStep
  obtain ⟨hInvN, ⟨pKeys, hDebtN⟩, hSatZero⟩ := debtChainTrace_preserves_debtChainInv tr hInv1 hDebt1
  have hZeroEq : (fun mk => 0 + traceTotalDebt log mk) = traceTotalDebt log := by
    funext mk
    exact Nat.zero_add _
  rw [hZeroEq] at hDebtN
  refine ⟨hInvN, ⟨pKeys, hDebtN, hDebtN.toMarketDebtHistory⟩, fun hNo mk => ?_⟩
  have hz := hSatZero hNo mk
  exact ⟨hz, by simp [traceTotalDebt, hz]⟩

/-- Headline #1b: Genesis + `VaultScopedTrace` over `ProgramAgaveTrace` establishes `MarketDebtHistory`,
with exact 1-to-1 step alignment `AgaveTraceAligned w tr log` to the supplied `AgaveTrace`. -/
theorem genesis_agaveTrace_establishes_marketDebtHistory (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    {tr : w.AgaveTrace c1 cN}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 signers mintKey payer c1)
    (scope : VaultScopedTrace w tr) :
    ∃ log pKeys, DebtChainTrace w log c1 cN ∧
      AgaveTraceAligned w tr log ∧
      DebtChainInv w.progId cN pKeys (traceTotalDebt log) ∧
      MarketDebtHistory cN w.progId (fun mk => progMarketLegs w.progId mk cN pKeys) (traceTotalDebt log) := by
  obtain ⟨log, dtr, hAlign⟩ := DebtChainTrace.of_programAgaveTrace scope
  obtain ⟨_, ⟨pKeys, hD, hH⟩, _⟩ := genesis_debtChainTrace_establishes_marketDebtHistory w genesis initStep dtr
  exact ⟨log, pKeys, dtr, hAlign, hD, hH⟩

/-- Headline #2: Genesis-derived `ResolveMarket` write-off bound (`insFronted ≤ traceTotalDebt`,
and `≤ traceUncoveredDebt` under `AllActiveNoSatLoss`), with zero free `U` or assumed `MarketDebtHistory`. -/
theorem genesis_dispatch_resolveMarket_fronted_le_trace_debt (w : TypedWorld)
    {c0 c1 cN : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds cN metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx cN metas signers ix w.progId) =
      .ok (n, first, slice, program) (serializeTx cN metas signers ix w.progId))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx cN metas signers ix w.progId).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx cN metas signers ix w.progId) = .ok () t) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle cN metas signers ix w.progId) (d m : ChainAcct) (mid : SvmState),
      cN.accts b.dexKey = some d ∧ cN.accts b.mktKey = some m ∧
      (mktOf m).insFronted.toNat ≤ traceTotalDebt log b.mktKey ∧
      (0 < (mktOf m).insFronted.toNat →
        (mktOf m).insFronted.toNat + (mktOf m).totalPosPnl.toNat ≤ traceTotalDebt log b.mktKey ∧
        (Market.read t b.mktData).resolvedNum = 0) ∧
      ((∀ r ∈ log, AllActiveNoSatLoss w.progId r.pre) →
        (mktOf m).insFronted.toNat ≤ traceUncoveredDebt log b.mktKey ∧
        (traceUncoveredDebt log b.mktKey = 0 → (mktOf m).insFronted.toNat = 0)) ∧
      Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      sweepResolvedDust b.dexData b.mktData mid = .ok () t := by
  obtain ⟨_, ⟨pKeys, _, hHist⟩, hSatZero⟩ :=
    genesis_debtChainTrace_establishes_marketDebtHistory w genesis initStep tr
  obtain ⟨b, d, m, mid, hd, hm, hLe, hPos, hMid, hFr0, hSw⟩ :=
    dispatch_resolveMarket_fronted_le_uncovered_debt bounds parse length opcode run hHist
  refine ⟨b, d, m, mid, hd, hm, hLe, hPos, ?_, hMid, hFr0, hSw⟩
  intro hNo
  have hEq := (hSatZero hNo b.mktKey).2
  have hLeU : (mktOf m).insFronted.toNat ≤ traceUncoveredDebt log b.mktKey := hEq ▸ hLe
  exact ⟨hLeU, fun hz => Nat.le_zero.mp (hz ▸ hLeU)⟩

private theorem div_add_le_div_add_ceilDivN {a b d : Nat} (hd : 0 < d) :
    (a + b) / d ≤ a / d + ceilDivN b d := by
  have hb : b ≤ ceilDivN b d * d := by
    unfold ceilDivN
    have hDiv := Nat.div_add_mod (b + d - 1) d
    have hMod : (b + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    rw [Nat.mul_comm] at hDiv
    omega
  have ha : a ≤ a / d * d + (d - 1) := by
    have hDiv := Nat.div_add_mod a d
    have hMod : a % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt a hd)
    rw [Nat.mul_comm] at hDiv
    omega
  have hSum : a + b < (a / d + ceilDivN b d + 1) * d := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr hSum)

private theorem proratedPayout_loss_of_ratio {burn xCap p I0 F0 S0 I_post U S_pre : Nat}
    (hS0 : 0 < S0) (hS_pre : 0 < S_pre)
    (hRatio : (I0 + F0) * S_pre ≤ (I_post + U) * S0) :
    proratedClaimPayout burn (I0 + F0) S0 xCap p ≤
      proratedClaimPayout burn I_post S_pre xCap p + ceilDivN (burn * U) S_pre := by
  have hStep := proratedClaimPayout_mono_of_ratio (burn := burn) (exitCap := xCap) (pending := p) hS0 hS_pre hRatio
  have hDiv : burn * (I_post + U) / S_pre ≤ burn * I_post / S_pre + ceilDivN (burn * U) S_pre := by
    rw [Nat.mul_add]
    exact div_add_le_div_add_ceilDivN hS_pre
  unfold proratedClaimPayout claimPayout at hStep ⊢
  omega

/-- Headline #3: Genesis-derived insurance LP queued-exit payout loss bound on the final
post-`sweepResolvedDust` `ResolveMarket` state `t`. -/
theorem genesis_resolve_insLp_queued_payout_loss_bound (w : TypedWorld)
    {c0 c1 cN : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds cN metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx cN metas signers ix w.progId) =
      .ok (n, first, slice, program) (serializeTx cN metas signers ix w.progId))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx cN metas signers ix w.progId).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx cN metas signers ix w.progId) = .ok () t)
    {cap I0 F0 S0 S_pre burn xCap p : Nat} (hS0 : 0 < S0)
    (hPool : ∀ (b : Lifecycle.ResolveMarketAccs.Bundle cN metas signers ix w.progId) (m : ChainAcct),
      cN.accts b.mktKey = some m →
      InsPoolTrace cap (I0, F0, S0, false)
        ((mktOf m).insurance.toNat, (mktOf m).insFronted.toNat, S_pre, false))
    (hNoOrphan : ∀ (b : Lifecycle.ResolveMarketAccs.Bundle cN metas signers ix w.progId) (m : ChainAcct),
      cN.accts b.mktKey = some m →
      (mktOf m).insuranceAuth ≠ Pubkey.zero ∨ (mktOf m).rewardRecipient = Pubkey.zero) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle cN metas signers ix w.progId) (m : ChainAcct) (mid : SvmState),
      cN.accts b.mktKey = some m ∧ Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      (Market.read mid b.mktData).insurance = (mktOf m).insurance ∧
      (Market.read mid b.mktData).insurance.toNat ≤ (Market.read t b.mktData).insurance.toNat ∧
      (Market.read t b.mktData).insFronted = 0 ∧ 0 < S_pre ∧
      (I0 + F0) * S_pre ≤ ((Market.read t b.mktData).insurance.toNat + traceTotalDebt log b.mktKey) * S0 ∧
      proratedClaimPayout burn (I0 + F0) S0 xCap p ≤
        proratedClaimPayout burn (Market.read t b.mktData).insurance.toNat S_pre xCap p +
          ceilDivN (burn * traceTotalDebt log b.mktKey) S_pre ∧
      ((∀ r ∈ log, AllActiveNoSatLoss w.progId r.pre) →
        (I0 + F0) * S_pre ≤
          ((Market.read t b.mktData).insurance.toNat + traceUncoveredDebt log b.mktKey) * S0 ∧
        proratedClaimPayout burn (I0 + F0) S0 xCap p ≤
          proratedClaimPayout burn (Market.read t b.mktData).insurance.toNat S_pre xCap p +
            ceilDivN (burn * traceUncoveredDebt log b.mktKey) S_pre ∧
        (traceUncoveredDebt log b.mktKey = 0 →
          proratedClaimPayout burn (I0 + F0) S0 xCap p ≤
            proratedClaimPayout burn (Market.read t b.mktData).insurance.toNat S_pre xCap p)) := by
  obtain ⟨b0, _, m0, _, _, hm0, hLe, _, hNoSat, _, hFr0, _⟩ :=
    genesis_dispatch_resolveMarket_fronted_le_trace_debt w genesis initStep tr bounds parse length opcode run
  have hRun' : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx cN metas signers ix w.progId) = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
    exact run
  obtain ⟨b, _, m, mid, _, hm, -, -, -, pf, -, -, hMid, hSw⟩ := (TypedSimpleSpecs.resolveMarket_effect bounds hRun').2
  have hmEq : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  change Market.read mid b.mktData = resolvedMarketOf (mktOf m) at hMid
  have hInsEq : (Market.read mid b.mktData).insurance = (mktOf m).insurance := hMid ▸ rfl
  have hInsLe : (Market.read mid b.mktData).insurance.toNat ≤ (Market.read t b.mktData).insurance.toNat :=
    sweepResolvedDust_ins_nondec pf (hMid ▸ hNoOrphan b m hm) hSw
  have hTr := hPool b m hm
  have hS_pre : 0 < S_pre := insPoolTrace_positive hTr hS0
  have hNav : (I0 + F0) * S_pre ≤ ((mktOf m).insurance.toNat + (mktOf m).insFronted.toNat) * S0 :=
    (insPoolTrace_nav_nondecreasing hS0 hTr).2 rfl
  have hRatioTot : (I0 + F0) * S_pre ≤
      ((Market.read t b.mktData).insurance.toNat + traceTotalDebt log b.mktKey) * S0 :=
    Nat.le_trans hNav (Nat.mul_le_mul_right S0 (Nat.add_le_add (hInsEq ▸ hInsLe) hLe))
  refine ⟨b, m, mid, hm, hMid, hInsEq, hInsLe, hFr0, hS_pre, hRatioTot,
    proratedPayout_loss_of_ratio hS0 hS_pre hRatioTot, fun hNo => ?_⟩
  have hRatioU : (I0 + F0) * S_pre ≤
      ((Market.read t b.mktData).insurance.toNat + traceUncoveredDebt log b.mktKey) * S0 :=
    Nat.le_trans hNav (Nat.mul_le_mul_right S0 (Nat.add_le_add (hInsEq ▸ hInsLe) (hNoSat hNo).1))
  have hLossU := proratedPayout_loss_of_ratio (burn := burn) (xCap := xCap) (p := p) hS0 hS_pre hRatioU
  refine ⟨hRatioU, hLossU, fun hz => ?_⟩
  rw [hz, Nat.mul_zero] at hLossU
  rwa [show ceilDivN 0 S_pre = 0 from Nat.div_eq_of_lt (by omega), Nat.add_zero] at hLossU

#print axioms genesis_debtChainTrace_establishes_marketDebtHistory
#print axioms genesis_agaveTrace_establishes_marketDebtHistory
#print axioms genesis_dispatch_resolveMarket_fronted_le_trace_debt
#print axioms genesis_resolve_insLp_queued_payout_loss_bound

end Percolator.Verify.TypedResolveDebtTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTrace."
