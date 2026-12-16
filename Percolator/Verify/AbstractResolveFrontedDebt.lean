import Percolator.Verify.AbstractResolveFrontedDebtKernelPostings
import Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost

/-! Historical debt accounting at resolution: oracle, cash-operation and `resolveMarket` bridges. -/
namespace Percolator.Verify.AbstractResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts AbstractExactCoreSpecClaimResolvedPost

/-- Changing the two marks changes each side by its complete raw basis. -/
theorem debt_sideUnreal_shift (side : UInt8) (legs : List Leg) (k k' : Nat) :
    sideUnreal side k' legs = sideUnreal side k legs + (sideRaw side legs : Int) * ((k : Int) - k') := by
  unfold sideUnreal sideRaw PureChainInvariants.sumBy
  induction legs.filter (·.side == side) with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, legUnreal, ih, Int.mul_sub]
    omega

/-- The rounded loser payment covers the winner payment for balanced open interest. -/
theorem debt_oracle_rounding (oi rw rl delta : Nat) (_hw : oi ≤ rw) (hl : oi ≤ rl) :
    rw * AbstractCoreExactRules.gainK oi rw delta ≤ rl * AbstractCoreExactRules.lossK oi rl delta := by
  apply Nat.le_trans (m := oi * delta)
  · unfold AbstractCoreExactRules.gainK
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_comm rw _ ▸ Nat.div_mul_le_self _ _
  · unfold AbstractCoreExactRules.lossK
    split
    · exact Nat.mul_le_mul_right _ hl
    · exact Nat.mul_comm rl _ ▸ TypedAdlSafety.le_ceilDivN_mul (by omega)

/-- Direct handler bridge. Completeness connects the supplied legs to the kernel's raw totals. -/
theorem compiled_updateOracle_preserves_debt {input : Ptr} {s t : SvmState}
    {legs : List Leg} {U : Nat}
    (lo : 400 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ne : s.stackSp - 40 ≠ 0)
    (run : Core.SimpleOps.handleUpdateOracle input s = .ok () t) :
    ∃ (acct auth : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (acct, auth, ix, program) s ∧
      (let m := Market.read s acct.dataPtr
       SpanValid acct.dataPtr Market.size → SpanValid ix.ptr ix.len →
       m.oiLong = m.oiShort → m.oiLong.toNat ≤ m.rawBasisLong.toNat →
       m.oiShort.toNat ≤ m.rawBasisShort.toNat →
       m.rawBasisLong.toNat = sideRaw SIDE_LONG legs →
       m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs →
       FrontedDebtInv m legs U → FrontedDebtInv (Market.read t acct.dataPtr) legs U) := by
  obtain ⟨acct, auth, ix, program, parsed, rules⟩ :=
    AbstractCoreExactRules.handleUpdateOracle_funding_and_snap input s t lo hi ne run
  refine ⟨acct, auth, ix, program, parsed, ?_⟩
  dsimp only
  intro hv hix balanced longBound shortBound longRaw shortRaw inv
  have r := rules hv hix
  have marks := r.2.2.2.2.2.2.2.2.2.1
  have keep := r.2.2.2.2.2.2.2.2.2.2
  have net : poolNet (Market.read t acct.dataPtr) = poolNet (Market.read s acct.dataPtr) := by
    have eqR := congrArg Market.realizedPool keep
    have eqP := congrArg Market.totalPosPnl keep
    have eqF := congrArg Market.insFronted keep
    simp only at eqR eqP eqF
    simp only [poolNet, eqR, eqP, eqF]
  apply frontedDebtInv_preserved_step (a := ⟨Market.read s acct.dataPtr, legs, U⟩)
    (b := ⟨Market.read t acct.dataPtr, legs, U⟩) _ inv
  refine .unchanged (Int.le_of_eq net.symm) ?_ rfl
  dsimp only
  unfold unrealLong unrealShort
  rw [debt_sideUnreal_shift SIDE_LONG legs (Market.read s acct.dataPtr).kLong.toNat
      (Market.read t acct.dataPtr).kLong.toNat,
    debt_sideUnreal_shift SIDE_SHORT legs (Market.read s acct.dataPtr).kShort.toNat
      (Market.read t acct.dataPtr).kShort.toNat,
    ← longRaw, ← shortRaw]
  let price := s.readU64 (ix.ptr + 1)
  let pre := Market.read s acct.dataPtr
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let n := AbstractCoreExactRules.oracleNet price pre.markPrice diff
    (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))
  change AbstractCoreExactRules.KUpdate pre n.1 n.2 _ _ at marks
  rcases marks with ⟨zero, long, short⟩
  by_cases hz : n.2 = 0
  · obtain ⟨hl, hs⟩ := zero hz
    rw [hl, hs]
    simp only [pre, Int.sub_self, Int.mul_zero, Int.add_zero]
    exact Int.le_refl _
  · have rS := Int.ofNat_le.mpr (debt_oracle_rounding
      (Market.read s acct.dataPtr).oiShort.toNat _ _ (n.2.toNat * K_SCALE.toNat)
      shortBound (balanced ▸ longBound))
    have rL := Int.ofNat_le.mpr (debt_oracle_rounding
      (Market.read s acct.dataPtr).oiLong.toNat _ _ (n.2.toNat * K_SCALE.toNat)
      longBound (balanced.symm ▸ shortBound))
    cases hd : n.1
    all_goals
      first
        | have step := short hz hd
        | have step := long hz hd
      obtain ⟨hs, hl, bound⟩ := step
      dsimp only [pre] at hs hl bound
      rw [hs, hl, Int.ofNat_sub bound]
      simp only [balanced, Int.natCast_add, Int.natCast_mul] at rS rL ⊢
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      omega

/-- The four compiled cash handlers preserve debt, including historical U, at transaction commit. -/
theorem compiled_insBufCashOp_preserves_debt
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {t : SvmState} {legs : List Leg} {U : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (ne22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleDepositBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (after : ChainAcct),
      c.accts (b.key 1) = some (b.acct 1) ∧
      (commitTx c metas sg t).accts (b.key 1) = some after ∧
      (FrontedDebtInv (mktOf (b.acct 1)) legs U → FrontedDebtInv (mktOf after) legs U) := by
  have fin (b : TxSlotBundle c metas sg ix pid 7) (after : ChainAcct) {M : Market}
      (pre : c.accts (b.key 1) = some (b.acct 1))
      (post : (commitTx c metas sg t).accts (b.key 1) = some after)
      (read : mktOf after = M)
      (keep : FrontedDebtInv (mktOf (b.acct 1)) legs U → FrontedDebtInv M legs U) :
      ∃ (b : TxSlotBundle c metas sg ix pid 7) (after : ChainAcct),
        c.accts (b.key 1) = some (b.acct 1) ∧ (commitTx c metas sg t).accts (b.key 1) = some after ∧
        (FrontedDebtInv (mktOf (b.acct 1)) legs U → FrontedDebtInv (mktOf after) legs U) :=
    ⟨b, after, pre, post, fun inv => read ▸ keep inv⟩
  rcases run with run | run | run | run
  · obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
      AbstractVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    exact fin b after pre.stPresent post read id
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ :=
      AbstractVaultSpecs.handleWithdrawInsurance_gen bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    exact fin b after pre.stPresent post read id
  · obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
      AbstractVaultSpecs.handleDepositBuffer_gen_noWrap bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    exact fin b after pre.stPresent post read id
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ :=
      AbstractVaultSpecs.handleWithdrawBuffer_gen bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    exact fin b after pre.stPresent post read id

/-- The existing compiled refresh invariant supplies the seniority mutex after settlement. -/
theorem compiled_refresh_potMutex {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool}
    {s t : SvmState} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s (40 + 8 + 8))
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (inv : MktGlobalInv (Market.read s m)) (buckets : DexBucketsConserved (Dex.read s d))
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t) : PotMutex (Market.read t m) := by
  obtain ⟨dex, market, header, leg, ctx, keep, -⟩ :=
    InvMkt.settleAndRefreshLeg_preserves_inv pf hi slot ab s t ret rfl rfl rfl rfl
      room firewall winner inv buckets run
  rw [ctx.rm]
  exact globalInv_potMutex keep.1

/-- Fronting caps are event bounds, independent of the historical bad-debt invariant. -/
theorem compiled_fronting_event_cap {pid : Pubkey} {signers : List Pubkey} {m n : ChainAcct}
    (law : AbstractInsuranceSpecs.MktInsStepLaw pid signers m n)
    (before : AbstractInsuranceSpecs.isLiveMktAcct pid m) (after : AbstractInsuranceSpecs.isLiveMktAcct pid n)
    (zero : AbstractCoreLiveInsBuf.ResolvedFrontedZero m)
    (fronting : (AbstractInsuranceSpecs.acctMktInsFronted m).toNat <
      (AbstractInsuranceSpecs.acctMktInsFronted n).toNat) :
    (AbstractInsuranceSpecs.acctMktInsFronted n).toNat * 10000 ≤
      ((AbstractInsuranceSpecs.acctMktInsurance n).toNat + (AbstractInsuranceSpecs.acctMktInsFronted n).toNat) *
        (AbstractInsuranceSpecs.acctMktMaxFrontBps m).toNat :=
  AbstractCorePoolNav.mktInsStepLaw_fronting_event_cap law before after zero fronting

/-- Raw-basis completeness, rather than balanced OI, suffices at wind-down exit. -/
theorem zero_raw_unreal {m : Market} {legs : List Leg}
    (longRaw : m.rawBasisLong.toNat = sideRaw SIDE_LONG legs)
    (shortRaw : m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs)
    (longZero : m.rawBasisLong = 0) (shortZero : m.rawBasisShort = 0) :
    unrealLong m legs = 0 ∧ unrealShort m legs = 0 := by
  have zero (side : UInt8) (k : Nat) (raw : sideRaw side legs = 0) : sideUnreal side k legs = 0 := by
    unfold sideUnreal
    unfold sideRaw PureChainInvariants.sumBy at raw
    revert raw
    induction legs.filter (·.side == side) with
    | nil => exact fun _ => rfl
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff]
      exact fun raw => by simp [legUnreal, raw.1, ih raw.2]
  exact ⟨zero SIDE_LONG _ (by simpa [longZero] using longRaw.symm),
    zero SIDE_SHORT _ (by simpa [shortZero] using shortRaw.symm)⟩

theorem resolve_fronted_bound {m : Market} {legs : List Leg} {U : Nat}
    (inv : FrontedDebtInv m legs U) (mutex : PotMutex m)
    (unreal : unrealLong m legs = 0 ∧ unrealShort m legs = 0) :
    m.insFronted.toNat ≤ U ∧
      (0 < m.insFronted.toNat → m.insFronted.toNat + m.totalPosPnl.toNat ≤ U ∧
        (resolvedMarketOf m).resolvedNum = 0) := by
  have scaled := inv
  simp only [FrontedDebtInv, unreal.1, unreal.2, Int.add_zero] at scaled
  have unscaled := Int.le_of_mul_le_mul_right scaled (show (0 : Int) < D by decide)
  have one : m.realizedPool.toNat = 0 ∨ m.insFronted.toNat = 0 := mutex.imp (congrArg _) (congrArg _)
  exact ⟨by omega, fun h => ⟨by omega, (resolveMarket_fronted_implies_zero_realized mutex h).2.1⟩⟩

/-- A chain-level historical invariant also binds each raw-basis aggregate to its legs. -/
def MarketDebtHistory (c : Chain) (pid : Pubkey) (legs : Pubkey → List Leg) (U : Pubkey → Nat) : Prop :=
  ∀ key a, c.accts key = some a → IsMktAcct pid a →
    FrontedDebtInv (mktOf a) (legs key) (U key) ∧ PotMutex (mktOf a) ∧
      (mktOf a).rawBasisLong.toNat = sideRaw SIDE_LONG (legs key) ∧
      (mktOf a).rawBasisShort.toNat = sideRaw SIDE_SHORT (legs key)

theorem dustSweep_num_fronted (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedNum = m.resolvedNum ∧
      (TypedDustRouting.dustSweepSpec a b c dex m).2.insFronted = 0 :=
  ⟨(dustSweepSpec_keeps a b c dex m).1.2.2.2.2.2.2.2.1, (dustSweepSpec_keeps a b c dex m).2⟩

theorem compiled_sweep_num_fronted {d m p : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (zero : (Market.read s m).insFronted = 0)
    (run : sweepResolvedDust d m s = .ok () t) :
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
      (Market.read t m).insFronted = 0 := by
  rw [(sweepResolvedDust_exact pf resolved run).2.1]
  exact ⟨(sweepQ_keeps _ _).1.2.2.2.2.2.2.2.1, (sweepQ_keeps _ _).2 zero⟩

/-- The actual compiled write-off, including the zero-claim sweep branch.
The intermediate state is the real state immediately before `sweepResolvedDust`.
-/
theorem resolveMarket_fronted_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix pid) (d m : ChainAcct) (mid : SvmState),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
      (mktOf m).insFronted.toNat ≤ U b.mktKey ∧
      (0 < (mktOf m).insFronted.toNat →
        (mktOf m).insFronted.toNat + (mktOf m).totalPosPnl.toNat ≤ U b.mktKey ∧
        (Market.read t b.mktData).resolvedNum = 0) ∧
      Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      sweepResolvedDust b.dexData b.mktData mid = .ok () t := by
  have effect := AbstractSimpleSpecs.resolveMarket_effect bounds run
  obtain ⟨v, d0, m0, -, hm0, -, -, -, -, rawLong, rawShort, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, -, market, -, pf, -, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  obtain ⟨inv, mutex, longRaw, shortRaw⟩ := history b.mktKey m hm market
  have zero := zero_raw_unreal longRaw shortRaw rawLong rawShort
  have bound := resolve_fronted_bound inv mutex zero
  change Market.read mid b.mktData = resolvedMarketOf (mktOf m) at read
  have swept := compiled_sweep_num_fronted pf (congrArg Market.status read)
    (congrArg Market.insFronted read) sweep
  refine ⟨b, d, m, mid, hd, hm, bound.1, ?_, read, swept.2, sweep⟩
  intro fronted
  exact ⟨(bound.2 fronted).1, swept.1.trans ((congrArg Market.resolvedNum read).trans (bound.2 fronted).2)⟩

/-- Direct dispatch version: opcode 16 selects the same compiled handler. -/
theorem dispatch_resolveMarket_fronted_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix pid) =
      .ok (n, first, slice, program) (serializeTx c metas signers ix pid))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx c metas signers ix pid).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    type_of% (resolveMarket_fronted_le_uncovered_debt bounds
      (show Core.SimpleOps.handleResolveMarket ACC_MEM_LO
        (serializeTx c metas signers ix pid) = .ok () t from by
          rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
          exact run) history) := by
  rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
  exact resolveMarket_fronted_le_uncovered_debt bounds run history

end Percolator.Verify.AbstractResolveFrontedDebt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveFrontedDebt."
