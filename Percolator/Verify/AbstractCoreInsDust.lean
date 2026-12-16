import Percolator.Verify.AbstractCoreInsSettle

/-!
Compiled dust sweep routing, the zero-share withdrawal obstruction and the signed
insurance withdrawal laws.
-/
namespace Percolator.Verify.AbstractCoreInsBufLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)
open Percolator.Core.Kernels.Specs (PFrame)

/-- Every dust stage has a dex-independent market projection and keeps status and positive PnL. -/
private theorem stage_props (a b c : Bool) (D : Dex) (M : Market) :
    ((TypedDustRouting.stageResidual a c D M).2 =
        (TypedDustRouting.stageResidual a c (Dex.readBytes ByteArray.empty) M).2 ∧
      (TypedDustRouting.stageResidual a c D M).2.status = M.status ∧
      (TypedDustRouting.stageResidual a c D M).2.totalPosPnl = M.totalPosPnl) ∧
    ((TypedDustRouting.stageOrphanIns a c D M).2 =
        (TypedDustRouting.stageOrphanIns a c (Dex.readBytes ByteArray.empty) M).2 ∧
      (TypedDustRouting.stageOrphanIns a c D M).2.status = M.status ∧
      (TypedDustRouting.stageOrphanIns a c D M).2.totalPosPnl = M.totalPosPnl) ∧
    (TypedDustRouting.stageOrphanBuf a b c D M).2 =
        (TypedDustRouting.stageOrphanBuf a b c (Dex.readBytes ByteArray.empty) M).2 ∧
      (TypedDustRouting.stageOrphanBuf a b c D M).2.status = M.status ∧
      (TypedDustRouting.stageOrphanBuf a b c D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.stageResidual TypedDustRouting.stageOrphanIns TypedDustRouting.stageOrphanBuf
  by_cases h1 : M.realizedPool > 0
  all_goals by_cases h2 : M.insurance > 0
  all_goals by_cases h3 : M.buffer > 0
  all_goals cases a
  all_goals cases b
  all_goals cases c
  all_goals simp [h1, h2, h3]

/-- The compiled dust sweep's market projection does not depend on the dex
input (the dex fields only move in the first components of each stage). -/
theorem dustSweepSpec_snd_indep (a b c : Bool) (D1 D2 : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D1 M).2 =
      (TypedDustRouting.dustSweepSpec a b c D2 M).2 := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stage_props a b c D1 M).1.1, (stage_props a b c D2 M).1.1]
  rw [(stage_props a b c _ _).2.1.1]
  symm
  rw [(stage_props a b c _ _).2.1.1]
  symm
  rw [(stage_props a b c _ _).2.2.1]
  symm
  rw [(stage_props a b c _ _).2.2.1]

/-- The compiled dust sweep never changes the market status. -/
theorem dustSweepSpec_status (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D M).2.status = M.status := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stage_props a b c _ _).2.2.2.1, (stage_props a b c _ _).2.1.2.1,
    (stage_props a b c D M).1.2.1]

/-- The compiled dust sweep never changes the outstanding positive PnL. -/
theorem dustSweepSpec_totalPosPnl (a b c : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec a b c D M).2.totalPosPnl = M.totalPosPnl := by
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  rw [(stage_props a b c _ _).2.2.2.2, (stage_props a b c _ _).2.1.2.2,
    (stage_props a b c D M).1.2.2]

/-- Compiled `sweepResolvedDust` on a resolved market with no outstanding
positive PnL satisfies `BufResolvedSweep` and both step laws, from
`resolved_dust_routing_exhaustive`. -/
theorem compiled_sweepResolvedDust_bufRouting {pid : Pubkey} {sg : List Pubkey}
    {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (run : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t)
    (hPos : (Market.read s m).totalPosPnl = 0)
    (hRes : (Market.read s m).status = STATUS_RESOLVED)
    (hNW : (Market.read s m).insurance.toNat + (Market.read s m).realizedPool.toNat +
      (Market.read s m).buffer.toNat < 2 ^ 64)
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = Market.read s m)
    (hm2 : mktOf m2 = Market.read t m) :
    BufResolvedSweep m1 m2 ∧ MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨⟨-, hM⟩, -, ⟨-, hFront0, hInsEq, -, hBufEq⟩, -, -⟩ :=
    TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hPos hRes run
  have hS1 : acctMktStatus m1 = STATUS_RESOLVED := (congrArg Market.status hm1).trans hRes
  have hS2 : acctMktStatus m2 = STATUS_RESOLVED :=
    (congrArg Market.status (hm2.trans hM)).trans ((dustSweepSpec_status ..).trans hRes)
  have hF2 : (acctMktInsFronted m2).toNat = 0 :=
    congrArg UInt64.toNat ((congrArg Market.insFronted hm2).trans hFront0)
  have ht1 : (mktOf m1).totalPosPnl = 0 := hm1 ▸ hPos
  have ht2' : (mktOf m2).totalPosPnl = 0 := by rw [hm2, hM, dustSweepSpec_totalPosPnl, hPos]
  have hpre : bufPreSweep m1 m2 = mktOf m1 := by
    have hst : (mktOf m1).status ≠ STATUS_WINDDOWN := by
      rw [hm1, hRes]
      decide
    unfold bufPreSweep
    simp [hst, ht1, ht2']
    rw [← ht1]
  have hRouting : BufResolvedRouting m1 m2 := by
    simp only [BufResolvedRouting]
    rw [hpre, ite_eq_left ht1, hm2, hM, dustSweepSpec_snd_indep, hm1]
    exact ⟨by rw [dustSweepSpec_totalPosPnl, hPos]
              exact Nat.zero_le _, rfl⟩
  have hBmono : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat := by
    show (mktOf m2).buffer.toNat ≤ (mktOf m1).buffer.toNat
    rw [hm1, hm2, hBufEq]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have hImono : acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat := by
    intro hauth
    have hdet : decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero) = true :=
      decide_eq_true (hm1 ▸ (hauth : (mktOf m1).insuranceAuth ≠ Pubkey.zero))
    show (mktOf m1).insurance.toNat ≤ (mktOf m2).insurance.toNat
    rw [hm1, hm2, hInsEq]
    simp [hdet]
    split
    all_goals try simp only [UInt64.toNat_zero]
    all_goals omega
  have hSweep : BufResolvedSweep m1 m2 := ⟨Or.inr hS1, hS2, hF2, hBmono, hRouting⟩
  exact ⟨hSweep, mktInsStepLaw_of_resolveRecord hS2 hF2 hImono,
    mktBufStepLaw_of_resolveRecord hSweep⟩

/-- At zero shares, the existing insurance trace cannot reduce active insurance NAV. -/
private theorem zeroShares_nav {cap I F : Nat} {last : Nat × Nat × Nat × Bool}
    (trace : InsPoolTrace cap (I, F, 0, false) last) :
    last.2.2.1 = 0 ∧ (last.2.2.2 = false → I + F ≤ last.1 + last.2.1) := by
  induction trace with
  | refl => exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | @snoc pre post _ step ih =>
    rcases pre with ⟨i, f, sh, resolved⟩
    obtain ⟨hS, hNav⟩ := ih
    dsimp only at hS hNav ⊢
    cases step
    all_goals first
      | (refine ⟨hS, fun hr => ?_⟩
         dsimp only at hr
         exact absurd hr (by decide))
      | omega
      | (refine ⟨by simp [hS], fun hr => ?_⟩
         dsimp only at hr
         have := hNav hr
         dsimp only
         omega)

/-- A signed Core withdrawal at unchanged zero shares is outside `CombinedInsStep`.
That relation's Core constructor explicitly excludes the pool authority's signature. -/
theorem combinedInsStep_withdrawal_obstruction {perc pool : Pubkey} {cap I F J G : Nat}
    (decrease : J + G < I + F) :
    ¬ CombinedInsStep perc pool cap (I, F, 0, false) (J, G, 0, false) := by
  intro step
  have initial : (I, F, 0, false).2.2.2 = true → (I, F, 0, false).2.1 = 0 := by
    intro h
    cases h
  have trace := combinedInsStep_refines_insPoolTrace step initial
  have nav := (zeroShares_nav trace).2 rfl
  dsimp only at nav
  omega

/-- Both market laws for an actual compiled signed insurance withdrawal.
The signer membership comes from the serialized handler's signer check. -/
theorem compiled_withdrawInsurance_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Percolator.Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      (acctMktInsurance m2).toNat < (acctMktInsurance m1).toNat ∧
      acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨b, auth, -, hNZ, hAuth, hPos, hLe, -, -, pre, result⟩ :=
    AbstractVaultSpecs.handleWithdrawInsurance_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, hM2⟩ := result.stateCommit
  have hRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← hRead] at hNZ hAuth hLe
  have hSub : (acctMktInsurance m2).toNat + (byteArrayReadU64 ix 1).toNat =
      (acctMktInsurance (b.acct 1)).toNat := by
    change (Market.readBytes m2.data).insurance.toNat + (byteArrayReadU64 ix 1).toNat =
      (Market.readBytes (b.acct 1).data).insurance.toNat
    have he := congrArg UInt64.toNat (congrArg Market.insurance hM2)
    rw [UInt64.toNat_sub_of_le _ _ hLe] at he
    have hn := UInt64.le_iff_toNat_le.mp hLe
    dsimp only at he hn
    omega
  have hS : acctMktStatus m2 = acctMktStatus (b.acct 1) := congrArg Market.status hM2
  have hF : acctMktInsFronted m2 = acctMktInsFronted (b.acct 1) := congrArg Market.insFronted hM2
  have law := (core_withdrawInsurance_mktInsStepLaw bounds policy hNe22 run).1
    (b.key 1) (b.acct 1) m2 pre.stPresent hm2
  have positive : 0 < (byteArrayReadU64 ix 1).toNat := by
    simpa using UInt64.lt_iff_toNat_lt.mp hPos
  refine ⟨b.key 1, b.acct 1, m2, pre.stPresent, hm2, hNZ,
    (show acctMktInsuranceAuth (b.acct 1) = b.key 2 from hAuth) ▸ auth.signer,
    by omega, hF, hS, law,
    mktBufStepLaw_of_withdrawInsuranceRecord hS
      (congrArg UInt64.toNat (congrArg Market.buffer hM2)) (congrArg UInt64.toNat hF)⟩

end Percolator.Verify.AbstractCoreInsBufLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreInsBufLink."
