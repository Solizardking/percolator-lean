import Percolator.Verify.AbstractVaultLpWitnessFixture
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene
/-!
Compiled non-vacuity steps for `VaultLpStep.vaultSetMatcherCpi` (Op 1 + Core Op 22) and
active-AMM (`paused = 0`) takeover exclusion (#131, #150, #171).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultPackCompiled
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.SimpleOps TypedChainComposition TypedCoreOwnerScopedNi AbstractOpenOwnerBase
open AbstractShareLedgerTrace AbstractVaultLpNavMath AbstractVaultLpDeferredCpi AbstractVaultLpVaultLink
open AbstractVaultLpReceiptNi AbstractVaultLpDelta AbstractVaultLpStep AbstractVaultLpHistory
open AbstractVaultLpWitnessFixture AbstractCpiWitnessKit

theorem of_svm_err {x : SvmStep Unit} {c : UInt64}
    (h : (match x with | .err code _ => code == c | .ok () _ => false) = true) : ∃ s, x = .err c s := by
  cases x with
  | ok u _ =>
    cases u
    cases h
  | err code s => exact (beq_iff_eq.mp h) ▸ ⟨s, rfl⟩
theorem ro_of_all {ms : List TxAccMeta} {k : Pubkey}
    (h : ms.all (fun m => !m.isWritable || m.key != k) = true) : ∀ m ∈ ms, m.isWritable = true → m.key ≠ k := by
  intro m hm hw
  have h1 := List.all_eq_true.mp h m hm
  rw [hw] at h1
  simpa using h1
theorem sampleDb0_stride_bound (k : Pubkey) :
    (sampleDb0.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  have hAll : sampleAccts0.all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
    decide +kernel
  unfold Chain.acctOrEmpty sampleDb0
  dsimp only
  cases h : sampleAccts0.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h))
def mkNonDupBundle {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {n : Nat} (hB : AgaveTxBounds c metas sg ix) (hLen : n ≤ metas.length)
    (hNd : (txAccSpecs c metas sg).all (fun s => !s.isDup) = true) : TxSlotBundle c metas sg ix progId n :=
  { hB := hB, hLen := hLen, nonDup := fun _ => true, hNonDup := fun i _ => by
      simpa using List.all_eq_true.mp hNd _ (List.getElem_mem (l := txAccSpecs c metas sg) (n := i.val)
        (by rw [txAccSpecs_length]
            exact Nat.lt_of_lt_of_le i.isLt hLen)) }

def setPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨samplePayerKey, false⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨concreteTypedWorld.progId, false⟩, ⟨sampleAmmCtxKey, false⟩]
def setPvSigners : List Pubkey := [sampleVaultKey]
def setPvIx : ByteArray := ByteArray.mk #[1]
def setCoreMetas : List TxAccMeta := [⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩, ⟨sampleAmmCtxKey, false⟩]
def setCoreSigners : List Pubkey := [sampleVaultAuthPda]
def setCoreIx : ByteArray := ByteArray.mk #[22]

theorem witness_vaultSetMatcherCpi_step :
    ∃ c' postPfl, VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧ (pflOf postPfl).matcherCtx = sampleAmmCtxKey := by
  let setPvS0 := serializeTxWithCpi sampleDb0 setPvMetas setPvSigners setPvIx sampleVaultLpConfig.vaultProgId
    deferredCoreCpiHandler
  let setCoreS0 := serializeTx sampleDb0 setCoreMetas setCoreSigners setCoreIx sampleVaultLpConfig.w.progId
  have setPv_bounds : AgaveTxBounds sampleDb0 setPvMetas setPvSigners setPvIx :=
    ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
  have setCore_bounds0 : AgaveTxBounds sampleDb0 setCoreMetas setCoreSigners setCoreIx :=
    ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
  let bPv := mkNonDupBundle (progId := sampleVaultLpConfig.vaultProgId) (n := 6) setPv_bounds (by decide)
    (by decide +kernel : (txAccSpecs sampleDb0 setPvMetas setPvSigners).all (fun s => !s.isDup) = true)
  let setPvPost := stepPost (handleSetVaultMatcher ACC_MEM_LO setPvS0)
  have hPvRun : handleSetVaultMatcher ACC_MEM_LO setPvS0 = .ok () setPvPost :=
    of_stepOkVal (by decide +kernel : stepOkVal (handleSetVaultMatcher ACC_MEM_LO setPvS0) () = true)
  obtain ⟨setCorePost, hCoreRun, hMcW0⟩ := checkedResult_ok (post := fun t => t.readU64 (AccountView.dataPtr
    (accPtr ACC_MEM_LO (txAccSpecs sampleDb0 setCoreMetas setCoreSigners) 0) + PflOff.matcherCtx) =
    sampleAmmCtxKey.w0) (by decide +kernel : checkedResult (handleSetPortfolioMatcher ACC_MEM_LO setCoreS0) _ = true)
  let db1 := commitTx sampleDb0 setPvMetas setPvSigners setPvPost
  have hFrame := pv_setMatcher_commit_frame setPv_bounds hPvRun
  have hInDb : setCoreMetas.all (fun x => (sampleDb0.accts x.key).isSome) = true := by decide +kernel
  have hCoreEq : ∀ m ∈ setCoreMetas, db1.accts m.key = sampleDb0.accts m.key := fun m hm =>
    hFrame m.key _ (Option.isSome_iff_exists.mp (List.all_eq_true.mp hInDb m hm)).choose_spec
  obtain ⟨hSerEq, hBndLift⟩ := serializeTx_commit_eq (progId := sampleVaultLpConfig.w.progId)
    (coreSigners := setCoreSigners) (coreIx := setCoreIx) hCoreEq
  have hCorePost : handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx db1 setCoreMetas setCoreSigners setCoreIx sampleVaultLpConfig.w.progId) = .ok () setCorePost := by
    rw [hSerEq]
    exact hCoreRun
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0
      (commitTx db1 setCoreMetas setCoreSigners setCorePost) :=
    .vaultSetMatcherCpi setPvMetas setPvSigners setPvIx setPvPost bPv rfl rfl rfl hPvRun setCoreMetas
      setCoreSigners setCoreIx setCorePost (hBndLift setCore_bounds0) ⟨by decide, by decide, rfl, rfl, rfl⟩ hCorePost
  have hPfl1 := (hFrame sampleLpPflKey sampleLpPflAcct sample_pfl_lk).trans sample_pfl_lk
  have hOpen1 := AbstractVaultLpStepProof.openPortfolio_of_owner_data sample_pfl_open sample_pfl_lk hPfl1 rfl rfl
  obtain ⟨postPfl, hPostPfl, hRes, _, _⟩ :=
    AbstractVaultLpCoreCpi.core_setPortfolioMatcher_signed_delta hOpen1 hPfl1 (hBndLift setCore_bounds0) hCorePost
  have hBind : (pflOf postPfl).matcherCtx = sampleAmmCtxKey := by
    rcases hRes with hEq | hB
    · exfalso
      have hSpEq : txAccSpecs db1 setCoreMetas setCoreSigners = txAccSpecs sampleDb0 setCoreMetas setCoreSigners :=
        have hAux : ∀ ms sRev, (∀ m ∈ ms, m ∈ setCoreMetas) →
            txAccSpecsAux db1 setCoreMetas setCoreSigners sRev ms =
              txAccSpecsAux sampleDb0 setCoreMetas setCoreSigners sRev ms := fun ms sRev hSub => by
          induction ms generalizing sRev with
          | nil => rfl
          | cons m rest ih =>
            unfold txAccSpecsAux Chain.acctOrEmpty
            rw [hCoreEq m (hSub m (List.Mem.head _)), ih _ (fun x hx => hSub x (List.Mem.tail _ hx))]
        hAux setCoreMetas [] (fun _ h => h)
      have hNd0_b : ((txAccSpecs sampleDb0 setCoreMetas setCoreSigners)[0]'(by
          rw [txAccSpecs_length]
          decide)).isDup = false := by decide +kernel
      have hRd := commitTx_slot_readU64 db1 setCoreMetas setCoreSigners setCorePost (j := 0) (by decide) rfl
        (by simp only [hSpEq]
            exact hNd0_b) (by decide) hPostPfl PflOff.matcherCtx.toNat (by
          rw [hEq]
          decide +kernel) (by
          rw [hSpEq]
          decide +kernel)
      rw [hEq, hSpEq] at hRd
      exact (by decide : (0 : UInt64) ≠ sampleAmmCtxKey.w0)
        ((by decide +kernel : byteArrayReadU64 sampleLpPflAcct.data PflOff.matcherCtx.toNat = 0) ▸ (hRd.trans hMcW0))
    · exact congrArg PortfolioHeader.matcherCtx hB.2.2.1
  exact ⟨_, postPfl, hStep, hPostPfl, hBind⟩

theorem witness_vaultSetMatcherCpi_headline :
    ∃ c' postPfl postRec,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      c'.accts sampleLpPflKey = some postPfl ∧ (pflOf postPfl).matcherCtx = sampleAmmCtxKey ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda c' sampleLpPflKey ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDb0 sampleVaultKey) (vaultTotalShares c' sampleVaultKey) ∧
      VaultLiveAt sampleVaultProgId sampleVaultKey c' ∧
      c'.accts sampleOtherRecKey = some postRec ∧ postRec.data = sampleOtherRecAcct.data := by
  obtain ⟨c', p1, step, hP1, hBind⟩ := witness_vaultSetMatcherCpi_step
  obtain ⟨⟨postPfl, hPfl, hOpen, _, hNav⟩, hLive, ⟨postRec, hRec, _, hData, _, _, _⟩⟩ :=
    vault_lp_step_rule_bounded_ni step sample_pfl_open sample_pfl_lk
      sample_vault_live.1 sample_rec_protected sample_otherRec_lk
  exact ⟨c', postPfl, postRec, step, hPfl, (Option.some.inj (hPfl.symm.trans hP1)) ▸ hBind,
    hOpen, hNav (fun h => nomatch h), hLive, hRec, hData⟩

def sampleMktKey : Pubkey := ⟨0x4d4b545f4b455900, 0x0000000000000010, 0, 16⟩
def sampleVictimPflKey : Pubkey := ⟨0x56494354494d5f50, 0x464c000000000011, 0, 17⟩
def sampleFeeTokKey : Pubkey := ⟨0x4645455f544f4b00, 0x0000000000000012, 0, 18⟩
def sampleFeedKey : Pubkey := ⟨0x4f5241434c455f46, 0x4545440000000013, 0, 19⟩
def sampleTakeoverAccts : List ChainAcct :=
  [wAcct sampleVaultKey sampleVaultProgId 2000000 (wWord (MAGIC_PVAULT.toUInt64 ||| ((253 : UInt64) <<< 32) |||
    ((1 : UInt64) <<< 40)) ++ wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++
    wPub sampleLpPflKey ++ wPub sampleFeeTokKey ++ wWord 0 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++
    wWord 100000), sampleAmmCtxAcct, sampleDexAcct,
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 (wWord (MAGIC_MARKET.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
    wWord 1 ++ wPub concreteTypedWorld.dexKey ++ wZeros 416),
   wAcct sampleVictimPflKey concreteTypedWorld.progId 1000000 samplePflData,
   wAcct sampleFeeTokKey splTokenProgId 1000000 (wTokData sampleMintKey sampleVaultAuthPda 0),
   sampleMintAcct, sampleDexVaultAcct, sampleTokProgAcct,
   wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++
    wPub sampleAmmCtxKey ++ wZeros 832),
   sampleVaultAuthAcct, sampleCoreProgAcct, wAcct sampleFeedKey systemProgId 1000000 (wZeros 64)]
def sampleDbTakeover : AccountDb :=
  { slot := 10, accts := fun k => sampleTakeoverAccts.find? (fun a => a.key == k),
    keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h }
def takeoverMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleAmmCtxKey, false⟩, ⟨concreteTypedWorld.dexKey, true⟩,
   ⟨sampleMktKey, true⟩, ⟨sampleVictimPflKey, true⟩, ⟨sampleFeeTokKey, true⟩, ⟨sampleMintKey, false⟩,
   ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨concreteTypedWorld.progId, false⟩, ⟨sampleFeedKey, false⟩]
def sActiveAmmTakeover : SvmState :=
  serializeTx sampleDbTakeover takeoverMetas [] (ByteArray.mk #[4] ++ wWord 100) sampleVaultProgId

theorem witness_active_amm_takeover_rejected_exact :
    ∃ sErr, handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover = .err VErr.matcherNotAllowed sErr :=
  of_svm_err (by decide +kernel : (match handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover with
    | .err code _ => code == VErr.matcherNotAllowed | .ok () _ => false) = true)
theorem witness_active_amm_takeover_excluded (t : SvmState) :
    handleVaultTakeoverLiquidate ACC_MEM_LO sActiveAmmTakeover ≠ .ok () t := by
  obtain ⟨_, h⟩ := witness_active_amm_takeover_rejected_exact
  rw [h]
  intro h2
  cases h2

end Percolator.Verify.AbstractVaultPackCompiled
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultPackCompiled."