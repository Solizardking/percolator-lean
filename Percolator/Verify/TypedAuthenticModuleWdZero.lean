import Percolator.Verify.TypedAuthenticModuleWdPost
import Percolator.Verify.TypedAuthenticModuleWithdrawFrame

/-!
Helper lemmas for `.committed`-mode `InsuranceModule.handleWithdraw`:
1. `wdPreWrites_mkt_key_eq`: extracts `readPubkey s (keyPtr a.market) = readPubkey s (a.pool.dataPtr + market)`
   directly from `wdPreWrites` before market spans are established.
2. `wd_zero_pay_step`: handles the `pay = 0` branch (`c' = cMid`, no Core CPI executed).
-/
namespace Percolator.Verify.TypedAuthenticModuleWdZero

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleWithdrawStage
open Percolator.Verify.AbstractAuthenticLinkedMidInv Percolator.Verify.TypedAuthenticModulePoolHelpers
open Percolator.Verify.TypedAuthenticModuleWdPost Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedShareLedgerIns

theorem wdPreWrites_mkt_key_eq {kind : UInt8} {input : Ptr} {s pre : SvmState}
    {a : InsLiquidityAccounts} {b c t d k ins pay nt : UInt64}
    (hAdm : InsLiquidityAdmission a input s)
    (hRun : wdPreWrites kind input s = .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    readPubkey s (AccountView.keyPtr a.market) = readPubkey s (a.pool.dataPtr + InsPoolOff.market) := by
  unfold wdPreWrites at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  have hInj := SvmStep.ok.inj (hAdm.parsed.1.symm.trans hparse)
  have hP0 : a.pool = pool := (Prod.mk.inj (Prod.mk.inj hInj.1).2).1
  have h1 : a.receipt = receipt := (SvmStep.ok.inj (hAdm.parsed.2.2.2.1.symm.trans (hP0 ▸ hcursor))).1
  have h2 : a.owner = owner := (SvmStep.ok.inj (hAdm.parsed.2.2.2.2.1.symm.trans (h1 ▸ hcursor_1))).1
  have h3 : a.dex = dex := (SvmStep.ok.inj (hAdm.parsed.2.2.2.2.2.1.symm.trans (h2 ▸ hcursor_2))).1
  have h4 : a.market = mkt := (SvmStep.ok.inj (hAdm.parsed.2.2.2.2.2.2.1.symm.trans (h3 ▸ hcursor_3))).1
  rw [hP0, h4]
  exact hreq_9

theorem wd_zero_pay_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {written : SvmState} {bSh newTot : UInt64}
    (isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hLen10 : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs s1.chain metas sg)[j.val]'(txAccSpecs_length s1.chain metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen10)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hK0 : (metas[0]'(by omega)).key = if isBuf then t.bufPool else t.insPool)
    (hK4 : (metas[4]'(by omega)).key = t.key)
    (hOwn0 : (s1.chain.acctOrEmpty (metas[0]'(by omega)).key).owner = t.moduleId)
    (hOwn1 : (s1.chain.acctOrEmpty (metas[1]'(by omega)).key).owner = t.moduleId)
    (hRecSz : (s1.chain.acctOrEmpty (metas[1]'(by omega)).key).data.size = InsRecOff.size.toNat)
    (hFrWr : MemStackOr (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) written (fun x =>
      let specs := txAccSpecs s1.chain metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length s1.chain metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length s1.chain metas sg ▸ by omega)).dataLen x))
    (hPoolOnly : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0))
        InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
        InsPoolOff.totalShares) 8 x →
      written.mem x = (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).mem x)
    (hTotWr0 : written.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
      InsPoolOff.totalShares) = newTot)
    (hBurnLt : bSh.toNat < if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)
    (hNewTotNat : newTot.toNat =
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - bSh.toNat) :
    let c' := commitTx s1.chain metas sg written
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ WdPostFacts isBuf s1 s2 := by
  intro c'
  let poolKey := if isBuf then t.bufPool else t.insPool
  let otherKey := if isBuf then t.insPool else t.bufPool
  have hPb0 : PoolBound t s1.chain poolKey (if isBuf then 1 else 0) s1.nav.market
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    cases isBuf
    · exact s1.bound.insurancePool
    · exact s1.bound.bufferPool
  have hPbO : PoolBound t s1.chain otherKey (if isBuf then 0 else 1) s1.nav.market
      (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares) := by
    cases isBuf
    · exact s1.bound.bufferPool
    · exact s1.bound.insurancePool
  have hNeOP : otherKey ≠ poolKey := by
    cases isBuf
    · exact t.distinct.symm
    · exact t.distinct
  obtain ⟨hInv', hFrz'⟩ := cMid_preserves_inv bounds hLen10 hNd hW0 hW1 hFrWr hInv hOwn0 hOwn1
    env.modNeCore env.modNeSpl
  have hNe40 : t.key ≠ (metas[0]'(by omega)).key :=
    hK4 ▸ txAccSpecs_nonDup_key_ne s1.chain metas sg (by omega) (by omega) (by decide) (hNd 4) (hNd 0)
  have hNe41 : t.key ≠ (metas[1]'(by omega)).key :=
    hK4 ▸ txAccSpecs_nonDup_key_ne s1.chain metas sg (by omega) (by omega) (by decide) (hNd 4) (hNd 1)
  obtain ⟨mPost, hmPost, hmPO, hmPD, _⟩ := (cMid_accts_other bounds hLen10 hNd hFrWr hNe40 hNe41).1
    s1.nav.market s1.bound.market
  have hMktIdEq : byteArrayReadU64 mPost.data MktOff.marketId.toNat =
      byteArrayReadU64 s1.nav.market.data MktOff.marketId.toNat := by rw [hmPD]
  obtain ⟨hPb0', hFr0'⟩ := pool_slot0_bound_and_frame bounds hLen10 hNd hW0 hW1 hK0 hFrWr hPoolOnly
    hTotWr0 rfl hPb0 hMktIdEq
  have hNeO1 : otherKey ≠ (metas[1]'(by omega)).key := by
    obtain ⟨pOth, hpOth, _, hSzOth, _, _, _, _, _⟩ := hPbO
    intro hEq
    rw [← hEq, acctOrEmpty_eq_of_lookup hpOth] at hRecSz
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    have h136 : InsRecOff.size.toNat = 136 := rfl
    omega
  have hPbO' := unaffected_pool_bound hPbO (fun p hp => by
    obtain ⟨p', hp', hO', hD', _⟩ := (cMid_accts_other bounds hLen10 hNd hFrWr (hK0.symm ▸ hNeOP) hNeO1).1 p hp
    exact ⟨p', hp', hO', hD'⟩) hMktIdEq
  have hMktEq : mktOf mPost =
      if isBuf then { mktOf s1.nav.market with buffer := (mktOf s1.nav.market).buffer - 0 }
      else { mktOf s1.nav.market with insurance := (mktOf s1.nav.market).insurance - 0 } := by
    have hEqM : mktOf mPost = mktOf s1.nav.market := by
      unfold mktOf
      rw [hmPD]
    rw [hEqM]
    cases isBuf
    · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.sub_zero]
    · simp only [↓reduceIte, UInt64.sub_zero]
  refine ⟨hInv', hFrz', wd_build_post (pay := 0) isBuf s1 hGood hDex hmPost hmPO (congrArg ByteArray.size hmPD) hMktEq
    (by cases isBuf
        · exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
        · exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hBurnLt hNewTotNat
    (Nat.zero_le _)
    (by cases isBuf
        · exact hPb0'
        · exact hPbO')
    (by cases isBuf
        · exact hPbO'
        · exact hPb0')
    (fun _ d1 d2 hD1 hD2 => by
      have hNeD0 : w.dexKey ≠ (metas[0]'(by omega)).key := fun hEq => by
        obtain ⟨d, _, hdL, hdI, _⟩ := hInv
        rw [← hEq, acctOrEmpty_eq_of_lookup hdL] at hOwn0
        exact env.modNeCore (hOwn0.symm.trans hdI.1)
      have hNeD1 : w.dexKey ≠ (metas[1]'(by omega)).key := fun hEq => by
        obtain ⟨d, _, hdL, hdI, _⟩ := hInv
        rw [← hEq, acctOrEmpty_eq_of_lookup hdL] at hOwn1
        exact env.modNeCore (hOwn1.symm.trans hdI.1)
      obtain ⟨dm, hdm, _, hdmD, _⟩ := (cMid_accts_other bounds hLen10 hNd hFrWr hNeD0 hNeD1).1 d1 hD1
      have hEq := Option.some.inj (hD2.symm.trans hdm)
      rw [hEq]
      unfold dexOf
      rw [hdmD]
      simp only [UInt64.sub_zero])
    (fun hB => by
      subst hB
      exact hFr0')
    (fun _ v1 v2 hV1 hV2 _ => by
      obtain ⟨_, vL, _, _, _, _, hvL, hvI, _, _, _, _, _, _⟩ := id hInv
      have hNeV0 : w.vaultKey ≠ (metas[0]'(by omega)).key := by
        intro hEq
        rw [← hEq, acctOrEmpty_eq_of_lookup hvL] at hOwn0
        exact env.modNeSpl (hOwn0.symm.trans hvI.1)
      have hNeV1 : w.vaultKey ≠ (metas[1]'(by omega)).key := by
        intro hEq
        rw [← hEq, acctOrEmpty_eq_of_lookup hvL] at hOwn1
        exact env.modNeSpl (hOwn1.symm.trans hvI.1)
      obtain ⟨vm, hvm, _, hvmD, _⟩ := (cMid_accts_other bounds hLen10 hNd hFrWr hNeV0 hNeV1).1 v1 hV1
      have hEq := Option.some.inj (hV2.symm.trans hvm)
      rw [hEq, hvmD])⟩

#print axioms wdPreWrites_mkt_key_eq
#print axioms wd_zero_pay_step
end Percolator.Verify.TypedAuthenticModuleWdZero
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWdZero."
