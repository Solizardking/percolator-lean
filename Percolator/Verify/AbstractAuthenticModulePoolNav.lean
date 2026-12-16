import Percolator.Verify.AbstractAuthenticModuleDepExtract
import Percolator.Verify.AbstractAuthenticModulePoolHelpers
import Percolator.Verify.AbstractCpiWitnessKit

/-!
Tier-2 `AbstractPoolWorld` refinement for `.committed`-mode `InsuranceModule` liquidity
operations (`deposit` / `withdraw` across insurance `isBuf = false` and buffer `isBuf = true`).
-/
namespace Percolator.Verify.AbstractAuthenticModulePoolNav
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
open Percolator.InsuranceModule Percolator.Verify.TypedChainComposition Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.AbstractAuthenticModulePoolHelpers Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.AbstractCoreLiveInsBuf
open Percolator.Verify.AbstractCoreLiveClaim Percolator.Verify.AbstractCoreLiveTradeCore
open Percolator.Verify.TypedCorePoolNavComplete

theorem commitTx_eq_of_mem_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) {s1 s2 : SvmState}
    (hMem : s1.mem = s2.mem) : commitTx c metas sg s1 = commitTx c metas sg s2 :=
  AbstractCpiWitnessKit.commitTx_congr_mem c metas sg hMem

theorem poolOp_kind (isWithdraw isBuf : Bool) :
    (if isWithdraw then poolWithdrawOp (if isBuf then 1 else 0) else poolDepositOp (if isBuf then 1 else 0)) =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance) := by
  cases isWithdraw
  all_goals cases isBuf
  all_goals rfl

theorem poolCashOff_kind (isBuf : Bool) :
    poolCashOff (if isBuf then 1 else 0) = if isBuf then MktOff.buffer else MktOff.insurance := by
  solve
  | cases isBuf
    · rfl
    · rfl
    all_goals solve | assumption | rfl | simp_all | omega | grind
  | assumption
  | rfl
  | trivial
  | simp_all
  | omega
  | apply poolOp_kind
    all_goals first | assumption | rfl | omega
  | grind

theorem extSigner_singleton {isOff : Pubkey → Prop} {al pd : Pubkey → Prop} {sg : List Pubkey} {k : Pubkey}
    (h : ExtendedSignerOk isOff al pd sg) (hk : k ∈ sg) : ExtendedSignerOk isOff al pd [k] :=
  fun _ hx => List.mem_singleton.mp hx ▸ h k hk

theorem extSigner_pda {w : TypedWorld} {t : Tracking w} (env : ModuleEnv w t) (isBuf : Bool) :
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas [if isBuf then t.bufPool else t.insPool] :=
  fun _ hx => by
    rw [List.mem_singleton.mp hx]
    cases isBuf
    · exact Or.inr ⟨env.insInbound, env.insOffCurve⟩
    · exact Or.inr ⟨env.bufInbound, env.bufOffCurve⟩

/-- Extended withdraw post-state facts: `PoolNavEdgeFacts` plus branch-specific invariants. -/
abbrev WdPostFacts {w : TypedWorld} {t : Tracking w} (isBuf : Bool) (s1 s2 : Snapshot t) : Prop :=
  PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
    ((isBuf = false → (acctMktInsurance s1.nav.market).toNat * s2.nav.insuranceShares ≤
        (acctMktInsurance s2.nav.market).toNat * s1.nav.insuranceShares ∧ s2.nav.buffer = s1.nav.buffer) ∧
     (isBuf = true → s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer.cumCharged = s1.nav.buffer.cumCharged ∧
      (∀ d1 d2, s1.chain.accts w.dexKey = some d1 → s2.chain.accts w.dexKey = some d2 →
        dexOf d2 = { dexOf d1 with
          totalBuffer := (dexOf d1).totalBuffer - ((mktOf s1.nav.market).buffer - (mktOf s2.nav.market).buffer),
          vaultBalance := (dexOf d1).vaultBalance - ((mktOf s1.nav.market).buffer - (mktOf s2.nav.market).buffer) }) ∧
      (∀ p1 p2, s1.chain.accts t.bufPool = some p1 → s2.chain.accts t.bufPool = some p2 →
        p2.data.size = p1.data.size ∧ ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d) ∧
      (∀ v1 v2, s1.chain.accts w.vaultKey = some v1 → s2.chain.accts w.vaultKey = some v2 →
        v2.data.size = 165 → byteArrayReadU32 v2.data 109 = byteArrayReadU32 v1.data 109)))

/-- Tier-2 abstract pool step unifying deposit & withdraw across insurance & buffer pools. -/
def AbstractPoolStep (isWithdraw isBuf : Bool) (delta minted newTot : UInt64)
    (mPre mPost : ChainAcct) (nav1 : PoolNavState) : Prop :=
  mPost.owner = mPre.owner ∧ mPost.data.size = mPre.data.size ∧
  (if isWithdraw then
    (if isBuf then mktOf mPost = { mktOf mPre with buffer := (mktOf mPre).buffer - delta } ∧ delta ≤ (mktOf mPre).buffer
     else mktOf mPost = { mktOf mPre with insurance := (mktOf mPre).insurance - delta } ∧
       delta ≤ (mktOf mPre).insurance) ∧
    minted.toNat < (if isBuf then nav1.buffer.totalShares else nav1.insuranceShares) ∧
    newTot.toNat = (if isBuf then nav1.buffer.totalShares else nav1.insuranceShares) - minted.toNat ∧
    delta.toNat ≤ (minted.toNat * (if isBuf then (acctMktBuffer mPre).toNat else (acctMktInsurance mPre).toNat)) /
      (if isBuf then nav1.buffer.totalShares else nav1.insuranceShares)
   else
    (if isBuf then mktOf mPost = { mktOf mPre with buffer := (mktOf mPre).buffer + delta } ∧
      (mktOf mPre).buffer.toNat + delta.toNat < 2 ^ 64
     else mktOf mPost = { mktOf mPre with insurance := (mktOf mPre).insurance + delta } ∧
      (mktOf mPre).insurance.toNat + delta.toNat < 2 ^ 64) ∧
    acctMktStatus mPre = STATUS_ACTIVE ∧
    0 < (if isBuf then (acctMktBuffer mPre).toNat
         else (acctMktInsurance mPre).toNat + (acctMktInsFronted mPre).toNat) ∧
    minted.toNat = (delta.toNat * (if isBuf then nav1.buffer.totalShares else nav1.insuranceShares)) /
      (if isBuf then (acctMktBuffer mPre).toNat
       else (acctMktInsurance mPre).toNat + (acctMktInsFronted mPre).toNat) ∧
    newTot.toNat = (if isBuf then nav1.buffer.totalShares else nav1.insuranceShares) + minted.toNat)

/-- Parametric Tier-2 pool refinement theorem covering ALL 4 `(isWithdraw, isBuf)` transitions. -/
theorem abstractPoolStep_preserves_nav {w : TypedWorld} {t : Tracking w} {c' : Chain}
    {mPost : ChainAcct} {delta minted newTot : UInt64} (isWithdraw isBuf : Bool) (s1 : Snapshot t)
    (hGood : s1.nav.Good) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hMktPost : c'.accts t.key = some mPost)
    (hStep : AbstractPoolStep isWithdraw isBuf delta minted newTot s1.nav.market mPost s1.nav)
    (hInsPb : PoolBound t c' t.insPool 0 mPost (if isBuf then s1.nav.insuranceShares else newTot.toNat))
    (hBufPb : PoolBound t c' t.bufPool 1 mPost (if isBuf then newTot.toNat else s1.nav.buffer.totalShares))
    (hBufDex : isWithdraw = true → isBuf = true → ∀ d1 d2, s1.chain.accts w.dexKey = some d1 →
      c'.accts w.dexKey = some d2 → dexOf d2 = { dexOf d1 with
        totalBuffer := (dexOf d1).totalBuffer - delta, vaultBalance := (dexOf d1).vaultBalance - delta })
    (hBufFr : isWithdraw = true → isBuf = true → ∀ p1 p2, s1.chain.accts t.bufPool = some p1 →
      c'.accts t.bufPool = some p2 → p2.data.size = p1.data.size ∧
        ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d)
    (hVltNn : isWithdraw = true → isBuf = true → ∀ v1 v2, s1.chain.accts w.vaultKey = some v1 →
      c'.accts w.vaultKey = some v2 → v2.data.size = 165 →
      byteArrayReadU32 v2.data 109 = byteArrayReadU32 v1.data 109) :
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧ s2.nav.Good ∧
      (if isWithdraw then WdPostFacts isBuf s1 s2 else PoolNavEdgeFacts t.cap s1.nav s2.nav) := by
  obtain ⟨hMOwn, hMSz, hTail⟩ := hStep
  have hMktEq : mktOf mPost = { mktOf s1.nav.market with
      insurance := if isBuf then (mktOf s1.nav.market).insurance
        else if isWithdraw then (mktOf s1.nav.market).insurance - delta else (mktOf s1.nav.market).insurance + delta,
      buffer := if isBuf then
          (if isWithdraw then (mktOf s1.nav.market).buffer - delta else (mktOf s1.nav.market).buffer + delta)
        else (mktOf s1.nav.market).buffer } := by
    cases isWithdraw
    all_goals cases isBuf
    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hTail ⊢
    all_goals exact hTail.1.1
  obtain ⟨hLive2, hId2, hInsA2, hBufA2, hCap2, hDex2, hSt2, hFr2, hIns2, hBuf2⟩ := mkt_post_bound_facts s1.bound.live
    s1.bound.marketId s1.bound.insuranceAuthority s1.bound.bufferAuthority s1.bound.cap hDex hMOwn hMSz hMktEq
  have hZero2 : ResolvedFrontedZero mPost := fun hRes => hFr2 ▸ hGood.1 (hSt2.symm.trans hRes)
  cases isBuf with
  | false =>
    have hCash2 : s1.nav.buffer.cash = (acctMktBuffer mPost).toNat :=
      s1.bound.cash.trans (congrArg UInt64.toNat hBuf2).symm
    simp only [Bool.false_eq_true, ↓reduceIte] at hInsPb hBufPb
    let s2 : Snapshot t := ⟨c', ⟨mPost, newTot.toNat, s1.nav.buffer⟩,
      ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, hCash2⟩⟩
    have hEdge (hStep : InsPoolStep t.cap s1.nav.insurance s2.nav.insurance) : PoolNavEdgeFacts t.cap s1.nav s2.nav :=
      ⟨.single hStep, .refl _, fun _ => Nat.le_refl _, fun h => absurd (hFr2 ▸ h) (Nat.lt_irrefl _)⟩
    cases isWithdraw
    · obtain ⟨hMktB, hStatAct, hNavPos, hMintEq, hNewTot⟩ := by simpa only [Bool.false_eq_true, ↓reduceIte] using hTail
      refine ⟨s2, rfl, hDex2,
        ⟨hZero2, hCash2,
          (show 0 < newTot.toNat from Nat.lt_of_lt_of_le hGood.2.2.1 (hNewTot ▸ Nat.le_add_right _ _)), hGood.2.2.2⟩,
        hEdge (by
          unfold PoolNavState.insurance
          dsimp only [s2]
          rw [show decide (acctMktStatus s1.nav.market = STATUS_RESOLVED) = false from hStatAct ▸ rfl,
            show decide (acctMktStatus mPost = STATUS_RESOLVED) = false from hSt2 ▸ hStatAct ▸ rfl,
            (congrArg UInt64.toNat hIns2).trans (u64_add_toNat_noWrap hMktB.2), hFr2, hNewTot, hMintEq]
          exact .deposit _ _ _ _ false hNavPos)⟩
    · obtain ⟨hMktB, hBurnLt, hNewTot, hPayBound⟩ := by simpa only [Bool.false_eq_true, ↓reduceIte] using hTail
      have hInsSub : (acctMktInsurance mPost).toNat = (acctMktInsurance s1.nav.market).toNat - delta.toNat :=
        (congrArg UInt64.toNat hIns2).trans (UInt64.toNat_sub_of_le _ _ hMktB.2)
      refine ⟨s2, rfl, hDex2,
        ⟨hZero2, hCash2, (show 0 < newTot.toNat from hNewTot.symm ▸ Nat.sub_pos_of_lt hBurnLt), hGood.2.2.2⟩,
        hEdge (by
          unfold PoolNavState.insurance
          dsimp only [s2]
          rw [hInsSub, hFr2, hSt2, hNewTot]
          exact .withdraw _ _ _ minted.toNat delta.toNat _ hBurnLt hPayBound), fun _ => ⟨by
          dsimp only [s2]
          rw [hInsSub, hNewTot, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib,
            Nat.mul_comm (acctMktInsurance s1.nav.market).toNat minted.toNat]
          exact Nat.sub_le_sub_left (Nat.le_trans (Nat.mul_le_mul_right _ hPayBound) (Nat.div_mul_le_self _ _)) _,
        rfl⟩, fun h => Bool.noConfusion h⟩
  | true =>
    simp only [↓reduceIte] at hInsPb hBufPb
    let b2 : BufferState := ⟨(acctMktBuffer mPost).toNat, newTot.toNat,
      if isWithdraw then s1.nav.buffer.cumIn else s1.nav.buffer.cumIn + delta.toNat,
      if isWithdraw then s1.nav.buffer.cumOut + delta.toNat else s1.nav.buffer.cumOut, s1.nav.buffer.cumCharged⟩
    let s2 : Snapshot t := ⟨c', ⟨mPost, s1.nav.insuranceShares, b2⟩,
      ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, rfl⟩⟩
    have hInsEq : s2.nav.insurance = s1.nav.insurance := by
      simp only [PoolNavState.insurance, s2, hIns2, hFr2, hSt2, ↓reduceIte]
      rfl
    cases isWithdraw with
    | false =>
      obtain ⟨hMktB, _, _, hMintEq, hNewTot⟩ := by simpa only [Bool.false_eq_true, ↓reduceIte] using hTail
      have hBufAdd : (acctMktBuffer mPost).toNat = s1.nav.buffer.cash + delta.toNat :=
        (congrArg UInt64.toNat hBuf2).trans ((u64_add_toNat_noWrap hMktB.2).trans (s1.bound.cash ▸ rfl))
      refine ⟨s2, rfl, hDex2,
        ⟨hZero2, rfl, hGood.2.2.1,
          (show 0 < newTot.toNat from Nat.lt_of_lt_of_le hGood.2.2.2 (hNewTot ▸ Nat.le_add_right _ _))⟩,
        hInsEq.symm ▸ .refl _, by
          dsimp only [s2, b2]
          rw [hBufAdd, hNewTot]
          exact .step (.refl _) (BufferStep.deposit delta.toNat minted.toNat), fun _ => by
          rw [← s1.bound.cash] at hMintEq
          change s1.nav.buffer.cash * newTot.toNat ≤ (acctMktBuffer mPost).toNat * s1.nav.buffer.totalShares
          rw [hBufAdd, hNewTot, Nat.mul_add, Nat.add_mul, Nat.mul_comm s1.nav.buffer.cash minted.toNat]
          exact Nat.add_le_add_left (hMintEq ▸ Nat.div_mul_le_self _ _) _,
        fun h => absurd (hFr2 ▸ h) (Nat.lt_irrefl _)⟩
    | true =>
      obtain ⟨hMktB, hBurnLt, hNewTot, hPayBound⟩ := by simpa only [↓reduceIte] using hTail
      have hBufSub : (acctMktBuffer mPost).toNat = s1.nav.buffer.cash - delta.toNat :=
        (congrArg UInt64.toNat hBuf2).trans ((UInt64.toNat_sub_of_le _ _ hMktB.2).trans (s1.bound.cash ▸ rfl))
      refine ⟨s2, rfl, hDex2,
        ⟨hZero2, rfl, hGood.2.2.1, (show 0 < newTot.toNat from hNewTot.symm ▸ Nat.sub_pos_of_lt hBurnLt)⟩,
        ⟨hInsEq.symm ▸ .refl _, by
          change BufferTrace s1.nav.buffer b2
          dsimp only [b2]
          rw [hBufSub, hNewTot]
          exact .step (.refl _) (BufferStep.withdraw minted.toNat delta.toNat (Nat.le_of_lt hBurnLt)
            (s1.bound.cash ▸ UInt64.le_iff_toNat_le.mp hMktB.2)
            (s1.bound.cash ▸ Nat.le_trans (Nat.mul_le_mul_right _ hPayBound) (Nat.div_mul_le_self _ _))),
          fun _ => by
          change s1.nav.buffer.cash * newTot.toNat ≤ (acctMktBuffer mPost).toNat * s1.nav.buffer.totalShares
          rw [hBufSub, hNewTot, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib,
            Nat.mul_comm s1.nav.buffer.cash minted.toNat]
          exact Nat.sub_le_sub_left
            (Nat.le_trans (Nat.mul_le_mul_right _ hPayBound) (s1.bound.cash ▸ Nat.div_mul_le_self _ _)) _,
          fun h => absurd (hFr2 ▸ h) (Nat.lt_irrefl _)⟩,
        ⟨fun h => Bool.noConfusion h, fun _ => ⟨hInsEq, rfl, fun d1 d2 hD1 hD2 => by
          have hSubEq : (mktOf s1.nav.market).buffer - (mktOf mPost).buffer = delta := by
            rw [congrArg Market.buffer hMktB.1]
            have hLeN := UInt64.le_iff_toNat_le.mp hMktB.2
            have hSub := UInt64.toNat_sub_of_le _ _ hLeN
            exact UInt64.toNat_inj.mp (by
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hSub ▸ Nat.sub_le _ _)), hSub]
              exact Nat.sub_sub_self hLeN)
          change dexOf d2 = { dexOf d1 with
            totalBuffer := (dexOf d1).totalBuffer - ((mktOf s1.nav.market).buffer - (mktOf mPost).buffer),
            vaultBalance := (dexOf d1).vaultBalance - ((mktOf s1.nav.market).buffer - (mktOf mPost).buffer) }
          exact hSubEq ▸ hBufDex rfl rfl d1 d2 hD1 hD2, hBufFr rfl rfl, hVltNn rfl rfl⟩⟩⟩
end Percolator.Verify.AbstractAuthenticModulePoolNav
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModulePoolNav."
