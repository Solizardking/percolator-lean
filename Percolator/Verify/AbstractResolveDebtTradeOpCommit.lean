import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeOpBase
import LeanSVM.Verify.Hygiene
/-!
# Op 11 (`trade`): commit lifting of the handler debt step (Issue #171)

`trade_commit_debt` lifts the post-state `TradeDebtState` of a trade and the frame facts of the
committed transaction to `DebtChainInv` on the committed `AccountDb`. Pure account-level algebra
(the step-free statement and proof of the former `AbstractResolveDebtTradeOpCommit`), no handler stepping.
-/
namespace Percolator.Verify.AbstractResolveDebtTradeOpCommit
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto AbstractTradeWire3
open TxCommitFrame Classical
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2D AbstractResolveDebtT2E
open AbstractResolveDebtVault
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeOpBase
/-- Commit lifting for Op 11: the post-state trade debt facts on the SVM state give `DebtChainInv` on the
    committed database, with `U` raised by `recSatDebt` on the traded market. -/
theorem trade_commit_debt (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {pKeys : List Pubkey} {U : Pubkey → Nat}
    {hB : AgaveTxBounds c metas signers ix}
    (len : 5 ≤ metas.length)
    (inv : DebtChainInv w.progId c pKeys U)
    (hNe24 : (fullBundle hB w.progId).key ⟨2, by omega⟩ ≠ (fullBundle hB w.progId).key ⟨4, by omega⟩)
    (hOldL : c.accts ((fullBundle hB w.progId).key ⟨2, by omega⟩) =
      some ((fullBundle hB w.progId).acct ⟨2, by omega⟩))
    (hIsL : IsPflAcct w.progId ((fullBundle hB w.progId).acct ⟨2, by omega⟩))
    (hOldR : c.accts ((fullBundle hB w.progId).key ⟨4, by omega⟩) =
      some ((fullBundle hB w.progId).acct ⟨4, by omega⟩))
    (hIsR : IsPflAcct w.progId ((fullBundle hB w.progId).acct ⟨4, by omega⟩))
    (fr : CreditFrame c (commitTx c metas signers sPost)
      (fun k => k = (fullBundle hB w.progId).key ⟨0, by omega⟩ ∨
        k = (fullBundle hB w.progId).key ⟨1, by omega⟩ ∨
        k = (fullBundle hB w.progId).key ⟨2, by omega⟩ ∨
        k = (fullBundle hB w.progId).key ⟨4, by omega⟩))
    (hRdL : (commitTx c metas signers sPost).accts ((fullBundle hB w.progId).key ⟨0, by omega⟩) =
      some ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨0, by omega⟩)))
    (hRmL : (commitTx c metas signers sPost).accts ((fullBundle hB w.progId).key ⟨1, by omega⟩) =
      some ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨1, by omega⟩)))
    (hRlL : (commitTx c metas signers sPost).accts ((fullBundle hB w.progId).key ⟨2, by omega⟩) =
      some ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨2, by omega⟩)))
    (hRrL : (commitTx c metas signers sPost).accts ((fullBundle hB w.progId).key ⟨4, by omega⟩) =
      some ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨4, by omega⟩)))
    (hPostD : ((commitTx c metas signers sPost).acctOrEmpty
      ((fullBundle hB w.progId).key ⟨0, by omega⟩)).data.size = Dex.size.toNat)
    (hPostM : IsMktAcct w.progId
      ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨1, by omega⟩)))
    (hPostL : IsPflAcct w.progId
      ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨2, by omega⟩)))
    (hPostR : IsPflAcct w.progId
      ((commitTx c metas signers sPost).acctOrEmpty ((fullBundle hB w.progId).key ⟨4, by omega⟩)))
    (hMktMono : ∀ mk mA, c.accts mk = some mA → (IsMktAcct w.progId mA ∨ IsRetiredAcct w.progId mA) →
      ∃ mA', (commitTx c metas signers sPost).accts mk = some mA' ∧
        (IsMktAcct w.progId mA' ∨ IsRetiredAcct w.progId mA'))
    (hLegsPostL : ∀ j < 8, legOf ((commitTx c metas signers sPost).acctOrEmpty
      ((fullBundle hB w.progId).key ⟨2, by omega⟩)) j =
      Leg.read sPost (legPtrAt ((fullBundle hB w.progId).dataPtr 2) (UInt64.ofNat j)))
    (hLegsPostR : ∀ j < 8, legOf ((commitTx c metas signers sPost).acctOrEmpty
      ((fullBundle hB w.progId).key ⟨4, by omega⟩)) j =
      Leg.read sPost (legPtrAt ((fullBundle hB w.progId).dataPtr 4) (UInt64.ofNat j)))
    (hMktPost : mktOf ((commitTx c metas signers sPost).acctOrEmpty
      ((fullBundle hB w.progId).key ⟨1, by omega⟩)) =
      Market.read sPost ((fullBundle hB w.progId).dataPtr 1))
    (hLMem : (fullBundle hB w.progId).key ⟨2, by omega⟩ ∈ pKeys)
    (hRMem : (fullBundle hB w.progId).key ⟨4, by omega⟩ ∈ pKeys)
    (hRestEq : ∀ mk, progOtherLegs2 w.progId mk (commitTx c metas signers sPost) pKeys
        ((fullBundle hB w.progId).key ⟨2, by omega⟩) ((fullBundle hB w.progId).key ⟨4, by omega⟩) =
      progOtherLegs2 w.progId mk c pKeys
        ((fullBundle hB w.progId).key ⟨2, by omega⟩) ((fullBundle hB w.progId).key ⟨4, by omega⟩))
    (hSvmPreL : ∀ mk, pflLegsFor mk ((fullBundle hB w.progId).acct ⟨2, by omega⟩) =
      svmPflLegs mk ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 2))
    (hSvmPreR : ∀ mk, pflLegsFor mk ((fullBundle hB w.progId).acct ⟨4, by omega⟩) =
      svmPflLegs mk ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 4))
    (hSvmPostL : ∀ mk, pflLegsFor mk ((commitTx c metas signers sPost).acctOrEmpty
        ((fullBundle hB w.progId).key ⟨2, by omega⟩)) =
      svmPflLegs mk sPost ((fullBundle hB w.progId).dataPtr 2))
    (hSvmPostR : ∀ mk, pflLegsFor mk ((commitTx c metas signers sPost).acctOrEmpty
        ((fullBundle hB w.progId).key ⟨4, by omega⟩)) =
      svmPflLegs mk sPost ((fullBundle hB w.progId).dataPtr 4))
    (hStPost : TradeDebtState w.progId c ((fullBundle hB w.progId).key ⟨1, by omega⟩)
      ((fullBundle hB w.progId).dataPtr 1) ((fullBundle hB w.progId).dataPtr 2)
      ((fullBundle hB w.progId).dataPtr 4)
      (progOtherLegs2 w.progId ((fullBundle hB w.progId).key ⟨1, by omega⟩) c pKeys
        ((fullBundle hB w.progId).key ⟨2, by omega⟩) ((fullBundle hB w.progId).key ⟨4, by omega⟩))
      (U ((fullBundle hB w.progId).key ⟨1, by omega⟩) +
        (svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
            (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1))
            ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 2) +
          svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
            (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1))
            ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 4) -
          (svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
              (Market.read sPost ((fullBundle hB w.progId).dataPtr 1))
              sPost ((fullBundle hB w.progId).dataPtr 2) +
            svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
              (Market.read sPost ((fullBundle hB w.progId).dataPtr 1))
              sPost ((fullBundle hB w.progId).dataPtr 4)))) sPost)
    (hOthL : OtherMktEq ((fullBundle hB w.progId).key ⟨1, by omega⟩)
      ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 2))
    (hOthR : OtherMktEq ((fullBundle hB w.progId).key ⟨1, by omega⟩)
      ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 4))
    (hSatPreEq : svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
        (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1))
        ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 2) +
      svmPflSat ((fullBundle hB w.progId).key ⟨1, by omega⟩)
        (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1))
        ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 4) =
      recSatDebt ⟨.live .trade, c, commitTx c metas signers sPost, metas, ix⟩
        ((fullBundle hB w.progId).key ⟨1, by omega⟩)) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recSatDebt ⟨.live .trade, c, commitTx c metas signers sPost, metas, ix⟩ mk) := by
  let b := fullBundle hB w.progId
  let post := commitTx c metas signers sPost
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk p hp hP
    by_cases e2 : pk = b.key ⟨2, by omega⟩
    · exact e2 ▸ hLMem
    by_cases e4 : pk = b.key ⟨4, by omega⟩
    · exact e4 ▸ hRMem
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      cases Option.some.inj (hRdL.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostD) (by decide)
    by_cases e1 : pk = b.key ⟨1, by omega⟩
    · subst pk
      cases Option.some.inj (hRmL.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 fr (not_or.mpr ⟨e0, not_or.mpr ⟨e1, not_or.mpr ⟨e2, e4⟩⟩⟩) hp
      (by
        have := hP.2.1
        change p.data.size = portfolioLayout.totalSize.toNat at this
        have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
        omega)
    exact inv.2.1 pk a ha (isPfl_of_eq ho.symm hd.symm hP)
  · intro pk p hp hP j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases e2 : pk = b.key ⟨2, by omega⟩
    · subst pk
      cases Option.some.inj (hRlL.symm.trans hp)
      rw [hLegsPostL j hj]
      exact legWellFormed_of_mkt_mono hMktMono (hStPost.2.1 (UInt64.ofNat j) hJ8)
    by_cases e4 : pk = b.key ⟨4, by omega⟩
    · subst pk
      cases Option.some.inj (hRrL.symm.trans hp)
      rw [hLegsPostR j hj]
      exact legWellFormed_of_mkt_mono hMktMono (hStPost.2.2 (UInt64.ofNat j) hJ8)
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      cases Option.some.inj (hRdL.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostD) (by decide)
    by_cases e1 : pk = b.key ⟨1, by omega⟩
    · subst pk
      cases Option.some.inj (hRmL.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 fr (not_or.mpr ⟨e0, not_or.mpr ⟨e1, not_or.mpr ⟨e2, e4⟩⟩⟩) hp
      (by
        have := hP.2.1
        change p.data.size = portfolioLayout.totalSize.toNat at this
        have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
        omega)
    have hLegEq : legOf p j = legOf a j := by
      unfold legOf
      rw [hd]
    rw [hLegEq]
    exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 pk a ha (isPfl_of_eq ho.symm hd.symm hP) j hj)
  · intro mk a ha hM
    have hP2Post := progMarketLegs_perm_split2 (mk := mk) inv.1 hNe24 hLMem hRMem
      hRlL hPostL hRrL hPostR
    have hP2Pre := progMarketLegs_perm_split2 (mk := mk) inv.1 hNe24 hLMem hRMem
      hOldL hIsL hOldR hIsR
    by_cases e1 : mk = b.key ⟨1, by omega⟩
    · subst mk
      cases Option.some.inj (hRmL.symm.trans ha)
      have hSatPreEq' : svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
            (b.sPreCpi hCpi) (b.dataPtr 2) +
          svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
            (b.sPreCpi hCpi) (b.dataPtr 4) =
          recSatDebt ⟨.live .trade, c, post, metas, ix⟩ (b.key ⟨1, by omega⟩) := hSatPreEq
      have hOk1 := mktDebtOk_mono (by omega : U (b.key ⟨1, by omega⟩) +
        (svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
            (b.sPreCpi hCpi) (b.dataPtr 2) +
          svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
            (b.sPreCpi hCpi) (b.dataPtr 4) -
          (svmPflSat (b.key ⟨1, by omega⟩) (Market.read sPost (b.dataPtr 1)) sPost (b.dataPtr 2) +
            svmPflSat (b.key ⟨1, by omega⟩) (Market.read sPost (b.dataPtr 1)) sPost (b.dataPtr 4))) ≤
        U (b.key ⟨1, by omega⟩) + recSatDebt ⟨.live .trade, c, post, metas, ix⟩ (b.key ⟨1, by omega⟩)) hStPost.1
      rw [← hMktPost, ← hSvmPostL, ← hSvmPostR, ← hRestEq] at hOk1
      exact mktDebtOk_perm hP2Post.symm hOk1
    · by_cases e0 : mk = b.key ⟨0, by omega⟩
      · subst mk
        cases Option.some.inj (hRdL.symm.trans ha)
        exact absurd (hM.2.1.symm.trans hPostD) (by decide)
      by_cases e2 : mk = b.key ⟨2, by omega⟩
      · subst mk
        cases Option.some.inj (hRlL.symm.trans ha)
        exact ((pfl_not_mkt_or_ret hPostL).1 hM).elim
      by_cases e4 : mk = b.key ⟨4, by omega⟩
      · subst mk
        cases Option.some.inj (hRrL.symm.trans ha)
        exact ((pfl_not_mkt_or_ret hPostR).1 hM).elim
      obtain ⟨a0, ha0, ho, hd⟩ := creditFrame_clean_ge4 fr (not_or.mpr ⟨e0, not_or.mpr ⟨e1, not_or.mpr ⟨e2, e4⟩⟩⟩) ha
        (by
          have := hM.2.1
          change a.data.size = Market.size.toNat at this
          have : 4 ≤ Market.size.toNat := by decide
          omega)
      have hM0 : IsMktAcct w.progId a0 := isMkt_of_eq ho.symm hd.symm hM
      have hMktEq : mktOf a = mktOf a0 := by
        unfold mktOf
        rw [hd]
      rw [hMktEq]
      have hPre := mktDebtOk_perm hP2Pre (inv.2.2.2 mk a0 ha0 hM0)
      have hOL := hOthL mk (mktOf a0) e1
      have hOR := hOthR mk (mktOf a0) e1
      apply mktDebtOk_mono (Nat.le_add_right _ _)
      apply mktDebtOk_perm hP2Post.symm
      rw [hRestEq mk, hSvmPostL mk, hSvmPostR mk]
      rw [hSvmPreL mk, hSvmPreR mk] at hPre
      apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hPre
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := hOL.1
        have h2 := hOR.1
        unfold sideRaw PureChainInvariants.sumBy at h1 h2
        rw [h1, h2]
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := hOL.2.1
        have h2 := hOR.2.1
        unfold sideRaw PureChainInvariants.sumBy at h1 h2
        rw [h1, h2]
      · simp only [unrealLong, sideUnreal_append]
        have h1 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk sPost (b.dataPtr 2)) =
            sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) := hOL.2.2.1
        have h2 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk sPost (b.dataPtr 4)) =
            sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 4)) := hOR.2.2.1
        rw [h1, h2]
      · simp only [unrealShort, sideUnreal_append]
        have h1 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk sPost (b.dataPtr 2)) =
            sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) := hOL.2.2.2.1
        have h2 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk sPost (b.dataPtr 4)) =
            sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 4)) := hOR.2.2.2.1
        rw [h1, h2]

end Percolator.Verify.AbstractResolveDebtTradeOpCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeOpCommit."
