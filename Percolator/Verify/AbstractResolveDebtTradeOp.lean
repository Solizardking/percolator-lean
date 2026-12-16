import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtTradeOpBase
import Percolator.Verify.AbstractResolveDebtTradeOpCommit
import Percolator.Verify.AbstractResolveDebtNettedTop
import Percolator.Verify.AbstractResolveDebtT2E
/-!
# Op 11 (`trade`) preserves `DebtChainInv` (Issue #171)

`trade_preserves_debtChainInv`, with the statement of the former `AbstractResolveDebtTradeOp`. The handler
debt step is `AbstractResolveDebtTradeOpBase.trade_debt_step`, derived from the one-time factorization
`AbstractExactCoreSpecTradeHandler*` and `AbstractResolveDebtNettedTop.trade_dispatch_debt`. The rest
is commit lifting to `AccountDb` (`AbstractResolveDebtTradeOpCommit.trade_commit_debt`).
-/
namespace Percolator.Verify.AbstractResolveDebtTradeOp
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto AbstractTradeWire3
open TxCommitFrame Classical
open AbstractTradeWire1 (dmp_mkt_mem)
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2D AbstractResolveDebtT2E
open AbstractResolveDebtVault AbstractResolveDebtTradeRules
open Percolator.Verify.AbstractResolveDebtTradeOpBase Percolator.Verify.AbstractResolveDebtTradeOpCommit
export Percolator.Verify.AbstractResolveDebtTradeOpBase (isMkt_of_eq isRet_of_eq isPfl_of_eq creditFrame_clean_ge4
  owned_mktKeyCtx trade_debt_step)
/-- Op 11 (`trade`) preserves `DebtChainInv`, incrementing `U(mkt)` by at most `recSatDebt` (`0` under `NoSatLoss`). -/
theorem trade_preserves_debtChainInv (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {pKeys : List Pubkey} {U : Pubkey → Nat}
    (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (inv : DebtChainInv w.progId c pKeys U) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recSatDebt ⟨.live .trade, c, commitTx c metas signers sPost, metas, ix⟩ mk) := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have dStep := trade_debt_step w hB run len dex mkt left right
  have mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hNe24 : b.key ⟨2, by omega⟩ ≠ b.key ⟨4, by omega⟩ :=
    b.key_ne (by simp) left.nd right.nd
  obtain ⟨_, hMktEff, hPlEff, hPsEff, _⟩ := body.effect
  have fr := AbstractMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [0, 1, 2, 4])
    (dirty := fun k => k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
      k = b.key ⟨2, by omega⟩ ∨ k = b.key ⟨4, by omega⟩)
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e | e | e
      · exact Or.inl (congrArg b.key (Fin.ext e))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem dex.nd)).1
  have rm := (readback_of_header (b := b) ⟨mkt.nd, mkt.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem mkt.nd)).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem left.nd)).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  let post := commitTx c metas signers sPost
  have hPostD : (post.acctOrEmpty (b.key ⟨0, by omega⟩)).data.size = Dex.size.toNat :=
    rd.data_size_eq.trans dex.is.2.1
  have hPostM : IsMktAcct w.progId (post.acctOrEmpty (b.key ⟨1, by omega⟩)) := by
    refine ⟨rm.owner_eq.trans mkt.is.1, rm.data_size_eq.trans mkt.is.2.1, ?_⟩
    have hRd := rm.readStruct (svm_codec Market) mkt.fits
    have hPre := TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
    change Market.read b.sPre (b.dataPtr 1) = mktOf (b.acct ⟨1, by omega⟩) at hPre
    have hMag : (Market.read sPost (b.dataPtr 1)).magic = MAGIC_MARKET := by
      have h1 : (Market.read sPost (b.dataPtr 1)).magic = (Market.read b.sPre (b.dataPtr 1)).magic := hMktEff.1
      rw [h1, hPre]
      exact mkt.is.2.2
    have hE := congrArg Market.magic hRd
    simpa only [mktOf, Market.readBytes] using hE.trans hMag
  have hPostL : IsPflAcct w.progId (post.acctOrEmpty (b.key ⟨2, by omega⟩)) := by
    refine ⟨rl.owner_eq.trans left.is.1, rl.data_size_eq.trans left.is.2.1, ?_⟩
    have hFitsH : PortfolioHeader.size.toNat ≤ (b.acct ⟨2, by omega⟩).data.size :=
      Nat.le_trans (by decide) left.fits
    have hRd := rl.readStruct (svm_codec PortfolioHeader) hFitsH
    have hPre := TxBuilderAuto.readStruct b left.nd (svm_codec PortfolioHeader) hFitsH
    change PortfolioHeader.read b.sPre (b.dataPtr 2) = pflOf (b.acct ⟨2, by omega⟩) at hPre
    have hMag : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = MAGIC_PORTFOLIO := by
      have h1 : (PortfolioHeader.read sPost (b.dataPtr 2)).magic =
          (PortfolioHeader.read b.sPre (b.dataPtr 2)).magic := hPlEff.1
      rw [h1, hPre]
      exact left.is.2.2
    have hE := congrArg PortfolioHeader.magic hRd
    simpa only [pflOf, PortfolioHeader.readBytes] using hE.trans hMag
  have hPostR : IsPflAcct w.progId (post.acctOrEmpty (b.key ⟨4, by omega⟩)) := by
    refine ⟨rr.owner_eq.trans right.is.1, rr.data_size_eq.trans right.is.2.1, ?_⟩
    have hFitsH : PortfolioHeader.size.toNat ≤ (b.acct ⟨4, by omega⟩).data.size :=
      Nat.le_trans (by decide) right.fits
    have hRd := rr.readStruct (svm_codec PortfolioHeader) hFitsH
    have hPre := TxBuilderAuto.readStruct b right.nd (svm_codec PortfolioHeader) hFitsH
    change PortfolioHeader.read b.sPre (b.dataPtr 4) = pflOf (b.acct ⟨4, by omega⟩) at hPre
    have hMag : (PortfolioHeader.read sPost (b.dataPtr 4)).magic = MAGIC_PORTFOLIO := by
      have h1 : (PortfolioHeader.read sPost (b.dataPtr 4)).magic =
          (PortfolioHeader.read b.sPre (b.dataPtr 4)).magic := hPsEff.1
      rw [h1, hPre]
      exact right.is.2.2
    have hE := congrArg PortfolioHeader.magic hRd
    simpa only [pflOf, PortfolioHeader.readBytes] using hE.trans hMag
  have hMktMono : ∀ mk mA, c.accts mk = some mA → (IsMktAcct w.progId mA ∨ IsRetiredAcct w.progId mA) →
      ∃ mA', post.accts mk = some mA' ∧ (IsMktAcct w.progId mA' ∨ IsRetiredAcct w.progId mA') := by
    intro mk mA hmA hLive
    by_cases e0 : mk = b.key ⟨0, by omega⟩
    · subst mk
      cases Option.some.inj (dex.old.symm.trans hmA)
      exact hLive.elim (fun h => absurd (dex.is.2.1.symm.trans h.2.1) (by decide))
        (fun h => absurd (dex.is.2.2.symm.trans h.2.2) (by decide))
    by_cases e1 : mk = b.key ⟨1, by omega⟩
    · subst mk
      exact ⟨_, rm.lookup, Or.inl hPostM⟩
    by_cases e2 : mk = b.key ⟨2, by omega⟩
    · subst mk
      cases Option.some.inj (left.old.symm.trans hmA)
      exact (hLive.elim (pfl_not_mkt_or_ret left.is).1 (pfl_not_mkt_or_ret left.is).2).elim
    by_cases e4 : mk = b.key ⟨4, by omega⟩
    · subst mk
      cases Option.some.inj (right.old.symm.trans hmA)
      exact (hLive.elim (pfl_not_mkt_or_ret right.is).1 (pfl_not_mkt_or_ret right.is).2).elim
    obtain ⟨mA', hmA', ho, hd⟩ := fr.present mk mA (not_or.mpr ⟨e0, not_or.mpr ⟨e1, not_or.mpr ⟨e2, e4⟩⟩⟩) hmA
    exact ⟨mA', hmA', hLive.elim (fun h => Or.inl (isMkt_of_eq ho hd h)) (fun h => Or.inr (isRet_of_eq ho hd h))⟩
  have hLegsPreL : ∀ j < 8, legOf (b.acct ⟨2, by omega⟩) j =
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := fun j hj =>
    ((portfolioLayout.readBytes_pre b (i := ⟨2, by omega⟩) left.nd left.fits).2.1 j hj).trans
      (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).symm
  have hLegsPreR : ∀ j < 8, legOf (b.acct ⟨4, by omega⟩) j =
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 4) (UInt64.ofNat j)) := fun j hj =>
    ((portfolioLayout.readBytes_pre b (i := ⟨4, by omega⟩) right.nd right.fits).2.1 j hj).trans
      (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).symm
  have hLegsPostL : ∀ j < 8, legOf (post.acctOrEmpty (b.key ⟨2, by omega⟩)) j =
      Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := fun j hj =>
    (rl.readArray portfolioLayout left.fits).2 j hj
  have hLegsPostR : ∀ j < 8, legOf (post.acctOrEmpty (b.key ⟨4, by omega⟩)) j =
      Leg.read sPost (legPtrAt (b.dataPtr 4) (UInt64.ofNat j)) := fun j hj =>
    (rr.readArray portfolioLayout right.fits).2 j hj
  have hMktPre : mktOf (b.acct ⟨1, by omega⟩) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) := by
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)]
    exact (TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits).symm
  have hMktPost : mktOf (post.acctOrEmpty (b.key ⟨1, by omega⟩)) = Market.read sPost (b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) mkt.fits
  have hLMem : b.key ⟨2, by omega⟩ ∈ pKeys := inv.2.1 _ _ left.old left.is
  have hRMem : b.key ⟨4, by omega⟩ ∈ pKeys := inv.2.1 _ _ right.old right.is
  have hRestEq : ∀ mk,
      progOtherLegs2 w.progId mk post pKeys (b.key ⟨2, by omega⟩) (b.key ⟨4, by omega⟩) =
      progOtherLegs2 w.progId mk c pKeys (b.key ⟨2, by omega⟩) (b.key ⟨4, by omega⟩) := fun mk => by
    unfold progOtherLegs2
    apply flatMap_eq_of_pfl_eq
    intro pk hpk
    have hF : pk ≠ b.key ⟨2, by omega⟩ ∧ pk ≠ b.key ⟨4, by omega⟩ := by
      simpa using (List.mem_filter.mp hpk).2
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj (rd.lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans hPostD) (by decide)
      · cases Option.some.inj (dex.old.symm.trans ha)
        exact absurd (hp.2.1.symm.trans dex.is.2.1) (by decide)
    by_cases e1 : pk = b.key ⟨1, by omega⟩
    · subst pk
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj (rm.lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans hPostM.2.1) (by decide)
      · cases Option.some.inj (mkt.old.symm.trans ha)
        exact absurd (hp.2.1.symm.trans mkt.is.2.1) (by decide)
    have hCl : ¬ (pk = b.key ⟨0, by omega⟩ ∨ pk = b.key ⟨1, by omega⟩ ∨
        pk = b.key ⟨2, by omega⟩ ∨ pk = b.key ⟨4, by omega⟩) :=
      not_or.mpr ⟨e0, not_or.mpr ⟨e1, not_or.mpr ⟨hF.1, hF.2⟩⟩⟩
    exact ⟨fun a' ha' hp => by
        obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 fr hCl ha' (by
          have := hp.2.1
          change a'.data.size = portfolioLayout.totalSize.toNat at this
          have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
          omega)
        exact ⟨a, ha, isPfl_of_eq ho.symm hd.symm hp, hd⟩,
      fun a ha hp => by
        obtain ⟨a', ha', ho, hd⟩ := fr.present pk a hCl ha
        exact ⟨a', ha', isPfl_of_eq ho hd hp, hd⟩⟩
  have hSvmPreL (mk : Pubkey) : pflLegsFor mk (b.acct ⟨2, by omega⟩) =
      svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPreL j hj).symm).symm
  have hSvmPreR (mk : Pubkey) : pflLegsFor mk (b.acct ⟨4, by omega⟩) =
      svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 4) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPreR j hj).symm).symm
  have hSvmPostL (mk : Pubkey) : pflLegsFor mk (post.acctOrEmpty (b.key ⟨2, by omega⟩)) =
      svmPflLegs mk sPost (b.dataPtr 2) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPostL j hj).symm).symm
  have hSvmPostR (mk : Pubkey) : pflLegsFor mk (post.acctOrEmpty (b.key ⟨4, by omega⟩)) =
      svmPflLegs mk sPost (b.dataPtr 4) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPostR j hj).symm).symm
  have hStInit : TradeDebtState w.progId c (b.key ⟨1, by omega⟩)
      (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)
      (progOtherLegs2 w.progId (b.key ⟨1, by omega⟩) c pKeys (b.key ⟨2, by omega⟩) (b.key ⟨4, by omega⟩))
      (U (b.key ⟨1, by omega⟩)) (b.sPreCpi hCpi) := by
    have hP2Pre := progMarketLegs_perm_split2 (mk := b.key ⟨1, by omega⟩) inv.1 hNe24 hLMem hRMem
      left.old left.is right.old right.is
    have hOk := mktDebtOk_perm hP2Pre (inv.2.2.2 _ _ mkt.old mkt.is)
    rw [hMktPre, hSvmPreL, hSvmPreR] at hOk
    refine ⟨hOk, fun j hj => ?_, fun j hj => ?_⟩
    · have hE : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
      rw [← hE, ← hLegsPreL j.toNat hj]
      exact inv.2.2.1 _ _ left.old left.is j.toNat hj
    · have hE : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
      rw [← hE, ← hLegsPreR j.toNat hj]
      exact inv.2.2.1 _ _ right.old right.is j.toNat hj
  obtain ⟨_, _, _, hStPost, hOthL, hOthR⟩ := dStep.step _ _ hStInit
  have hSatPreEq :
      svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
          (b.sPreCpi hCpi) (b.dataPtr 2) +
      svmPflSat (b.key ⟨1, by omega⟩) (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
          (b.sPreCpi hCpi) (b.dataPtr 4) =
      recSatDebt ⟨.live .trade, c, post, metas, ix⟩ (b.key ⟨1, by omega⟩) := by
    have hL := svmPflSat_eq_pflSatExcess (mk := b.key ⟨1, by omega⟩)
      (M := mktOf (b.acct ⟨1, by omega⟩)) (mA := b.acct ⟨1, by omega⟩) (pA := b.acct ⟨2, by omega⟩)
      (s := b.sPreCpi hCpi) (p := b.dataPtr 2) rfl (fun j hj => (hLegsPreL j hj).symm)
    have hR := svmPflSat_eq_pflSatExcess (mk := b.key ⟨1, by omega⟩)
      (M := mktOf (b.acct ⟨1, by omega⟩)) (mA := b.acct ⟨1, by omega⟩) (pA := b.acct ⟨4, by omega⟩)
      (s := b.sPreCpi hCpi) (p := b.dataPtr 4) rfl (fun j hj => (hLegsPreR j hj).symm)
    rw [← hMktPre, hL, hR]
    unfold recSatDebt acctPairDebt
    have hK1 : metaKeyAt metas 1 = some (b.key ⟨1, by omega⟩) := by
      unfold metaKeyAt
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 1 < metas.length by omega]
    have hK2 : metaKeyAt metas 2 = some (b.key ⟨2, by omega⟩) := by
      unfold metaKeyAt
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 2 < metas.length by omega]
    have hK4 : metaKeyAt metas 4 = some (b.key ⟨4, by omega⟩) := by
      unfold metaKeyAt
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 4 < metas.length by omega]
    have hmO : c.accts (b.key ⟨1, by omega⟩) = some (b.acct ⟨1, by omega⟩) := mkt.old
    have hlO : c.accts (b.key ⟨2, by omega⟩) = some (b.acct ⟨2, by omega⟩) := left.old
    have hrO : c.accts (b.key ⟨4, by omega⟩) = some (b.acct ⟨4, by omega⟩) := right.old
    simp only [hK1, hK2, hK4, beq_self_eq_true, ↓reduceIte, hmO, hlO, hrO]
  exact trade_commit_debt w (Nat.le_trans (by decide) len) inv hNe24 left.old left.is right.old right.is fr
    rd.lookup rm.lookup rl.lookup rr.lookup hPostD hPostM hPostL hPostR hMktMono hLegsPostL hLegsPostR
    hMktPost hLMem hRMem hRestEq hSvmPreL hSvmPreR hSvmPostL hSvmPostR hStPost hOthL hOthR hSatPreEq

end Percolator.Verify.AbstractResolveDebtTradeOp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeOp."
