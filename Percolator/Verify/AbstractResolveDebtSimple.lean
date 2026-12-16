import Percolator.Verify.AbstractResolveDebtSimpleC
import LeanSVM.Verify.Hygiene

/-!
# Simple Ops Final: `resolveMarket` & Combined 8-Op Simple Dispatch (Issue #158)

Proves `DebtChainInv` preservation with zero debt increment for `resolveMarket`
and combines all 8 simple lifecycle ops (`initDex`, `createMarket`, `updateOracle`,
`initPortfolio`, `startWindDown`, `resolveMarket`, `closeAccount`,
`setPortfolioMatcher`).
-/

namespace Percolator.Verify.AbstractResolveDebtSimple

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractResolveDebtVault AbstractResolveDebtSimpleA AbstractResolveDebtSimpleB
open AbstractResolveDebtSimpleC AbstractMarketSumsTransport AbstractSimpleSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost t : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

private theorem dustSweep_fields (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.totalPosPnl = m.totalPosPnl ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.status = m.status ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedDen = m.resolvedDen := by
  have h1 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageResidual a c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageResidual a c d x).2.status = x.status ∧
      (TypedDustRouting.stageResidual a c d x).2.resolvedDen = x.resolvedDen := by
    intro d x
    unfold TypedDustRouting.stageResidual
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  have h2 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageOrphanIns a c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.status = x.status ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.resolvedDen = x.resolvedDen := by
    intro d x
    unfold TypedDustRouting.stageOrphanIns
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  have h3 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageOrphanBuf a b c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.status = x.status ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.resolvedDen = x.resolvedDen := by
    intro d x
    unfold TypedDustRouting.stageOrphanBuf
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  have s1 := h1 dex m
  have s2 := h2 (TypedDustRouting.stageResidual a c dex m).1 (TypedDustRouting.stageResidual a c dex m).2
  have s3 := h3 (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).1
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).2
  exact ⟨s3.1.trans (s2.1.trans s1.1), s3.2.1.trans (s2.2.1.trans s1.2.1),
    s3.2.2.trans (s2.2.2.trans s1.2.2)⟩

private theorem sweep_no_op_of_posPnl {d m : Ptr} {mid t : SvmState}
    (hPos : (Market.read mid m).totalPosPnl ≠ 0)
    (tail : sweepResolvedDust d m mid = .ok () t) : t = mid := by
  unfold sweepResolvedDust at tail
  obtain ⟨v, s1, hGet, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨hv, hs⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
  subst hv
  subst s1
  have hNe : ((Market.read mid m).totalPosPnl == 0) = false := beq_false_of_ne hPos
  simp only [hNe, Bool.false_eq_true, ↓reduceIte] at tail
  exact ((pure_ok_iff ..).mp tail).2

/-- `resolveMarket` preserves `DebtChainInv` with zero debt. -/
theorem debtResolveMarket_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨_, d0, m0, _, hm0, _, _, _, _, hRL0, hRS0, _⟩ := (resolveMarket_effect bounds run).1
  obtain ⟨b, d, m, mid, hd, hm, dl, ml, _, pf, mem, _, rm, tail⟩ := (resolveMarket_effect bounds run).2
  have hmEq : m = m0 := Option.some.inj (hm.symm.trans hm0)
  subst hmEq
  have frTail := (AbstractTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
    hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
      (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
  have frame := ((mem.weaken fun _ => Or.inr).trans_same frTail).weaken
    (dirty01 b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 ml.2.1)
  have fr := AbstractMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  have rd := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, b.dex_writable⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
  have oldD : b.tx.acct 0 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hSzD : ((commitTx c metas signers t).acctOrEmpty b.dexKey).data.size = Dex.size.toNat :=
    rd.data_size_eq.trans (oldD ▸ dl.2.1)
  obtain ⟨aM, haM, hOwnM, hSzM, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hm
    (ml.2.1 ▸ Nat.le_refl _) b.mkt_writable
  have hNP_D : ¬ IsPflAcct w.progId ((commitTx c metas signers t).acctOrEmpty b.dexKey) := fun h =>
    (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzD.symm.trans h.2.1)
  have hNP_D0 : ¬ IsPflAcct w.progId d := fun h =>
    (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (dl.2.1.symm.trans h.2.1)
  have hNP_M : ¬ IsPflAcct w.progId aM := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) ((hSzM.trans ml.2.1).symm.trans h.2.1)
  have hNP_M0 : ¬ IsPflAcct w.progId m := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (ml.2.1.symm.trans h.2.1)
  have hRdLook : (commitTx c metas signers t).accts b.dexKey =
      some ((commitTx c metas signers t).acctOrEmpty b.dexKey) := rd.lookup
  have hMLook : (commitTx c metas signers t).accts b.mktKey = some aM := haM
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers t) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hq => by
      rcases hq with rfl | rfl
      · rw [hRdLook, hd]
        simp only [ite_eq_right hNP_D, ite_eq_right hNP_D0]
      · rw [hMLook, hm]
        simp only [ite_eq_right hNP_M, ite_eq_right hNP_M0]
  have hMidSt : (Market.read mid b.mktData).status = STATUS_RESOLVED := by rw [rm]
  have hMidFr : (Market.read mid b.mktData).insFronted = 0 := by rw [rm]
  have hSw := compiled_sweep_num_fronted pf hMidSt hMidFr tail
  have hId := (AbstractTradeWire1.sweepResolvedDust_id pf tail).1.2
  have hSwF : (Market.read t b.mktData).status = STATUS_RESOLVED ∧
      (Market.read t b.mktData).resolvedDen = (Market.read mid b.mktData).resolvedDen := by
    by_cases hTot0 : (Market.read mid b.mktData).totalPosPnl = 0
    · have hT := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hTot0 hMidSt tail).1.2
      rw [hT]
      exact ⟨(dustSweep_fields _ _ _ _ _).2.1.trans hMidSt, (dustSweep_fields _ _ _ _ _).2.2⟩
    · rw [sweep_no_op_of_posPnl hTot0 tail]
      exact ⟨hMidSt, rfl⟩
  have hOiRaw := AbstractOiLeRawIdK.sweep_oiRaw pf tail
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h) ?_ ?_ ?_ ?_
  · intro k a' hD ha' hP
    rcases hD with rfl | rfl
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      exact (hNP_D hP).elim
    · cases Option.some.inj (haM.symm.trans ha')
      exact (hNP_M hP).elim
  · intro k a' hD ha' hM
    rcases hD with rfl | rfl
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (hSzD.symm.trans hM.2.1)).elim
    · cases Option.some.inj (haM.symm.trans ha')
      rw [hLegs b.mktKey]
      have ok0 := inv.2.2.2 b.mktKey m hm ml
      have hRead : mktOf aM = Market.read t b.mktData := read
      rw [hRead]
      have hRLPost : (Market.read t b.mktData).rawBasisLong = (mktOf m).rawBasisLong := by
        rw [hOiRaw.2.2.1, rm]
      have hRSPost : (Market.read t b.mktData).rawBasisShort = (mktOf m).rawBasisShort := by
        rw [hOiRaw.2.2.2, rm]
      have hOLPost : (Market.read t b.mktData).oiLong = (mktOf m).oiLong := by
        rw [hOiRaw.1, rm]
      have hOSPost : (Market.read t b.mktData).oiShort = (mktOf m).oiShort := by
        rw [hOiRaw.2.1, rm]
      have hZeroUn := zero_raw_unreal (hRLPost ▸ ok0.2.2.2.2.2.2.1) (hRSPost ▸ ok0.2.2.2.2.2.2.2)
        (hRLPost.trans hRL0) (hRSPost.trans hRS0)
      have hZeroPre := zero_raw_unreal ok0.2.2.2.2.2.2.1 ok0.2.2.2.2.2.2.2 hRL0 hRS0
      have hNumLe : (Market.read t b.mktData).resolvedNum.toNat ≤ (Market.read t b.mktData).resolvedDen.toNat := by
        rw [hSw.1, hSwF.2, rm]
        change (if (mktOf m).realizedPool ≤ (mktOf m).totalPosPnl then (mktOf m).realizedPool
          else (mktOf m).totalPosPnl).toNat ≤ (mktOf m).totalPosPnl.toNat
        split
        · rename_i hle
          exact UInt64.le_iff_toNat_le.mp hle
        · exact Nat.le_refl _
      have hDebtPost : FrontedDebtInv (Market.read t b.mktData)
          (progMarketLegs w.progId b.mktKey c pKeys) (U b.mktKey) := by
        unfold FrontedDebtInv
        rw [hZeroUn.1, hZeroUn.2, hSw.2]
        have hD : (0 : Int) < D := by decide
        by_cases hTot0 : (Market.read mid b.mktData).totalPosPnl = 0
        · have hTotPost : (Market.read t b.mktData).totalPosPnl = 0 := by
            have hT := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hTot0 hMidSt tail).1.2
            rw [hT, (dustSweep_fields _ _ _ _ _).1, hTot0]
          rw [hTotPost]
          simp only [UInt64.toNat_zero, Int.natCast_zero, Int.add_zero, Int.zero_mul]
          exact Int.mul_nonneg (by omega) (by decide)
        · rw [sweep_no_op_of_posPnl hTot0 tail, rm]
          have hPre := ok0.1
          unfold FrontedDebtInv at hPre
          rw [hZeroPre.1, hZeroPre.2] at hPre
          have hUnsc := Int.le_of_mul_le_mul_right (by simpa only [Int.add_zero] using hPre) hD
          simp only [UInt64.toNat_zero, Int.natCast_zero, Int.add_zero]
          exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      refine ⟨hDebtPost, Or.inr hSw.2, fun _ => ⟨hNumLe, hSw.2, hRLPost.trans hRL0, hRSPost.trans hRS0⟩,
        fun hs => absurd (hSwF.1.symm.trans hs) (by decide), ?_, ?_, ?_, ?_⟩
      · rw [hOLPost, hRLPost]
        exact ok0.2.2.2.2.1
      · rw [hOSPost, hRSPost]
        exact ok0.2.2.2.2.2.1
      · rw [hRLPost]
        exact ok0.2.2.2.2.2.2.1
      · rw [hRSPost]
        exact ok0.2.2.2.2.2.2.2
  · intro k m0 hD hm0 hL
    rcases hD with rfl | rfl
    · cases Option.some.inj (hd.symm.trans hm0)
      rcases hL with hM | hR
      · exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (dl.2.1.symm.trans hM.2.1)).elim
      · exact ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (dl.2.2.symm.trans hR.2.2)).elim
    · cases Option.some.inj (hm.symm.trans hm0)
      have hMagMid : (Market.read mid b.mktData).magic = MAGIC_MARKET := by
        rw [rm]
        exact ml.2.2
      have hMagPost : (mktOf aM).magic = MAGIC_MARKET :=
        (congrArg Market.magic read).trans (hId.1.trans hMagMid)
      exact ⟨aM, haM, Or.inl ⟨hOwnM.trans ml.1, hSzM.trans ml.2.1, hMagPost⟩⟩
  · intro k a' _ ha' hM
    rw [hLegs k]
    exact inv.2.2.2 k a' ha' hM

/-- All eight simple lifecycle handlers preserve `DebtChainInv` with zero debt increment. -/
theorem simple_preserves_debtChainInv {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ pKeys', DebtChainInv w.progId (commitTx c metas signers sPost) pKeys' U := by
  by_cases init : o = .initDex
  · subst o
    exact ⟨pKeys, debtInitDex_pres inv bounds policy h22 run⟩
  obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) run
  rw [← commit]
  cases o
  all_goals simp at scope
  all_goals try contradiction
  case createMarket => exact ⟨pKeys, debtCreateMarket_pres inv bounds run⟩
  case updateOracle => exact ⟨pKeys, debtUpdateOracle_pres inv bounds run⟩
  case initPortfolio => exact debtInitPortfolio_pres inv bounds run
  case startWindDown => exact ⟨pKeys, debtStartWindDown_pres inv bounds run⟩
  case resolveMarket => exact ⟨pKeys, debtResolveMarket_pres inv bounds run⟩
  case closeAccount => exact ⟨pKeys, debtCloseAccount_pres inv bounds run⟩
  case setPortfolioMatcher => exact ⟨pKeys, debtSetPortfolioMatcher_pres inv bounds run⟩

#print axioms debtResolveMarket_pres
#print axioms simple_preserves_debtChainInv

end Percolator.Verify.AbstractResolveDebtSimple

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSimple."
