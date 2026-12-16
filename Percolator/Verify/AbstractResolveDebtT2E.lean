import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2D
import LeanSVM.Verify.Hygiene

/-!
# Liquidation Mode-1 Commit Transport (2 Portfolios, Issue #158)

Proves `debt_commit_mode1`: transports `DebtChainInv` across `commitTx` for Op 12
(`liquidate` `mode = 1`) modifying market slot 1, victim portfolio slot 2, takeover
portfolio slot 7 (`b8.key 7 ≠ b.key 2`), and fee-CPI token slots `[3, 5]`.
-/

namespace Percolator.Verify.AbstractResolveDebtT2E

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtLegOps AbstractResolveDebtLegRaw
open AbstractResolveDebtVault AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtSlot
open AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA AbstractResolveDebtT2C AbstractResolveDebtT2D Classical

/-- Commit `DebtChainInv` for `liquidate` `mode = 1` (victim slot 2 + takeover slot 7). -/
theorem debt_commit_mode1 {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {b8 : TxSlotBundle c metas signers ix w.progId 8}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds : List Nat} {pKeys : List Pubkey}
    {U : Pubkey → Nat} {dU : Nat} {a7 : ChainAcct}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (inv : DebtChainInv w.progId c pKeys U) (fee : DebtFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [7])))
    (hNd7 : b8.nonDup 7 = true) (hWr7 : metaIsWritable metas (b8.key 7) = true)
    (hOld7 : c.accts (b8.key 7) = some a7) (hPfl7 : IsPflAcct w.progId a7)
    (hNe27 : b.key 2 ≠ b8.key 7)
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hMag7 : (PortfolioHeader.read t (b8.dataPtr 7)).magic = MAGIC_PORTFOLIO)
    (hLegsPreQ : ∀ j < 8, legOf a7 j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j)))
    (hWfP : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read t (legPtrAt (b.dataPtr 2) j)))
    (hWfQ : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read t (legPtrAt (b8.dataPtr 7) j)))
    (hOtherP : ∀ mk M, mk ≠ b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk t (b.dataPtr 2)) =
        sideRaw SIDE_LONG (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t (b.dataPtr 2)) =
        sideRaw SIDE_SHORT (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealLong M (svmPflLegs mk t (b.dataPtr 2)) =
        unrealLong M (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealShort M (svmPflLegs mk t (b.dataPtr 2)) =
        unrealShort M (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)))
    (hOtherQ : ∀ mk M, mk ≠ b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk t (b8.dataPtr 7)) =
        sideRaw SIDE_LONG (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t (b8.dataPtr 7)) =
        sideRaw SIDE_SHORT (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
      unrealLong M (svmPflLegs mk t (b8.dataPtr 7)) =
        unrealLong M (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
      unrealShort M (svmPflLegs mk t (b8.dataPtr 7)) =
        unrealShort M (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)))
    (hMktStep : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++
          svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b8.dataPtr 7) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read t (b.dataPtr 1))
        (svmPflLegs (b.key 1) t (b.dataPtr 2) ++
          svmPflLegs (b.key 1) t (b8.dataPtr 7) ++ ext) (U (b.key 1) + dU)) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys
      (fun k => if k = b.key 1 then U k + dU else U k) := by
  let post := commitTx c metas signers t
  obtain ⟨header, _⟩ := debt_commit_frames hnd fee tail (fun _ => List.mem_singleton.mp)
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rm := read 1 (by decide) P.wM
  have rp := read 2 (by decide) P.wP
  have hHdr7 : AccMemUnchanged b8.sPre t (b8.slotPtr 7) 88 :=
    header 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 hNd7) (.inr rfl)
  have rq := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨hNd7, hWr7⟩ hHdr7).1
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup P.hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
  have oldQ : b8.acct 7 = a7 := acctOrEmpty_eq_of_lookup hOld7
  have hSzQ : PflOff.size.toNat ≤ (b8.acct 7).data.size := by
    rw [oldQ, hPfl7.2.1]
    decide
  have hMp : mktOf (post.acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) (size_le P.hM P.szM)
  have hMktPre : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    P.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm
  have hPostM : IsMktAcct w.progId (post.acctOrEmpty (b.key 1)) := by
    refine ⟨rm.owner_eq.trans (oldM ▸ P.ownM), rm.data_size_eq.trans (oldM ▸ P.szM), ?_⟩
    rw [hMp, ident.2.1, ← hMktPre]
    exact P.magM
  have hPostP : IsPflAcct w.progId (post.acctOrEmpty (b.key 2)) := by
    refine ⟨rp.owner_eq.trans (oldP ▸ P.ownP), rp.data_size_eq.trans (oldP ▸ P.szP), ?_⟩
    have hPp : pflOf (post.acctOrEmpty (b.key 2)) = PortfolioHeader.read t (b.dataPtr 2) :=
      rp.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (size_le P.hP P.szP))
    have hPreP : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) := by
      have h1 := (portfolioLayout.readBytes_pre b (i := 2) (hnd 2) (size_le P.hP P.szP)).1
      rw [oldP] at h1
      exact h1.trans (PortfolioHeader.read_eq_of_mem_agree (P.pf.vp.mono (by decide))
        (fun x _ => (congrFun (b.sPreCpi_mem hCpi) x).symm))
    rw [hPp, ident.2.2.2.1, ← hPreP]
    exact P.magP
  have hPostQ : IsPflAcct w.progId (post.acctOrEmpty (b8.key 7)) := by
    refine ⟨rq.owner_eq.trans (oldQ ▸ hPfl7.1), rq.data_size_eq.trans (oldQ ▸ hPfl7.2.1), ?_⟩
    have hPq : pflOf (post.acctOrEmpty (b8.key 7)) = PortfolioHeader.read t (b8.dataPtr 7) :=
      rq.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) hSzQ)
    rw [hPq]
    exact hMag7
  have hLegsPostP : ∀ j < 8, legOf (post.acctOrEmpty (b.key 2)) j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := fun j hj =>
    (rp.readArray portfolioLayout (size_le P.hP P.szP)).2 j hj
  have hLegsPreP : ∀ j < 8, legOf P.oP j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
    fun j hj => by
      have h1 := (portfolioLayout.readBytes_pre b (i := 2) (hnd 2) (size_le P.hP P.szP)).2.1 j hj
      rw [oldP] at h1
      exact h1.trans (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).symm
  have hLegsPostQ : ∀ j < 8, legOf (post.acctOrEmpty (b8.key 7)) j =
      Leg.read t (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j)) := fun j hj =>
    (rq.readArray portfolioLayout hSzQ).2 j hj
  have hOtherKey (k : Pubkey) (hk1 : k ≠ b.key 1) (hk2 : k ≠ b.key 2) (hk7 : k ≠ b8.key 7) :
      TokenKeyPres w.progId c post k :=
    liq_other_key_pres P hnd fee tail (fun _ => List.mem_singleton.mp) hk1 hk2 (fun j hj hit eq => by
      obtain rfl := List.mem_singleton.mp hit
      exact hk7 eq.symm)
  have hMktMono : ∀ k m, c.accts k = some m → (IsMktAcct w.progId m ∨ IsRetiredAcct w.progId m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m') := by
    intro k m hm hL
    by_cases hk1 : k = b.key 1
    · subst k
      exact ⟨_, rm.lookup, Or.inl hPostM⟩
    by_cases hk2 : k = b.key 2
    · subst k
      cases Option.some.inj (P.hP.symm.trans hm)
      have hNp := pfl_not_mkt_or_ret (pid := w.progId) ⟨P.ownP, P.szP, P.magP⟩
      exact hL.elim (fun h => (hNp.1 h).elim) (fun h => (hNp.2 h).elim)
    by_cases hk7 : k = b8.key 7
    · subst k
      cases Option.some.inj (hOld7.symm.trans hm)
      have hNq := pfl_not_mkt_or_ret (pid := w.progId) hPfl7
      exact hL.elim (fun h => (hNq.1 h).elim) (fun h => (hNq.2 h).elim)
    exact (tokKey_mkt_mono (hOtherKey k hk1 hk2 hk7)).2 m hm hL
  have hRestEq : ∀ mk,
      progOtherLegs2 w.progId mk post pKeys (b.key 2) (b8.key 7) =
      progOtherLegs2 w.progId mk c pKeys (b.key 2) (b8.key 7) := fun mk => by
    unfold progOtherLegs2
    apply flatMap_eq_of_pfl_eq
    intro pk hpk
    have hF : pk ≠ b.key 2 ∧ pk ≠ b8.key 7 := by simpa using (List.mem_filter.mp hpk).2
    have hNe2 := hF.1
    have hNe7 := hF.2
    by_cases hNe1 : pk = b.key 1
    · subst pk
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj (rm.lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans hPostM.2.1) (by decide)
      · cases Option.some.inj (P.hM.symm.trans ha)
        exact absurd (hp.2.1.symm.trans P.szM) (by decide)
    · exact tokKey_pfl_eq (hOtherKey pk hNe1 hNe2 hNe7)
  have hP2Mem : b.key 2 ∈ pKeys := inv.2.1 (b.key 2) P.oP P.hP ⟨P.ownP, P.szP, P.magP⟩
  have hP7Mem : b8.key 7 ∈ pKeys := inv.2.1 (b8.key 7) a7 hOld7 hPfl7
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk p hp hP
    by_cases hk2 : pk = b.key 2
    · exact hk2 ▸ hP2Mem
    by_cases hk7 : pk = b8.key 7
    · exact hk7 ▸ hP7Mem
    by_cases hk1 : pk = b.key 1
    · subst pk
      cases Option.some.inj (rm.lookup.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, hPa, _⟩ := (tokKey_pfl_eq (hOtherKey pk hk1 hk2 hk7)).1 p hp hP
    exact inv.2.1 pk a ha hPa
  · intro pk p hp hP j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases hk2 : pk = b.key 2
    · subst pk
      cases Option.some.inj (rp.lookup.symm.trans hp)
      rw [hLegsPostP j hj]
      exact legWellFormed_of_mkt_mono hMktMono (hWfP (UInt64.ofNat j) hJ8)
    by_cases hk7 : pk = b8.key 7
    · subst pk
      cases Option.some.inj (rq.lookup.symm.trans hp)
      rw [hLegsPostQ j hj]
      exact legWellFormed_of_mkt_mono hMktMono (hWfQ (UInt64.ofNat j) hJ8)
    by_cases hk1 : pk = b.key 1
    · subst pk
      cases Option.some.inj (rm.lookup.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, hPa, hd⟩ := (tokKey_pfl_eq (hOtherKey pk hk1 hk2 hk7)).1 p hp hP
    have hLegEq : legOf p j = legOf a j := by
      unfold legOf
      rw [hd]
    rw [hLegEq]
    exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 pk a ha hPa j hj)
  · intro mk a ha hM
    have hP2Post := progMarketLegs_perm_split2 (mk := mk) inv.1 hNe27 hP2Mem hP7Mem
      rp.lookup hPostP rq.lookup hPostQ
    have hP2Pre := progMarketLegs_perm_split2 (mk := mk) inv.1 hNe27 hP2Mem hP7Mem
      P.hP ⟨P.ownP, P.szP, P.magP⟩ hOld7 hPfl7
    have hSvmPostP : pflLegsFor mk (post.acctOrEmpty (b.key 2)) = svmPflLegs mk t (b.dataPtr 2) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPostP j hj).symm)).symm
    have hSvmPreP : pflLegsFor mk P.oP = svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPreP j hj).symm)).symm
    have hSvmPostQ : pflLegsFor mk (post.acctOrEmpty (b8.key 7)) = svmPflLegs mk t (b8.dataPtr 7) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPostQ j hj).symm)).symm
    have hSvmPreQ : pflLegsFor mk a7 = svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPreQ j hj).symm)).symm
    by_cases hk1 : mk = b.key 1
    · subst mk
      cases Option.some.inj (rm.lookup.symm.trans ha)
      simp only [↓reduceIte]
      rw [hMp]
      have hPre := mktDebtOk_perm hP2Pre (inv.2.2.2 (b.key 1) P.oM P.hM ⟨P.ownM, P.szM, P.magM⟩)
      rw [hMktPre, hSvmPreP, hSvmPreQ] at hPre
      have hStep := hMktStep _ hPre
      rw [← hRestEq (b.key 1), ← hSvmPostP, ← hSvmPostQ] at hStep
      exact mktDebtOk_perm hP2Post.symm hStep
    · simp only [hk1, ↓reduceIte]
      have hk2 : mk ≠ b.key 2 := fun e => by
        subst mk
        cases Option.some.inj (rp.lookup.symm.trans ha)
        exact (pfl_not_mkt_or_ret hPostP).1 hM
      have hk7 : mk ≠ b8.key 7 := fun e => by
        subst mk
        cases Option.some.inj (rq.lookup.symm.trans ha)
        exact (pfl_not_mkt_or_ret hPostQ).1 hM
      obtain ⟨a0, ha0, hM0, hd⟩ := (tokKey_mkt_mono (hOtherKey mk hk1 hk2 hk7)).1 a ha hM
      have hPre := mktDebtOk_perm hP2Pre (inv.2.2.2 mk a0 ha0 hM0)
      have hMktEq : mktOf a = mktOf a0 := by
        unfold mktOf
        rw [hd]
      rw [hMktEq]
      have hOP := hOtherP mk (mktOf a0) hk1
      have hOQ := hOtherQ mk (mktOf a0) hk1
      apply mktDebtOk_perm hP2Post.symm
      rw [hRestEq mk, hSvmPostP, hSvmPostQ]
      rw [hSvmPreP, hSvmPreQ] at hPre
      apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hPre
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := hOP.1
        have h2 := hOQ.1
        unfold sideRaw PureChainInvariants.sumBy at h1 h2
        rw [h1, h2]
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        have h1 := hOP.2.1
        have h2 := hOQ.2.1
        unfold sideRaw PureChainInvariants.sumBy at h1 h2
        rw [h1, h2]
      · simp only [unrealLong, sideUnreal_append]
        have h1 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk t (b.dataPtr 2)) =
            sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) := hOP.2.2.1
        have h2 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk t (b8.dataPtr 7)) =
            sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)) := hOQ.2.2.1
        rw [h1, h2]
      · simp only [unrealShort, sideUnreal_append]
        have h1 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk t (b.dataPtr 2)) =
            sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) := hOP.2.2.2
        have h2 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk t (b8.dataPtr 7)) =
            sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk (b.sPreCpi hCpi) (b8.dataPtr 7)) := hOQ.2.2.2
        rw [h1, h2]

#print axioms debt_commit_mode1

end Percolator.Verify.AbstractResolveDebtT2E

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtT2E."
