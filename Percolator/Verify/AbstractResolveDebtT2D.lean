import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2C
import Percolator.Verify.AbstractResolveDebtVault
import LeanSVM.Verify.Hygiene

/-!
# Liquidation Commit Transport (`mode = 0` & `mode = 1`, Issue #158)

Proves `debt_commit_mode0` and `debt_commit_mode1`, transporting `DebtChainInv` across
`commitTx` for Op 12 (`liquidate`) with 1 or 2 modified portfolios and fee-CPI token slots.
-/

namespace Percolator.Verify.AbstractResolveDebtT2D

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtLegOps AbstractResolveDebtLegRaw
open AbstractResolveDebtVault AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtSlot
open AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA AbstractResolveDebtT2C Classical

theorem pfl_not_mkt_or_ret {pid : Pubkey} {a : ChainAcct} (hp : IsPflAcct pid a) :
    ¬ IsMktAcct pid a ∧ ¬ IsRetiredAcct pid a :=
  ⟨fun hm => (by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (hp.2.1.symm.trans hm.2.1),
    fun hr => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (hp.2.2.symm.trans hr.2.2)⟩

theorem tokKey_pfl_eq {pid : Pubkey} {c post : AccountDb} {k : Pubkey}
    (ht : TokenKeyPres pid c post k) :
    (∀ a', post.accts k = some a' → IsPflAcct pid a' →
      ∃ a, c.accts k = some a ∧ IsPflAcct pid a ∧ a'.data = a.data) ∧
    (∀ a, c.accts k = some a → IsPflAcct pid a →
      ∃ a', post.accts k = some a' ∧ IsPflAcct pid a' ∧ a'.data = a.data) := by
  rcases ht with ⟨hPost, hPre⟩ | ⟨hKeep, hNone⟩
  · exact ⟨fun a' ha' hp => absurd hp (hPost a' ha').1, fun a ha hp => absurd hp (hPre a ha).1⟩
  · refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
    · cases hc : c.accts k with
      | none =>
        have h0 := hNone hc a' ha'
        exact absurd (hp.2.1.symm.trans h0) (by decide)
      | some a =>
        obtain ⟨a1, ha1, ho, hd⟩ := hKeep a hc
        cases Option.some.inj (ha1.symm.trans ha')
        exact ⟨a, rfl, ⟨ho.symm.trans hp.1, hd ▸ hp.2.1, by
          unfold pflOf
          rw [← hd]
          exact hp.2.2⟩, hd⟩
    · obtain ⟨a', ha', ho, hd⟩ := hKeep a ha
      exact ⟨a', ha', ⟨ho.trans hp.1, hd ▸ hp.2.1, by
        unfold pflOf
        rw [hd]
        exact hp.2.2⟩, hd⟩

theorem tokKey_mkt_mono {pid : Pubkey} {c post : AccountDb} {k : Pubkey}
    (ht : TokenKeyPres pid c post k) :
    (∀ a', post.accts k = some a' → IsMktAcct pid a' →
      ∃ a, c.accts k = some a ∧ IsMktAcct pid a ∧ a'.data = a.data) ∧
    (∀ a, c.accts k = some a → (IsMktAcct pid a ∨ IsRetiredAcct pid a) →
      ∃ a', post.accts k = some a' ∧ (IsMktAcct pid a' ∨ IsRetiredAcct pid a')) := by
  rcases ht with ⟨hPost, hPre⟩ | ⟨hKeep, hNone⟩
  · exact ⟨fun a' ha' hm => absurd hm (hPost a' ha').2,
      fun a ha hL => hL.elim (fun hm => absurd hm (hPre a ha).2.1) (hPre a ha).2.2⟩
  · refine ⟨fun a' ha' hm => ?_, fun a ha hL => ?_⟩
    · cases hc : c.accts k with
      | none =>
        have h0 := hNone hc a' ha'
        exact absurd (hm.2.1.symm.trans h0) (by decide)
      | some a =>
        obtain ⟨a1, ha1, ho, hd⟩ := hKeep a hc
        cases Option.some.inj (ha1.symm.trans ha')
        exact ⟨a, rfl, ⟨ho.symm.trans hm.1, hd ▸ hm.2.1, by
          unfold mktOf
          rw [← hd]
          exact hm.2.2⟩, hd⟩
    · obtain ⟨a', ha', ho, hd⟩ := hKeep a ha
      refine ⟨a', ha', hL.imp (fun hm => ⟨ho.trans hm.1, hd ▸ hm.2.1, by
        unfold mktOf
        rw [hd]
        exact hm.2.2⟩) (fun hr => ⟨ho.trans hr.1, hd ▸ hr.2.1, hd ▸ hr.2.2⟩)⟩

theorem flatMap_eq_of_pfl_eq {pid mk : Pubkey} {c post : AccountDb} {ks : List Pubkey}
    (h : ∀ pk ∈ ks,
      (∀ a', post.accts pk = some a' → IsPflAcct pid a' →
        ∃ a, c.accts pk = some a ∧ IsPflAcct pid a ∧ a'.data = a.data) ∧
      (∀ a, c.accts pk = some a → IsPflAcct pid a →
        ∃ a', post.accts pk = some a' ∧ IsPflAcct pid a' ∧ a'.data = a.data)) :
    (ks.flatMap fun pk => match post.accts pk with
      | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else []) =
    (ks.flatMap fun pk => match c.accts pk with
      | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else []) := by
  induction ks with
  | nil => rfl
  | cons pk rest ih =>
    simp only [List.flatMap_cons]
    congr 1
    · obtain ⟨h1, h2⟩ := h pk List.mem_cons_self
      cases hc : c.accts pk with
      | none =>
        cases hp : post.accts pk with
        | none => rfl
        | some a' =>
          by_cases hP : IsPflAcct pid a'
          · obtain ⟨a, ha, _⟩ := h1 a' hp hP
            cases hc.symm.trans ha
          · simp [hP]
      | some a =>
        by_cases hP : IsPflAcct pid a
        · obtain ⟨a', ha', hP', hd⟩ := h2 a hc hP
          simp only [ha', hP, hP', ↓reduceIte]
          unfold pflLegsFor legOf
          rw [hd]
        · cases hp : post.accts pk with
          | none => simp [hP]
          | some a' =>
            by_cases hP' : IsPflAcct pid a'
            · obtain ⟨a0, ha0, hP0, _⟩ := h1 a' hp hP'
              cases Option.some.inj (hc.symm.trans ha0)
              exact absurd hP0 hP
            · simp [hP, hP']
    · exact ih (fun q hq => h q (List.mem_cons_of_mem pk hq))

/-- Commit `DebtChainInv` for `liquidate` `mode = 0` (single modified portfolio at slot 2). -/
theorem debt_commit_mode0 {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds : List Nat} {pKeys : List Pubkey}
    {U : Pubkey → Nat} {dU : Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (inv : DebtChainInv w.progId c pKeys U) (fee : DebtFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [])))
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hWfP : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read t (legPtrAt (b.dataPtr 2) j)))
    (hOtherP : ∀ mk M, mk ≠ b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk t (b.dataPtr 2)) =
        sideRaw SIDE_LONG (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t (b.dataPtr 2)) =
        sideRaw SIDE_SHORT (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealLong M (svmPflLegs mk t (b.dataPtr 2)) =
        unrealLong M (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealShort M (svmPflLegs mk t (b.dataPtr 2)) =
        unrealShort M (svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2)))
    (hMktStep : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read t (b.dataPtr 1))
        (svmPflLegs (b.key 1) t (b.dataPtr 2) ++ ext) (U (b.key 1) + dU)) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys
      (fun k => if k = b.key 1 then U k + dU else U k) := by
  let post := commitTx c metas signers t
  obtain ⟨header, _⟩ := debt_commit_frames hnd fee tail nofun
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rm := read 1 (by decide) P.wM
  have rp := read 2 (by decide) P.wP
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup P.hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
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
  have hLegsPostP : ∀ j < 8, legOf (post.acctOrEmpty (b.key 2)) j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := fun j hj =>
    (rp.readArray portfolioLayout (size_le P.hP P.szP)).2 j hj
  have hLegsPreP : ∀ j < 8, legOf P.oP j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
    fun j hj => by
      have h1 := (portfolioLayout.readBytes_pre b (i := 2) (hnd 2) (size_le P.hP P.szP)).2.1 j hj
      rw [oldP] at h1
      exact h1.trans (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).symm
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
    exact (tokKey_mkt_mono (liq_other_key_pres P hnd fee tail nofun hk1 hk2 nofun)).2 m hm hL
  have hRestEq : ∀ mk,
      progOtherLegs1 w.progId mk post pKeys (b.key 2) =
      progOtherLegs1 w.progId mk c pKeys (b.key 2) := fun mk => by
    unfold progOtherLegs1
    apply flatMap_eq_of_pfl_eq
    intro pk hpk
    have hNe2 : pk ≠ b.key 2 := by simpa using (List.mem_filter.mp hpk).2
    by_cases hNe1 : pk = b.key 1
    · subst pk
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj (rm.lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans hPostM.2.1) (by decide)
      · cases Option.some.inj (P.hM.symm.trans ha)
        exact absurd (hp.2.1.symm.trans P.szM) (by decide)
    · exact tokKey_pfl_eq (liq_other_key_pres P hnd fee tail nofun hNe1 hNe2 nofun)
  have hP2Mem : b.key 2 ∈ pKeys := inv.2.1 (b.key 2) P.oP P.hP ⟨P.ownP, P.szP, P.magP⟩
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk p hp hP
    by_cases hk2 : pk = b.key 2
    · exact hk2 ▸ hP2Mem
    by_cases hk1 : pk = b.key 1
    · subst pk
      cases Option.some.inj (rm.lookup.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, hPa, _⟩ := (tokKey_pfl_eq (liq_other_key_pres P hnd fee tail nofun hk1 hk2 nofun)).1 p hp hP
    exact inv.2.1 pk a ha hPa
  · intro pk p hp hP j hj
    by_cases hk2 : pk = b.key 2
    · subst pk
      cases Option.some.inj (rp.lookup.symm.trans hp)
      rw [hLegsPostP j hj]
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj
      exact legWellFormed_of_mkt_mono hMktMono (hWfP (UInt64.ofNat j) hJ8)
    by_cases hk1 : pk = b.key 1
    · subst pk
      cases Option.some.inj (rm.lookup.symm.trans hp)
      exact absurd (hP.2.1.symm.trans hPostM.2.1) (by decide)
    obtain ⟨a, ha, hPa, hd⟩ := (tokKey_pfl_eq (liq_other_key_pres P hnd fee tail nofun hk1 hk2 nofun)).1 p hp hP
    have hLegEq : legOf p j = legOf a j := by
      unfold legOf
      rw [hd]
    rw [hLegEq]
    exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 pk a ha hPa j hj)
  · intro mk a ha hM
    have hP1Post := progMarketLegs_perm_split1 (mk := mk) inv.1 hP2Mem rp.lookup hPostP
    have hP1Pre := progMarketLegs_perm_split1 (mk := mk) inv.1 hP2Mem P.hP ⟨P.ownP, P.szP, P.magP⟩
    have hSvmPost : pflLegsFor mk (post.acctOrEmpty (b.key 2)) = svmPflLegs mk t (b.dataPtr 2) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPostP j hj).symm)).symm
    have hSvmPre : pflLegsFor mk P.oP = svmPflLegs mk (b.sPreCpi hCpi) (b.dataPtr 2) :=
      (svmPflLegs_eq_pflLegsFor (fun j hj => (hLegsPreP j hj).symm)).symm
    by_cases hk1 : mk = b.key 1
    · subst mk
      cases Option.some.inj (rm.lookup.symm.trans ha)
      simp only [↓reduceIte]
      rw [hMp]
      have hPre := mktDebtOk_perm hP1Pre (inv.2.2.2 (b.key 1) P.oM P.hM ⟨P.ownM, P.szM, P.magM⟩)
      rw [hMktPre, hSvmPre] at hPre
      have hStep := hMktStep _ hPre
      rw [← hRestEq (b.key 1), ← hSvmPost] at hStep
      exact mktDebtOk_perm hP1Post.symm hStep
    · simp only [hk1, ↓reduceIte]
      have hk2 : mk ≠ b.key 2 := fun e => by
        subst mk
        cases Option.some.inj (rp.lookup.symm.trans ha)
        exact (pfl_not_mkt_or_ret hPostP).1 hM
      obtain ⟨a0, ha0, hM0, hd⟩ := (tokKey_mkt_mono (liq_other_key_pres P hnd fee tail nofun hk1 hk2 nofun)).1 a ha hM
      have hPre := mktDebtOk_perm hP1Pre (inv.2.2.2 mk a0 ha0 hM0)
      have hMktEq : mktOf a = mktOf a0 := by
        unfold mktOf
        rw [hd]
      rw [hMktEq]
      have hOth := hOtherP mk (mktOf a0) hk1
      apply mktDebtOk_perm hP1Post.symm
      rw [hRestEq mk, hSvmPost]
      rw [hSvmPre] at hPre
      apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hPre
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) hOth.1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) hOth.2.1
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) hOth.2.2.1
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) hOth.2.2.2

#print axioms debt_commit_mode0

end Percolator.Verify.AbstractResolveDebtT2D

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtT2D."
