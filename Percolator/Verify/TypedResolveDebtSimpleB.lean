import Percolator.Verify.TypedResolveDebtSimpleA
import LeanSVM.Verify.Hygiene
/-! Simple Ops Part B: `initPortfolio`, `setPortfolioMatcher`, `closeAccount` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtSimpleB
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtLegOps TypedResolveDebtVault TypedResolveDebtSimpleA
open AbstractMarketSumsTransport TypedSimpleSpecs AgaveAuto TxCommitFrame TypedSimpleWire Classical
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState} {pKeys : List Pubkey} {U : Pubkey → Nat}
private theorem zeroLeg_wf (pid : Pubkey) (db : AccountDb) :
    LegWellFormed pid db Percolator.Core.Kernels.Specs.zeroLeg :=
  ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
private theorem pflLegsFor_inactive {mk : Pubkey} {p : ChainAcct}
    (h : ∀ j < 8, (legOf p j).active = 0) : pflLegsFor mk p = [] := by
  unfold pflLegsFor
  rw [List.filter_eq_nil_iff]
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  have h0 := h j (List.mem_range.mp hj)
  simp [h0]
/-- `initPortfolio` preserves `DebtChainInv` with zero debt (growing `pKeys` by at most 1 key). -/
theorem debtInitPortfolio_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t) :
    ∃ pKeys', DebtChainInv w.progId (commitTx c metas signers t) pKeys' U := by
  obtain ⟨b, _, ⟨a, ha, hOwn, hSz, hHdr, hZero⟩, _⟩ := (initPortfolio_effect bounds run).1
  obtain ⟨old, ho, szOld, hUninit, mem⟩ := (initPortfolio_effect bounds run).2 b
  let post := commitTx c metas signers t
  have fr := AbstractMarketSumsTransport.avoid_frame bounds mem
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [1]) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
        (AbstractMarketSumsTransport.span_dirty b.tx 1 (b.allNonDup 1) ho szOld))
  let pKeys' := if b.pflKey ∈ pKeys then pKeys else b.pflKey :: pKeys
  have hNd' : pKeys'.Nodup := by
    dsimp only [pKeys']
    split
    · exact inv.1
    · exact List.nodup_cons.mpr ⟨by assumption, inv.1⟩
  have hSub : ∀ q, q ∈ pKeys → q ∈ pKeys' := by
    intro q hq
    dsimp only [pKeys']
    split
    · exact hq
    · exact List.mem_cons_of_mem _ hq
  have hMemNew : b.pflKey ∈ pKeys' := by
    dsimp only [pKeys']
    split
    · assumption
    · exact List.mem_cons_self
  have hOldNotPfl : ¬ IsPflAcct w.progId old := fun h =>
    (by decide : (0 : UInt32) ≠ MAGIC_PORTFOLIO) (hUninit.symm.trans h.2.2)
  have hOldNotMkt : ¬ IsMktAcct w.progId old := fun h =>
    (by decide : (0 : UInt32) ≠ MAGIC_MARKET) (hUninit.symm.trans h.2.2)
  have hOldNotRet : ¬ IsRetiredAcct w.progId old := fun h =>
    (by decide : (0 : UInt32) ≠ MAGIC_CLOSED) (hUninit.symm.trans h.2.2)
  have hLegsNew : ∀ mk, pflLegsFor mk a = [] := fun mk =>
    pflLegsFor_inactive fun j hj => by
      change (portfolioLayout.readSlotBytes a.data j).active = 0
      rw [hZero j hj]
      rfl
  have hLegsSame : ∀ mk, progMarketLegs w.progId mk post pKeys = progMarketLegs w.progId mk c pKeys :=
    fun mk => progMarketLegs_eq_of_creditFrame fr fun q hq => by
      subst hq
      rw [ha, ho]
      simp [hOldNotPfl, hLegsNew mk]
  have hLegsEq : ∀ mk, progMarketLegs w.progId mk post pKeys' = progMarketLegs w.progId mk c pKeys := by
    intro mk
    dsimp only [pKeys']
    split
    · exact hLegsSame mk
    · unfold progMarketLegs
      rw [List.flatMap_cons, ha]
      simp only [hLegsNew mk, ite_self, List.nil_append]
      exact hLegsSame mk
  refine ⟨pKeys', debtChainInv_of_creditFrame inv fr hNd' hSub ?_ ?_ ?_ ?_⟩
  · intro k a' hk ha' _
    subst hk
    cases Option.some.inj (ha.symm.trans ha')
    refine ⟨hMemNew, fun j hj => ?_⟩
    change LegWellFormed w.progId post (portfolioLayout.readSlotBytes a.data j)
    rw [hZero j hj]
    exact zeroLeg_wf w.progId post
  · intro k a' hk ha' hM
    subst hk
    cases Option.some.inj (ha.symm.trans ha')
    exact ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (hSz.symm.trans hM.2.1)).elim
  · intro k m hk hm hL
    subst hk
    cases Option.some.inj (ho.symm.trans hm)
    exact hL.elim (fun h => (hOldNotMkt h).elim) (fun h => (hOldNotRet h).elim)
  · intro k a' _ ha' hM
    rw [hLegsEq k]
    exact inv.2.2.2 k a' ha' hM
/-- `setPortfolioMatcher` preserves `DebtChainInv` with zero debt. -/
theorem debtSetPortfolioMatcher_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨b, old, ho, _, _, a, ha, hOwn, hSz, hH, hSlots, _⟩ := (setPortfolioMatcher_effect bounds run).1
  obtain ⟨old', ho', hOwnOld, szOld, hMagOld, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
  cases Option.some.inj (ho.symm.trans ho')
  let post := commitTx c metas signers t
  have fr := AbstractMarketSumsTransport.avoid_frame bounds mem
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.pflKey)) (slots := [0]) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).mono
        (AbstractMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ho szOld))
  have hLegEq : ∀ j < 8, legOf a j = legOf old j := by
    intro j hj
    have h1 := portfolioLayout.slotListBytes_getElem a.data (i := j) hj
    have h2 := portfolioLayout.slotListBytes_getElem old.data (i := j) hj
    have hEq := congrArg (fun xs => xs[j]?) hSlots
    rw [List.getElem?_eq_getElem (by
          rw [portfolioLayout.slotListBytes_length]
          exact hj),
        List.getElem?_eq_getElem (by
          rw [portfolioLayout.slotListBytes_length]
          exact hj), h1, h2] at hEq
    exact Option.some.inj hEq
  have hPOld : IsPflAcct w.progId old := ⟨hOwnOld, szOld, hMagOld⟩
  have hOldNotMkt : ¬ IsMktAcct w.progId old := fun h =>
    (by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (szOld.symm.trans h.2.1)
  have hOldNotRet : ¬ IsRetiredAcct w.progId old := fun h =>
    (by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (hMagOld.symm.trans h.2.2)
  have hMktMono : ∀ k m, c.accts k = some m → (IsMktAcct w.progId m ∨ IsRetiredAcct w.progId m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m') := by
    intro k m hm hL
    by_cases hq : k = b.pflKey
    · subst hq
      cases Option.some.inj (ho.symm.trans hm)
      exact hL.elim (fun h => (hOldNotMkt h).elim) (fun h => (hOldNotRet h).elim)
    · obtain ⟨m', hm', ho', hd'⟩ := fr.present k m hq hm
      exact ⟨m', hm', hL.imp (fun h => isMktAcct_of_eq ho'.symm hd'.symm h)
        (fun h => ⟨ho'.trans h.1, hd' ▸ h.2.1, by simp [hd', h.2.2]⟩)⟩
  have hLegs : ∀ mk, progMarketLegs w.progId mk post pKeys = progMarketLegs w.progId mk c pKeys := by
    intro mk
    apply progMarketLegs_eq_of_creditFrame fr
    intro q hq
    subst hq
    rw [ha, ho]
    have hPNew : IsPflAcct w.progId a := ⟨hOwn, hSz, (congrArg PortfolioHeader.magic hH).trans hPOld.2.2⟩
    simp only [hPNew, hPOld, ↓reduceIte, pflLegsFor]
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLegEq j (List.mem_range.mp hj))
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h) ?_ ?_ ?_ ?_
  · intro k a' hk ha' _
    subst hk
    cases Option.some.inj (ha.symm.trans ha')
    refine ⟨inv.2.1 b.pflKey old ho hPOld, fun j hj => ?_⟩
    rw [hLegEq j hj]
    exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 b.pflKey old ho hPOld j hj)
  · intro k a' hk ha' hM
    subst hk
    cases Option.some.inj (ha.symm.trans ha')
    exact ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (hSz.symm.trans hM.2.1)).elim
  · intro k m hk hm hL
    subst hk
    cases Option.some.inj (ho.symm.trans hm)
    exact hL.elim (fun h => (hOldNotMkt h).elim) (fun h => (hOldNotRet h).elim)
  · intro k a' _ ha' hM
    rw [hLegs k]
    exact inv.2.2.2 k a' ha' hM
private theorem closeAccount_pfl_flat {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p)
    (hPfl : IsPflAcct p (b.tx.acct 0)) :
    ∀ j < 8, (legOf (b.tx.acct 0) j).active = 0 := by
  unfold Core.SimpleOps.handleCloseAccount at run
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b', rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  dsimp only at run
  have hData : b'.tx.dataPtr 0 = b.tx.dataPtr 0 := rfl
  have hSPre : b'.tx.sPre = b.tx.sPre := rfl
  have ni := b.acc_nonDup
  iterate 3 svm_peel_step run
  obtain ⟨_, sNe, hNe, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := PureM.requireKeyNe _ _ _ _ _ _ hNe
  obtain ⟨_, sEq, hEq, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := PureM.requireKeyEq _ _ _ _ _ _ hEq
  svm_peel_all run
  have hMag : (serializeTx c metas signers ix p).readU32
      (AccountView.dataPtr (b'.tx.slotPtr 0) + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO := by
    have hRd := TxBuilderAuto.readStruct b.tx ni (svm_codec PortfolioHeader)
      (Nat.le_trans (show PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat by decide)
        (Nat.le_of_eq hPfl.2.1.symm))
    exact (congrArg PortfolioHeader.magic hRd).trans hPfl.2.2
  rw [hMag] at run
  simp only [beq_self_eq_true, ↓reduceIte] at run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨_, s2, hReq2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := PureM.requireKeyEq _ _ _ _ _ _ hReq2
  svm_peel_all run
  obtain ⟨_, sF, hFlat, _⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hAll⟩ := checkAllLegsFlatLoop_spec (b.tx.dataPtr 0) 0 b.tx.sPre sF hFlat
  intro j hj
  have hJNat : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSlot := (hAll (UInt64.ofNat j) (by simp) (by omega)).1
  have hRd : Leg.read b.tx.sPre (legPtrAt (b.tx.dataPtr 0) (UInt64.ofNat j)) = legOf (b.tx.acct 0) j :=
    ((portfolioLayout.readBytes_pre b.tx ni (Nat.le_of_eq hPfl.2.1.symm)).2.1 j hj).symm
  exact (congrArg Leg.active hRd).symm.trans hSlot
/-- `closeAccount` preserves `DebtChainInv` with zero debt. -/
theorem debtCloseAccount_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨b, _, ne, _, wi, wj, hOwn0, sz, sizes, len, fits, tail⟩ := closeAccount_effect bounds run
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [len] at info
  have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm
  have fit4 : 4 ≤ sz.toNat := sizes.elim (· ▸ by decide) (· ▸ by decide)
  have hold : c.accts b.accKey = some (b.tx.acct 0) := by
    cases hEq : c.accts b.accKey with
    | some a0 =>
      have hA : b.tx.acct 0 = a0 := AgaveAuto.acctOrEmpty_eq_of_lookup hEq
      rw [hA]
    | none =>
      have hE : (b.tx.acct 0).data.size = 0 := by
        change (c.acctOrEmpty b.accKey).data.size = 0
        unfold Chain.acctOrEmpty
        rw [hEq]
        rfl
      omega
  obtain ⟨_, mid, mem, lam, magic⟩ := closeTail b.tx ni nj
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits fit4 b.dest_canon_key tail
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) :
      t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact lam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots mem ni
  have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni len).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left h4 _)⟩)))).trans magic
  obtain ⟨a, ha, hOwnA, hSzA, _, _, _, read, _⟩ := b.tx.commitTx_dirty_readback _ (i := 0) ni hold wi
    (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have retired : byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
    rw [read 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm
  have hRetA : IsRetiredAcct w.progId a := ⟨hOwnA.trans hOwn0, by omega, retired⟩
  have fr := AbstractMarketSumsTransport.avoid_frame bounds (mem.trans_union lam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).union
        ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni)))
  have hNPNew : ¬ IsPflAcct w.progId a := fun h =>
    (by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (h.2.2.symm.trans retired)
  have hNMNew : ¬ IsMktAcct w.progId a := fun h =>
    (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (h.2.2.symm.trans retired)
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers t) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hq => by
      subst hq
      have ha' : (commitTx c metas signers t).accts b.accKey = some a := ha
      rw [ha', hold]
      simp only [hNPNew, ↓reduceIte]
      by_cases hP0 : IsPflAcct w.progId (b.tx.acct 0)
      · simp only [hP0, ↓reduceIte]
        exact (pflLegsFor_inactive (closeAccount_pfl_flat bounds run b hP0)).symm
      · simp [hP0]
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h)
    (fun k a' hk ha' hP => by
      subst hk
      cases Option.some.inj (ha.symm.trans ha')
      exact (hNPNew hP).elim)
    (fun k a' hk ha' hM => by
      subst hk
      cases Option.some.inj (ha.symm.trans ha')
      exact (hNMNew hM).elim)
    (fun k m hk hm _ => by
      subst hk
      exact ⟨a, ha, Or.inr hRetA⟩)
    (fun k a' _ ha' hM => by
      rw [hLegs k]
      exact inv.2.2.2 k a' ha' hM)
#print axioms debtInitPortfolio_pres
#print axioms debtSetPortfolioMatcher_pres
#print axioms debtCloseAccount_pres
end Percolator.Verify.TypedResolveDebtSimpleB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtSimpleB."
