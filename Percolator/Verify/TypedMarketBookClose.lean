import Percolator.Verify.TypedMarketBookSimple

/-!
# `closeAccount` + Unified Simple Ops Preserve `MarketBookInv` (Issue #146)

Handles `handleCloseAccount` (both portfolio and market branches) and combines all 8 simple
lifecycle handlers into `simple_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookClose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2
open TypedMarketBookTransport3 TypedMarketBookVault TypedMarketBookSimple1
open TypedMarketBookCloseAux TypedMarketBookSimple
open TypedChainSums.Transport (key_ne_dex)

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

private theorem list_sum_elem_le {α : Type} {f : α → Nat} {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl
      omega

private theorem sumListMap_elem_le {α : Type} {f : α → Nat} {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ sumListMap f l := by
  rw [sumListMap_eq_list_sum]
  exact list_sum_elem_le hx

private theorem no_active_leg_for_zero_mkt {p d mk : Pubkey} {db : AccountDb} {m : ChainAcct}
    (h : MarketLegBookInv p d db) (hm : MarketAt p d db mk m)
    (hRL : (mktOf m).rawBasisLong = 0) (hRS : (mktOf m).rawBasisShort = 0) (hPP : (mktOf m).totalPosPnl = 0) :
    ∀ pk pA, PortfolioAt p d db pk pA → ∀ j < 8, (legOf pA j).active ≠ 0 → (legOf pA j).market ≠ mk := by
  obtain ⟨pkeys, _, pcov, _, hPfl, hMkt⟩ := h
  obtain ⟨_, _, _, hs1, hs2, _, hs4⟩ := hMkt mk m hm
  intro pk pA hp j hj hact hEqMk
  have hMem : pk ∈ pkeys := pcov pk pA hp
  have hJMem : j ∈ List.range 8 := List.mem_range.mpr hj
  rcases (hPfl pk pA hp).1 j hj hact with ⟨hSide, hRaw⟩ | ⟨_, _, _, hPnl⟩
  · rcases hSide with hL | hS
    · have h1 : (legOf pA j).rawBasis.toNat ≤ pflMktLong mk pA := by
        unfold pflMktLong pflSlotSum
        have hle := list_sum_elem_le (f := fun k => slotLong mk (legOf pA k)) hJMem
        have heq : slotLong mk (legOf pA j) = (legOf pA j).rawBasis.toNat := by
          simp [slotLong, hact, hEqMk, hL]
        omega
      have h2 := sumListMap_elem_le (f := pflMktLongAt p d mk db) hMem
      unfold pflMktLongAt at h2 hs1
      rw [pflAt_of_live hp] at h2
      rw [hRL, UInt64.toNat_zero] at hs1
      omega
    · have h1 : (legOf pA j).rawBasis.toNat ≤ pflMktShort mk pA := by
        unfold pflMktShort pflSlotSum
        have hle := list_sum_elem_le (f := fun k => slotShort mk (legOf pA k)) hJMem
        have heq : slotShort mk (legOf pA j) = (legOf pA j).rawBasis.toNat := by
          simp [slotShort, hact, hEqMk, hS]
        omega
      have h2 := sumListMap_elem_le (f := pflMktShortAt p d mk db) hMem
      unfold pflMktShortAt at h2 hs2
      rw [pflAt_of_live hp] at h2
      rw [hRS, UInt64.toNat_zero] at hs2
      omega
  · have h1 : (legOf pA j).posPnl.toNat ≤ pflMktPosPnl mk pA := by
      unfold pflMktPosPnl pflSlotSum
      have hle := list_sum_elem_le (f := fun k => slotPosPnl mk (legOf pA k)) hJMem
      have heq : slotPosPnl mk (legOf pA j) = (legOf pA j).posPnl.toNat := by
        simp [slotPosPnl, hact, hEqMk]
      omega
    have h2 := sumListMap_elem_le (f := pflMktPosPnlAt p d mk db) hMem
    unfold pflMktPosPnlAt at h2 hs4
    rw [pflAt_of_live hp] at h2
    rw [hPP, UInt64.toNat_zero] at hs4
    omega

theorem closeAccount_preserves_marketBookInv {t : SvmState} (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b, _, ne, _, wi, wj, _, sz, sizes, len, fits, tail⟩ := closeAccount_effect bounds run
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := []) (s := b.tx.sPre)
    (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [len] at info
  have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm
  have fit4 : 4 ≤ sz.toNat := sizes.elim (· ▸ by decide) (· ▸ by decide)
  have hold : c.accts b.accKey = some (b.tx.acct 0) := present_of_data_size_pos (hs.symm ▸ by omega)
  obtain ⟨_, mid, mem, lam, magic⟩ := closeTail b.tx ni nj
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits fit4 b.dest_canon_key tail
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact lam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots mem ni
  have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni len).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  obtain ⟨a, ha, _, _, _, _, _, read, _⟩ := b.tx.commitTx_dirty_readback _ (i := 0) ni hold wi
    (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32) (by decide) x hx).symm))
    fun x hx => (keep (.inr (.inl hx))).trans ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have retired : byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
    rw [read 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm
  have fr := TypedMarketSumsTransport.avoid_frame bounds (mem.trans_union lam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))).union
        ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni)))
  have neD : w.dexKey ≠ b.accKey := key_ne_dex b.tx 0 inv hold
    (sizes.elim (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide)
      (fun eq => hs.trans (congrArg UInt64.toNat eq) ▸ by decide))
  have hDex := dex_unchanged_of_framed inv fr neD
  have hNoMktPost : ∀ x, ¬ MarketAt w.progId w.dexKey (commitTx c metas signers t) b.accKey x := fun x hx => by
    cases Option.some.inj (ha.symm.trans hx.1)
    exact (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (hx.2.1.2.2.symm.trans retired)
  have hNoPflPost : ∀ x, ¬ PortfolioAt w.progId w.dexKey (commitTx c metas signers t) b.accKey x := fun x hx => by
    cases Option.some.inj (ha.symm.trans hx.1)
    exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (hx.2.1.2.2.symm.trans retired)
  obtain ⟨hRS, hRes, hBook⟩ := h
  obtain ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩ := hBook
  have hRS' : ResidualSum w.progId (commitTx c metas signers t) w.dexKey :=
    hRS.of_single_update (key := b.accKey)
      (fun k x hx => if eq : k = b.accKey then Or.inl eq
        else Or.inr (((mktBij_of_framed fr eq).1 x hx).imp fun _ ho => ho.1))
      (fun k ne => resAt_eq_of_bij (mktBij_of_framed fr ne))
      (by
        have ha' : (commitTx c metas signers t).accts b.accKey = some a := ha
        rw [resCredit_lookup hold, resCredit_lookup ha', hDex]
        have hnp : ¬ (IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) := fun hl => hNoMktPost a ⟨ha, hl⟩
        rw [ite_eq_right hnp]
        by_cases hl : IsMktAcct w.progId (b.tx.acct 0) ∧ (mktOf (b.tx.acct 0)).dex = w.dexKey
        · have hz := (close_market_book_zero b bounds run hold hl.1).2.2.2.2
          rw [ite_eq_left hl, hz, UInt64.toNat_zero]
        · rw [ite_eq_right hl])
  have hPflAtEq (g : ChainAcct → Nat) (hg : ∀ x y, (∀ j < 8, legOf x j = legOf y j) → g x = g y)
      (hz : ∀ x, (∀ j < 8, (legOf x j).active = 0) → g x = 0) (k : Pubkey) :
      accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g (commitTx c metas signers t) k =
      accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g c k := by
    by_cases eq : k = b.accKey
    · subst k
      rw [pflAt_zero_of_not_live hNoPflPost, pflAt_lookup hold]
      by_cases hl : IsPflAcct w.progId (b.tx.acct 0) ∧ (pflOf (b.tx.acct 0)).dex = w.dexKey
      · rw [ite_eq_left hl, hz _ (close_pfl_all_inactive b bounds run hold hl.1)]
      · rw [ite_eq_right hl]
    · exact pflAt_eq_of_bij hg (pflBij_of_framed fr eq)
  refine ⟨⟨hRS', fun k x hx => by
      by_cases eq : k = b.accKey
      · exact absurd (eq ▸ hx) (hNoMktPost x)
      · exact ((mktBij_of_framed fr eq).1 x hx).elim fun o ho => ho.2.2.2.2.2.2.2 (hRes k o ho.1),
    pkeys, pnd,
    fun k x hx => by
      by_cases eq : k = b.accKey
      · exact absurd (eq ▸ hx) (hNoPflPost x)
      · exact ((pflBij_of_framed fr eq).1 x hx).elim fun o ho => pcov k o ho.1,
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      have ne1 : mk1 ≠ b.accKey := fun eq => hNoMktPost m1 (eq ▸ h1)
      have ne2 : mk2 ≠ b.accKey := fun eq => hNoMktPost m2 (eq ▸ h2)
      obtain ⟨o1, ho1, e1⟩ := (mktBij_of_framed fr ne1).1 m1 h1
      obtain ⟨o2, ho2, e2⟩ := (mktBij_of_framed fr ne2).1 m2 h2
      exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.1.symm.trans (heq.trans e2.1)),
    fun pk pA hp => by
      have neP : pk ≠ b.accKey := fun eq => hNoPflPost pA (eq ▸ hp)
      obtain ⟨o, ho, hlegs⟩ := (pflBij_of_framed fr neP).1 pA hp
      obtain ⟨hwf, hdm, hbd⟩ := hPfl pk o ho
      refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
          rw [hlegs i hi, hlegs j hj]
          exact hdm i j hi hj,
        fun j hj hact => ?_⟩
      rw [hlegs j hj] at hact ⊢
      obtain ⟨h1, h2, mo, hmo⟩ := hbd j hj hact
      have neM : (legOf o j).market ≠ b.accKey := fun eqM => by
        have hmo' : MarketAt w.progId w.dexKey c b.accKey mo := eqM ▸ hmo
        cases Option.some.inj (hold.symm.trans hmo'.1)
        have hz := close_market_book_zero b bounds run hold hmo'.2.1
        exact no_active_leg_for_zero_mkt ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩ hmo' hz.1 hz.2.1 hz.2.2.2.1
          pk o ho j hj hact eqM
      obtain ⟨m', hm', _⟩ := (mktBij_of_framed fr neM).2 mo hmo
      exact ⟨h1, hDex ▸ h2, m', hm'⟩,
    fun mk m hm => by
      have neM : mk ≠ b.accKey := fun eq => hNoMktPost m (eq ▸ hm)
      obtain ⟨o, ho, heq⟩ := (mktBij_of_framed fr neM).1 m hm
      obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk o ho
      refine ⟨heq.1.symm ▸ h1, hDex ▸ heq.1.symm ▸ h2, fun pk pA hp j hj hact => ?_,
        (sumListMap_congr _ _ pkeys fun k _ => hPflAtEq (pflMktLong mk) (fun _ _ hl => pflSlotSum_congr hl)
          (fun _ hz => (pflMkt_zero_of_all_inactive hz).1) k).trans (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
        (sumListMap_congr _ _ pkeys fun k _ => hPflAtEq (pflMktShort mk) (fun _ _ hl => pflSlotSum_congr hl)
          (fun _ hz => (pflMkt_zero_of_all_inactive hz).2.1) k).trans
          (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
        (sumListMap_congr _ _ pkeys fun k _ => hPflAtEq (pflMktActive mk) (fun _ _ hl => pflSlotSum_congr hl)
          (fun _ hz => (pflMkt_zero_of_all_inactive hz).2.2.1) k).trans
          (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
        (sumListMap_congr _ _ pkeys fun k _ => hPflAtEq (pflMktPosPnl mk) (fun _ _ hl => pflSlotSum_congr hl)
          (fun _ hz => (pflMkt_zero_of_all_inactive hz).2.2.2) k).trans
          (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
      have neP : pk ≠ b.accKey := fun eq => hNoPflPost pA (eq ▸ hp)
      obtain ⟨po, hpo, hlegs⟩ := (pflBij_of_framed fr neP).1 pA hp
      rw [hlegs j hj] at hact ⊢
      rw [heq.1]
      exact hbi pk po hpo j hj hact⟩, congrArg Dex.nextMarketId hDex⟩

/-- All eight simple lifecycle handlers preserve `MarketBookInv` and `0 < nextMarketId`. -/
theorem simple_preserves_marketBookInv {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (hNextPos : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    0 < (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  by_cases init : o = .initDex
  · subst o
    refine ⟨initDex_preserves_marketBookInv inv h bounds policy h22 run, ?_⟩
    obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, _, mem, header, tail⟩ :=
      initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
    have nd := b.allNonDup
    let D k := k = b.dexKey ∨ k = b.vaultPdaKey
    have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
      FrameAuto.slot_subspan (nd 3) (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
    have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
      (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
        Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
          (TypedMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)
    have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
      (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
        Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
          ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
    have fr := TypedMarketSumsTransport.avoid_frame bounds (mem.trans tail)
      (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
    obtain ⟨d, _, hd', live, _⟩ := id inv
    have neD : w.dexKey ≠ b.dexKey := fun eq => by
      cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
      exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
    have neV : w.dexKey ≠ b.vaultPdaKey := fun eq => by
      have h3 : c.accts (b.tx.key 3) = some d := by
        change c.accts b.vaultPdaKey = some d
        rw [← eq]
        exact hd'
      have h3eq : b.tx.acct 3 = d := acctOrEmpty_eq_of_lookup h3
      rw [h3eq] at vsz
      exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans live.2.1)
    have hDex := dex_unchanged_of_framed inv fr (not_or.mpr ⟨neD, neV⟩)
    rw [hDex]
    exact hNextPos
  · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using scope) run
    rw [← commit]
    cases o
    all_goals simp at scope
    all_goals try contradiction
    case createMarket => exact createMarket_preserves_marketBookInv inv h hNextPos bounds run
    case updateOracle =>
      obtain ⟨h1, h2⟩ := updateOracle_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩
    case startWindDown =>
      obtain ⟨h1, h2⟩ := startWindDown_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩
    case setPortfolioMatcher =>
      obtain ⟨h1, h2⟩ := setPortfolioMatcher_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩
    case resolveMarket =>
      obtain ⟨h1, h2⟩ := resolveMarket_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩
    case initPortfolio =>
      obtain ⟨h1, h2⟩ := initPortfolio_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩
    case closeAccount =>
      obtain ⟨h1, h2⟩ := closeAccount_preserves_marketBookInv inv h bounds run
      exact ⟨h1, h2.symm ▸ hNextPos⟩

#print axioms closeAccount_preserves_marketBookInv
#print axioms simple_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookClose."
