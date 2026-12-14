import Percolator.Verify.TypedMarketBookT2Commit0

/-!
# Chain-Commit Bridge for Op 12 (`liquidate`) Mode 1 (Issue #146)

Proves `book_commit_mode1`, committing `TwoPflBookRel` + `BookFeeAccounting` through
`MarketBookInv.of_multi_mp_update`.
-/

namespace Percolator.Verify.TypedMarketBookT2Commit1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2
open TypedChainSums.Transport TypedPoolBucketT2Fee
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookT1Aux TypedMarketBookT2Fee TypedMarketBookTwoPfl
open TypedMarketBookT2Commit0

private theorem u64_ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  simp only [UInt64.toNat_ofNat']
  omega

theorem book_commit_mode1 {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {b8 : TxSlotBundle c metas signers ix w.progId 8} {hCpi : VerifyCpiHandler} {u t : SvmState}
    {ds : List Nat} {oQ : ChainAcct} (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hCan7 : b8.nonDup 7 = true) (hWr7 : metaIsWritable metas (b8.key 7) = true)
    (hNeP : b.key 2 ≠ b8.key 7) (hOldQ : c.accts (b8.key 7) = some oQ) (hOwnQ : oQ.owner = w.progId)
    (hSzQ : oQ.data.size = PflOff.size.toNat) (hMagQ : (pflOf oQ).magic = MAGIC_PORTFOLIO)
    (hDexQ : (pflOf oQ).dex = b.key 0)
    (hRdQ : pflOf oQ = PortfolioHeader.read (b.sPreCpi hCpi) (b8.dataPtr 7))
    (hPreLegsQ : ∀ j < 8, legOf oQ j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j)))
    (inv : w.Inv c) (hB : MarketBookInv w.progId w.dexKey c) (fee : BookFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [7])))
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (identQ : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b8.dataPtr 7))
    (hNotRes0 : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).status ≠ STATUS_RESOLVED)
    (rel : b.key 0 = w.dexKey → TwoPflBookRel (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b8.dataPtr 7)
      (b.key 1) (b.sPreCpi hCpi) t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨hD, hM, hP, hPreD, hPreM, hPreP, hLinkM, hLinkP, wD, wM, wP⟩ := dmp_pre7 (b := b) (hCpi := hCpi) P
  obtain ⟨header, frame⟩ := book_commit_frames hnd fee tail (fun _ => List.mem_singleton.mp)
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rd := read 0 (by decide) wD
  have rm := read 1 (by decide) wM
  have rp := read 2 (by decide) wP
  have rq := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨hCan7, hWr7⟩
    (header 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 hCan7) (.inr rfl))).1
  have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup hD
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup hP
  have oldQ : b8.acct 7 = oQ := acctOrEmpty_eq_of_lookup hOldQ
  have hSzQ' : oQ.data.size = portfolioLayout.totalSize.toNat :=
    hSzQ.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hFitP : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    rw [oldP, P.szP]
    exact Nat.le_refl _
  have hFitQ : portfolioLayout.totalSize.toNat ≤ (b8.acct 7).data.size := by
    rw [oldQ, hSzQ']
    exact Nat.le_refl _
  obtain ⟨_, hPreLegsP0, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (hnd 2) hFitP
  obtain ⟨hp0, hPostLegsP0⟩ := rp.readArray portfolioLayout hFitP
  obtain ⟨hq0, hPostLegsQ0⟩ := rq.readArray portfolioLayout hFitQ
  have hp : pflOf ((commitTx c metas signers t).acctOrEmpty (b.key 2)) =
      PortfolioHeader.read t (b.dataPtr 2) := readHeader_pfl hp0
  have hq : pflOf ((commitTx c metas signers t).acctOrEmpty (b8.key 7)) =
      PortfolioHeader.read t (b8.dataPtr 7) := readHeader_pfl hq0
  have hPreLegsP : ∀ j < 8, legOf P.oP j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    have h0 := readPre_legs (a := b.acct 2) pf hPreLegsP0 (b.sPreCpi_mem hCpi)
    rw [oldP] at h0
    exact h0
  have hPostLegsP : ∀ j < 8, legOf ((commitTx c metas signers t).acctOrEmpty (b.key 2)) j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := readArray_legs hPostLegsP0
  have hPostLegsQ : ∀ j < 8, legOf ((commitTx c metas signers t).acctOrEmpty (b8.key 7)) j =
      Leg.read t (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j)) := readArray_legs hPostLegsQ0
  have dp : dexOf ((commitTx c metas signers t).acctOrEmpty (b.key 0)) = Dex.read t (b.dataPtr 0) :=
    readStruct_dex (rd.readStruct dexCodec (size_le hD P.szD))
  have mp : mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    readStruct_mkt (rm.readStruct mktCodec (size_le hM P.szM))
  have hLinkM' : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
    (congrArg Market.dex mp).trans (ident.2.2.1.trans ((congrArg Market.dex hPreM.symm).trans hLinkM))
  have hLinkP' : (pflOf ((commitTx c metas signers t).acctOrEmpty (b.key 2))).dex = b.key 0 :=
    (congrArg PortfolioHeader.dex hp).trans
      (ident.2.2.2.2.trans ((congrArg PortfolioHeader.dex hPreP.symm).trans hLinkP))
  have hLinkQ' : (pflOf ((commitTx c metas signers t).acctOrEmpty (b8.key 7))).dex = b.key 0 :=
    (congrArg PortfolioHeader.dex hq).trans
      (identQ.2.2.2.2.trans ((congrArg PortfolioHeader.dex hRdQ.symm).trans hDexQ))
  have hOther (k : Pubkey) (neM : k ≠ b.key 1) (neP : k ≠ b.key 2) (neQ : k ≠ b8.key 7) :
      BookKeyPres w.progId w.dexKey c (commitTx c metas signers t) k := by
    by_cases dx : k = b.key 0
    · subst k
      exact bookKey_of_sized hD rd.lookup P.szD (rd.data_size_eq.trans (oldD ▸ P.szD)) (by decide) (by decide)
    by_cases dirty : ∃ j, ∃ hj : j < metas.length,
        j ∈ [0, 1, 2] ++ [7] ++ ds ∧ (metas[j]'hj).key = k
    · obtain ⟨j, hj, hit, key⟩ := dirty
      rcases List.mem_append.mp hit with body | token
      · rcases List.mem_append.mp body with small | ext
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact (dx key.symm).elim
          · exact (neM key.symm).elim
          · exact (neP key.symm).elim
        · obtain rfl := List.mem_singleton.mp ext
          exact (neQ key.symm).elim
      · exact key ▸ fee.tokens tail (fun j hj => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
            omega) j hj token
    · exact bookKey_of_framed frame dirty
  have hNotPflM : PflBijAt w.progId w.dexKey c (commitTx c metas signers t) (b.key 1) :=
    pflBij_of_sized hM rm.lookup P.szM (rm.data_size_eq.trans (oldM ▸ P.szM)) (by decide)
  have hNotMktP : MktBijAt w.progId w.dexKey c (commitTx c metas signers t) (b.key 2) :=
    mktBij_of_sized hP rp.lookup P.szP (rp.data_size_eq.trans (oldP ▸ P.szP)) (by decide)
  have hNotMktQ : MktBijAt w.progId w.dexKey c (commitTx c metas signers t) (b8.key 7) :=
    mktBij_of_sized hOldQ rq.lookup hSzQ' (rq.data_size_eq.trans (oldQ ▸ hSzQ')) (by decide)
  by_cases hEq : w.dexKey = b.key 0
  · have R := rel hEq.symm
    have hMPre : MarketAt w.progId w.dexKey c (b.key 1) P.oM :=
      ⟨hM, ⟨P.ownM, P.szM, P.magM⟩, hLinkM.trans hEq.symm⟩
    have hMPost : MarketAt w.progId w.dexKey (commitTx c metas signers t) (b.key 1)
        ((commitTx c metas signers t).acctOrEmpty (b.key 1)) :=
      ⟨rm.lookup, ⟨rm.owner_eq.trans (oldM ▸ P.ownM), rm.data_size_eq.trans (oldM ▸ P.szM), by
        change (mktOf _).magic = _
        rw [mp, ident.2.1, ← hPreM]
        exact P.magM⟩, hLinkM'.trans hEq.symm⟩
    have hPPre : PortfolioAt w.progId w.dexKey c (b.key 2) P.oP :=
      ⟨hP, ⟨P.ownP, P.szP, P.magP⟩, hLinkP.trans hEq.symm⟩
    have hPPost : PortfolioAt w.progId w.dexKey (commitTx c metas signers t) (b.key 2)
        ((commitTx c metas signers t).acctOrEmpty (b.key 2)) :=
      ⟨rp.lookup, ⟨rp.owner_eq.trans (oldP ▸ P.ownP), rp.data_size_eq.trans (oldP ▸ P.szP), by
        change (pflOf _).magic = _
        rw [hp, ident.2.2.2.1, ← hPreP]
        exact P.magP⟩, hLinkP'.trans hEq.symm⟩
    have hQPre : PortfolioAt w.progId w.dexKey c (b8.key 7) oQ :=
      ⟨hOldQ, ⟨hOwnQ, hSzQ', hMagQ⟩, hDexQ.trans hEq.symm⟩
    have hQPost : PortfolioAt w.progId w.dexKey (commitTx c metas signers t) (b8.key 7)
        ((commitTx c metas signers t).acctOrEmpty (b8.key 7)) :=
      ⟨rq.lookup, ⟨rq.owner_eq.trans (oldQ ▸ hOwnQ), rq.data_size_eq.trans (oldQ ▸ hSzQ'), by
        change (pflOf _).magic = _
        rw [hq, identQ.2.2.2.1, ← hRdQ]
        exact hMagQ⟩, hLinkQ'.trans hEq.symm⟩
    have hNext : (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [hEq, dp, show c.acctOrEmpty (b.key 0) = P.oD from oldD, hPreD]
      exact R.nextId
    have hWfP := svmPflWf_of_acct hPreLegsP (hB.2.2.choose_spec.2.2.2.1 (b.key 2) P.oP hPPre).1
      (hB.2.2.choose_spec.2.2.2.1 (b.key 2) P.oP hPPre).2.1
    have hWfQ := svmPflWf_of_acct hPreLegsQ (hB.2.2.choose_spec.2.2.2.1 (b8.key 7) oQ hQPre).1
      (hB.2.2.choose_spec.2.2.2.1 (b8.key 7) oQ hQPre).2.1
    have hPostWfP := acct_of_svmPflWf hPostLegsP (R.wf1 hWfP)
    have hPostWfQ := acct_of_svmPflWf hPostLegsQ (R.wf2 hWfQ)
    let e : MktUpdEntry w.progId w.dexKey c (commitTx c metas signers t) P.oP
        ((commitTx c metas signers t).acctOrEmpty (b.key 2)) oQ
        ((commitTx c metas signers t).acctOrEmpty (b8.key 7)) :=
      ⟨b.key 1, P.oM, (commitTx c metas signers t).acctOrEmpty (b.key 1), hMPre, hMPost,
        fun hSt => absurd (mp ▸ hSt) (R.notRes hNotRes0), by
          rw [mp, hPreM]
          exact R.mid,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsP).1, (svmPfl_eq_acct hPreLegsQ).1,
            (svmPfl_eq_acct hPostLegsP).1, (svmPfl_eq_acct hPostLegsQ).1]
          exact R.deltaL hWfP hWfQ,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsP).2.1, (svmPfl_eq_acct hPreLegsQ).2.1,
            (svmPfl_eq_acct hPostLegsP).2.1, (svmPfl_eq_acct hPostLegsQ).2.1]
          exact R.deltaS hWfP hWfQ,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsP).2.2.1, (svmPfl_eq_acct hPreLegsQ).2.2.1,
            (svmPfl_eq_acct hPostLegsP).2.2.1, (svmPfl_eq_acct hPostLegsQ).2.2.1]
          exact R.deltaA hWfP hWfQ,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsP).2.2.2, (svmPfl_eq_acct hPreLegsQ).2.2.2,
            (svmPfl_eq_acct hPostLegsP).2.2.2, (svmPfl_eq_acct hPostLegsQ).2.2.2]
          exact R.deltaP hWfP hWfQ⟩
    refine ⟨MarketBookInv.of_multi_mp_update [e] hB hNeP (by simp) hNext hPPre hPPost hQPre hQPost
      (fun k hnot => by
        have hneM : k ≠ b.key 1 := fun he => hnot (by simp [e, he])
        exact if ep : k = b.key 2 then ep ▸ hNotMktP
          else if eq : k = b8.key 7 then eq ▸ hNotMktQ else (hOther k hneM ep eq).1)
      (fun k hne1 hne2 => if em : k = b.key 1 then em ▸ hNotPflM else (hOther k em hne1 hne2).2)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, e]
        rw [hEq, dp, show c.acctOrEmpty (b.key 0) = P.oD from oldD, hPreD, mp, hPreM]
        exact R.res)
      ⟨hPostWfP.1, hPostWfP.2, fun j hj => by
          rw [hPostLegsP j hj, hPreLegsP j hj]
          rcases R.slot1 (UInt64.ofNat j) (u64_ofNat_lt8 hj) with hE | h0 | ⟨hm, hi⟩
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨e, List.mem_singleton_self _, hm, hi.trans (congrArg Market.marketId hPreM.symm)⟩),
        fun mk' hnot => by
          have hne : mk' ≠ b.key 1 := fun he => hnot (by simp [e, he])
          have hO := R.other1 mk' hne
          rw [(svmPfl_eq_acct hPostLegsP).1, (svmPfl_eq_acct hPostLegsP).2.1,
            (svmPfl_eq_acct hPostLegsP).2.2.1, (svmPfl_eq_acct hPostLegsP).2.2.2,
            (svmPfl_eq_acct hPreLegsP).1, (svmPfl_eq_acct hPreLegsP).2.1,
            (svmPfl_eq_acct hPreLegsP).2.2.1, (svmPfl_eq_acct hPreLegsP).2.2.2]
          exact hO⟩
      ⟨hPostWfQ.1, hPostWfQ.2, fun j hj => by
          rw [hPostLegsQ j hj, hPreLegsQ j hj]
          rcases R.slot2 (UInt64.ofNat j) (u64_ofNat_lt8 hj) with hE | h0 | ⟨hm, hi⟩
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨e, List.mem_singleton_self _, hm, hi.trans (congrArg Market.marketId hPreM.symm)⟩),
        fun mk' hnot => by
          have hne : mk' ≠ b.key 1 := fun he => hnot (by simp [e, he])
          have hO := R.other2 mk' hne
          rw [(svmPfl_eq_acct hPostLegsQ).1, (svmPfl_eq_acct hPostLegsQ).2.1,
            (svmPfl_eq_acct hPostLegsQ).2.2.1, (svmPfl_eq_acct hPostLegsQ).2.2.2,
            (svmPfl_eq_acct hPreLegsQ).1, (svmPfl_eq_acct hPreLegsQ).2.1,
            (svmPfl_eq_acct hPreLegsQ).2.2.1, (svmPfl_eq_acct hPreLegsQ).2.2.2]
          exact hO⟩, hNext⟩
  · have hDData := liq_dex_ne_data P inv fee tail (fun _ => List.mem_singleton.mp)
      (fun j hj hit => by
        obtain rfl := List.mem_singleton.mp hit
        exact Ne.symm (TypedChainSums.Transport.key_ne_dex b8 7 inv hOldQ (hSzQ ▸ by decide))) frame hEq
    have hDeq : dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey) =
        dexOf (c.acctOrEmpty w.dexKey) := by
      unfold dexOf
      rw [hDData]
    refine ⟨MarketBookInv.of_preserved_fields hB (congrArg Dex.totalResidual hDeq)
      (Nat.le_of_eq (congrArg (fun x => x.nextMarketId.toNat) hDeq.symm))
      (fun k => if em : k = b.key 1 then em ▸ ⟨fun a ha => by
            cases Option.some.inj (rm.lookup.symm.trans ha.1)
            exact absurd (ha.2.2.symm.trans hLinkM') hEq,
          fun old ho => by
            cases Option.some.inj (hM.symm.trans ho.1)
            exact absurd (ho.2.2.symm.trans hLinkM) hEq⟩
        else if ep : k = b.key 2 then ep ▸ hNotMktP
        else if eq : k = b8.key 7 then eq ▸ hNotMktQ else (hOther k em ep eq).1)
      (fun k => if ep : k = b.key 2 then ep ▸ ⟨fun a ha => by
            cases Option.some.inj (rp.lookup.symm.trans ha.1)
            exact absurd (ha.2.2.symm.trans hLinkP') hEq,
          fun old ho => by
            cases Option.some.inj (hP.symm.trans ho.1)
            exact absurd (ho.2.2.symm.trans hLinkP) hEq⟩
        else if eq : k = b8.key 7 then eq ▸ ⟨fun a ha => by
            cases Option.some.inj (rq.lookup.symm.trans ha.1)
            exact absurd (ha.2.2.symm.trans hLinkQ') hEq,
          fun old ho => by
            cases Option.some.inj (hOldQ.symm.trans ho.1)
            exact absurd (ho.2.2.symm.trans hDexQ) hEq⟩
        else if em : k = b.key 1 then em ▸ hNotPflM else (hOther k em ep eq).2),
      congrArg Dex.nextMarketId hDeq⟩

#print axioms book_commit_mode1

end Percolator.Verify.TypedMarketBookT2Commit1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2Commit1."
