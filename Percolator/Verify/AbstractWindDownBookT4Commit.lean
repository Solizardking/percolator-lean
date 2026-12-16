import Percolator.Verify.AbstractWindDownBookT4CommitAux

/-! Multi-market `MarketBookInv` commit helper for Op 23 (`tradeWithMatcher`). -/

namespace Percolator.Verify.AbstractWindDownBookT4Commit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
  LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TxCommitFrame Classical AbstractMarketSumsTransport
  AbstractMarketSumsT3 AbstractMarketSumsT4 TypedTradeWire3
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketT4Commit AbstractWindDownBookBase AbstractWindDownBookTransport AbstractWindDownBookTransport2
  AbstractWindDownBookTransport3 AbstractWindDownBookTwoPfl AbstractWindDownBookT2Fee AbstractWindDownBookT2Commit0
  AbstractWindDownBookT3Commit AbstractWindDownBookT3 AbstractWindDownBookT4Loop AbstractWindDownBookT4CommitAux

/-- Op 23 commit: one DEX, two portfolios, `k` markets and one foreign matcher-context slot. -/
theorem mb_commit_multi {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (k : Nat) (hk : 6 + k ≤ metas.length)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (inv : w.Inv c) (hBook : MarketBookInv w.progId w.dexKey c)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨
      b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k).map (6 + ·)) x))
    (own5 : ∃ oa, c.accts (b.key ⟨5, by omega⟩) = some oa ∧ oa.owner ≠ w.progId)
    (magic5 : ∀ a', (commitTx c metas signers sPost).accts (b.key ⟨5, by omega⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (linkM : ∀ j, j < k → (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key ⟨0, by omega⟩)
    (linkL : (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key ⟨0, by omega⟩)
    (linkR : (PortfolioHeader.read b.sPre (b.dataPtr 3)).dex = b.key ⟨0, by omega⟩)
    (mp : ∀ j, j < k → MktPres (Market.read b.sPre (b.dataPtr (6 + j))) (Market.read sPost (b.dataPtr (6 + j))))
    (lp : PflPres b.sPre sPost (b.dataPtr 1)) (rp : PflPres b.sPre sPost (b.dataPtr 3))
    (R : MultiMktBookRel b k hk b.sPre sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  classical
  let post := commitTx c metas signers sPost
  let kf : Nat → Pubkey := fun j => if h : 6 + j < metas.length then b.key ⟨6 + j, h⟩ else w.dexKey
  have hkf (j : Nat) (hj : j < k) : kf j = b.key ⟨6 + j, by omega⟩ := by
    simp only [kf, show 6 + j < metas.length by omega, dite_true]
  have nd : ((List.range k).map kf).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => by
      have hx := List.mem_range.mp hx
      have hy := List.mem_range.mp hy
      rw [hkf x hx, hkf y hy] at e
      exact b.key_ne (fun h => ne (by simpa using congrArg Fin.val h)) (mkt x hx).nd (mkt y hy).nd e)
      List.nodup_range)
  have hdr {i : Fin metas.length} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : i.val ≠ 5) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b mem o.nd (by simpa using ne)
  let D : Pubkey → Prop := fun x => x = b.key ⟨5, by omega⟩ ∨ x = b.key ⟨0, by omega⟩ ∨
    x = b.key ⟨1, by omega⟩ ∨ x = b.key ⟨3, by omega⟩ ∨ x ∈ (List.range k).map kf
  have fr := AbstractMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [5]) fun i hi =>
      Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D)
      (slots := 0 :: 1 :: 3 :: (List.range k).map (6 + ·)) fun i hi => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
      rcases hi with e | e | e | ⟨j, hj, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))))
        rw [hkf j hj]
        exact congrArg b.key (Fin.ext e)))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (hdr dex (show 0 ≠ 5 by decide))).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (hdr left (show 1 ≠ 5 by decide))).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (hdr right (show 3 ≠ 5 by decide))).1
  have rm (j : Nat) (hj : j < k) :=
    (readback_of_header (b := b) ⟨(mkt j hj).nd, (mkt j hj).wr⟩ (hdr (mkt j hj) (show 6 + j ≠ 5 by omega))).1
  have hSzL' : (b.acct ⟨1, by omega⟩).data.size = portfolioLayout.totalSize.toNat :=
    left.is.2.1.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hSzR' : (b.acct ⟨3, by omega⟩).data.size = portfolioLayout.totalSize.toNat :=
    right.is.2.1.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hFitL : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size := Nat.le_of_eq hSzL'.symm
  have hFitR : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨3, by omega⟩).data.size := Nat.le_of_eq hSzR'.symm
  have hPreD : dexOf (b.acct ⟨0, by omega⟩) = Dex.read b.sPre (b.dataPtr 0) :=
    readStruct_dex (TxBuilderAuto.readStruct b dex.nd dexCodec dex.fits).symm
  have hPreM (j : Nat) (hj : j < k) : mktOf (b.acct ⟨6 + j, by omega⟩) = Market.read b.sPre (b.dataPtr (6 + j)) :=
    readStruct_mkt (TxBuilderAuto.readStruct b (mkt j hj).nd mktCodec (mkt j hj).fits).symm
  obtain ⟨hPreL0, hPreLegsL0, _⟩ := portfolioLayout.readBytes_pre b left.nd hFitL
  obtain ⟨hPreR0, hPreLegsR0, _⟩ := portfolioLayout.readBytes_pre b right.nd hFitR
  have hPreL : pflOf (b.acct ⟨1, by omega⟩) = PortfolioHeader.read b.sPre (b.dataPtr 1) := readHeader_pfl hPreL0
  have hPreR : pflOf (b.acct ⟨3, by omega⟩) = PortfolioHeader.read b.sPre (b.dataPtr 3) := readHeader_pfl hPreR0
  have hPreLegsL := readArray_legs hPreLegsL0
  have hPreLegsR := readArray_legs hPreLegsR0
  obtain ⟨hpL0, hPostLegsL0⟩ := rl.readArray portfolioLayout hFitL
  obtain ⟨hpR0, hPostLegsR0⟩ := rr.readArray portfolioLayout hFitR
  have dp : dexOf (post.acctOrEmpty (b.key ⟨0, by omega⟩)) = Dex.read sPost (b.dataPtr 0) :=
    readStruct_dex (rd.readStruct dexCodec (dex.is.2.1 ▸ Nat.le_refl _))
  have mpRead (j : Nat) (hj : j < k) :
      mktOf (post.acctOrEmpty (b.key ⟨6 + j, by omega⟩)) = Market.read sPost (b.dataPtr (6 + j)) :=
    readStruct_mkt ((rm j hj).readStruct mktCodec ((mkt j hj).is.2.1 ▸ Nat.le_refl _))
  have hpL := readHeader_pfl hpL0
  have hpR := readHeader_pfl hpR0
  have hPostLegsL := readArray_legs hPostLegsL0
  have hPostLegsR := readArray_legs hPostLegsR0
  have hLinkL : (pflOf (b.acct ⟨1, by omega⟩)).dex = b.key ⟨0, by omega⟩ :=
    (congrArg PortfolioHeader.dex hPreL).trans linkL
  have hLinkR : (pflOf (b.acct ⟨3, by omega⟩)).dex = b.key ⟨0, by omega⟩ :=
    (congrArg PortfolioHeader.dex hPreR).trans linkR
  have hLinkL' : (pflOf (post.acctOrEmpty (b.key ⟨1, by omega⟩))).dex = b.key ⟨0, by omega⟩ := by
    rw [hpL, lp.2.1, ← hPreL]
    exact hLinkL
  have hLinkR' : (pflOf (post.acctOrEmpty (b.key ⟨3, by omega⟩))).dex = b.key ⟨0, by omega⟩ := by
    rw [hpR, rp.2.1, ← hPreR]
    exact hLinkR
  have hLinkM' (j : Nat) (hj : j < k) :
      (mktOf (post.acctOrEmpty (b.key ⟨6 + j, by omega⟩))).dex = b.key ⟨0, by omega⟩ := by
    rw [mpRead j hj, (mp j hj).2.1]
    exact linkM j hj
  have hSlot5 : BookKeyPres w.progId w.dexKey c post (b.key ⟨5, by omega⟩) :=
    slot5_bookKey own5 magic5
  have hOther (x : Pubkey) (hNotM : x ∉ (List.range k).map kf) (neL : x ≠ b.key ⟨1, by omega⟩)
      (neR : x ≠ b.key ⟨3, by omega⟩) : BookKeyPres w.progId w.dexKey c post x := by
    by_cases e0 : x = b.key ⟨0, by omega⟩
    · subst x
      exact bookKey_of_sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide) (by decide)
    by_cases e5 : x = b.key ⟨5, by omega⟩
    · subst x
      exact hSlot5
    · exact bookKey_of_framed fr (not_or.mpr ⟨e5, not_or.mpr ⟨e0, not_or.mpr ⟨neL, not_or.mpr ⟨neR, hNotM⟩⟩⟩⟩)
  have hNotMktL : MktBijAt w.progId w.dexKey c post (b.key ⟨1, by omega⟩) :=
    mktBij_of_sized left.old rl.lookup hSzL' (rl.data_size_eq.trans hSzL') (by decide)
  have hNotMktR : MktBijAt w.progId w.dexKey c post (b.key ⟨3, by omega⟩) :=
    mktBij_of_sized right.old rr.lookup hSzR' (rr.data_size_eq.trans hSzR') (by decide)
  have hNotPflM (j : Nat) (hj : j < k) : PflBijAt w.progId w.dexKey c post (b.key ⟨6 + j, by omega⟩) :=
    pflBij_of_sized (mkt j hj).old (rm j hj).lookup (mkt j hj).is.2.1
      ((rm j hj).data_size_eq.trans (mkt j hj).is.2.1) (by decide)
  have hNeLR : b.key ⟨1, by omega⟩ ≠ b.key ⟨3, by omega⟩ :=
    b.key_ne (fun h => by simp at h) left.nd right.nd
  by_cases hEq : w.dexKey = b.key ⟨0, by omega⟩
  · have hLPre : PortfolioAt w.progId w.dexKey c (b.key ⟨1, by omega⟩) (b.acct ⟨1, by omega⟩) :=
      ⟨left.old, ⟨left.is.1, hSzL', left.is.2.2⟩, hLinkL.trans hEq.symm⟩
    have hLPost : PortfolioAt w.progId w.dexKey post (b.key ⟨1, by omega⟩)
        (post.acctOrEmpty (b.key ⟨1, by omega⟩)) :=
      ⟨rl.lookup, ⟨rl.owner_eq.trans left.is.1, rl.data_size_eq.trans hSzL', by
        change (pflOf _).magic = _
        rw [hpL, lp.1, ← hPreL]
        exact left.is.2.2⟩, hLinkL'.trans hEq.symm⟩
    have hRPre : PortfolioAt w.progId w.dexKey c (b.key ⟨3, by omega⟩) (b.acct ⟨3, by omega⟩) :=
      ⟨right.old, ⟨right.is.1, hSzR', right.is.2.2⟩, hLinkR.trans hEq.symm⟩
    have hRPost : PortfolioAt w.progId w.dexKey post (b.key ⟨3, by omega⟩)
        (post.acctOrEmpty (b.key ⟨3, by omega⟩)) :=
      ⟨rr.lookup, ⟨rr.owner_eq.trans right.is.1, rr.data_size_eq.trans hSzR', by
        change (pflOf _).magic = _
        rw [hpR, rp.1, ← hPreR]
        exact right.is.2.2⟩, hLinkR'.trans hEq.symm⟩
    have hNext : (dexOf (post.acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [hEq, dp, show c.acctOrEmpty (b.key ⟨0, by omega⟩) = b.acct ⟨0, by omega⟩ from rfl, hPreD]
      exact R.nextId
    have hWfL := svmPflWf_of_acct hPreLegsL (hBook.2.2.choose_spec.2.2.2.1 _ _ hLPre).1
      (hBook.2.2.choose_spec.2.2.2.1 _ _ hLPre).2.1
    have hWfR := svmPflWf_of_acct hPreLegsR (hBook.2.2.choose_spec.2.2.2.1 _ _ hRPre).1
      (hBook.2.2.choose_spec.2.2.2.1 _ _ hRPre).2.1
    have hPostWfL := acct_of_svmPflWf hPostLegsL (R.wf1 hWfL)
    have hPostWfR := acct_of_svmPflWf hPostLegsR (R.wf2 hWfR)
    have h1Lt : 1 < metas.length := by omega
    have h3Lt : 3 < metas.length := by omega
    let mkEntry (j : Nat) (hj : j < k) : MktUpdEntry w.progId w.dexKey c post (b.acct ⟨1, h1Lt⟩)
        (post.acctOrEmpty (b.key ⟨1, h1Lt⟩)) (b.acct ⟨3, h3Lt⟩)
        (post.acctOrEmpty (b.key ⟨3, h3Lt⟩)) := by
      have hMPre : MarketAt w.progId w.dexKey c (b.key ⟨6 + j, by omega⟩) (b.acct ⟨6 + j, by omega⟩) :=
        ⟨(mkt j hj).old, ⟨(mkt j hj).is.1, (mkt j hj).is.2.1, (mkt j hj).is.2.2⟩,
          ((congrArg Market.dex (hPreM j hj)).trans (linkM j hj)).trans hEq.symm⟩
      have hMPost : MarketAt w.progId w.dexKey post (b.key ⟨6 + j, by omega⟩)
          (post.acctOrEmpty (b.key ⟨6 + j, by omega⟩)) :=
        ⟨(rm j hj).lookup, ⟨(rm j hj).owner_eq.trans (mkt j hj).is.1,
          (rm j hj).data_size_eq.trans (mkt j hj).is.2.1, by
            change (mktOf _).magic = _
            rw [mpRead j hj, (mp j hj).1, ← hPreM j hj]
            exact (mkt j hj).is.2.2⟩, (hLinkM' j hj).trans hEq.symm⟩
      exact ⟨b.key ⟨6 + j, by omega⟩, b.acct ⟨6 + j, by omega⟩, post.acctOrEmpty (b.key ⟨6 + j, by omega⟩),
        hMPre, hMPost,
        by
          rw [mpRead j hj]
          exact R.resInv j hj (hPreM j hj ▸ hBook.2.1 _ _ hMPre),
        by
          rw [mpRead j hj, hPreM j hj]
          exact R.mid j hj,
        by
          rw [mpRead j hj, hPreM j hj, (svmPfl_eq_acct hPreLegsL).1, (svmPfl_eq_acct hPreLegsR).1,
            (svmPfl_eq_acct hPostLegsL).1, (svmPfl_eq_acct hPostLegsR).1]
          exact R.deltaL hWfL hWfR j hj,
        by
          rw [mpRead j hj, hPreM j hj, (svmPfl_eq_acct hPreLegsL).2.1, (svmPfl_eq_acct hPreLegsR).2.1,
            (svmPfl_eq_acct hPostLegsL).2.1, (svmPfl_eq_acct hPostLegsR).2.1]
          exact R.deltaS hWfL hWfR j hj,
        by
          rw [mpRead j hj, hPreM j hj, (svmPfl_eq_acct hPreLegsL).2.2.1, (svmPfl_eq_acct hPreLegsR).2.2.1,
            (svmPfl_eq_acct hPostLegsL).2.2.1, (svmPfl_eq_acct hPostLegsR).2.2.1]
          exact R.deltaA hWfL hWfR j hj,
        by
          rw [mpRead j hj, hPreM j hj, (svmPfl_eq_acct hPreLegsL).2.2.2, (svmPfl_eq_acct hPreLegsR).2.2.2,
            (svmPfl_eq_acct hPostLegsL).2.2.2, (svmPfl_eq_acct hPostLegsR).2.2.2]
          exact R.deltaP hWfL hWfR j hj⟩
    let entries := (List.range k).attach.map fun x => mkEntry x.1 (List.mem_range.mp x.2)
    have hMapKey : entries.map MktUpdEntry.key = (List.range k).map kf := by
      simp only [entries, List.map_map]
      exact map_attach_eq (List.range k) _ kf fun x => (hkf x.1 (List.mem_range.mp x.2)).symm
    have hPreSum : (entries.map fun e => (mktOf e.mPre).realizedPool.toNat).sum = rPoolSum b k b.sPre := by
      unfold rPoolSum
      simp only [entries, List.map_map]
      exact congrArg List.sum (map_attach_eq (List.range k) _ _ fun x =>
        congrArg (fun y => y.realizedPool.toNat) (hPreM x.1 (List.mem_range.mp x.2)))
    have hPostSum : (entries.map fun e => (mktOf e.mPost).realizedPool.toNat).sum = rPoolSum b k sPost := by
      unfold rPoolSum
      simp only [entries, List.map_map]
      exact congrArg List.sum (map_attach_eq (List.range k) _ _ fun x =>
        congrArg (fun y => y.realizedPool.toNat) (mpRead x.1 (List.mem_range.mp x.2)))
    have hDp' : dexOf (post.acctOrEmpty w.dexKey) = Dex.read sPost (b.dataPtr 0) := by
      rw [hEq]
      exact dp
    have hD0' : dexOf (c.acctOrEmpty w.dexKey) = Dex.read b.sPre (b.dataPtr 0) := by
      rw [hEq]
      exact hPreD
    refine ⟨MarketBookInv.of_multi_mp_update entries hBook hNeLR (hMapKey ▸ nd) hNext
      hLPre hLPost hRPre hRPost
      (fun x hx => by
        rw [hMapKey] at hx
        exact if eL : x = b.key ⟨1, by omega⟩ then eL ▸ hNotMktL
          else if eR : x = b.key ⟨3, by omega⟩ then eR ▸ hNotMktR else (hOther x hx eL eR).1)
      (fun x neL neR => by
        by_cases hm : x ∈ (List.range k).map kf
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
          have hj' := List.mem_range.mp hj
          rw [hkf j hj']
          exact hNotPflM j hj'
        · exact (hOther x hm neL neR).2)
      (by
        rw [hPreSum, hPostSum, show dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) =
            Dex.read sPost (b.dataPtr 0) from hDp', hD0']
        exact R.res)
      ⟨hPostWfL.1, hPostWfL.2, fun u hu => by
          rw [hPostLegsL u hu, hPreLegsL u hu]
          rcases R.slot1 (UInt64.ofNat u) (Core.Kernels.Specs.ofNat_lt8 hu) with hE | h0 | ⟨j, hj, hm, hi⟩
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨mkEntry j hj,
              List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩,
              hm, hi.trans (congrArg Market.marketId (hPreM j hj).symm)⟩),
        fun mk' hnot => by
          rw [hMapKey] at hnot
          have hne : ∀ j (hj : j < k), mk' ≠ b.key ⟨6 + j, by omega⟩ := fun j hj he =>
            hnot (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, (hkf j hj).trans he.symm⟩)
          have hO := R.other1 mk' hne
          rw [(svmPfl_eq_acct hPostLegsL).1, (svmPfl_eq_acct hPostLegsL).2.1,
            (svmPfl_eq_acct hPostLegsL).2.2.1, (svmPfl_eq_acct hPostLegsL).2.2.2,
            (svmPfl_eq_acct hPreLegsL).1, (svmPfl_eq_acct hPreLegsL).2.1,
            (svmPfl_eq_acct hPreLegsL).2.2.1, (svmPfl_eq_acct hPreLegsL).2.2.2]
          exact hO⟩
      ⟨hPostWfR.1, hPostWfR.2, fun u hu => by
          rw [hPostLegsR u hu, hPreLegsR u hu]
          rcases R.slot2 (UInt64.ofNat u) (Core.Kernels.Specs.ofNat_lt8 hu) with hE | h0 | ⟨j, hj, hm, hi⟩
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨mkEntry j hj,
              List.mem_map.mpr ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, rfl⟩,
              hm, hi.trans (congrArg Market.marketId (hPreM j hj).symm)⟩),
        fun mk' hnot => by
          rw [hMapKey] at hnot
          have hne : ∀ j (hj : j < k), mk' ≠ b.key ⟨6 + j, by omega⟩ := fun j hj he =>
            hnot (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, (hkf j hj).trans he.symm⟩)
          have hO := R.other2 mk' hne
          rw [(svmPfl_eq_acct hPostLegsR).1, (svmPfl_eq_acct hPostLegsR).2.1,
            (svmPfl_eq_acct hPostLegsR).2.2.1, (svmPfl_eq_acct hPostLegsR).2.2.2,
            (svmPfl_eq_acct hPreLegsR).1, (svmPfl_eq_acct hPreLegsR).2.1,
            (svmPfl_eq_acct hPreLegsR).2.2.1, (svmPfl_eq_acct hPreLegsR).2.2.2]
          exact hO⟩, hNext⟩
  · exact mb_commit_multi_ne (hk := hk) hkf left right mkt inv hBook own5 fr rl rr rm
      hPreM linkM hLinkM' hLinkL hLinkR hLinkL' hLinkR' hOther hNotMktL hNotMktR hNotPflM hEq

end Percolator.Verify.AbstractWindDownBookT4Commit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookT4Commit."
