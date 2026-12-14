import Percolator.Verify.TypedMarketBookTradeCore
import Percolator.Verify.TypedMarketBookT2Commit0
import Percolator.Verify.TypedPoolBucketT3

/-! Commit and helper lemmas for Op 11 (`trade`) preserving `MarketBookInv`. -/

namespace Percolator.Verify.TypedMarketBookT3Commit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookTwoPfl TypedMarketBookT2Fee TypedMarketBookT2Commit0
open TypedMarketBookTradeCore1 TypedMarketBookTradeCore

theorem readPubkey_mem_eq {s1 s2 : SvmState} (hm : s1.mem = s2.mem) (p : Ptr) :
    readPubkey s1 p = readPubkey s2 p := by
  simp only [readPubkey, SvmState.readU64, SvmState.readU32, hm]

theorem pflHdr_mem_eq {s1 s2 : SvmState} (hm : s1.mem = s2.mem) (p : Ptr) :
    PortfolioHeader.read s1 p = PortfolioHeader.read s2 p := by
  simp only [PortfolioHeader.read, SvmState.readU32, SvmState.readU64, SvmState.readU8, readPubkey, hm]

theorem keyPtr_disj_data {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i j : Fin n} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true)
    {sz : UInt64} (hFit : sz.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (AccountView.keyPtr (b.slotPtr i.val)) 32 (b.dataPtr j.val) sz := by
  have hI := b.slot_info hndi
  have hJ := b.slot_info hndj
  have hKI := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hDJ : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold spansDisjoint
  rw [hKI, hDJ, h32]
  by_cases hEq : i = j
  · subst hEq
    exact Or.inl (by omega)
  · rcases serializeTx_nonDup_disj_slots c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun he => hEq (Fin.ext he)) (b.hNonDup i hndi) (b.hNonDup j hndj) with h | h
    · change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr j.val).toNat at h
      exact Or.inl (by omega)
    · change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr i.val).toNat at h
      exact Or.inr (by omega)

theorem mktKeyOk_of_owned {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {iD iM iL iR : Fin n} (dex : Owned b iD Dex.size MAGIC_DEX) (mkt : Owned b iM Market.size MAGIC_MARKET)
    (left : Owned b iL PflOff.size MAGIC_PORTFOLIO) (right : Owned b iR PflOff.size MAGIC_PORTFOLIO)
    (hCpi : VerifyCpiHandler) :
    MktKeyOk (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iL.val) (b.dataPtr iR.val)
      (AccountView.keyPtr (b.slotPtr iM.val)) (b.key iM) (b.sPreCpi hCpi) :=
  ⟨b.keyPtr_spanValid mkt.nd,
    keyPtr_disj_data mkt.nd dex.nd dex.fits,
    keyPtr_disj_data mkt.nd mkt.nd mkt.fits,
    keyPtr_disj_data mkt.nd left.nd left.fits,
    keyPtr_disj_data mkt.nd right.nd right.fits,
    (readPubkey_mem_eq (b.sPreCpi_mem hCpi) _).trans (b.lift_read_keyPtr mkt.nd)⟩

private theorem u64_ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  simp only [UInt64.toNat_ofNat']
  omega

theorem trade_book_commit {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (hn : 5 ≤ n)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (mkt : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET)
    (left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (qf : QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4))
    (inv : w.Inv c) (hBook : MarketBookInv w.progId w.dexKey c)
    (mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]))
    (mpE : MktPres (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)))
    (lpE : PflPres b.sPre sPost (b.dataPtr 2)) (rpE : PflPres b.sPre sPost (b.dataPtr 4))
    (linkM : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).dex = b.key ⟨0, by omega⟩)
    (linkL : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key ⟨0, by omega⟩)
    (linkR : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 4)).dex = b.key ⟨0, by omega⟩)
    (hNotRes0 : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).status ≠ STATUS_RESOLVED)
    (R : TwoPflBookRel (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)
      (b.key ⟨1, by omega⟩) (b.sPreCpi hCpi) sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [0, 1, 2, 4])
    (dirty := fun k => k = b.key i0 ∨ k = b.key i1 ∨ k = b.key i2 ∨ k = b.key i4)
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
  have hPreMem := b.sPreCpi_mem hCpi
  have hPreD : dexOf (b.acct i0) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    (readStruct_dex (TxBuilderAuto.readStruct b dex.nd dexCodec dex.fits).symm).trans
      (dmp_dex_mem hPreMem (b.dataPtr 0)).symm
  have hPreM : mktOf (b.acct i1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    (readStruct_mkt (TxBuilderAuto.readStruct b mkt.nd mktCodec mkt.fits).symm).trans
      (dmp_mkt_mem hPreMem (b.dataPtr 1)).symm
  have hFitL : portfolioLayout.totalSize.toNat ≤ (b.acct i2).data.size := by
    rw [left.is.2.1, portfolioLayout_totalSize]
    exact Nat.le_refl _
  have hFitR : portfolioLayout.totalSize.toNat ≤ (b.acct i4).data.size := by
    rw [right.is.2.1, portfolioLayout_totalSize]
    exact Nat.le_refl _
  obtain ⟨hPreL0, hPreLegsL0, _⟩ := portfolioLayout.readBytes_pre b left.nd hFitL
  obtain ⟨hPreR0, hPreLegsR0, _⟩ := portfolioLayout.readBytes_pre b right.nd hFitR
  have hPreL : pflOf (b.acct i2) = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    (readHeader_pfl hPreL0).trans (pflHdr_mem_eq hPreMem (b.dataPtr 2)).symm
  have hPreR : pflOf (b.acct i4) = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 4) :=
    (readHeader_pfl hPreR0).trans (pflHdr_mem_eq hPreMem (b.dataPtr 4)).symm
  have hPreLegsL := readPre_legs qf.pfL hPreLegsL0 hPreMem
  have hPreLegsR := readPre_legs qf.pfS hPreLegsR0 hPreMem
  obtain ⟨hpL0, hPostLegsL0⟩ := rl.readArray portfolioLayout hFitL
  obtain ⟨hpR0, hPostLegsR0⟩ := rr.readArray portfolioLayout hFitR
  have dp : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i0)) = Dex.read sPost (b.dataPtr 0) :=
    readStruct_dex (rd.readStruct dexCodec (dex.is.2.1 ▸ Nat.le_refl _))
  have mp : mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i1)) = Market.read sPost (b.dataPtr 1) :=
    readStruct_mkt (rm.readStruct mktCodec (mkt.is.2.1 ▸ Nat.le_refl _))
  have hpL := readHeader_pfl hpL0
  have hpR := readHeader_pfl hpR0
  have hPostLegsL := readArray_legs hPostLegsL0
  have hPostLegsR := readArray_legs hPostLegsR0
  have hLinkM : (mktOf (b.acct i1)).dex = b.key i0 := (congrArg Market.dex hPreM).trans linkM
  have hLinkL : (pflOf (b.acct i2)).dex = b.key i0 := (congrArg PortfolioHeader.dex hPreL).trans linkL
  have hLinkR : (pflOf (b.acct i4)).dex = b.key i0 := (congrArg PortfolioHeader.dex hPreR).trans linkR
  have hLinkM' : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i1))).dex = b.key i0 := by
    rw [mp, mpE.2.1, ← dmp_mkt_mem hPreMem (b.dataPtr 1), ← hPreM]
    exact hLinkM
  have hLinkL' : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i2))).dex = b.key i0 := by
    rw [hpL, lpE.2.1, ← pflHdr_mem_eq hPreMem (b.dataPtr 2), ← hPreL]
    exact hLinkL
  have hLinkR' : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i4))).dex = b.key i0 := by
    rw [hpR, rpE.2.1, ← pflHdr_mem_eq hPreMem (b.dataPtr 4), ← hPreR]
    exact hLinkR
  have hOther (k : Pubkey) (neM : k ≠ b.key i1) (neL : k ≠ b.key i2) (neR : k ≠ b.key i4) :
      BookKeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
    by_cases eD : k = b.key i0
    · subst k
      exact bookKey_of_sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide) (by decide)
    · exact bookKey_of_framed fr (not_or.mpr ⟨eD, not_or.mpr ⟨neM, not_or.mpr ⟨neL, neR⟩⟩⟩)
  have hSzL' : (b.acct i2).data.size = portfolioLayout.totalSize.toNat :=
    left.is.2.1.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hSzR' : (b.acct i4).data.size = portfolioLayout.totalSize.toNat :=
    right.is.2.1.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hNotPflM : PflBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i1) :=
    pflBij_of_sized mkt.old rm.lookup mkt.is.2.1 (rm.data_size_eq.trans mkt.is.2.1) (by decide)
  have hNotMktL : MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i2) :=
    mktBij_of_sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)
  have hNotMktR : MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i4) :=
    mktBij_of_sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)
  by_cases hEq : w.dexKey = b.key i0
  · let post := commitTx c metas signers sPost
    have hNext : (dexOf (post.acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [hEq, dp, show c.acctOrEmpty (b.key i0) = b.acct i0 from rfl, hPreD]
      exact R.nextId
    have hPreMkt : MarketAt w.progId w.dexKey c (b.key i1) (b.acct i1) :=
      ⟨mkt.old, mkt.is, hLinkM.trans hEq.symm⟩
    have hPostMkt : MarketAt w.progId w.dexKey post (b.key i1) (post.acctOrEmpty (b.key i1)) :=
      ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rm.lookup ▸ rm.lookup,
        ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rm.lookup ▸ rm.owner_eq.trans mkt.is.1,
         AgaveAuto.acctOrEmpty_eq_of_lookup rm.lookup ▸ rm.data_size_eq.trans mkt.is.2.1,
         (congrArg Market.magic mp).trans (mpE.1.trans ((congrArg Market.magic
           (dmp_mkt_mem hPreMem (b.dataPtr 1))).symm.trans ((congrArg Market.magic hPreM).symm.trans mkt.is.2.2)))⟩,
        hLinkM'.trans hEq.symm⟩
    have hPrePflL : PortfolioAt w.progId w.dexKey c (b.key i2) (b.acct i2) :=
      ⟨left.old, ⟨left.is.1, hSzL', left.is.2.2⟩, hLinkL.trans hEq.symm⟩
    have hPrePflR : PortfolioAt w.progId w.dexKey c (b.key i4) (b.acct i4) :=
      ⟨right.old, ⟨right.is.1, hSzR', right.is.2.2⟩, hLinkR.trans hEq.symm⟩
    have hPostPflL : PortfolioAt w.progId w.dexKey post (b.key i2) (post.acctOrEmpty (b.key i2)) :=
      ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rl.lookup ▸ rl.lookup,
        ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rl.lookup ▸ rl.owner_eq.trans left.is.1,
         AgaveAuto.acctOrEmpty_eq_of_lookup rl.lookup ▸ rl.data_size_eq.trans hSzL',
         (congrArg PortfolioHeader.magic hpL).trans (lpE.1.trans ((congrArg PortfolioHeader.magic
           (pflHdr_mem_eq hPreMem (b.dataPtr 2))).symm.trans
           ((congrArg PortfolioHeader.magic hPreL).symm.trans left.is.2.2)))⟩,
        hLinkL'.trans hEq.symm⟩
    have hPostPflR : PortfolioAt w.progId w.dexKey post (b.key i4) (post.acctOrEmpty (b.key i4)) :=
      ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rr.lookup ▸ rr.lookup,
        ⟨AgaveAuto.acctOrEmpty_eq_of_lookup rr.lookup ▸ rr.owner_eq.trans right.is.1,
         AgaveAuto.acctOrEmpty_eq_of_lookup rr.lookup ▸ rr.data_size_eq.trans hSzR',
         (congrArg PortfolioHeader.magic hpR).trans (rpE.1.trans ((congrArg PortfolioHeader.magic
           (pflHdr_mem_eq hPreMem (b.dataPtr 4))).symm.trans
           ((congrArg PortfolioHeader.magic hPreR).symm.trans right.is.2.2)))⟩,
        hLinkR'.trans hEq.symm⟩
    have hNeLR : b.key i2 ≠ b.key i4 := b.key_ne (fun h => by simp [i2, i4] at h) left.nd right.nd
    have hWfL := svmPflWf_of_acct hPreLegsL (hBook.2.2.choose_spec.2.2.2.1 _ _ hPrePflL).1
      (hBook.2.2.choose_spec.2.2.2.1 _ _ hPrePflL).2.1
    have hWfR := svmPflWf_of_acct hPreLegsR (hBook.2.2.choose_spec.2.2.2.1 _ _ hPrePflR).1
      (hBook.2.2.choose_spec.2.2.2.1 _ _ hPrePflR).2.1
    have hPostWfL := acct_of_svmPflWf hPostLegsL (R.wf1 hWfL)
    have hPostWfR := acct_of_svmPflWf hPostLegsR (R.wf2 hWfR)
    let e : MktUpdEntry w.progId w.dexKey c post (b.acct i2) (post.acctOrEmpty (b.key i2))
        (b.acct i4) (post.acctOrEmpty (b.key i4)) :=
      ⟨b.key i1, b.acct i1, post.acctOrEmpty (b.key i1), hPreMkt, hPostMkt,
        fun hSt => absurd (mp ▸ hSt) (R.notRes hNotRes0),
        mp.symm ▸ hPreM.symm ▸ R.mid,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsL).1, (svmPfl_eq_acct hPreLegsR).1,
              (svmPfl_eq_acct hPostLegsL).1, (svmPfl_eq_acct hPostLegsR).1]
          exact R.deltaL hWfL hWfR,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsL).2.1, (svmPfl_eq_acct hPreLegsR).2.1,
              (svmPfl_eq_acct hPostLegsL).2.1, (svmPfl_eq_acct hPostLegsR).2.1]
          exact R.deltaS hWfL hWfR,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsL).2.2.1, (svmPfl_eq_acct hPreLegsR).2.2.1,
              (svmPfl_eq_acct hPostLegsL).2.2.1, (svmPfl_eq_acct hPostLegsR).2.2.1]
          exact R.deltaA hWfL hWfR,
        by
          rw [mp, hPreM, (svmPfl_eq_acct hPreLegsL).2.2.2, (svmPfl_eq_acct hPreLegsR).2.2.2,
              (svmPfl_eq_acct hPostLegsL).2.2.2, (svmPfl_eq_acct hPostLegsR).2.2.2]
          exact R.deltaP hWfL hWfR⟩
    refine ⟨MarketBookInv.of_multi_mp_update [e] hBook hNeLR (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) hNext
      hPrePflL hPostPflL hPrePflR hPostPflR
      (fun k hk => by
        have neM : k ≠ b.key i1 := fun he => hk (by simp [e, he])
        exact if eL : k = b.key i2 then eL ▸ hNotMktL
          else if eR : k = b.key i4 then eR ▸ hNotMktR else (hOther k neM eL eR).1)
      (fun k neL neR => if eM : k = b.key i1 then eM ▸ hNotPflM else (hOther k eM neL neR).2)
      (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, e]
        rw [hEq, dp, show c.acctOrEmpty (b.key i0) = b.acct i0 from rfl, hPreD, mp, hPreM]
        have hRes := R.res
        unfold ResidualDelta at hRes
        omega)
      ⟨hPostWfL.1, hPostWfL.2,
        fun j hj => by
          rw [hPostLegsL j hj, hPreLegsL j hj]
          rcases R.slot1 (UInt64.ofNat j) (u64_ofNat_lt8 hj) with hE | h0 | ⟨hm, hi⟩
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨e, List.mem_singleton_self _, hm, hi.trans (congrArg Market.marketId hPreM.symm)⟩),
        fun mk' hnot => by
          have hO := R.other1 mk' (fun he => hnot (by simp [e, i1, he]))
          have p1 := svmPfl_eq_acct (mk := mk') hPostLegsL
          have p0 := svmPfl_eq_acct (mk := mk') hPreLegsL
          rw [p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, p0.1, p0.2.1, p0.2.2.1, p0.2.2.2]
          exact hO⟩
      ⟨hPostWfR.1, hPostWfR.2,
        fun j hj => by
          rw [hPostLegsR j hj, hPreLegsR j hj]
          exact (R.slot2 (UInt64.ofNat j) (u64_ofNat_lt8 hj)).imp id fun h =>
            h.imp id fun ⟨hm, hi⟩ => ⟨e, List.mem_singleton_self _, hm, hi.trans (congrArg Market.marketId hPreM.symm)⟩,
        fun mk' hnot => by
          have hO := R.other2 mk' (fun he => hnot (by simp [e, i1, he]))
          have p1 := svmPfl_eq_acct (mk := mk') hPostLegsR
          have p0 := svmPfl_eq_acct (mk := mk') hPreLegsR
          rw [p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, p0.1, p0.2.1, p0.2.2.1, p0.2.2.2]
          exact hO⟩, hNext⟩
  · have neM := TypedChainSums.Transport.key_ne_dex b i1 inv mkt.old (mkt.is.2.1 ▸ by decide)
    have neL := TypedChainSums.Transport.key_ne_dex b i2 inv left.old (left.is.2.1 ▸ by decide)
    have neR := TypedChainSums.Transport.key_ne_dex b i4 inv right.old (right.is.2.1 ▸ by decide)
    obtain ⟨da, _, hda, _, _⟩ := inv
    obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨hEq, not_or.mpr ⟨neM, not_or.mpr ⟨neL, neR⟩⟩⟩) hda
    have hDeq : dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) =
        dexOf (c.acctOrEmpty w.dexKey) := by
      simp only [Chain.acctOrEmpty, hp, hda, dexOf, bytes]
    refine ⟨MarketBookInv.of_preserved_fields hBook (congrArg Dex.totalResidual hDeq)
      (Nat.le_of_eq (congrArg (fun x => x.nextMarketId.toNat) hDeq.symm))
      (fun k => if eM : k = b.key i1 then eM ▸ ⟨fun a ha => absurd (ha.2.2.symm.trans
            (Option.some.inj (rm.lookup.symm.trans ha.1) ▸ hLinkM')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans
            (Option.some.inj (mkt.old.symm.trans ho.1) ▸ hLinkM)) hEq⟩
        else if eL : k = b.key i2 then eL ▸ hNotMktL
        else if eR : k = b.key i4 then eR ▸ hNotMktR else (hOther k eM eL eR).1)
      (fun k => if eL : k = b.key i2 then eL ▸ ⟨fun a ha => absurd (ha.2.2.symm.trans
            (Option.some.inj (rl.lookup.symm.trans ha.1) ▸ hLinkL')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans
            (Option.some.inj (left.old.symm.trans ho.1) ▸ hLinkL)) hEq⟩
        else if eR : k = b.key i4 then eR ▸ ⟨fun a ha => absurd (ha.2.2.symm.trans
            (Option.some.inj (rr.lookup.symm.trans ha.1) ▸ hLinkR')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans
            (Option.some.inj (right.old.symm.trans ho.1) ▸ hLinkR)) hEq⟩
        else if eM : k = b.key i1 then eM ▸ hNotPflM else (hOther k eM eL eR).2),
      congrArg Dex.nextMarketId hDeq⟩

end Percolator.Verify.TypedMarketBookT3Commit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT3Commit."
