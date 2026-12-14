import Percolator.Verify.TypedMarketBookT2Mode1

/-!
# Chain-Commit Bridge for Op 12 (`liquidate`) Mode 0 (Issue #146)

Proves `liq_dex_ne_data` and `book_commit_mode0`, committing `DmpBookStep` + `BookFeeAccounting`
through `MarketBookInv.of_single_mp_update`.
-/

namespace Percolator.Verify.TypedMarketBookT2Commit0

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2
open TypedChainSums.Transport TypedPoolBucketT2Fee
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookT1Aux TypedMarketBookT2Fee TypedMarketBookTwoPfl

theorem liq_dex_ne_data {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (inv : w.Inv c) (fee : BookFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (extraNe : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ w.dexKey)
    (frame : TypedMarketSumsTransport.CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k))
    (ne : w.dexKey ≠ b.key 0) :
    ((commitTx c metas signers t).acctOrEmpty w.dexKey).data = (c.acctOrEmpty w.dexKey).data := by
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := fun j hit => by
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact Or.inr (ex7 j h)
  rcases fee.dexNe (Ne.symm ne) tail slots with hDexNe | hDexKeep
  · obtain ⟨d, _, hd, _, _⟩ := id inv
    obtain ⟨d', hd', _, bytes⟩ := frame.present w.dexKey d (by
      rintro ⟨j, hj, hit, key⟩
      rcases List.mem_append.mp hit with body | token
      · rcases List.mem_append.mp body with small | ext
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact ne key.symm
          · exact TypedChainSums.Transport.key_ne_dex b 1 inv P.hM (P.szM ▸ by decide) key.symm
          · exact TypedChainSums.Transport.key_ne_dex b 2 inv P.hP (P.szP ▸ by decide) key.symm
        · exact extraNe j hj ext key
      · exact hDexNe j hj token key) hd
    simp only [Chain.acctOrEmpty, hd', hd, bytes]
  · obtain ⟨d, _, hd, _⟩ := inv
    obtain ⟨d', hd', bytes⟩ := hDexKeep d hd
    simp only [Chain.acctOrEmpty, hd', hd, bytes]

def dexCodec : TypedStructCodec Dex := svm_codec Dex
def mktCodec : TypedStructCodec Market := svm_codec Market

theorem readStruct_dex {a : ChainAcct} {s : SvmState} {p : Ptr}
    (h : dexCodec.readBytes a.data = dexCodec.read s p) :
    dexOf a = Dex.read s p := h

theorem readStruct_mkt {a : ChainAcct} {s : SvmState} {p : Ptr}
    (h : mktCodec.readBytes a.data = mktCodec.read s p) :
    mktOf a = Market.read s p := h

theorem readHeader_pfl {a : ChainAcct} {s : SvmState} {p : Ptr}
    (eq : portfolioLayout.readHdrBytes a.data = portfolioLayout.readHdr s p) :
    pflOf a = PortfolioHeader.read s p := eq

theorem readArray_legs {a : ChainAcct} {s : SvmState} {p : Ptr}
    (h : ∀ j < portfolioLayout.count.toNat,
      portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlot s p (UInt64.ofNat j)) :
    ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) := h

theorem readPre_legs {d m p : Ptr} {a : ChainAcct} {s s0 : SvmState} (pf : PFrame d m p)
    (h : ∀ j < portfolioLayout.count.toNat,
      portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlot s0 p (UInt64.ofNat j))
    (hMem : s.mem = s0.mem) :
    ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) := fun j hj =>
  (readArray_legs h j hj).trans
    (Leg.read_eq_of_mem_agree (pf.leg (i := UInt64.ofNat j) (by
      simp only [UInt64.toNat_ofNat']
      omega)).vl fun x _ => congrFun hMem x)

theorem dmp_pre7 {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} (P : DMPCtx c metas signers ix w.progId) :
    c.accts (b.key 0) = some P.oD ∧ c.accts (b.key 1) = some P.oM ∧ c.accts (b.key 2) = some P.oP ∧
    dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) ∧
    mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) ∧
    pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) ∧
    (mktOf P.oM).dex = b.key 0 ∧ (pflOf P.oP).dex = b.key 0 ∧
    metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
    metaIsWritable metas (b.key 2) = true :=
  ⟨P.hD, P.hM, P.hP,
   P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) _).symm,
   P.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm,
   P.rdP.trans (dmp_hdr_mem (b.sPreCpi_mem hCpi) _).symm,
   (congrArg Market.dex P.rdM).trans P.mktDex,
   (congrArg PortfolioHeader.dex P.rdP).trans P.pflDex,
   P.wD, P.wM, P.wP⟩

theorem book_commit_mode0 {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true)
    (inv : w.Inv c) (hB : MarketBookInv w.progId w.dexKey c) (fee : BookFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b [0, 1, 2]))
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (step : b.key 0 = w.dexKey → ∃ idx, DmpBookStep (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (b.key 1) idx (b.sPreCpi hCpi) t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨hD, hM, hP, hPreD, hPreM, hPreP, hLinkM, hLinkP, wD, wM, wP⟩ := dmp_pre7 (b := b) (hCpi := hCpi) P
  have tail' : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [])) := by simpa using tail
  obtain ⟨header, frame⟩ := book_commit_frames hnd fee tail' nofun
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rd := read 0 (by decide) wD
  have rm := read 1 (by decide) wM
  have rp := read 2 (by decide) wP
  have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup hD
  have oldM : b.acct 1 = P.oM := acctOrEmpty_eq_of_lookup hM
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup hP
  have hFitP : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    rw [oldP, P.szP]
    exact Nat.le_refl _
  obtain ⟨_, hPreLegs0, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (hnd 2) hFitP
  obtain ⟨hp0, hPostLegs0⟩ := rp.readArray portfolioLayout hFitP
  have hp : pflOf ((commitTx c metas signers t).acctOrEmpty (b.key 2)) =
      PortfolioHeader.read t (b.dataPtr 2) := readHeader_pfl hp0
  have hPreLegs : ∀ j < 8, legOf P.oP j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    have h0 := readPre_legs (a := b.acct 2) pf hPreLegs0 (b.sPreCpi_mem hCpi)
    rw [oldP] at h0
    exact h0
  have hPostLegs : ∀ j < 8, legOf ((commitTx c metas signers t).acctOrEmpty (b.key 2)) j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := readArray_legs hPostLegs0
  have dp : dexOf ((commitTx c metas signers t).acctOrEmpty (b.key 0)) = Dex.read t (b.dataPtr 0) :=
    readStruct_dex (rd.readStruct dexCodec (size_le hD P.szD))
  have mp : mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    readStruct_mkt (rm.readStruct mktCodec (size_le hM P.szM))
  have hLinkM' : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
    (congrArg Market.dex mp).trans (ident.2.2.1.trans ((congrArg Market.dex hPreM.symm).trans hLinkM))
  have hLinkP' : (pflOf ((commitTx c metas signers t).acctOrEmpty (b.key 2))).dex = b.key 0 :=
    (congrArg PortfolioHeader.dex hp).trans
      (ident.2.2.2.2.trans ((congrArg PortfolioHeader.dex hPreP.symm).trans hLinkP))
  have hOther (k : Pubkey) (neM : k ≠ b.key 1) (neP : k ≠ b.key 2) :
      BookKeyPres w.progId w.dexKey c (commitTx c metas signers t) k := by
    by_cases dx : k = b.key 0
    · subst k
      exact bookKey_of_sized hD rd.lookup P.szD (rd.data_size_eq.trans (oldD ▸ P.szD)) (by decide) (by decide)
    by_cases dirty : ∃ j, ∃ hj : j < metas.length,
        j ∈ [0, 1, 2] ++ [] ++ ds ∧ (metas[j]'hj).key = k
    · obtain ⟨j, hj, hit, key⟩ := dirty
      rcases List.mem_append.mp hit with body | token
      · rcases List.mem_append.mp body with small | ext
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · exact (dx key.symm).elim
          · exact (neM key.symm).elim
          · exact (neP key.symm).elim
        · exact (List.not_mem_nil ext).elim
      · exact key ▸ fee.tokens tail' (fun j hj => by
            simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
            omega) j hj token
    · exact bookKey_of_framed frame dirty
  have hNotPflM : PflBijAt w.progId w.dexKey c (commitTx c metas signers t) (b.key 1) :=
    pflBij_of_sized hM rm.lookup P.szM (rm.data_size_eq.trans (oldM ▸ P.szM)) (by decide)
  have hNotMktP : MktBijAt w.progId w.dexKey c (commitTx c metas signers t) (b.key 2) :=
    mktBij_of_sized hP rp.lookup P.szP (rp.data_size_eq.trans (oldP ▸ P.szP)) (by decide)
  by_cases hEq : w.dexKey = b.key 0
  · obtain ⟨idx, st⟩ := step hEq.symm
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
    have hNext : (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [hEq, dp, show c.acctOrEmpty (b.key 0) = P.oD from oldD, hPreD]
      exact st.nextId
    have hPrePfl := hB.2.2.choose_spec.2.2.2.1 (b.key 2) P.oP hPPre
    obtain ⟨hUpd, dL, dS, dA, dP⟩ := dmpBookStep_to_pflUpdOk st hPreLegs hPostLegs hPrePfl.1 hPrePfl.2.1
    rw [← hPreM] at hUpd dL dS dA dP
    rw [← mp] at dL dS dA dP
    refine ⟨MarketBookInv.of_single_mp_update hB hNext hMPre hMPost hPPre hPPost
      (fun k hne => if ep : k = b.key 2 then ep ▸ hNotMktP else (hOther k hne ep).1)
      (fun k hne => if em : k = b.key 1 then em ▸ hNotPflM else (hOther k em hne).2)
      (by
        rw [hEq, dp, show c.acctOrEmpty (b.key 0) = P.oD from oldD, hPreD, mp, hPreM]
        exact st.res)
      (by
        rw [mp]
        exact st.resolved (hPreM ▸ hB.2.1 (b.key 1) P.oM hMPre))
      (by
        rw [mp, hPreM]
        exact st.mid)
      hUpd dL dS dA dP, hNext⟩
  · have hDData := liq_dex_ne_data P inv fee tail' nofun nofun frame hEq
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
        else if ep : k = b.key 2 then ep ▸ hNotMktP else (hOther k em ep).1)
      (fun k => if ep : k = b.key 2 then ep ▸ ⟨fun a ha => by
            cases Option.some.inj (rp.lookup.symm.trans ha.1)
            exact absurd (ha.2.2.symm.trans hLinkP') hEq,
          fun old ho => by
            cases Option.some.inj (hP.symm.trans ho.1)
            exact absurd (ho.2.2.symm.trans hLinkP) hEq⟩
        else if em : k = b.key 1 then em ▸ hNotPflM else (hOther k em ep).2),
      congrArg Dex.nextMarketId hDeq⟩

#print axioms book_commit_mode0

end Percolator.Verify.TypedMarketBookT2Commit0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2Commit0."
