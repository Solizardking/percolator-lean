import Percolator.Verify.AbstractMarketSumsT3Core
namespace Percolator.Verify.AbstractMarketSumsT3
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open AbstractMarketSumsTransport AbstractMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
open AbstractMarketSumsT3Rules AbstractMarketSumsT3Core
variable {d m p q : Ptr} {s s' t : SvmState}
attribute [local svm_symexec_rule] step_clock
export TypedCoreLiveOpsDischarge.FinancialTrade (owned_valid owned_quad)
private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' d m :=
  have c := core_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' d m :=
  netted_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h
private theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    MktDelta ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_top, netted_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : MktDelta (b.sPreCpi hCpi) s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) := stack_mktDelta qf'.pfL (mem0.to_memStackOr hHi)
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1
section Commit
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}
/-- A trade writes one DEX, one market and two portfolios: only the market's credit can move. -/
private theorem four_update {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i j l r : Fin n)
    (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val, l.val, r.val]))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [i.val, j.val, l.val, r.val]) (dirty := fun k => k = b.key i ∨ k = b.key j ∨ k = b.key l ∨ k = b.key r)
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
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  have szM := mkt.is.2.1
  apply h.of_single_update (key := b.key j)
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · refine .inr ?_
      by_cases eD : k = b.key i
      · subst k
        exact (sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)).2 a live
      by_cases eL : k = b.key l
      · subst k
        exact (sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)).2 a live
      by_cases eR : k = b.key r
      · subst k
        exact (sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)).2 a live
      exact (framed fr (not_or.mpr ⟨eD, not_or.mpr ⟨eq, not_or.mpr ⟨eL, eR⟩⟩⟩)).2 a live
  · intro k ne
    by_cases eD : k = b.key i
    · subst k
      exact (sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)).1
    by_cases eL : k = b.key l
    · subst k
      exact (sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)).1
    by_cases eR : k = b.key r
    · subst k
      exact (sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)).1
    exact (framed fr (not_or.mpr ⟨eD, not_or.mpr ⟨ne, not_or.mpr ⟨eL, eR⟩⟩⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans rfl) (rm.data_size_eq.trans rfl)
      (rm.readStruct (svm_codec Market) (by simpa only [szM] using Nat.le_refl Market.size.toNat))
    rw [credit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [dex.is.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD] using localBalance
    · have ne := TypedChainSums.Transport.key_ne_dex b j inv mkt.old (szM ▸ by decide)
      have neL := TypedChainSums.Transport.key_ne_dex b l inv left.old (left.is.2.1 ▸ by decide)
      have neR := TypedChainSums.Transport.key_ne_dex b r inv right.old (right.is.2.1 ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨ne, not_or.mpr ⟨neL, neR⟩⟩⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance
private theorem trade_balance {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i j : Fin n)
    (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (md : MktDelta b.sPre sPost (b.dataPtr i.val) (b.dataPtr j.val))
    (link : (Market.read b.sPre (b.dataPtr j.val)).dex = b.key i)
    (mp : MktPres (Market.read b.sPre (b.dataPtr j.val)) (Market.read sPost (b.dataPtr j.val))) :
    ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0) := by
  intro a _ hown hsize hread
  have pd := TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) dex.fits
  have pm := TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
  change Dex.read b.sPre (b.dataPtr i.val) = dexOf (b.acct i) at pd
  change Market.read b.sPre (b.dataPtr j.val) = mktOf (b.acct j) at pm
  have livePre : IsMktAcct w.progId (b.acct j) := ⟨mkt.is.1, mkt.is.2.1, mkt.is.2.2⟩
  have livePost : IsMktAcct w.progId a := ⟨hown.trans mkt.is.1, hsize.trans mkt.is.2.1, by
    rw [hread, mp.1, pm]
    exact mkt.is.2.2⟩
  have dexPre : (mktOf (b.acct j)).dex = b.key i := pm ▸ link
  have dexPost : (mktOf a).dex = b.key i := by rw [hread, mp.2.1, pm, dexPre]
  rw [credit_lookup mkt.old]
  by_cases eq : w.dexKey = b.key i
  · simp only [eq, ite_true, livePre, livePost, true_and, dexPre, dexPost]
    rw [show c.acctOrEmpty (b.key i) = b.acct i from AgaveAuto.acctOrEmpty_eq_of_lookup dex.old, ← pd]
    simp only [MktDelta, mc, dexMarketCredit] at md
    simp only [marketCredit, dexMarketCredit, hread, ← pm]
    omega
  · simp only [eq, ite_false, dexPre, dexPost, Ne.symm eq, and_false]
/-- Op 11 (`Trade`) preserves the market-credit sum: fees move DEX rewards and market rewards in lockstep,
and settlement is `MktDelta`-exact. -/
theorem trade_preserves_marketSums (w : TypedWorld) {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (sums : MarketSums w.progId c w.dexKey) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨md, link⟩ := trade_md w hB run qf
  obtain ⟨_, mp, _⟩ := body.effect
  have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hd := dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)
  have hm := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
  have same (ptr : Ptr) : readPubkey (b.sPreCpi hCpi) ptr = readPubkey b.sPre ptr :=
    congrArg (memReadPubkey · ptr) (b.sPreCpi_mem hCpi)
  have mdPre : MktDelta b.sPre sPost (b.dataPtr 0) (b.dataPtr 1) := (MktDelta.of_reads hd hm).trans md
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have linkPre : (Market.read b.sPre (b.dataPtr 1)).dex = b.key ⟨0, by omega⟩ := by
    refine (congrArg Market.dex hm.symm).trans ?_
    refine link.trans ?_
    refine (same _).trans ?_
    exact k0
  have bal := trade_balance (sPost := sPost) b ⟨0, by omega⟩ ⟨1, by omega⟩ dex mkt mdPre linkPre mp
  exact four_update b ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ dex mkt left right inv sums memory bal
end Commit
end Percolator.Verify.AbstractMarketSumsT3
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsT3."
