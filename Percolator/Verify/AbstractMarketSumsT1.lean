import Percolator.Verify.AbstractMarketSumsT1Kernels
import Percolator.Verify.AbstractExactCoreSpecLiqClear
namespace Percolator.Verify.AbstractMarketSumsT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame AbstractMarketSumsTransport
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
open AbstractExactCoreSpecLiqModel (closeM clearM adlM mode0M debitM)
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) := ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}
theorem dmp_marketSums (u : DMPCtx c metas signers ix w.progId) (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (delta : w.dexKey = u.b.key 0 → MktDelta u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) := (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have dp := d.readStruct (svm_codec Dex) (by
    rw [oldD, u.szD]
    exact Nat.le_refl _)
  change dexOf _ = Dex.read sPost (u.b.dataPtr 0) at dp
  have mp := m.readStruct (svm_codec Market) (by
    rw [oldM, u.szM]
    exact Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := AbstractMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with h | h
        · exact Or.inl (congrArg u.b.key (Fin.ext h))
        rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext h)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp h)))))
  have other (k : Pubkey) (ne : k ≠ u.b.key 1) :
      AbstractMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
    by_cases hd : k = u.b.key 0
    · subst k
      exact AbstractMarketSumsTransport.sized u.hD d.lookup u.szD (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
    by_cases hp : k = u.b.key 2
    · subst k
      exact AbstractMarketSumsTransport.sized u.hP p.lookup u.szP (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide)
    exact AbstractMarketSumsTransport.framed fr (not_or.mpr ⟨hd, not_or.mpr ⟨ne, hp⟩⟩)
  apply sums.of_single_update (key := u.b.key 1)
  · intro k a live
    by_cases eq : k = u.b.key 1
    · exact Or.inl eq
    · exact Or.inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
    have post : IsMktAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) := by
      refine ⟨m.owner_eq.trans (oldM ▸ u.ownM), ?_, ?_⟩
      · exact m.data_size_eq.trans (oldM ▸ pre.2.1)
      · change (mktOf _).magic = _
        rw [mp, ident.2.1, ← u.rdM]
        exact u.magM
    have link : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    rw [AbstractMarketSumsTransport.credit_lookup u.hM, AbstractMarketSumsTransport.credit_lookup m.lookup]
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    simp only [pre, post, true_and, linkPost, link]
    by_cases eq : w.dexKey = u.b.key 0
    · have balance := delta eq
      simp only [MktDelta, ← u.rdD, ← u.rdM] at balance
      simp only [eq, ite_true]
      rw [dp]
      rw [show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      simp only [marketCredit, mp]
      simp only [mktOf, dexOf, mc, dexMarketCredit] at *
      omega
    · have neM := TypedChainSums.Transport.key_ne_dex u.b 1 inv u.hM (u.szM ▸ sz_dm.symm)
      have neP := TypedChainSums.Transport.key_ne_dex u.b 2 inv u.hP (u.szP ▸ by decide)
      obtain ⟨dex, _, hdex, _⟩ := inv
      obtain ⟨a, ha, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨neM, neP⟩⟩)
        hdex
      simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, ha, hdex, dexOf, bytes]
theorem claim_tail_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have next := sweep_delta pf h
    rw [hd, hm, c.rd, c.rm] at next
    exact next
theorem probe_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold MktDelta
  rw [c.rd, c.rm]
theorem mc_closeM (long wd : Bool) (M : Market) (raw : UInt64) : mc (closeM long wd M raw) = mc M := by
  cases long
  all_goals rfl
theorem mc_clearM (long wd : Bool) (M : Market) (raw : UInt64) : mc (clearM long wd M raw) = mc M :=
  mc_closeM long wd M raw
theorem clear_rest_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : MktDelta s t d m := by
  obtain ⟨q, -⟩ := AbstractExactCoreSpecLiqClear.clearTail_exact pf hi side raw wd slot Ctx.init room h
  simp only [MktDelta, q.rd, q.rm, mc_clearM]
set_option hygiene false in
local macro "market_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))
def Trade1MktDelta (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix → w.Inv c →
    MarketSums w.progId c w.dexKey →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ u0 : DMPCtx c metas signers ix w.progId, w.dexKey = u0.b.key 0 →
      MktDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1)
theorem claimResolved_mktDelta : Trade1MktDelta w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_peel_step h
    exact claim_tail_mktDelta pf hi _ _ h
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    exact (stack_mktDelta pf (mulDiv64_step room hp).2.2.2.1).trans (claim_tail_mktDelta pf hi _ _ h)
theorem refreshLeg_mktDelta : Trade1MktDelta w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  apply (stack_mktDelta pf step.1).trans
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
        svm_peel_all h
        exact probe_mktDelta pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      exact (settleAndRefreshLeg_mktDelta pf hi sr settle).trans (free_mktDelta pf hi free)
theorem clearDeadLeg_mktDelta : Trade1MktDelta w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have balance := settleAndRefreshLeg_mktDelta pf hi sr settle
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (o13_room room (clockStep.trans stack) (by decide)) h
  exact (stack_mktDelta pf clockMem).trans (balance.trans ((stack_mktDelta pf freshMem).trans
    (clear_rest_mktDelta pf hi slot _ _ _ (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest)))
theorem trade1_preserves_marketSums {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]) (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (_policy : CpiPolicyAgave w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have certificate : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    cases o
    all_goals simp at scope
    case refreshLeg => exact handleRefreshLeg_cert w bounds run
    case claimResolved => exact handleClaimResolved_cert w bounds run
    case clearDeadLeg =>
      obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
  obtain ⟨u0, cert⟩ := certificate
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  apply dmp_marketSums u0 inv sums (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro eq
    suffices delta : MktDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1) by
      exact (MktDelta.of_reads (dmp_dex_mem hs _) (dmp_mkt_mem hs _)).trans delta
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_mktDelta bounds inv sums run u0 eq
    case refreshLeg => exact refreshLeg_mktDelta bounds inv sums run u0 eq
    case clearDeadLeg => exact clearDeadLeg_mktDelta bounds inv sums run u0 eq
end Percolator.Verify.AbstractMarketSumsT1
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsT1."
