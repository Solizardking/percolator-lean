import Percolator.Verify.AbstractCoreTxWireLaw
import Percolator.Verify.AbstractMarketSumsLaw
import LeanSVM.Verify.Hygiene

/-!
# `refreshLeg`, `clearDeadLeg`, and `claimResolved` preserve `AllMkts P`

`dmp_commit` is the dex / market / portfolio commit transport for any market step, and the three
handler skeletons consult `MktLaw` only at `settle`, `clear` and `claim`.
-/
namespace Percolator.Verify.AbstractCoreTxWireT1
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open AbstractTradeWire1 AgaveAuto TxCommitFrame AbstractMarketSumsTransport AbstractMarketSumsT1
open AbstractCoreTxWireBase AbstractCoreTxWireLaw
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {P : Market → Prop}

theorem dmp_commit (u : DMPCtx c metas signers ix w.progId)
    (h : AllMkts P w.progId w.dexKey c)
    (mem : MemStackOr u.b.sPre sPost (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (step : P (Market.read u.b.sPre (u.b.dataPtr 1)) →
      P (Market.read sPost (u.b.dataPtr 1))) :
    AllMkts P w.progId w.dexKey (commitTx c metas signers sPost) := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) :=
    (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have mp := m.readStruct (svm_codec Market) (by simpa only [oldM, u.szM] using Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := AbstractMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg u.b.key (Fin.ext e))
        rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext e)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp e)))))
  intro k a ha
  by_cases eqM : k = u.b.key 1
  · subst k
    cases Option.some.inj (m.lookup.symm.trans ha.1)
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    have linkPre : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    have dexEq : (mktOf u.oM).dex = w.dexKey := linkPre.trans (linkPost.symm.trans ha.2.2)
    have pre : P (Market.read u.b.sPre (u.b.dataPtr 1)) := by
      rw [← u.rdM]
      exact h (u.b.key 1) u.oM ⟨u.hM, ⟨u.ownM, u.szM, u.magM⟩, dexEq⟩
    rw [mp]
    exact step pre
  by_cases eqD : k = u.b.key 0
  · subst k
    exact keyOk_of_sized d.lookup (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide) a ha
  by_cases eqP : k = u.b.key 2
  · subst k
    exact keyOk_of_sized p.lookup (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide) a ha
  exact keyOk_of_framed h fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, eqP⟩⟩) a ha

private theorem probe_read {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) :
    Market.read t m = Market.read s m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  exact c.rm

/-- `freeLegIfEmpty` never touches the market. -/
theorem free_pres {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) (pre : P (Market.read s m)) :
    P (Market.read t m) := by
  obtain ⟨-, -, -, -, -, -, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact hm ▸ pre

set_option hygiene false in
local macro "dmp1_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))

private theorem claimResolved_step (law : MktLaw P) {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.claimResolved.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    P (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      P (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  dmp1_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := AbstractKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 4 svm_peel_step h
  subst hs0
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 8) (by decide)
  exact law.claim pf hi room h pre

private theorem refreshLeg_step (law : MktLaw P) {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.refreshLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    P (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      P (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  dmp1_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have preC := P_of_stackOnly pf.vm step.1 pre
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := findLegLoop_spec (h := find)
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
        exact (probe_read pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h) ▸ preC
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      have preS := law.settle pf hi sr settle preC
      exact free_pres pf hi free preS

private theorem clearDeadLeg_step (law : MktLaw P) {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (u0 : DMPCtx c metas signers ix w.progId) :
    P (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) →
      P (Market.read sPost (u0.b.dataPtr 1)) := by
  intro pre
  dmp1_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  have preC := P_of_stackOnly pf.vm clockMem pre
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have preS := law.settle pf hi sr settle preC
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  have preF := P_of_stackOnly pf.vm freshMem preS
  exact law.clear pf hi (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest preF

/-- `refreshLeg`, `clearDeadLeg`, and `claimResolved` all preserve `AllMkts P`. -/
theorem trade1_preserves {o : LiveOp} {hCpi : VerifyCpiHandler} (law : MktLaw P)
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (h : AllMkts P w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMkts P w.progId w.dexKey (commitTx c metas signers sPost) := by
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
  apply dmp_commit u0 h (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro pre
    have preCpi : P (Market.read (u0.b.sPreCpi hCpi) (u0.b.dataPtr 1)) :=
      (dmp_mkt_mem hs (u0.b.dataPtr 1)).symm ▸ pre
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_step law bounds run u0 preCpi
    case refreshLeg => exact refreshLeg_step law bounds run u0 preCpi
    case clearDeadLeg => exact clearDeadLeg_step law bounds run u0 preCpi


end Percolator.Verify.AbstractCoreTxWireT1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireT1."
