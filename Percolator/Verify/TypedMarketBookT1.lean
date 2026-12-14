import Percolator.Verify.TypedMarketBookT1Claim

/-!
# `refreshLeg`, `clearDeadLeg`, and `claimResolved` Preserve `MarketBookInv` (Issue #146)

Wires Ops 10, 13, 17 through `dmp_marketBookInv` and `TypedMarketBookT1Helpers` into
`trade1_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookT1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3 TypedMarketBookT1Aux
open TypedMarketBookT1Helpers
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

open TypedMarketBookT1Claim
export TypedMarketBookT1Claim (Trade1BookStep)

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}

set_option hygiene false in
local macro "mb1_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  rw [dmp_bundle_eq u0 u]
  have pf := u.pf))

private theorem clearDeadLeg_bookStep : Trade1BookStep w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost bounds run u0
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  mb1_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  have hSt0 : (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_WINDDOWN := by assumption
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  svm_peel_step h
  bdn idx sF find
  obtain ⟨hSF, hResF⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hHit := firstRes_hit hResF hi
  bdn _ sR hRm
  obtain ⟨hMktEq, hSR⟩ := (Leg.require_market_ok_iff ..).mp hRm
  subst sR
  have hMkt0 : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hMktEq.trans (dmp_key1_after_stack u hs clockMem)
  refine ⟨idx, stack_bookStep pf clockMem ?_⟩
  svm_peel_step h
  have hOpen0 : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT := hg.1
  bdn sf mid settle
  have active : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := hHit.1
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have sb := settleAndRefreshLeg_book pf hi sr settle
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  have hNotRes0 : (Market.read sC (u.b.dataPtr 1)).status ≠ STATUS_RESOLVED := by
    have hM := Market.read_eq_of_memStackOr pf.vm clockMem (fun _ _ => id)
    rw [hM]
    change (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status ≠ STATUS_RESOLVED
    rcases hSt0 with hA | hW
    · rw [hA]
      decide
    · rw [hW]
      decide
  have hM3 := Market.read_eq_of_memStackOr pf.vm freshMem (fun _ _ => id)
  have hL3 := Leg.read_eq_of_memStackOr (pf.leg hi).vl freshMem (fun _ _ => id)
  have hD3 := Dex.read_eq_of_memStackOr pf.vd freshMem (fun _ _ => id)
  have cr := clear_rest_bookStep pf hi slot _ _ _
    (o13_room room ((clockStep.trans stack).trans freshStep) (by decide))
    (hM3 ▸ sb.notRes hNotRes0) (hL3 ▸ sb.legAct ▸ active)
    (hL3 ▸ sb.legMkt.trans hMkt0) (hL3 ▸ hM3 ▸ sb.mid ▸ sb.legMid.trans hHit.2)
    (hL3 ▸ sb.legSide) (hL3 ▸ sb.legRaw) hOpen0 rest
  have hResMid : ResidualDelta sC s3 (u.b.dataPtr 0) (u.b.dataPtr 1) :=
    sb.res.trans (ResidualDelta.of_reads hD3 hM3)
  have hWf3 (hwf : LegWf (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx))) :
      LegWf (Leg.read s3 (legPtrAt (u.b.dataPtr 2) idx)) := by
    rw [hL3]
    intro _
    rcases hwf active with ⟨hS, hR⟩ | ⟨hFl, _⟩
    · exact Or.inl ⟨sb.legSide ▸ hS, sb.legRaw ▸ hR⟩
    · exact absurd hFl hOpen0
  refine ⟨hResMid.trans cr.res,
    cr.nextId.trans ((congrArg Dex.nextMarketId hD3).trans sb.nextId),
    cr.mid.trans ((congrArg Market.marketId hM3).trans sb.mid),
    fun _ hSt => cr.resolved (fun hSt3 => absurd (hM3 ▸ hSt3) (sb.notRes hNotRes0)) hSt, hi,
    fun j hj hne => (cr.otherLeg j hj hne).trans
      ((Leg.read_eq_of_memStackOr (pf.leg hj).vl freshMem (fun _ _ => id)).trans (sb.otherLeg j hj hne)),
    fun hwf => cr.legWf (hWf3 hwf),
    Or.inr ⟨active, hMkt0, hHit.2, ?_⟩, fun hwf => ?_, fun hwf => ?_, fun hwf => ?_, fun hwf => ?_⟩
  · rcases cr.legSlot with hEq | ⟨_, _, _, h0 | ⟨hm, hi'⟩⟩
    · rw [hEq, hL3]
      exact Or.inr ⟨sb.legMkt.trans hMkt0, sb.legMid.trans hHit.2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hm, hi'.trans ((congrArg Market.marketId hM3).trans sb.mid)⟩
  · have d1 := cr.deltaL (hWf3 hwf)
    rw [hM3, hL3, sb.rawL] at d1
    simpa only [slotLong, sb.legAct, sb.legMkt, sb.legSide, sb.legRaw] using d1
  · have d2 := cr.deltaS (hWf3 hwf)
    rw [hM3, hL3, sb.rawS] at d2
    simpa only [slotShort, sb.legAct, sb.legMkt, sb.legSide, sb.legRaw] using d2
  · have d3 := cr.deltaA (hWf3 hwf)
    rw [hM3, hL3, sb.actL] at d3
    simpa only [slotActive, sb.legAct, sb.legMkt, sb.legSide] using d3
  · have d4 := cr.deltaP (hWf3 hwf)
    rw [hM3, hL3] at d4
    have hPnl := sb.pnl
    have hActMid : (Leg.read mid (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := sb.legAct ▸ active
    have hMktMid : (Leg.read mid (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 := sb.legMkt.trans hMkt0
    simp only [slotPosPnl, active, hMkt0, hActMid, hMktMid, and_self, ne_eq, not_false_eq_true, ↓reduceIte] at d4 ⊢
    omega

/-- `refreshLeg`, `clearDeadLeg`, and `claimResolved` preserve `MarketBookInv` and `nextMarketId`. -/
theorem trade1_preserves_marketBookInv {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]) (inv : w.Inv c)
    (hB : MarketBookInv w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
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
  apply dmp_marketBookInv u0 inv hB (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro _
    suffices hStep : ∃ idx, DmpBookStep (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2)
        (u0.b.key 1) idx (u0.b.sPreCpi hCpi) sPost by
      obtain ⟨idx, hS⟩ := hStep
      have mem0 : MemStackOr u0.b.sPre (u0.b.sPreCpi hCpi) (fun _ => False) := fun x _ => congrFun hs x
      exact ⟨idx, stack_bookStep u0.pf mem0 hS⟩
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_bookStep bounds run u0
    case refreshLeg => exact refreshLeg_bookStep bounds run u0
    case clearDeadLeg => exact clearDeadLeg_bookStep bounds run u0

#print axioms trade1_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookT1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT1."
