import Percolator.Verify.AbstractResolveDebtFronted
import Percolator.Verify.AbstractResolveDebtWitnessEndC
import Percolator.Verify.TypedGeneralLiveness

/-! # Closed Compiled Concrete Genesis-to-Resolve Bad-Debt Witness (Issue #158) -/
namespace Percolator.Verify.AbstractResolveDebtWitness

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto TypedAccounts Core.Kernels Core.Kernels.Specs TypedChainComposition
open AbstractGenesisReachable AbstractResolveFrontedDebt AbstractResolveDebtBase AbstractResolveDebtSteps
open AbstractResolveDebtTrace TypedGeneralLiveness AbstractResolveDebtWitFix AbstractResolveDebtWitKit
open AbstractResolveDebtRally AbstractResolveDebtFronted AbstractResolveDebtWitnessEndC AbstractWindDownTrace
open AbstractWindDownAndLiveness AbstractLiqMultiFinalA AbstractLiqMultiExistsA AbstractLiqMultiExistsB
  AbstractLiqMultiExistsD AbstractLiqMultiExistsF AbstractLiqMultiCompleteA
open TypedLiqChainCommit AbstractLiqForwardHelpers AbstractInsuranceSpecs TypedQueueNiMath

/-- Chain-level Mode 0 bankruptcy liquidation with positive capital/locked-MM repayment. -/
theorem op12_liquidate_mode0_repay_constructive (c : Chain) (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey
    tokProgKey : Pubkey) (h : Mode0RepayConds c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey)
    (hBufLeSf : (Market.readBytes h.m.data).buffer.toNat ≤ (UInt64.ofNat (legLossNat (portfolioLayout.readSlotBytes
    h.f.data h.i.toNat) (Market.readBytes h.m.data) - ((portfolioLayout.readSlotBytes h.f.data h.i.toNat).posPnl.toNat +
    (PortfolioHeader.readBytes h.f.data).capital.toNat + (portfolioLayout.readSlotBytes h.f.data
    h.i.toNat).lockedMm.toNat))).toNat) :
    let D := Dex.readBytes h.d.data
    let M := Market.readBytes h.m.data
    let H := PortfolioHeader.readBytes h.f.data
    let L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    let chg := minU (UInt64.ofNat (legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat))) M.buffer
    let capDeb := H.capital + L.lockedMm
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey
      []) [] liqMode0Ix pid) = .ok () t ∧
      let post := commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧ d'.owner =
        pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = h.d.data.size ∧ m'.data.size = h.m.data.size ∧
        f'.data.size = h.f.data.size ∧ Dex.readBytes d'.data = lossDex D M chg capDeb ∧ Market.readBytes m'.data = {
        closeWdM (lossMkt M L.posPnl chg capDeb true) L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data = { H with
          totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0, totalIm := if H.totalIm ≥
          L.cachedIm then H.totalIm - L.cachedIm else 0, capital := 0, totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data h.i.toNat = zeroLeg ∧ ∀ j, j < 8 → j ≠ h.i.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes h.f.data j) ∧ ∀ k, k ≠ dexKey → k ≠
        mktKey → k ≠ pflKey → post.accts k = c.accts k := by
  dsimp only
  let metas := liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []
  let b : TxSlotBundle c metas [] liqMode0Ix pid 7 := mkCanonBundle (k := 7) h.bounds (by simp only [metas,
    liqMetas_length, List.length_nil, Nat.add_zero, Nat.le_refl])
  have nd (j : Fin 7) : b.nonDup j = true := by
    simpa only [b, mkCanonBundle, Bool.not_eq_true'] using txAccSpecs_all_nonDup_of_nodup c metas [] h.keys j.val j.isLt
  have ad := slot_acct b (i := 0) h.hd
  have am := slot_acct b (i := 1) h.hm
  have af := slot_acct b (i := 2) h.hf
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := Nat.le_of_eq (ad ▸ h.size.1.symm)
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq (am ▸ h.size.2.1.symm)
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := Nat.le_of_eq (af ▸ h.size.2.2.symm)
  have facts (j : Fin 7) := slotFacts b j.isLt (nd j)
  have key (j : Fin 7) := b.lift_read_keyPtr (i := j) (nd j)
  have pf := mode0_bundle_frame b nd ds ms fs
  have rd := (facts 0).readStruct (svm_codec Dex) ds
  have rm := (facts 1).readStruct (svm_codec Market) ms
  have rh := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  rw [ad] at rd
  rw [am] at rm
  rw [af] at rh
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b (nd 2) fs
      (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) h.i) _ _ _ _
    from ⟨rd, rm, rh, leg h.i h.idx, MemStackOr.refl _ _⟩).stackOnly (pf.leg h.idx) clockFrame
  have clean := Ctx.mk ctx.rd ctx.rm ctx.rh ctx.rl (MemStackOr.refl clk _)
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes
    h.f.data j.toNat := (leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)
  have wr (j : Fin 7) (hj : j.val < 3) : metaIsWritable metas (b.key j) = true := metaIsWritable_of_getElem _
    (Nat.lt_of_lt_of_le j.isLt b.hLen) (match j with | 0 | 1 | 2 => rfl | 3 | 4 | 5 | 6 => absurd hj (by decide))
  have hZeroClk (j : Nat) (hj : j < 8) (hne : j ≠ h.i.toNat) : Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))
      = zeroLeg := (legs _ (by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])).trans ((congrArg
    (portfolioLayout.readSlotBytes h.f.data) (UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega)))).trans
    (h.otherZero j hj hne))
  have cohF (g : Leg → UInt64) (hg : g zeroLeg = 0) {v : PortfolioHeader → UInt64} (hv : v (PortfolioHeader.readBytes
      h.f.data) = g (portfolioLayout.readSlotBytes h.f.data h.i.toNat)) : (v (PortfolioHeader.read clk
      (b.dataPtr 2))).toNat = ((List.range 8).map fun j => (g (Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat
      j)))).toNat).sum := (clean.rh : PortfolioHeader.read clk (b.dataPtr 2) = _) ▸ hv ▸ ((single_slot_sum g hg h.idx
    hZeroClk).trans (congrArg (fun x => (g x).toNat) clean.rl)).symm
  have hCoh : PortfolioMarginCoherent clk (b.dataPtr 2) := ⟨cohF _ rfl h.singleLock, cohF _ rfl h.singleMm, cohF _ rfl
    h.singleIm, fun j hj hIn => if hji : j = h.i then (clean.rl ▸ hji ▸ hIn).elim (fun hA => absurd hA
    h.arith.activeLeg) (·.elim (fun hS => h.arith.openLeg.elim (fun e => absurd (e.symm.trans hS) (by decide)) (fun e =>
    absurd (e.symm.trans hS) (by decide))) (fun hR => absurd (congrArg UInt64.toNat hR) (Nat.ne_of_gt h.arith.risk)))
    else (legs j hj ▸ h.otherZero j.toNat hj (fun e => hji (UInt64.toNat_inj.mp e)) ▸ ⟨rfl, rfl, rfl⟩)⟩
  obtain ⟨hPk, hMh, hMhv⟩ := mode0_mktHdr_facts b nd facts am h.owner.2.1 h.size.2.1 h.target.2 clockFrame fun hx =>
    mode0_wall_slots b nd pf ds ms fs h.idx hx
  let a := h.arith
  let okS {α} {x y : α} (e : x = y) := congrArg (SvmStep.ok · b.sPre) e
  let h0 : AbstractLiqMultiCompleteA.MultiLegMode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3, mint := b.slotPtr 4, vault :=
      b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b, pid := b.progIdPtr, sIn := clk, nAcc := 7, trailStart := 0
    D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data, slot := c.slot, frame := pf, H :=
      PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat, i := h.i, idx := h.idx
    reads := clean, room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩, unpack := bind_step (fwd_unpack7 b
      PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl, num := okS (by simpa only [TxSlotBundle.specs,
      txAccSpecs_length, metas, liqMetas_length, List.length_nil, Nat.add_zero, show UInt64.ofNat 7 = 7 from rfl] using
      b.validInput.numAccsEq), mode := okS (readIxByte b 1 (by decide)), qty := okS (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b nd wr h.hd h.hm h.hf h.owner h.size h.magic, marketDex :=
      (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex rm).trans (h.linked.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex rh).trans (h.linked.2.trans
      (key 0).symm), rfl⟩, vaultMint := mode0_bundle_vault b nd rd h.vault.1 h.vault.2.1 h.vault.2.2 ((slot_acct b (i :=
      4) h.hmint) ▸ h.mintOwner) ((slot_acct b (i := 5) h.hv) ▸ h.vaultOwner), distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5) ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans (okS a.activeMarket)
    clock := clock, scan := find_leg_from_slots h.idx legs h.first ⟨a.activeLeg, h.target.1⟩, oracle := bind_step
      (fieldRun Market.lastOracleSlot clean.rm) (bind_step (fieldRun Market.maxStaleness clean.rm) (guard
      (decide_eq_true a.fresh)))
    marketKey := (Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans
      ((u64_add_0 _ ▸ clockFrame.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)).trans
      (key 1)).symm), rfl⟩, trailRun := fun _ _ => rfl, nonzero := fun e => absurd (e ▸ (facts 1).above) (by decide)
    pubkeys := hPk, mktHdr := hMh, mktHdrValid := hMhv, activeMarket := a.activeMarket, magic := h.magic.2.1, fresh :=
      a.fresh, activeLeg := a.activeLeg, openLeg := a.openLeg, risk := a.risk, liveOi := a.liveOi, coherent := hCoh
    cachedPositive := a.cachedPos, shortfall := a.shortfall, fits := a.fits, totPnl := a.totPnl, capDex := a.capDex
    bufDex := a.bufDex, insMktFit := a.insMktFit, insDexFit := a.insDexFit, realMktFit := a.realMktFit, resDexFit :=
      a.resDexFit, feeLe := a.feeLe, rawFits := a.rawFits, balOi := a.balOi, oiLongLe := a.oiLongLe, oiShortLe :=
      a.oiShortLe, count := a.count, mm := a.mm, im := a.im
    siblings := fun j hj hne hAct => absurd (congrArg Leg.active ((legs j hj).trans (h.otherZero j.toNat hj fun e =>
      hne (UInt64.toNat_inj.mp e)))) hAct
    parse := parseIxOnly_ok b, ixLen := (by decide : 1 ≤ (10 : Nat)), opcode := (by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, show byteArrayRead liqMode0Ix 0 = 12 from rfl] using
        readIxByte b 0 (by decide)) }
  obtain ⟨t, _, dispatch, post, wall⟩ := multiLeg_mode0_constructive_framed h0
  have writes := MemStackOr.stack_then clockFrame (wall.weaken fun _ hx => mode0_wall_slots b nd pf ds ms fs h.idx hx)
  have read (j : Fin 7) (hj : j.val < 3) := fwd_commitTx_readback (b := b) (written := [0, 1, 2]) writes ⟨nd j, wr j hj⟩
  have fr (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes ((commitTx c metas [] t).acctOrEmpty (b.key 2)).data
      j = Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem (read 2 (by decide)) fs
      (by decide) hj).symm
  obtain ⟨r0, r1, r2⟩ : SlotReadback b t 0 ∧ SlotReadback b t 1 ∧ SlotReadback b t 2 :=
    ⟨read 0 (by decide), read 1 (by decide), read 2 (by decide)⟩
  have hUnt : ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → (commitTx c metas [] t).accts k = c.accts k := fun k hd hm
      hf => b.commitTx_untouched_of_memStackOr rfl (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (fun j
    _ eq mem => (by simpa only [List.mem_cons, List.mem_nil_iff, or_false] using mem : j.val = 0 ∨ j.val = 1 ∨ j.val =
    2).elim (fun e => hd (by simpa only [(Fin.ext e : j = 0)] using! eq.symm)) (·.elim (fun e => hm (by simpa only
    [(Fin.ext e : j = 1)] using! eq.symm)) (fun e => hf (by simpa only [(Fin.ext e : j = 2)] using! eq.symm)))) fun
    abs => by simp [metas, liqMetas, metaIsWritable, beq_false_of_ne hd.symm, beq_false_of_ne hm.symm, beq_false_of_ne
    hf.symm, beq_false_of_ne (fun e => Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans abs))),
    beq_false_of_ne (fun e => Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans abs)))]
  refine ⟨t, dispatch, ⟨_, _, _, r0.lookup, r1.lookup, r2.lookup, (by rw [r0.owner_eq, ad, h.owner.1]), (by rw
    [r1.owner_eq, am, h.owner.2.1]), (by rw [r2.owner_eq, af, h.owner.2.2]), (by rw [r0.data_eq, readByteArray_size,
    ad]), (by rw [r1.data_eq, readByteArray_size, am]), (by rw [r2.data_eq, readByteArray_size, af]), ?_, ?_, ?_, ?_,
    ?_⟩, hUnt⟩
  · exact (r0.readStruct (svm_codec Dex) ds).trans post.2.2.2.1
  · obtain ⟨_, hMPost⟩ := post.2.2.2.2.1
    simpa only [h0, decide_eq_true hBufLeSf, ↓reduceIte] using (r1.readStruct (svm_codec Market) ms).trans hMPost
  · exact (r2.readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans post.2.2.2.2.2.1
  · exact Eq.trans (by simpa only [UInt64.ofNat_toNat] using fr h.i.toNat h.idx : _ = Leg.read t (legPtrAt (b.dataPtr
      2) h.i)) post.2.2.2.2.2.2.2.1
  · intro j hj hne
    have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
    have hSib : Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = Leg.read clk (legPtrAt (b.dataPtr 2)
        (UInt64.ofNat j)) := post.2.2.2.2.2.2.2.2.2 (UInt64.ofNat j) (by omega) fun e => hne (hJ ▸ congrArg
      UInt64.toNat e)
    rw [fr j hj, hSib, legs _ (by omega), hJ]

/-- Compiled `Core.dispatch` trace from clean `InitDex` genesis to post-liquidation `c16` (`U = 51`). -/
theorem wGenesis_to_c16 : ∃ c1 c16 log16, InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧ DebtChainTrace wW log16 c1
    c16 ∧ (∀ r ∈ log16, AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log16 wMkt = 51 ∧ PostLiq16 c16 := by
  obtain ⟨c1, c15, _, hInit, hTr15, hNo15Pre, hU15, ⟨hSl15, hDb15, ⟨d15, hd15, hd15O, hd15S, hd15M, hd15QM, hd15VP,
    hd15TC, hd15TI, hd15TR, hd15TB⟩, ⟨m15, hm15, hm15O, hm15S, hm15Eq⟩, ⟨fW15, hfW15, hfW15O, hfW15S, hfW15HEq,
    hfW150Eq, hfW15Rest⟩, ⟨fL15, hfL15, hfL15O, hfL15S, hfL15H, hfL150, hfL15Rest⟩, ⟨v15, hv15, hv15O⟩, hM15, hL15,
    hOP15, hOM15⟩⟩ := wGenesis_to_c15
  have hNo15 : AllActiveNoSatLoss wPid c15 := noSat_twoPfl_slot0 hOM15 hOP15 hm15 hfW15 hfL15 hm15Eq hfW150Eq
    hfW15Rest hfL150 hfL15Rest noSat_dec noSat_dec
  let liqM := liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId []
  have hB16 : AgaveTxBounds c15 liqM [] liqMode0Ix := wBounds hDb15 (by decide) (by decide) (by decide)
  have hfL160' : portfolioLayout.readSlotBytes fL15.data (0 : UInt64).toNat = wLegLOpen := hfL150
  let hC16 : Mode0RepayConds c15 wPid wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId := {
    bounds := hB16, d := d15, m := m15, f := fL15, q := ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩
    mint := ⟨wMint, splTokenProgId, 1, mkMintData, false⟩, v := v15, hd := hd15, hm := hm15, hf := hfL15, hq := hL15
    hmint := hM15, hv := hv15, keys := by decide, owner := ⟨hd15O, hm15O, hfL15O⟩, mintOwner := rfl, vaultOwner :=
      hv15O, i := 0, idx := by decide, size := ⟨hd15S, hm15S, hfL15S⟩, magic := ⟨hd15M, hm15Eq ▸ rfl, hfL15H ▸ rfl⟩
    linked := ⟨hm15Eq ▸ rfl, hfL15H ▸ rfl⟩, vault := ⟨hd15QM, hd15VP, rfl⟩, first := fun _ hj => absurd hj
      (Nat.not_lt_zero _), target := ⟨hm15Eq ▸ hfL160' ▸ rfl, hfL160' ▸ rfl⟩, otherZero := hfL15Rest, singleLock :=
      (congrArg PortfolioHeader.totalLockedMm hfL15H).trans (congrArg Leg.lockedMm hfL160').symm, singleMm := (congrArg
      PortfolioHeader.totalMm hfL15H).trans (congrArg Leg.cachedMm hfL160').symm, singleIm := (congrArg
      PortfolioHeader.totalIm hfL15H).trans (congrArg Leg.cachedIm hfL160').symm, arith := by
      rw [hm15Eq, hfL15H, hfL160', hSl15]
      exact ⟨rfl, by decide, rfl, by decide, Or.inr rfl, by decide, (by
          unfold SyncFits
          decide), by decide, by decide, by decide, by decide, by decide, by decide, hd15TC ▸ by decide, hd15TB ▸ by
        decide, by decide, by decide, hd15TI ▸ by decide, by decide, hd15TR ▸ by decide, by decide, by decide, by
        decide, by decide⟩ }
  obtain ⟨t16, hDisp16, ⟨d16, m16, fL16, hd16, hm16, hfL16, hd16O, hm16O, _, hd16S, hm16S, hfL16S, hd16R, hm16R,
      hfL16H, hfL160, hfL16Rest⟩, hFr16⟩ := op12_liquidate_mode0_repay_constructive c15 wPid wDex wMkt wPflL wTokLiq
    wMint wVlt splTokenProgId hC16 (hm15Eq ▸ hfL15H ▸ hfL160' ▸ by decide)
  let c16 := commitTx c15 liqM [] t16
  have hm16Eq : Market.readBytes m16.data = wMkt16 := hm16R ▸ hm15Eq ▸ hfL15H ▸ hfL160' ▸ by decide
  have hd16M : (Dex.readBytes d16.data).magic = MAGIC_DEX := hd16R ▸ hd15M
  have hfW16 : c16.accts wPflW = some fW15 := (hFr16 wPflW (by decide) (by decide) (by decide)).trans hfW15
  refine ⟨c1, c16, _, hInit, DebtChainTrace.step hTr15 rfl rfl (wLiveStep (o := .liquidate) hB16 (by decide) rfl (by
    decide) (fun _ _ bump => ⟨bump, rfl⟩) hDisp16), (fun r hr => (List.mem_append.mp hr).elim (hNo15Pre r) (fun h =>
    (List.mem_singleton.mp h) ▸ hNo15)), (by
      rw [traceUncoveredDebt_snoc, hU15, Nat.zero_add, recUncoveredDebt_slot0 rfl rfl hm15 hfL15 hm15Eq hfL15H hfL150
        (Or.inl ⟨rfl, by decide⟩) (by decide) rfl rfl (post := c16), legUncoveredDebt,
        AbstractResolveDebtBase.legLossNat, TypedAdlSafety.ceilDivN, ite_eq_right (by decide)]
      decide), ⟨npb_upd3 hDb15 hd16 hm16 hfL16 hFr16 (hd16S ▸ hd15S ▸ by decide) (hm16S ▸ hm15S ▸ by decide) (hfL16S
    ▸ hfL15S ▸ by decide), ⟨fW15, hfW16, hfW15O, hfW15S, hfW15HEq, hfW150Eq, hfW15Rest⟩, noSat_twoPfl_slot0
    (onlyMkt_upd3 hd16 hfL16 hFr16 (fun h => absurd (hd16M.symm.trans h.2.2) (by decide)) rfl (fun h => absurd ((hfL16H
    ▸ hfL15H ▸ rfl : (PortfolioHeader.readBytes fL16.data).magic = MAGIC_PORTFOLIO).symm.trans h.2.2) (by decide))
    hOM15) (onlyPfl_upd3 hd16 hm16 hfL16 hFr16 (fun h => absurd (hd16M.symm.trans h.2.2) (by decide)) (fun h => absurd
    ((congrArg Market.magic hm16Eq).symm.trans h.2.2) (by decide)) (Or.inr rfl) hOP15) hm16 hfW16 hfL16 hm16Eq hfW150Eq
    hfW15Rest hfL160 (fun j hj hne => (hfL16Rest j hj hne).trans (hfL15Rest j hj hne)) noSat_dec (fun h => absurd rfl
    h), ⟨d16, hd16, hd16O, hd16S.trans hd15S, hd16M⟩, ⟨m16, hm16, hm16O, hm16S.trans hm15S, hm16Eq⟩⟩⟩

/-- Full compiled `Core.dispatch` trace from clean `InitDex` genesis through Op 13 to `c17` (`U = 51`). -/
theorem wGenesis_to_c17 : ∃ c1 c17 log17, InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧ DebtChainTrace wW log17 c1
    c17 ∧ (∀ r ∈ log17, AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log17 wMkt = 51 ∧ ReadyResolve c17 := by
  obtain ⟨c1, c16, _, hInit, hTr16, hNo16Pre, hU16, ⟨hDb16, ⟨fW15, hfW16, hfW15O, hfW15S, hfW15HEq, hfW150Eq, _⟩,
    hNo16, ⟨d16, hd16, hd16O, hd16S, hd16M⟩, ⟨m16, hm16, hm16O, hm16S, hm16Eq⟩⟩⟩ := wGenesis_to_c16
  have hB17 := wBounds hDb16 (metas := op17Metas wDex wMkt wPflW) (sg := []) (ix := clearDeadIx) (by decide) (by
    decide) (by decide)
  obtain ⟨t17, _, hDisp17, ⟨d17, m17, fW17, hd17, hm17, hfW17, hd17O, hm17O, _, hd17S, hm17S, hfW17S, hd17R, hm17R, _,
      _, _, _⟩, hFr17⟩ := op13_clearDeadLeg_winddown_nonlosing c16 wPid wDex wMkt wPflW d16 m16 fW15 hB17 (by decide)
    hd16 hm16 hfW16 ⟨hd16O, hm16O, hfW15O⟩ ⟨hd16S, hm16S, hfW15S⟩ ⟨hd16M, hm16Eq ▸ rfl, hfW15HEq ▸ rfl⟩ ⟨hm16Eq ▸
    rfl, hfW15HEq ▸ rfl⟩ (hm16Eq ▸ rfl) 0 (by decide) (fun _ hj => absurd hj (Nat.not_lt_zero _)) ⟨hfW150Eq ▸ by
    decide, hm16Eq ▸ hfW150Eq ▸ rfl, hfW150Eq ▸ rfl, hfW150Eq ▸ by decide, hfW150Eq ▸ by decide⟩ (hm16Eq ▸ hfW150Eq ▸
    by decide) (hm16Eq ▸ hfW150Eq ▸ by decide) (hm16Eq ▸ by decide) (hm16Eq ▸ hfW15HEq ▸ hfW150Eq ▸ by decide)
    (hfW15HEq ▸ hfW150Eq ▸ by decide) (hfW15HEq ▸ by decide)
  let c17 := commitTx c16 (op17Metas wDex wMkt wPflW) [] t17
  refine ⟨c1, c17, _, hInit, DebtChainTrace.step hTr16 rfl rfl (wLiveStep (o := .clearDeadLeg) hB17 (by decide) rfl (by
    decide) (fun h => by cases h) hDisp17), (fun r hr => (List.mem_append.mp hr).elim (hNo16Pre r) (fun h =>
    (List.mem_singleton.mp h) ▸ hNo16)), (by
      rw [traceUncoveredDebt_snoc, hU16, recUncoveredDebt_slot0 (metas := op17Metas wDex wMkt wPflW) (ix :=
        clearDeadIx) rfl rfl hm16 hfW16 hm16Eq hfW15HEq hfW150Eq (Or.inr rfl) (by decide) rfl rfl (post := c17),
        legUncoveredDebt, AbstractResolveDebtBase.legLossNat, ite_eq_left (by decide)]
      rfl), ⟨npb_upd3 hDb16 hd17 hm17 hfW17 hFr17 (hd17S ▸ hd16S ▸ by decide) (hm17S ▸ hm16S ▸ by decide) (hfW17S ▸
    hfW15S ▸ by decide), ⟨d17, hd17, hd17O, hd17S.trans hd16S, hd17R ▸ hd16M⟩, ⟨m17, hm17, hm17O, hm17S.trans hm16S,
    hm17R ▸ hm16Eq ▸ hfW150Eq ▸ by decide⟩⟩⟩

/-- 2-step `InsPoolTrace` matching our compiled trace (`fronting 771` then `repay 720`). -/
theorem wInsPool_trace : InsPoolTrace 5000 (2000, 0, 2000, false) (1949, 51, 2000, false) :=
  InsPoolTrace.trans (InsPoolTrace.single (InsPoolStep.fronting 2000 0 2000 771 (by decide) (by decide)))
    (InsPoolTrace.single (InsPoolStep.repay 1229 771 2000 720 false (by decide)))

private abbrev wResMetas : List TxAccMeta := AbstractWindDownAndLiveness.resolveMetas wDex wMkt
private abbrev wResIx : ByteArray := AbstractWindDownAndLiveness.resolveIx

/-- Closed compiled witness from `InitDex` genesis through Op 16 `ResolveMarket` (`U = 51`). -/
theorem concrete_genesis_resolve_debt_witness : ∃ (c1 c17 : AccountDb) (log : List DebtStepRec) (t : SvmState)
    (b : Lifecycle.ResolveMarketAccs.Bundle c17 wResMetas [] wResIx wPid) (m : ChainAcct) (mid : SvmState), CleanGenesis
    wW wC0 wMint wPayer ∧ InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧ DebtChainTrace wW log c1 c17 ∧ Core.dispatch
    ACC_MEM_LO (serializeTx c17 wResMetas [] wResIx wPid) = .ok () t ∧ b.mktKey = wMkt ∧ c17.accts wMkt = some m ∧
    (mktOf m).insFronted.toNat = 51 ∧ traceUncoveredDebt log wMkt = 51 ∧ traceSatDebt log wMkt = 0 ∧
    (mktOf m).insFronted.toNat ≤ traceUncoveredDebt log wMkt ∧ (Market.read t b.mktData).resolvedNum = 0 ∧
    (Market.read t b.mktData).insFronted = 0 ∧ (Market.read mid b.mktData).insurance.toNat = 1949 ∧ (Market.read mid
    b.mktData).insurance.toNat ≤ (Market.read t b.mktData).insurance.toNat ∧ proratedClaimPayout 2000 2000 2000 2000
    2000 ≤ proratedClaimPayout 2000 (Market.read t b.mktData).insurance.toNat 2000 2000 2000 + TypedAdlSafety.ceilDivN
    (2000 * traceUncoveredDebt log wMkt) 2000 := by
  obtain ⟨c1, c17, log, hInit, hTr, hNoSat, hU51, ⟨hDb17, ⟨d17, hd17, hd17O, hd17S, hd17M⟩, ⟨m17, hm17, hm17O, hm17S,
    hm17R⟩⟩⟩ := wGenesis_to_c17
  have hB18 : AgaveTxBounds c17 wResMetas [] wResIx := wBounds hDb17 (by decide) (by decide) (by decide)
  obtain ⟨t, hDisp, _⟩ := op16_resolveMarket_zero_pool_dispatch c17 wPid wDex wMkt d17 m17 (by decide) hd17 hm17 hd17O
    hm17O hd17S hm17S hd17M (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl)
    (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) hB18
  have hParse := (serializeTx_valid_input_of_bounds c17 wResMetas [] wResIx wPid hB18).parseIxOnly_valid
  have hLen := (by decide : 1 ≤ (UInt64.ofNat wResIx.size).toNat)
  have hOp := by simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, show byteArrayRead wResIx 0 = 16 from rfl]
    using ChainLiveness.serializeTx_ix_readU8 c17 wResMetas [] wResIx wPid hB18 0 (by decide)
  obtain ⟨b, d, m, mid, _, hmB, _, hPos, hNoSatRes, _, _, _⟩ :=
    genesis_dispatch_resolveMarket_fronted_le_trace_debt wW wC0_cleanGenesis hInit hTr hB18 hParse hLen hOp hDisp
  obtain rfl := Option.some.inj (hm17.symm.trans hmB)
  have hm17W : mktOf m17 = wMkt17 := hm17R
  have hFr51 : (mktOf m17).insFronted.toNat = 51 := hm17W ▸ rfl
  obtain ⟨b2, m2, mid2, hm2, _, hInsMid2, hInsLe2, hFr02, _, _, _, hNoSatPool⟩ :=
    genesis_resolve_insLp_queued_payout_loss_bound wW wC0_cleanGenesis hInit hTr hB18 hParse hLen hOp hDisp (cap :=
      5000) (I0 := 2000) (F0 := 0) (S0 := 2000) (S_pre := 2000) (burn := 2000) (xCap := 2000) (p := 2000) (by decide)
      (fun _ _ hm' => (Option.some.inj (hm17.symm.trans hm')) ▸ (hm17W ▸ rfl : 1949 = (mktOf m17).insurance.toNat) ▸
        hFr51.symm ▸ wInsPool_trace) (fun _ _ hm' => Or.inr ((Option.some.inj (hm17.symm.trans hm')) ▸ hm17W ▸ rfl))
  obtain rfl := Option.some.inj (hm17.symm.trans hm2)
  refine ⟨c1, c17, log, t, b2, m17, mid2, wC0_cleanGenesis, hInit, hTr, hDisp, rfl, hm17, hFr51, hU51,
    (genesis_debtChainTrace_establishes_marketDebtHistory wW wC0_cleanGenesis hInit hTr).2.2 hNoSat wMkt |>.1,
    (hNoSatRes hNoSat).1, (hPos (by omega)).2, hFr02, (congrArg UInt64.toNat hInsMid2).trans (hm17W ▸ rfl), hInsLe2,
    (hNoSatPool hNoSat).2.1⟩

end Percolator.Verify.AbstractResolveDebtWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitness."
