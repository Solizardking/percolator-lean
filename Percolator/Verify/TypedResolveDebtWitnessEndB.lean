import Percolator.Verify.TypedResolveDebtWitnessEndA
/-! Chain-level Mode 0 bankruptcy liquidation with positive capital/lock repayment. -/
namespace Percolator.Verify.TypedResolveDebtWitnessEndB
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegMode1 Percolator.Verify.TypedLiqMultiLegComplete
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedResolveDebtWitnessEndA
private theorem slotHdrSpan {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt) (j : Fin n) {off w : UInt64}
    (hw : off.toNat + w.toNat ≤ 88) : SpanValid (b.slotPtr j.val + off) w := by
  have hf := (facts j).fits
  have ha := (facts j).above
  have hnw : (b.slotPtr j.val + off).toNat = (b.slotPtr j.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩
/-- Chain-level Mode 0 bankruptcy liquidation with positive capital/locked-MM repayment. -/
theorem op12_liquidate_mode0_repay_constructive (c : Chain)
    (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (h : Mode0RepayConds c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey)
    (hBufLeSf : (Market.readBytes h.m.data).buffer.toNat ≤
      (UInt64.ofNat (legLossNat (portfolioLayout.readSlotBytes h.f.data h.i.toNat) (Market.readBytes h.m.data) -
        ((portfolioLayout.readSlotBytes h.f.data h.i.toNat).posPnl.toNat +
          (PortfolioHeader.readBytes h.f.data).capital.toNat +
          (portfolioLayout.readSlotBytes h.f.data h.i.toNat).lockedMm.toNat))).toNat) :
    let D := Dex.readBytes h.d.data
    let M := Market.readBytes h.m.data
    let H := PortfolioHeader.readBytes h.f.data
    let L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    let sf := UInt64.ofNat (legLossNat L M - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat))
    let chg := minU sf M.buffer
    let capDeb := H.capital + L.lockedMm
    let mSettled := lossMkt M L.posPnl chg capDeb true
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] liqMode0Ix pid) =
        .ok () t ∧
      let post := commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = h.d.data.size ∧ m'.data.size = h.m.data.size ∧ f'.data.size = h.f.data.size ∧
        Dex.readBytes d'.data = lossDex D M chg capDeb ∧
        Market.readBytes m'.data = { closeWdM mSettled L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                   totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
                   capital := 0
                   totalLockedMm := H.totalLockedMm - L.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data h.i.toNat = zeroLeg ∧
        (∀ j, j < 8 → j ≠ h.i.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes h.f.data j)) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → post.accts k = c.accts k := by
  dsimp only
  let metas := liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []
  let b : TxSlotBundle c metas [] liqMode0Ix pid 7 := mkCanonBundle (k := 7) h.bounds
    (by simp only [metas, liqMetas_length, List.length_nil, Nat.add_zero, Nat.le_refl])
  have keys : (metas.map TxAccMeta.key).Nodup := h.keys
  have nd (j : Fin 7) : b.nonDup j = true := by
    simp only [b, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ [] keys j.val j.isLt
  have ad := slot_acct b (i := 0) h.hd
  have am := slot_acct b (i := 1) h.hm
  have af := slot_acct b (i := 2) h.hf
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [ad, h.size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [am, h.size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by simp only [af, h.size.2.2, Nat.le_refl]
  have facts (j : Fin 7) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have key (j : Fin 7) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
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
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) h.i) _ _ _ _ from ⟨rd, rm, rh, leg h.i h.idx, MemStackOr.refl _ _⟩).stackOnly
      (pf.leg h.idx) clockFrame
  have clean := Ctx.mk ctx.rd ctx.rm ctx.rh ctx.rl (MemStackOr.refl clk _)
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)
  have wr (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) : metaIsWritable metas (b.key j) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
    match j with
    | 0 | 1 | 2 | 3 | 5 => rfl
    | 4 | 6 => exact absurd hj (by decide)
  have mkey : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
    have stable := clockFrame.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)
    rw [u64_add_0] at stable
    exact stable.trans (key 1)
  have wall012 {x : Ptr} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) h.i) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    mode0_wall_slots b nd pf ds ms fs h.idx hx
  have hZeroClk (j : Nat) (hj : j < 8) (hne : j ≠ h.i.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = zeroLeg := by
    have hj64 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    rw [legs _ hj64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact h.otherZero j hj hne
  have hCoherent : PortfolioMarginCoherent clk (b.dataPtr 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (PortfolioHeader.read clk (b.dataPtr 2)).totalLockedMm.toNat =
        ((List.range 8).map fun j => (Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).lockedMm.toNat).sum
      rw [clean.rh, single_slot_sum Leg.lockedMm rfl h.idx hZeroClk, clean.rl]
      exact congrArg UInt64.toNat h.singleLock
    · show (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat =
        ((List.range 8).map fun j => (Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).cachedMm.toNat).sum
      rw [clean.rh, single_slot_sum Leg.cachedMm rfl h.idx hZeroClk, clean.rl]
      exact congrArg UInt64.toNat h.singleMm
    · show (PortfolioHeader.read clk (b.dataPtr 2)).totalIm.toNat =
        ((List.range 8).map fun j => (Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).cachedIm.toNat).sum
      rw [clean.rh, single_slot_sum Leg.cachedIm rfl h.idx hZeroClk, clean.rl]
      exact congrArg UInt64.toNat h.singleIm
    · intro j hj
      dsimp only
      intro hInact
      by_cases hji : j = h.i
      · subst hji
        rw [clean.rl] at hInact
        rcases hInact with hA | hS | hR
        · exact absurd hA h.activeLeg
        · rcases h.openLeg with e | e
          all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT] at hS
        · exact absurd (congrArg UInt64.toNat hR) (Nat.ne_of_gt h.risk)
      · have hne : j.toNat ≠ h.i.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        have hEq : Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg := by
          rw [legs j hj]
          exact h.otherZero j.toNat hj hne
        rw [hEq]
        exact ⟨rfl, rfl, rfl⟩
  let h0 : TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b, pid := b.progIdPtr
    sIn := clk, nAcc := 7, trailStart := 0
    D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data
    H := PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    i := h.i, slot := c.slot, frame := pf, idx := h.idx, reads := clean
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, metas, liqMetas_length, List.length_nil,
          Nat.add_zero, show UInt64.ofNat 7 = 7 from rfl] using b.validInput.numAccsEq)
    mode := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b nd (fun j hj => wr j (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      omega)) h.hd h.hm h.hf h.owner h.size h.magic
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans (h.linked.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans (h.linked.2.trans (key 0).symm), rfl⟩
    vaultMint := mode0_bundle_vault b nd rd h.vault.1 h.vault.2.1 h.vault.2.2
      ((slot_acct b (i := 4) h.hmint) ▸ h.mintOwner) ((slot_acct b (i := 5) h.hv) ▸ h.vaultOwner)
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
        ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans
      (congrArg (fun x => SvmStep.ok x b.sPre) h.activeMarket)
    clock := clock
    oracle := by
      unfold checkOracleFresh
      exact bind_step (fieldRun Market.lastOracleSlot clean.rm)
        (bind_step (fieldRun Market.maxStaleness clean.rm) (guard (decide_eq_true h.fresh)))
    scan := find_leg_from_slots h.idx legs h.first ⟨h.activeLeg, h.target.1⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans mkey.symm), rfl⟩
    trailRun := fun _ _ => rfl
    pubkeys := fun u hu => by
      have writesU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
        MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
      have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writesU (nd 1))
      have prog := bundle_progId_stable b writesU (nd 1)
      rw [am] at hdr
      exact ⟨hdr.2.1.trans (h.owner.2.1.trans prog.symm),
        hdr.2.2.1.trans (by rw [h.size.2.1, UInt64.ofNat_toNat]), hdr.1.trans h.target.2.symm⟩
    nonzero := by
      have ha : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := (facts 1).above
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      intro e
      rw [e] at ha
      omega
    mktHdr := fun x hx hwl => by
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact TypedLiqMultiLegMode1.dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2])
          (off := ABI.accKeyOffset) (w := 32) (by decide) hk1 (wall012 hwl)
      · exact TypedLiqMultiLegMode1.dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2])
          (off := ABI.accOwnerOffset) (w := 32) (by decide) ho1 (wall012 hwl)
      · exact TypedLiqMultiLegMode1.dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2])
          (off := ABI.accDataLenOffset) (w := 8) (by decide) hl1 (wall012 hwl)
      · exact TypedLiqMultiLegMode1.dirty_disj_progId b (nd 0) (dirty := [0, 1, 2]) hp (wall012 hwl)
    mktHdrValid := ⟨slotHdrSpan b facts 1 (off := ABI.accKeyOffset) (w := 32) (by decide),
      slotHdrSpan b facts 1 (off := ABI.accOwnerOffset) (w := 32) (by decide),
      slotHdrSpan b facts 1 (off := ABI.accDataLenOffset) (w := 8) (by decide),
      ⟨by
        have ha := (facts 0).above
        have hds := (b.disj_stack (nd 0)).1
        have hdp := b.disj_progId (nd 0)
        omega, (b.disj_progId (nd 0)).2⟩⟩
    activeMarket := h.activeMarket, magic := h.magic.2.1, fresh := h.fresh
    activeLeg := h.activeLeg, openLeg := h.openLeg, risk := h.risk, liveOi := h.liveOi
    coherent := hCoherent, cachedPositive := h.cachedPos, shortfall := h.shortfall
    fits := h.fits, totPnl := h.totPnl, capDex := h.capDex, bufDex := h.bufDex
    insMktFit := h.insMktFit, insDexFit := h.insDexFit, realMktFit := h.realMktFit, resDexFit := h.resDexFit
    feeLe := h.feeLe, rawFits := h.rawFits, balOi := h.balOi, oiLongLe := h.oiLongLe
    oiShortLe := h.oiShortLe, count := h.count, mm := h.mm, im := h.im
    siblings := fun j hj hne hAct => by
      exfalso
      have hneN : j.toNat ≠ h.i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
      have hZ : Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg := by
        rw [legs j hj]
        exact h.otherZero j.toNat hj hneN
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).active ≠ 0 at hAct
      rw [hZ] at hAct
      exact hAct rfl
    parse := parseIxOnly_ok b
    ixLen := by
      change 1 ≤ (10 : Nat)
      decide
    opcode := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        show byteArrayRead liqMode0Ix 0 = 12 from rfl] using readIxByte b 0 (by decide) }
  obtain ⟨t, _, dispatch, post, wall⟩ := multiLeg_mode0_constructive_framed h0
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (wall.weaken fun _ hx => wall012 hx)
  have read (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [0, 1, 2]) writes ⟨nd j, wr j hj⟩
  have fr (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes
      ((commitTx c metas [] t).acctOrEmpty (b.key 2)).data j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read 2 (by decide)) fs (by decide) hj).symm
  have untouched (k : Pubkey) (hd : k ≠ dexKey) (hm : k ≠ mktKey) (hf : k ≠ pflKey) :
      (commitTx c metas [] t).accts k = c.accts k := by
    apply b.commitTx_untouched_of_memStackOr rfl
      (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e | e
      · exact hd (by simpa only [show j = 0 from Fin.ext e] using! eq.symm)
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
    · intro absent
      have nq : liqTokKey ≠ k := fun e =>
        Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans absent))
      have nv : vaultKey ≠ k := fun e =>
        Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans absent))
      simp [metas, liqMetas, metaIsWritable, beq_false_of_ne hd.symm, beq_false_of_ne hm.symm,
        beq_false_of_ne hf.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have hToWd : decide ((Market.readBytes h.m.data).buffer.toNat ≤
      (UInt64.ofNat (legLossNat (portfolioLayout.readSlotBytes h.f.data h.i.toNat) (Market.readBytes h.m.data) -
        ((portfolioLayout.readSlotBytes h.f.data h.i.toNat).posPnl.toNat +
          (PortfolioHeader.readBytes h.f.data).capital.toNat +
          (portfolioLayout.readSlotBytes h.f.data h.i.toNat).lockedMm.toNat))).toNat) = true :=
    decide_eq_true hBufLeSf
  refine ⟨t, dispatch, ⟨_, _, _, (read 0 (by decide)).lookup, (read 1 (by decide)).lookup,
    (read 2 (by decide)).lookup, by rw [(read 0 (by decide)).owner_eq, ad, h.owner.1],
    by rw [(read 1 (by decide)).owner_eq, am, h.owner.2.1],
    by rw [(read 2 (by decide)).owner_eq, af, h.owner.2.2],
    by rw [(read 0 (by decide)).data_eq, readByteArray_size, ad],
    by rw [(read 1 (by decide)).data_eq, readByteArray_size, am],
    by rw [(read 2 (by decide)).data_eq, readByteArray_size, af], ?_, ?_, ?_, ?_, ?_⟩, untouched⟩
  · exact ((read 0 (by decide)).readStruct (svm_codec Dex) ds).trans post.2.2.2.1
  · obtain ⟨_, hMPost⟩ := post.2.2.2.2.1
    simpa only [h0, hToWd, ↓reduceIte] using ((read 1 (by decide)).readStruct (svm_codec Market) ms).trans hMPost
  · exact ((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans post.2.2.2.2.2.1
  · have tSlot := fr h.i.toNat h.idx
    rw [UInt64.ofNat_toNat] at tSlot
    exact tSlot.trans post.2.2.2.2.2.2.2.1
  · intro j hj hne
    have hj64 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hne64 : UInt64.ofNat j ≠ h.i := fun e => by
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      exact hne this
    have hSib : Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) =
        Leg.read clk (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
      post.2.2.2.2.2.2.2.2.2 (UInt64.ofNat j) hj64 hne64
    rw [fr j hj, hSib, legs _ hj64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
#print axioms op12_liquidate_mode0_repay_constructive
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessEndB."
end Percolator.Verify.TypedResolveDebtWitnessEndB
