import Percolator.Verify.AbstractLiqMultiMode1D
namespace Percolator.Verify.AbstractLiqMultiMode1E
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMultiExistsA
  AbstractLiqMultiExistsB AbstractLiqMultiExistsJ AbstractLiqMultiExistsK LeanSVM.Verify.ChainLiveness LeanSVM.Input
  LeanSVM.Verify.WireAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMode1ChainA
  AbstractLiqMultiMode1C AbstractLiqMultiMode1D
open LeanSVM.Verify.FrameAuto (slotSize)
attribute [local irreducible] serializeTx
/-- Construct `TwoLegMode1Core` once for any 10-account two-leg Mode-1 fixture. -/
noncomputable def mkTwoLegMode1Core {c : Chain} {metas : List TxAccMeta} {koKey pid : Pubkey}
    (S : LocalTxSetup c metas [koKey] liqMode1Ix pid) (hml : metas.length = 10) (hSlot : c.slot = slot)
    {D : Dex} {M0 M1 : Market} {H HK : PortfolioHeader} {L0 L1 : Leg}
    {dexAcct m0Acct pflAcct kpAcct m1Acct : ChainAcct}
    (hd : c.accts (S.slots.key ⟨0, by omega⟩) = some dexAcct) (hm : c.accts (S.slots.key ⟨1, by omega⟩) = some m0Acct)
    (hf : c.accts (S.slots.key ⟨2, by omega⟩) = some pflAcct) (hkp : c.accts (S.slots.key ⟨7, by omega⟩) = some kpAcct)
    (hm1 : c.accts (S.slots.key ⟨9, by omega⟩) = some m1Acct) (hKoKey : S.slots.key ⟨8, by omega⟩ = koKey)
    (hWr : ∀ j : Fin metas.length, j.val ∈ [0, 1, 2, 3, 5, 7] → (metas[j.val]'j.isLt).isWritable = true)
    (hOwn : dexAcct.owner = pid ∧ m0Acct.owner = pid ∧ pflAcct.owner = pid ∧ kpAcct.owner = pid ∧ m1Acct.owner = pid)
    (hSz : dexAcct.data.size = Dex.size.toNat ∧ m0Acct.data.size = Market.size.toNat ∧
      pflAcct.data.size = portfolioLayout.totalSize.toNat ∧ kpAcct.data.size = portfolioLayout.totalSize.toNat ∧
      m1Acct.data.size = Market.size.toNat)
    (hRdD : Dex.readBytes dexAcct.data = D) (hRdM0 : Market.readBytes m0Acct.data = M0)
    (hRdM1 : Market.readBytes m1Acct.data = M1) (hRdH : PortfolioHeader.readBytes pflAcct.data = H)
    (hRdHK : PortfolioHeader.readBytes kpAcct.data = HK) (hRdL0 : portfolioLayout.readSlotBytes pflAcct.data 0 = L0)
    (hRdL1 : portfolioLayout.readSlotBytes pflAcct.data 1 = L1)
    (hRdLZ : ∀ j : Nat, j < 8 → 2 ≤ j → portfolioLayout.readSlotBytes pflAcct.data j = zeroLeg)
    (hRdKZ : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes kpAcct.data j = zeroLeg)
    (hMagic : byteArrayReadU32 dexAcct.data 0 = MAGIC_DEX ∧ byteArrayReadU32 m0Acct.data 0 = MAGIC_MARKET ∧
      byteArrayReadU32 pflAcct.data 0 = MAGIC_PORTFOLIO ∧ byteArrayReadU32 kpAcct.data 0 = MAGIC_PORTFOLIO)
    (hVault : D.quoteMint = S.slots.key ⟨4, by omega⟩ ∧ D.vaultPda = S.slots.key ⟨5, by omega⟩ ∧
      S.slots.key ⟨6, by omega⟩ = splTokenProgId ∧
      (S.slots.acct ⟨4, by omega⟩).owner = S.slots.key ⟨6, by omega⟩ ∧
      (S.slots.acct ⟨5, by omega⟩).owner = S.slots.key ⟨6, by omega⟩)
    (hLinks : M0.dex = S.slots.key ⟨0, by omega⟩ ∧ H.dex = S.slots.key ⟨0, by omega⟩ ∧
      HK.dex = S.slots.key ⟨0, by omega⟩ ∧ HK.owner = S.slots.key ⟨8, by omega⟩ ∧
      L0.market = S.slots.key ⟨1, by omega⟩ ∧ L1.market = S.slots.key ⟨9, by omega⟩)
    (hM0Facts : M0.status = STATUS_ACTIVE ∧ M0.lastOracleSlot.toNat ≤ slot.toNat ∧
      slot.toNat - M0.lastOracleSlot.toNat ≤ M0.maxStaleness.toNat ∧ L0.active ≠ 0 ∧ L0.marketId = M0.marketId)
    (hCohFacts : H.totalLockedMm.toNat = L0.lockedMm.toNat + L1.lockedMm.toNat ∧
      H.totalMm.toNat = L0.cachedMm.toNat + L1.cachedMm.toNat ∧
      H.totalIm.toNat = L0.cachedIm.toNat + L1.cachedIm.toNat ∧
      ¬ (L0.active = 0 ∨ L0.side = SIDE_FLAT ∨ L0.rawBasis = 0) ∧
      ¬ (L1.active = 0 ∨ L1.side = SIDE_FLAT ∨ L1.rawBasis = 0) ∧
      H.capital.toNat + H.totalLockedMm.toNat + L0.posPnl.toNat + L1.posPnl.toNat < H.totalMm.toNat ∧
      legIsOpen L0 = true ∧ legIsOpen L1 = true)
    (hSibFacts : L1.side ≠ SIDE_FLAT ∧ M1.magic = MAGIC_MARKET ∧ L1.bankruptMark = 0 ∧
      (if slot ≥ M1.lastOracleSlot then slot - M1.lastOracleSlot else 0) ≤ M1.maxStaleness ∧
      L1.lastRefreshSlot = slot ∧ L1.entryK = TypedGeneralLiveness.kSideOf L1 M1 ∧
      L1.postOracle = (if M1.lastOracleSlot == slot then 1 else 0) ∧ 0 < L1.rawBasis.toNat ∧
      L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps ∧ L1.cachedIm.toNat = newMarginNat L1 M1 M1.imBps ∧
      SyncFits L1 M1 H) :
    TwoLegMode1Core S hml slot D M0 M1 H HK L0 L1 := by
  let b := S.slots
  let b7 : TxSlotBundle c metas [koKey] liqMode1Ix pid 7 := mkCanonBundle (k := 7) S.bounds (by omega)
  have nd : ∀ j : Fin metas.length, b.nonDup j = true := S.nonDup
  have ndI (k : Nat) (hk : k < metas.length := by omega) : b.nonDup ⟨k, hk⟩ = true := nd ⟨k, hk⟩
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ [koKey] S.keys j.val (by omega)
  have am := slot_acct b (i := ⟨1, by omega⟩) hm
  have am1 := slot_acct b (i := ⟨9, by omega⟩) hm1
  have ds := bundle_slot_sz b (j := ⟨0, by omega⟩) hd hSz.1
  have ms := bundle_slot_sz b (j := ⟨1, by omega⟩) hm hSz.2.1
  have fs := bundle_slot_sz b (j := ⟨2, by omega⟩) hf hSz.2.2.1
  have ks := bundle_slot_sz b (j := ⟨7, by omega⟩) hkp hSz.2.2.2.1
  have ms1 := bundle_slot_sz b (j := ⟨9, by omega⟩) hm1 hSz.2.2.2.2
  have fs' : PflOff.size.toNat ≤ (b.acct ⟨7, by omega⟩).data.size := portfolioLayout_totalSize ▸ ks
  have fs2 : PflOff.size.toNat ≤ (b.acct ⟨2, by omega⟩).data.size := portfolioLayout_totalSize ▸ fs
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    mode0_bundle_frame b7 nd7 (bundle_slot_sz b7 (j := 0) hd hSz.1)
      (bundle_slot_sz b7 (j := 1) hm hSz.2.1) (bundle_slot_sz b7 (j := 2) hf hSz.2.2.1)
  have facts (j : Fin metas.length) := S.facts j.val j.isLt
  have disjD (i j : Nat) (hne : i ≠ j) {wi wj : UInt64} {hi : i < metas.length} {hj : j < metas.length}
      (swi : wi.toNat ≤ (b.acct ⟨i, hi⟩).data.size) (swj : wj.toNat ≤ (b.acct ⟨j, hj⟩).data.size) :
      spansDisjoint (b.dataPtr i) wi (b.dataPtr j) wj :=
    b.lift_disj_data (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne hne) (ndI i) (ndI j) swi swj
  have pfK : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) :=
    ⟨pf.vd, pf.vm, (facts ⟨7, by omega⟩).spanValid fs', pf.dm,
      disjD 0 7 (by decide) (hi := by omega) (hj := by omega) ds fs',
      disjD 1 7 (by decide) (hi := by omega) (hj := by omega) ms fs'⟩
  have qf : AbstractTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) :=
    ⟨pf, pfK, disjD 2 7 (by decide) (hi := by omega) (hj := by omega) fs2 fs'⟩
  have rd := bundle_readStruct facts (svm_codec Dex) (j := ⟨0, by omega⟩) hd ds hRdD
  have rm := bundle_readStruct facts (svm_codec Market) (j := ⟨1, by omega⟩) hm ms hRdM0
  have rh := bundle_readStruct facts portfolioLayout.hdr (j := ⟨2, by omega⟩) hf (Nat.le_trans (by decide) fs) hRdH
  have rk := bundle_readStruct facts portfolioLayout.hdr (j := ⟨7, by omega⟩) hkp (Nat.le_trans (by decide) ks) hRdHK
  have rm1 := bundle_readStruct facts (svm_codec Market) (j := ⟨9, by omega⟩) hm1 ms1 hRdM1
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes pflAcct.data j.toNat := bundle_readLeg b (ndI 2) hf fs hj
  have legPreK (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes kpAcct.data j.toNat := bundle_readLeg b (ndI 7) hkp ks hj
  let clkRes := clock_sample b
  let clk := Classical.choose clkRes
  have hClkAll := Classical.choose_spec clkRes
  have clock : Core.Kernels.getClockSlot b.sPre = .ok slot clk := hSlot ▸ hClkAll.1
  have clockFrame : MemStackOr b.sPre clk (fun _ => False) := hClkAll.2.1
  have spClk : clk.stackSp = STACK_MEM_HI - 40 := hClkAll.2.2
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes pflAcct.data j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have legsK (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 7) j) = zeroLeg :=
    ((leg_read_of_frame pfK.vp hj clockFrame).trans (legPreK j hj)).trans (hRdKZ j.toNat hj)
  have ctx := bundle_ctx_clk (pf.leg (by decide)) clockFrame rd rm rh ((legPre 0 (by decide)).trans hRdL0)
  have kctx := bundle_ctx_clk (pfK.leg (by decide)) clockFrame rd rm rk
    ((legPreK 0 (by decide)).trans (hRdKZ 0 (by decide)))
  have leg0Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 0) = L0 := ctx.rl
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = L1 := (legs 1 (by decide)).trans hRdL1
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg := (legs j hj).trans (hRdLZ j.toNat hj h2)
  have hSz9 : (b.acct ⟨9, by omega⟩).data.size = Market.size.toNat := am1 ▸ hSz.2.2.2.2
  have spM1 : SpanValid (b.dataPtr 9) Market.size := (facts ⟨9, by omega⟩).dataSpan.mono (by
    change Market.size.toNat ≤ (UInt64.ofNat (b.acct ⟨9, by omega⟩).data.size).toNat
    rw [hSz9, show Market.size.toNat = 464 from rfl]
    decide)
  have mkt1Clk : Market.read clk (b.dataPtr 9) = M1 :=
    (Market.read_eq_of_memStackOr spM1 clockFrame (by simp)).trans rm1
  have wr (j : Fin metas.length) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) : metaIsWritable metas (b.key j) = true :=
    ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen) (hWr j hj)
  have wr7 (j : Fin 7) (hj : j.val < 3) : metaIsWritable metas (b7.key j) = true :=
    wr ⟨j.val, by omega⟩ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have key (k : Nat) (hk : k < metas.length := by omega) := b.lift_read_keyPtr (i := ⟨k, hk⟩) (ndI k)
  have wallSlots : ∀ x, AbstractTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (b.dataPtr 7) x → b.inDirtyDataSlots [0, 1, 2, 7] x := fun x hx => by
    have mk (k : Fin metas.length) (hm : k.val ∈ [0, 1, 2, 7]) {w : UInt64} (hw : w.toNat ≤ (b.acct k).data.size)
        (hin : inSpan (b.dataPtr k.val) w x) : b.inDirtyDataSlots [0, 1, 2, 7] x :=
      ⟨k, hm, nd k, hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_trans hw (Nat.le_add_right ..)) _)⟩
    rcases hx with hx | hx | hx | hx
    · exact mk ⟨0, by omega⟩ (by simp) ds hx
    · exact mk ⟨1, by omega⟩ (by simp) ms hx
    · exact mk ⟨2, by omega⟩ (by simp) fs2 hx
    · exact mk ⟨7, by omega⟩ (by simp) fs' hx
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x → b.inDirtyDataSlots [0, 1, 2] x :=
    fun hx => op17Wall_sub_dirty012 b (by omega) (ndI 0) (ndI 1) (ndI 2) pf ds ms fs hx
  have lift {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
  have hdrI (j : Fin metas.length) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0)
      (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :=
    b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots (lift hu) (nd j))
  have hcoh : PortfolioMarginCoherent clk (b.dataPtr 2) :=
    portfolioMarginCoherent_two ctx.rh leg0Eq leg1Eq legZ hCohFacts.1 hCohFacts.2.1 hCohFacts.2.2.1
      hCohFacts.2.2.2.1 hCohFacts.2.2.2.2.1
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, legSum_two leg0Eq leg1Eq legZ (fun L => L.posPnl.toNat)]
    have := hCohFacts.2.2.2.2.2.1
    change _ + _ + (L0.posPnl.toNat + L1.posPnl.toNat + 6 * 0) < _
    omega
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [legSum_two leg0Eq leg1Eq legZ (fun L => if legIsOpen L then 1 else 0),
      hCohFacts.2.2.2.2.2.2.1, hCohFacts.2.2.2.2.2.2.2]
    decide
  have hKeyNe91 : b.key ⟨9, by omega⟩ ≠ b.key ⟨1, by omega⟩ :=
    b.key_ne (i := ⟨9, by omega⟩) (j := ⟨1, by omega⟩) (by simp) (ndI 9) (ndI 1)
  have hsib := twoLeg_siblingMarketAt b nd facts ⟨9, by omega⟩ (by simp) (by omega) (slot := slot)
    pf clockFrame wall012 ctx.rd ctx.rh leg1Eq legZ mkt1Clk ms1 hSz9 (am1.symm ▸ hOwn.2.2.2.2)
    hLinks.2.2.2.2.2 hKeyNe91 hSibFacts.1 hSibFacts.2.1 hSibFacts.2.2.1 hSibFacts.2.2.2.1 hSibFacts.2.2.2.2.1
    hSibFacts.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.2.1
    hSibFacts.2.2.2.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.2.2.2
  have hNum : b.sPre.readU64 ACC_MEM_LO = 10 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length, hml, show UInt64.ofNat 10 = 10 from rfl] using
      b.validInput.numAccsEq
  have hOp : b.sPre.readU8 (ixSlice b).ptr = 12 := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, show byteArrayRead liqMode1Ix 0 = 12 from rfl] using
      readIxByte b 0 (by decide)
  have disj7 : ∀ x, inSpan (b.dataPtr 7) PflOff.size x →
      ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x :=
    fun x hx hw => bundle_dirty_disj_data b (ndI 7) (dirty := [0, 1, 2]) (by simp) fs' hx (wall012 hw)
  exact {
    clk := clk, qf := qf, clock := clock, spClk := spClk, ctx := ctx, kctx := kctx
    leg1Eq := leg1Eq, legZ := legZ, legsK := legsK
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by omega) (fun j hj => ndI j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) hNum
    mode := congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b7 nd7 wr7 hd hm hf ⟨hOwn.1, hOwn.2.1, hOwn.2.2.1⟩
      ⟨hSz.1, hSz.2.1, hSz.2.2.1⟩ ⟨hMagic.1, hMagic.2.1, hMagic.2.2.1⟩
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans (hLinks.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans (hLinks.2.1.trans (key 0).symm), rfl⟩
    vaultMint := mode0_bundle_vault b7 nd7 rd hVault.1 hVault.2.1 hVault.2.2.1 hVault.2.2.2.1 hVault.2.2.2.2
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (i := ⟨3, by omega⟩) (j := ⟨5, by omega⟩) (by simp) (ndI 3) (ndI 5)
        ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := hM0Facts.1 ▸ fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))
    oracle := by
      unfold checkOracleFresh
      refine bind_step (fieldRun Market.lastOracleSlot ctx.rm)
        (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard ?_))
      have hge : slot ≥ M0.lastOracleSlot := UInt64.le_iff_toNat_le.mpr hM0Facts.2.1
      rw [ite_eq_left hge, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hge]
      exact hM0Facts.2.2.1
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs (fun j hj => absurd hj (Nat.not_lt_zero j))
      ⟨hRdL0.symm ▸ hM0Facts.2.2.2.1, hRdL0.symm ▸ hM0Facts.2.2.2.2⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market ctx.rl).trans
      (hLinks.2.2.2.2.1.trans ((hdrI ⟨1, by omega⟩ (MemStackOr.refl clk _)).1).symm), rfl⟩
    guards := fun t hW => twoLegMode1_guards S hml hkp hKoKey (wr ⟨7, by omega⟩ (by simp)) hOwn.2.2.2.1
      hSz.2.2.2.1 hRdHK hMagic.2.2.2 hLinks.2.2.1 hLinks.2.2.2.1 pfK kctx.rh disj7 hW (lift hW)
    pubkeys := fun t hW => by
      have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 7]) :=
        MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wallSlots _ hx)
      have hdr := b.slot_hdr_info_of_unchanged (ndI 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (ndI 1))
      rw [am] at hdr
      exact ⟨hdr.2.1.trans (hOwn.2.1.trans (bundle_progId_stable b writes (ndI 1)).symm),
        hdr.2.2.1.trans (by rw [hSz.2.1, UInt64.ofNat_toNat]), hdr.1.trans hLinks.2.2.2.2.1.symm⟩
    nonzero := fun e => by
      have ha := (facts ⟨1, by omega⟩).above
      rw [e] at ha
      exact absurd ha (by decide)
    keyValid := (facts ⟨1, by omega⟩).keySpan
    keyDisj := by
      simpa only [u64_add_0, TxSlotBundle.dataPtr] using spansDisjoint_symm
        (S.key_data_disjoint (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
          (off := 0) (w := PflOff.size) (Nat.le_trans fs' (Nat.le_add_right _ _)))
    mktHdr := fun _ hx hwl => by
      have hd1 (off w : UInt64) (hw : off.toNat + w.toNat ≤ 88) (hs : inSpan (b.slotPtr 1 + off) w _) :=
        bundle_dirty_disj_slotField b (ndI 1) (dirty := [0, 1, 2]) hw hs (wall012 hwl)
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact hd1 ABI.accKeyOffset 32 (by decide) hk1
      · exact hd1 ABI.accOwnerOffset 32 (by decide) ho1
      · exact hd1 ABI.accDataLenOffset 8 (by decide) hl1
      · exact bundle_dirty_disj_progId b (ndI 0) (dirty := [0, 1, 2]) hp (wall012 hwl)
    mktHdrValid :=
      let sf (off w : UInt64) (hw : off.toNat + w.toNat ≤ 88) :=
        slotHdrSpan b facts ⟨1, by omega⟩ (off := off) (w := w) hw
      ⟨sf ABI.accKeyOffset 32 (by decide), sf ABI.accOwnerOffset 32 (by decide), sf ABI.accDataLenOffset 8 (by decide),
        ⟨by
          have := (S.slots.disj_stack (ndI 0)).1
          have := (S.slots.disj_progId (ndI 0)).1
          omega, (S.slots.disj_progId (ndI 0)).2⟩⟩
    coherent := hcoh, equityBreach := hbreach, cnt := hcnt, siblings := hsib
    hkLegs := fun j hj => Or.inl (congrArg Leg.active (legsK j hj))
    parse := by simpa only [hml, show UInt64.ofNat 10 = 10 from rfl] using parseIxOnly_ok S.slots
    ixLen := S.ixLen.symm ▸ by decide
    opcode := hOp }
def mwDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0, quoteMint := mwMintKey,
    vaultPda := mwVaultKey, nextMarketId := 0, nextPortfolioId := 0, vaultBalance := 1120, totalCapital := 1100,
    totalInsurance := 0, totalResidual := 0, totalRewards := 0, totalBuffer := 20 }
end Percolator.Verify.AbstractLiqMultiMode1E
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1E."
