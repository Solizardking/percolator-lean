import Percolator.Verify.AbstractLiqMode1ChainA
namespace Percolator.Verify.AbstractLiqMode1ChainB
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator
  Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1ExistsA Percolator.Verify.AbstractLiqMode1ExistsB
  Percolator.Verify.AbstractLiqMode1ExistsC Percolator.Verify.TypedLiqChainCommit LeanSVM.Verify.TxBuilderAuto
  LeanSVM.Verify.TxCommitFrame Percolator.Verify.AbstractGovernanceSpecs LeanSVM.Verify.WireAuto
  LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.AbstractLiqMode1HelpersA
  Percolator.Verify.AbstractLiqMode1HelpersB Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedLiquidationExists Percolator.Verify.AbstractLiqMode1ChainA
attribute [local irreducible] serializeTx
/-- Keeper-side account guards, stable under the victim-side `Op17Wall` writes. -/
private theorem mode1_guards {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K)
    (nd : ∀ j, b.nonDup j = true)
    (qf : AbstractTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7)) {s t : SvmState}
    (cf : MemStackOr b.sPre s (fun _ => False))
    (rk : PortfolioHeader.read s (b.dataPtr 7) = PortfolioHeader.readBytes h.kpA.data)
    (hW : MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) h.i))) :
    AccountView.nextCursor (b.slotPtr 6) t = .ok (b.slotPtr 7) t ∧
      AccountView.nextCursor (b.slotPtr 7) t = .ok (b.slotPtr 8) t ∧
      AbstractLiqMode1Base.TakerGuards (b.slotPtr 0) (b.slotPtr 2) (b.slotPtr 7) (b.slotPtr 8) b.progIdPtr t := by
  obtain ⟨ds, ms, fs, -⟩ := sizes h b
  have ak := slot_acct b (i := 7) h.hk
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have w0 : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then cf (hW.weaken fun _ hx => hx.elim (dd nd 0 (by decide) ds) fun hx =>
      hx.elim (dd nd 1 (by decide) ms) fun hx => hx.elim (fun e => dd nd 2 (by decide) fs (hdr_pfl e))
        fun e => dd nd 2 (by decide) fs (AbstractTradeWire3.legPtrAt_inSpan_pfl qf.pfL h.idx e))
  have hu (j : Fin 9) := b.hdr_unchanged_of_inDirtyDataSlots w0 (nd j)
  have info (j : Fin 9) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
  have hv88 (j : Fin 9) : SpanValid (b.slotPtr j.val) 88 := by
    have hI := b.slot_info (nd j)
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  have sl : 9 ≤ b.specs.length := Nat.le_of_eq (by rw [TxSlotBundle.specs, txAccSpecs_length, K.metas_length])
  have cur (j : Fin 9) := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := j.val)
    (Nat.lt_of_lt_of_le j.isLt sl) fun x hx => hdr_disj_dirty b (nd j) [0, 1, 2] x (by
      have hd : (b.specs[j.val]'(Nat.lt_of_lt_of_le j.isLt sl)).isDup = false := b.hNonDup j (nd j)
      simpa only [accHeaderSize, hd, Bool.false_eq_true, ↓reduceIte] using! hx)
  have hrT : PortfolioHeader.read t (b.dataPtr 7) = PortfolioHeader.readBytes h.kpA.data :=
    (Percolator.Verify.TypedLiqId.pfl_read_frame qf.pfS hW fun _ hx hw => foreign_gone qf h.idx hx hw).1.trans rk
  have inf7 := info 7
  rw [ak] at inf7
  have mag7 : t.readU32 (AccountView.dataPtr (b.slotPtr 7)) = MAGIC_PORTFOLIO := by
    have e := (b.slot_unchanged_of_memStackOr (w0.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (nd 7)
      (by decide)).2.readU32 (off := 0) (b.slot_spanValid (nd 7)).1 (by
      change 0 + 4 ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
      rw [ak, h.size.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]
      decide)
    have m0 := (facts 7).readU32 0 (by
      rw [ak, h.size.2.2.2]
      decide)
    rw [UInt64.toNat_zero, ak, show byteArrayReadU32 h.kpA.data 0 = MAGIC_PORTFOLIO from h.magic.2.2.2] at m0
    rw [u64_add_0] at e m0
    exact e.symm.trans m0
  exact ⟨(cur 6).1, (cur 7).1, (requireNonDup_ok_iff ..).mpr ⟨(cur 7).2.2.2.1.mpr (b.hNonDup 7 (nd 7)), rfl⟩,
    (requireNonDup_ok_iff ..).mpr ⟨(cur 8).2.2.2.1.mpr (b.hNonDup 8 (nd 8)), rfl⟩,
    (requireSigner_ok_iff ..).mpr ⟨fun hz => (facts 8).signer_ne (List.mem_singleton.mpr rfl)
      (((hu 8).readU8 (off := ABI.accIsSignerOffset) (hv88 8) (by decide)).trans hz), rfl⟩,
    (requireWritable_ok_iff ..).mpr ⟨fun hz => (facts 7).writable_ne (wr9 b 7 (by decide))
      (((hu 7).readU8 (off := ABI.accIsWritableOffset) (hv88 7) (by decide)).trans hz), rfl⟩,
    (requireKeyNe_ok_iff ..).mpr ⟨fun eq => b.key_ne (by decide : (2 : Fin 9) ≠ 7) (nd 2) (nd 7)
      ((info 2).1.symm.trans (eq.trans (info 7).1)), rfl⟩,
    bind_step (fwd_checkOwned _ _ _ _
      (inf7.2.1.trans (h.owner.2.2.2.trans (bundle_progId_stable b w0 (nd 7)).symm))
      (inf7.2.2.1.trans (by rw [h.size.2.2.2, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
      (fwd_checkMagic _ _ _ _ mag7).run,
    (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex hrT).trans (h.linked.2.2.1.trans (info 0).1.symm), rfl⟩,
    (PortfolioHeader.require_owner_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.owner hrT).trans (h.linked.2.2.2.trans (info 8).1.symm), rfl⟩⟩
/-- Market account header facts, stable under the four-account `QuadWall` writes. -/
private theorem mode1_pubkeys {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K)
    (nd : ∀ j, b.nonDup j = true) {s t : SvmState} (cf : MemStackOr b.sPre s (fun _ => False))
    (hW : MemStackOr s t (AbstractTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7))) :
    readPubkey t (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey t b.progIdPtr ∧
      t.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
      readPubkey t (AccountView.keyPtr (b.slotPtr 1)) = (portfolioLayout.readSlotBytes h.f.data h.i.toNat).market := by
  obtain ⟨ds, ms, fs, ks⟩ := sizes h b
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    MemStackOr.stack_then cf (hW.weaken fun _ hx => hx.elim (dd nd 0 (by decide) ds) fun hx =>
      hx.elim (dd nd 1 (by decide) ms) fun hx => hx.elim (dd nd 2 (by decide) fs) (dd nd 7 (by decide) ks))
  have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (nd 1))
  rw [slot_acct b (i := 1) h.hm] at hdr
  exact ⟨hdr.2.1.trans (h.owner.2.1.trans (bundle_progId_stable b writes (nd 1)).symm),
    hdr.2.2.1.trans (by rw [h.size.2.1, UInt64.ofNat_toNat]), hdr.1.trans h.target.2.symm⟩
/-- Commit-side readback: the three written accounts decode to the post-state reads, the rest is unchanged. -/
private theorem commit_side {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K)
    (nd : ∀ j, b.nonDup j = true) {s sPost : SvmState} (cf : MemStackOr b.sPre s (fun _ => False))
    (vd : SpanValid (b.dataPtr 0) Dex.size) (rd : Dex.read s (b.dataPtr 0) = Dex.read sPost (b.dataPtr 0))
    (pWall : MemStackOr s sPost
      (AbstractTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7))) :
    (∃ m' f' kp', (commitTx c K.metas [K.ko] sPost).accts K.mkt = some m' ∧
      (commitTx c K.metas [K.ko] sPost).accts K.tgt = some f' ∧
      (commitTx c K.metas [K.ko] sPost).accts K.kp = some kp' ∧
      Market.readBytes m'.data = Market.read sPost (b.dataPtr 1) ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.read sPost (b.dataPtr 2) ∧
      (∀ j : UInt64, j.toNat < 8 →
        portfolioLayout.readSlotBytes f'.data j.toNat = Leg.read sPost (legPtrAt (b.dataPtr 2) j)) ∧
      ∀ j : UInt64, j.toNat < 8 →
        portfolioLayout.readSlotBytes kp'.data j.toNat = Leg.read sPost (legPtrAt (b.dataPtr 7) j)) ∧
    (commitTx c K.metas [K.ko] sPost).accts K.dex = some h.d ∧
    ∀ key, key ≠ K.mkt → key ≠ K.tgt → key ≠ K.kp → (commitTx c K.metas [K.ko] sPost).accts key = c.accts key := by
  obtain ⟨-, ms, fs, ks⟩ := sizes h b
  have wall' : MemStackOr s sPost (fun x => inSpan (b.dataPtr 1) Market.size x ∨
      inSpan (b.dataPtr 2) PflOff.size x ∨ inSpan (b.dataPtr 7) PflOff.size x) := by
    intro x hx
    by_cases hd : inSpan (b.dataPtr 0) Dex.size x
    · exact (memEq_of_dex_read vd rd x hd.1 hd.2).symm
    · exact pWall x fun hor => hx (hor.elim Or.inl fun e => e.elim (absurd · hd) Or.inr)
  have writes : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 2, 7]) :=
    MemStackOr.stack_then cf (wall'.weaken fun _ hx => hx.elim (dd nd 1 (by decide) ms) fun hx =>
      hx.elim (dd nd 2 (by decide) fs) (dd nd 7 (by decide) ks))
  have read (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [1, 2, 7]) writes ⟨nd j, wr9 b j hj⟩
  have fr (n : Fin 9) (hn : n.val ∈ [0, 1, 2, 3, 5, 7]) (sz : PflOff.size.toNat ≤ (b.acct n).data.size) (j : UInt64)
      (hj : j.toNat < 8) : portfolioLayout.readSlotBytes
        ((commitTx c K.metas [K.ko] sPost).acctOrEmpty (b.key n)).data j.toNat =
          Leg.read sPost (legPtrAt (b.dataPtr n.val) j) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read n hn) sz (by decide) hj).symm
  have untouched (key : Pubkey) (hm : key ≠ K.mkt) (hf : key ≠ K.tgt) (hk : key ≠ K.kp) :
      (commitTx c K.metas [K.ko] sPost).accts key = c.accts key := by
    apply b.commitTx_untouched_of_memStackOr rfl (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e | e
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
      · exact hk (by simpa only [show j = 7 from Fin.ext e] using! eq.symm)
    · intro absent
      by_cases hd : key = K.dex
      · exact (Option.some_ne_none h.d (h.hd.symm.trans ((congrArg c.accts hd.symm).trans absent))).elim
      · have nq : K.liqTok ≠ key := fun e =>
          Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans absent))
        have nv : K.vault ≠ key := fun e =>
          Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans absent))
        simp [Mode1Keys.metas, metaIsWritable, beq_false_of_ne (Ne.symm hd), beq_false_of_ne hm.symm,
          beq_false_of_ne hf.symm, beq_false_of_ne hk.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  exact ⟨⟨_, _, _, (read 1 (by decide)).lookup, (read 2 (by decide)).lookup, (read 7 (by decide)).lookup,
    (read 1 (by decide)).readStruct (svm_codec Market) ms,
    (read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs),
    fr 2 (by decide) fs, fr 7 (by decide) ks⟩,
    (untouched K.dex (b.key_ne (by decide : (0 : Fin 9) ≠ 1) (nd 0) (nd 1))
      (b.key_ne (by decide : (0 : Fin 9) ≠ 2) (nd 0) (nd 2))
      (b.key_ne (by decide : (0 : Fin 9) ≠ 7) (nd 0) (nd 7))).trans h.hd, untouched⟩
theorem handleLiquidate_mode1_chain_exists (c : Chain) (pid : Pubkey) (K : Mode1Keys) (hCpi : VerifyCpiHandler)
    (h : Mode1ChainConditions c pid K) :
    ∃ sPost, Core.dispatch ACC_MEM_LO (serializeTxWithCpi c K.metas [K.ko] liqMode1Ix pid hCpi) = .ok () sPost ∧
      Mode1ChainPost c K h.d h.m h.f h.kpA h.i.toNat h.k.toNat (commitTx c K.metas [K.ko] sPost) := by
  have keysN : (K.metas.map TxAccMeta.key).Nodup := h.keys
  have len9 : 9 ≤ K.metas.length := Nat.le_of_eq K.metas_length.symm
  have len7 : 7 ≤ K.metas.length := Nat.le_trans (by decide) len9
  let b : TxSlotBundle c K.metas [K.ko] liqMode1Ix pid 9 := mkCanonBundle (k := 9) h.bounds len9
  let b7 : TxSlotBundle c K.metas [K.ko] liqMode1Ix pid 7 := mkCanonBundle (k := 7) h.bounds len7
  have nd (j : Fin 9) : b.nonDup j = true := by
    simp only [b, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt len9)
  have nd7 (j : Fin 7) : b7.nonDup j = true := by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt len7)
  obtain ⟨ds, ms, fs, ks⟩ := sizes h b
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have qf := quad9 h b nd
  have rd := pre (svm_codec Dex) b nd 0 h.hd ds
  have rm := pre (svm_codec Market) b nd 1 h.hm ms
  have rh := pre portfolioLayout.hdr b nd 2 h.hf (Nat.le_trans (by decide) fs)
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  let sC : SvmState := { b.sPre with cpiHandler := hCpi }
  let clkC : SvmState := { clk with cpiHandler := hCpi }
  have clockC : Core.Kernels.getClockSlot sC = .ok c.slot clkC :=
    (by cpi_free : CpiHandlerFree Core.Kernels.getClockSlot) hCpi _ _ _ clock
  have cfC : MemStackOr b.sPre clkC (fun _ => False) := clockFrame
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clkC (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat := legAt b nd cfC 2 h.hf qf.pfL.vp fs j hj
  have legsK (j : UInt64) (hj : j.toNat < 8) : Leg.read clkC (legPtrAt (AccountView.dataPtr (b.slotPtr 7)) j) =
      portfolioLayout.readSlotBytes h.kpA.data j.toNat := legAt b nd cfC 7 h.hk qf.pfS.vp ks j hj
  have clean := ctxAt h b nd cfC 2 h.hf qf.pfL fs h.idx
  have kclean := ctxAt h b nd cfC 7 h.hk qf.pfS ks h.kidx
  have key (j : Fin 9) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
  have mkey : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = K.mkt :=
    (u64_add_0 _ ▸ clockFrame.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)).trans (key 1)
  have keySpan : FrameAuto.WithinSlot b 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) (nd 1) (by
      change 40 ≤ 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      svm_wire_arith)
  have hv7 := h.data
  let h1 : Mode1Conditions ACC_MEM_LO sC := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7, ko := b.slotPtr 8
    ix := ixSlice b, pid := b.progIdPtr
    sIn := clkC, D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data
    H := PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    HK := PortfolioHeader.readBytes h.kpA.data, LK := portfolioLayout.readSlotBytes h.kpA.data h.k.toNat
    i := h.i, k := h.k, slot := c.slot
    unpack := cpi_ok (m := Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO)
      (by
        unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
        cpi_free)
      (bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl) hCpi
    num := congrArg (fun x => SvmStep.ok x sC)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, K.metas_length, show UInt64.ofNat 9 = 9 from rfl,
          show sC.readU64 ACC_MEM_LO = b.sPre.readU64 ACC_MEM_LO from rfl]
        using b.validInput.numAccsEq)
    mode := congrArg (fun x => SvmStep.ok x sC) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x sC) (readIxWord b 2 (by decide))
    checks := cpi_ok (by
        unfold AbstractLiqMode1Base.checkDMP AbstractTradeWire1.DMPChecks
        cpi_free)
      (mode0_bundle_checks b7 nd7 (fun j hj => wr9 b ⟨j.val, by omega⟩ (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false]
          omega))
        h.hd h.hm h.hf ⟨h.owner.1, h.owner.2.1, h.owner.2.2.1⟩ ⟨h.size.1, h.size.2.1, h.size.2.2.1⟩
        ⟨h.magic.1, h.magic.2.1, h.magic.2.2.1⟩) hCpi
    marketDex := (Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex rm).trans (h.linked.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex rh).trans (h.linked.2.1.trans (key 0).symm), rfl⟩
    vaultMint := cpi_ok (by
        unfold checkDexVaultAndMint
        cpi_free)
      (mode0_bundle_vault b7 nd7 rd h.vault.1 h.vault.2.1 h.vault.2.2
        h.mintOwner ((slot_acct b7 (i := 5) h.hv) ▸ h.vaultOwner)) hCpi
    distinct := (requireKeyNe_ok_iff ..).mpr
        ⟨fun eq => b.key_ne (by decide : (3 : Fin 9) ≠ 5) (nd 3) (nd 5)
          ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans
      (congrArg (fun x => SvmStep.ok x sC) h.data.activeMarket)
    clock := clockC
    oracle := bind_step (fieldRun Market.lastOracleSlot clean.rm)
      (bind_step (fieldRun Market.maxStaleness clean.rm) (guard (decide_eq_true h.data.fresh)))
    scan := find_leg_from_slots h.idx legs h.first ⟨h.data.activeLeg, h.target.1⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans mkey.symm), rfl⟩
    frame := qf, idx := h.idx, kidx := h.kidx, reads := clean, kreads := kclean
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    guards := fun _ hW => mode1_guards h b nd qf cfC kclean.rh hW
    pubkeys := fun _ hW => mode1_pubkeys h b nd cfC hW
    nonzero := fun hz => (by decide : ¬ ACC_MEM_LO.toNat ≤ (0 : UInt64).toNat)
      ((show b.slotPtr 1 = 0 from hz) ▸ (show ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat from (b.slot_info (nd 1)).1))
    keyValid := (facts 1).keySpan
    keyDisj := FrameAuto.slots_disjoint keySpan (show FrameAuto.WithinSlot b 7 (b.dataPtr 7) PflOff.size from
      FrameAuto.slot_data_span (nd 7) (Nat.le_trans ks (Nat.le_add_right _ _))) (by decide) (nd 1) (nd 7)
    activeMarket := hv7.activeMarket, magic := h.magic.2.1, fresh := hv7.fresh
    activeLeg := hv7.activeLeg, openLeg := hv7.openLeg, risk := hv7.risk, liveOi := hv7.liveOi
    entry := hv7.entry, noPnl := hv7.noPnl, noCapital := hv7.noCapital, noLock := hv7.noLock
    noFee := hv7.noFee, fits := hv7.fits, unhealthy := hv7.unhealthy, count := hv7.count
    mm := hv7.mm, im := hv7.im, dropMm := hv7.dropMm, dropIm := hv7.dropIm
    other := fun j hj ne => legs j hj ▸ h.other j.toNat hj fun eq => ne (UInt64.toNat_inj.mp eq)
    kfree := hv7.kfree, kocc := fun j hj => legsK j (Nat.lt_trans hj h.kidx) ▸ h.kocc j.toNat hj
    kmiss := fun j hj => legsK j hj ▸ h.kmiss j.toNat hj
    kother := fun j hj ne => legsK j hj ▸ h.kother j.toNat hj fun eq => ne (UInt64.toNat_inj.mp eq)
    kmm := hv7.kmm, kim := hv7.kim, kcap := hv7.kcap, kcnt := hv7.kcnt
    kfits := hv7.kfits, kback := hv7.kback, kcover := hv7.kcover }
  obtain ⟨sPost, hand, pDex, pMkt, pHdr, pMm, pIm, pLeg, pSib, ⟨nM, nI, hnM, hnI, pKeep⟩, pKSib, pWall⟩ :=
    handleLiquidate_mode1_exists h1
  have parse : Input.parseIxOnly ACC_MEM_LO sC =
      .ok (UInt64.ofNat K.metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) sC :=
    (b.validInputWithCpi hCpi).parseIxOnly_valid
  have opcode : sC.readU8 (ixSlice b).ptr = 12 := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using! readIxByte b 0 (by decide)
  have hdisp : Core.dispatch ACC_MEM_LO sC = .ok () sPost := by
    rwa [TypedChainComposition.dispatch_eq_route parse (show 1 ≤ (10 : Nat) by decide), opcode]
  obtain ⟨⟨m', f', kp', lm, lf, lk, mktT, hdrT, frT, frK⟩, dexKept, untouched⟩ :=
    commit_side h b nd cfC qf.pfL.vd (clean.rd.trans pDex.symm) pWall
  exact ⟨sPost, hdisp, ⟨h.d, m', f', kp', dexKept, lm, lf, lk, rfl, mktT.trans pMkt, hdrT.trans pHdr, hdrT ▸ pMm,
    hdrT ▸ pIm, (frT h.i h.idx).trans pLeg, sib frT pSib legs, ⟨nM, nI, hnM, hnI, (frK h.k h.kidx).trans pKeep⟩,
    sib frK pKSib legsK⟩, untouched⟩
end Percolator.Verify.AbstractLiqMode1ChainB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ChainB."
