import Percolator.Verify.TypedLiqChainCommit
import LeanSVM.Verify.Hygiene

/-!
Owner- and size-preserving wrapper around compiled `Core.dispatch` Op 12 (`Liquidate mode = 0`)
for chaining bankrupt-loser liquidation directly into `Op 16 ResolveMarket`.
-/

namespace Percolator.Verify.TypedLiveWinnerHaircutStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiqForwardHelpers
open Percolator.Verify.TypedLiquidationExists Percolator.Verify.TypedLiqChainCommit

/-- Bankrupt single-leg Op 12 (`mode = 0`) chain execution preserving market owner and
market/portfolio byte sizes for downstream `ResolveMarket` composition. -/
theorem liquidate_mode0_chain_meta (c : Chain)
    (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [])
          [] liqMode0Ix pid) = .ok () t ∧
      let post := commitTx c
        (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t
      (∃ m1 f1, post.accts dexKey = some h.d ∧ post.accts mktKey = some m1 ∧
        post.accts pflKey = some f1 ∧ m1.owner = pid ∧ m1.data.size = h.m.data.size ∧
        f1.data.size = h.f.data.size ∧
        Market.readBytes m1.data =
          { closeWdM { Market.readBytes h.m.data with status := STATUS_WINDDOWN }
              (portfolioLayout.readSlotBytes h.f.data h.i.toNat).side
              (portfolioLayout.readSlotBytes h.f.data h.i.toNat).rawBasis with
            activeLegs := (Market.readBytes h.m.data).activeLegs - 1 }) ∧
      ∀ k, k ≠ mktKey → k ≠ pflKey → post.accts k = c.accts k := by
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
  have hWr3 : ∀ j : Fin 7, j.val < 3 → metaIsWritable metas (b.key j) = true := by
    intro j hj
    apply wr j
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega
  let h0 : Mode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b, pid := b.progIdPtr
    sIn := clk, D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data
    H := PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    i := h.i, slot := c.slot, frame := pf, idx := h.idx, reads := clean
    activeMarket := h.data.activeMarket, activeLeg := h.data.activeLeg, openLeg := h.data.openLeg
    risk := h.data.risk, liveOi := h.data.liveOi, loss := h.data.loss, noPnl := h.data.noPnl
    noCapital := h.data.noCapital, noLock := h.data.noLock, noBuffer := h.data.noBuffer, noFee := h.data.noFee
    fits := h.data.fits, positiveLoss := h.data.positiveLoss, rawFits := h.data.rawFits
    count := h.data.count, mm := h.data.mm, im := h.data.im
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, metas, liqMetas_length, List.length_nil,
          Nat.add_zero, show UInt64.ofNat 7 = 7 from rfl] using b.validInput.numAccsEq)
    mode := congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b nd hWr3 h.hd h.hm h.hf h.owner h.size h.magic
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
      (congrArg (fun x => SvmStep.ok x b.sPre) h.data.activeMarket)
    clock := clock
    oracle := bind_step (fieldRun Market.lastOracleSlot clean.rm)
      (bind_step (fieldRun Market.maxStaleness clean.rm) (guard (decide_eq_true h.data.oracle)))
    scan := find_leg_from_slots h.idx legs h.first ⟨h.data.activeLeg, h.target.1⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans mkey.symm), rfl⟩
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    other := by
      intro j hj ne
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).side = SIDE_FLAT
      rw [legs j hj]
      exact h.other j.toNat hj (fun eq => ne (UInt64.toNat_inj.mp eq))
    supplied := mode0_bundle_supplied b nd pf ds (by rw [am, h.size.2.1]) fs
      (by simpa only [am] using h.owner.2.1) clockFrame h.idx h.target.2 h.magic.2.1 h.data
    parse := parseIxOnly_ok b
    ixLen := by
      change 1 ≤ (10 : Nat)
      decide
    opcode := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        show byteArrayRead liqMode0Ix 0 = 12 from rfl] using readIxByte b 0 (by decide) }
  obtain ⟨t, _, dispatch, post, wall⟩ := liquidate_mode0_constructive_framed h0
  have dexEq := memEq_of_dex_read pf.vd (clean.rd.trans post.1.symm)
  have wall' : MemStackOr clk t (fun x => inSpan (b.dataPtr 1) Market.size x ∨
      inSpan (b.dataPtr 2) PortfolioHeader.size x ∨ inSpan (legPtrAt (b.dataPtr 2) h.i) Leg.size x) := by
    intro x hx
    by_cases hd : inSpan (b.dataPtr 0) Dex.size x
    · exact (dexEq x hd.1 hd.2).symm
    · exact wall x fun hor => hx (hor.elim Or.inl fun hw => Or.inr (hw.elim (fun e => absurd e hd) id))
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [1, 2]) := MemStackOr.stack_then clockFrame
    (wall'.weaken fun _ => mode0_wall_slots12 b nd pf ms fs h.idx)
  have read1 := ConstructiveChainAuto.fwd_commitTx_readback (b := b) (i := 1) (written := [1, 2])
    writes ⟨nd 1, wr 1 (by decide)⟩
  have read2 := ConstructiveChainAuto.fwd_commitTx_readback (b := b) (i := 2) (written := [1, 2])
    writes ⟨nd 2, wr 2 (by decide)⟩
  have untouched (k : Pubkey) (hm : k ≠ mktKey) (hf : k ≠ pflKey) :
      (commitTx c metas [] t).accts k = c.accts k := by
    apply b.commitTx_untouched_of_memStackOr rfl
      (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
    · intro absent
      by_cases hd : k = dexKey
      · exact (Option.some_ne_none h.d (h.hd.symm.trans ((congrArg c.accts hd.symm).trans absent))).elim
      · have nq : liqTokKey ≠ k := fun e =>
          Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans absent))
        have nv : vaultKey ≠ k := fun e =>
          Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans absent))
        simp [metas, liqMetas, metaIsWritable, beq_false_of_ne (Ne.symm hd), beq_false_of_ne hm.symm,
          beq_false_of_ne hf.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have dexKept := (untouched dexKey (b.key_ne (by decide : (0 : Fin 7) ≠ 1) (nd 0) (nd 1))
    (b.key_ne (by decide : (0 : Fin 7) ≠ 2) (nd 0) (nd 2))).trans h.hd
  refine ⟨t, dispatch, ⟨_, _, dexKept, read1.lookup, read2.lookup,
    read1.owner_eq.trans (am ▸ h.owner.2.1), read1.data_size_eq.trans (congrArg (·.data.size) am),
    read2.data_size_eq.trans (congrArg (·.data.size) af),
    (read1.readStruct (svm_codec Market) ms).trans post.2.1⟩, untouched⟩

#print axioms liquidate_mode0_chain_meta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiveWinnerHaircutStep."

end Percolator.Verify.TypedLiveWinnerHaircutStep
