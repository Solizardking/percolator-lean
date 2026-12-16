import Percolator.Verify.AbstractWindDownLosingLegI

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Pre-state reads, handler checks, trailing slot readbacks, and commit epilogue for `trailMetas`. -/
theorem trailExitFacts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct}
    (S : LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k) :
    let n := (trailMetas dexKey mktKey pflKey trailing).length
    let b : TxSlotBundle c (trailMetas dexKey mktKey pflKey trailing) [] ix pid n := S.slots
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (∀ i : Fin n, b.nonDup i = true) ∧
    (∀ r : Fin trailing.length, b.key ⟨3 + r.val, by simp [n]⟩ = trailing[r.val]) ∧
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
    (∀ (next : SolanaM Unit) t, next b.sPre = .ok () t →
      ((do AccountView.requireWritable (b.slotPtr 0)
           AccountView.requireWritable (b.slotPtr 1)
           AccountView.requireWritable (b.slotPtr 2)
           checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) >>= fun _ =>
        Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        next) b.sPre = .ok () t) ∧
    (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
      (∀ (next : UInt64 → SolanaM Unit) t, next idx s = .ok () t →
        withExitLeg (b.slotPtr 1) (b.slotPtr 2) next s = .ok () t)) ∧
    (∀ s, MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]) →
      s.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
      (∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) ∧
      (∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
        Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
        readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
        s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size) ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
      readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey) ∧
    ∀ s t, MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)) →
      ∀ {Q : ChainAcct → ChainAcct → ChainAcct → Prop}, (∀ d' m' f' : ChainAcct,
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) → Market.readBytes m'.data = Market.read t (b.dataPtr 1) →
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) →
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx) →
        (∀ j < 8, j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) →
        Q d' m' f') → let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Q d' m' f') ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro n b
  have hn3 : 3 ≤ n := by simp [n, trailMetas_length]
  have hNd (i : Fin n) := S.nonDup i
  have hKeysTr (r : Fin trailing.length) := trail_key_at b r
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have wr0 := S.metaWritable i0 rfl
  have wr1 := S.metaWritable i1 rfl
  have wr2 := S.metaWritable i2 rfl
  have ha0 : b.acct i0 = d := slot_acct b (i := i0) hd
  have ha1 : b.acct i1 = m := slot_acct b (i := i1) hm
  have ha2 : b.acct i2 = f := slot_acct b (i := i2) hf
  have facts (i : Fin n) := S.facts i i.isLt
  have ds : Dex.size.toNat ≤ (b.acct i0).data.size := ha0 ▸ Nat.le_of_eq size.1.symm
  have ms : Market.size.toNat ≤ (b.acct i1).data.size := ha1 ▸ Nat.le_of_eq size.2.1.symm
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct i2).data.size := ha2 ▸ Nat.le_of_eq size.2.2.symm
  have preD := (facts i0).readStruct (svm_codec Dex) ds
  have preM := (facts i1).readStruct (svm_codec Market) ms
  have preF := (facts i2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨(facts i0).spanValid ds, (facts i1).spanValid ms, (facts i2).spanValid fs,
      b.lift_disj_data (i := i0) (j := i1) (by simp [Fin.ext_iff, i0, i1]) (hNd i0) (hNd i1) ds ms,
      b.lift_disj_data (i := i0) (j := i2) (by simp [Fin.ext_iff, i0, i2]) (hNd i0) (hNd i2) ds fs,
      b.lift_disj_data (i := i1) (j := i2) (by simp [Fin.ext_iff, i1, i2]) (hNd i1) (hNd i2) ms fs⟩
  have leg {s : SvmState} (fr : MemStackOr b.sPre s (fun _ => False)) (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes f.data j.toNat := by
    refine (leg_read_of_frame pf.vp hj fr).trans ?_
    rw [← ha2]
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      S.readArray i2 legLayout portfolioLayout.elem fs (by decide) (j := j.toNat) hj
  refine ⟨pf, hNd, hKeysTr, parseNumAccounts_of_bundle b rfl, fun next t tail =>
    bind_step (a := ()) (t := b.sPre) ?_ (bind_step (a := ()) (t := b.sPre) ?_
      (bind_step (a := ()) (t := b.sPre) ?_ tail)), ?_, ?_, fun s t fr wall Q finish => ?_⟩
  · exact bind_step (writable b (i := i0) (hNd i0) wr0) (bind_step (writable b (i := i1) (hNd i1) wr1)
      (bind_step (writable b (i := i2) (hNd i2) wr2)
        (bind_step (owned_magic b (i := i0) (hNd i0) hd owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic))
          (bind_step (owned_magic b (i := i1) (hNd i1) hm owner.2.1 size.2.1 (by decide) magic.2.1
              (err := PErr.invalidMagic))
            (owned_magic b (i := i2) (hNd i2) hf owner.2.2 size.2.2 (by decide) magic.2.2
              (err := PErr.invalidMagic))))))
  · exact (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).trans
      (ha1 ▸ linked.1.trans (facts i0).key.symm), rfl⟩
  · exact (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).trans
      (ha2 ▸ linked.2.trans (facts i0).key.symm), rfl⟩
  · intro s fr
    have mkey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey :=
      (u64_add_0 _ ▸ fr.readPubkey_outside (facts i1).keySpan (off := 0) (by decide) (by simp)).trans (facts i1).key
    have stable := Ctx.stackOnly (s0 := b.sPre)
      ⟨ha0 ▸ preD, ha1 ▸ preM, ha2 ▸ preF, leg (MemStackOr.refl _ _) idx idxLt, MemStackOr.refl _ _⟩
      (pf.leg idxLt) fr
    refine ⟨⟨stable.rd, stable.rm, stable.rh, stable.rl, MemStackOr.refl _ _⟩, fun next t tail => ?_⟩
    exact bind_step (fieldRun Market.marketId stable.rm)
      (bind_step (find_leg_from_slots idxLt (leg fr) first ⟨target.1, target.2.1⟩)
        (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt)))
          (bind_step ((Leg.require_market_ok_iff ..).mpr
            ⟨(congrArg Leg.market stable.rl).trans (target.2.2.trans mkey.symm), rfl⟩) tail)))
  · intro s fr
    have hHdr (i : Fin n) := b.hdr_unchanged_of_inDirtyDataSlots (dirty := [0, 1, 2]) fr (hNd i)
    have hPidS := bundle_progId_stable b fr (hNd i0)
    have h1Info := b.slot_hdr_info_of_unchanged (hNd i1) (hHdr i1)
    refine ⟨(accMem_readU64_outside_dirty012 b hn3 (hNd i0) (hNd i1) (hNd i2) fr).trans
        (parseNumAccounts_of_bundle b rfl),
      hHdr, fun r a ha => ?_, h1Info.2.1.trans (by rw [ha1, owner.2.1, hPidS]),
      h1Info.2.2.1.trans (ha1 ▸ size.2.1 ▸ rfl), h1Info.1⟩
    let ir : Fin n := ⟨3 + r.val, by simp [n]⟩
    obtain ⟨a', ha', haOwn, haSz, -⟩ := (hTr trailing[r.val] (List.getElem_mem r.isLt)).acct
    cases ha'.symm.trans ha
    have hAcctR : b.acct ir = a := slot_acct b (i := ir) ((hKeysTr r).symm ▸ ha')
    have hUnch := b.slot_unchanged_of_memStackOr (fr.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
      (hNd ir) (by
        simp [ir]
        omega)
    have hSlInfo := b.slot_hdr_info_of_unchanged (hNd ir) (hHdr ir)
    have hSzR : Market.size.toNat ≤ (b.acct ir).data.size := hAcctR.symm ▸ Nat.le_of_eq haSz.symm
    exact ⟨(Market.read_eq_of_mem_agree ((facts ir).spanValid hSzR) fun x hx =>
        hUnch.2 x (by rwa [hAcctR, haSz, UInt64.ofNat_toNat])).trans
        (((facts ir).readStruct (svm_codec Market) hSzR).trans (by rw [hAcctR])),
      hSlInfo.2.1.trans (by rw [hAcctR, haOwn, hPidS]), hSlInfo.2.2.1.trans (hAcctR ▸ haSz ▸ rfl)⟩
  · have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
      WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ =>
        trail_wall_slots b hn3 (hNd i0) (hNd i1) (hNd i2) ds ms fs idxLt pf.vp)
    have read0 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i0) wr0)
    have read1 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i1) wr1)
    have read2 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i2) wr2)
    let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
    have fSlots (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes (post.acctOrEmpty (b.key i2)).data j =
        Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem read2 fs
        (by decide) hj).symm
    refine ⟨⟨_, _, _, read0.lookup, read1.lookup, read2.lookup,
      read0.owner_eq.trans (ha0 ▸ owner.1), read1.owner_eq.trans (ha1 ▸ owner.2.1),
      read2.owner_eq.trans (ha2 ▸ owner.2.2),
      read0.data_size_eq.trans (ha0 ▸ rfl), read1.data_size_eq.trans (ha1 ▸ rfl),
      read2.data_size_eq.trans (ha2 ▸ rfl),
      finish _ _ _ (read0.readStruct (svm_codec Dex) ds) (read1.readStruct (svm_codec Market) ms)
        (read2.readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs))
        (by rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat])
        (fun j hj hne => by
          have hjn := legLayout.ofNat_toNat_of_lt hj
          rw [fSlots j hj, op17_other_leg pf idxLt (by omega)
            (fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))) wall]
          simpa only [hjn] using! leg fr (UInt64.ofNat j) (by omega))⟩,
      fun _ h1 h2 h3 => trail_commit_readOnly c dexKey mktKey pflKey trailing t h1 h2 h3⟩

theorem verifyLegMktFresh_stepFrame {pflData lp freshCtx curSlot : UInt64} {s s' : SvmState}
    (h : Core.Kernels.verifyLegMktFresh pflData lp freshCtx curSlot false s = .ok () s')
    (hSp : StackRoom s 24) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [AbstractTradeAndLiqSpecs.findMktInArrLoop_pure,
    AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback, Core.Kernels.effQtyCeil, margin_frame, ceilSat_frame]
  all_goals
    subst_vars
    first
    | exact (by svm_step_compose)
    | exact AccountFrameAuto.StepFrame.refl _ _ _

theorem findMktInArrLoop_hit0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hMatch : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok mkt s := by
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), show (0 : UInt64) * 8 = 0 from rfl]
  exact bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩)
    (bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hMatch).symm, rfl⟩) rfl)

theorem findMktInArrLoop_miss0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hNe : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok 0 s := by
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), show (0 : UInt64) * 8 = 0 from rfl]
  refine bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩)
    (bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hNe).symm, rfl⟩) ?_)
  rw [Core.Kernels.findMktInArrLoop, dite_eq_right (by decide)]
  rfl

local macro "peel_verify_mkt_fresh " ctx:ident h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg : tactic =>
  `(tactic| (
    unfold Core.Kernels.verifyLegMktFresh
    refine bind_step ((loadU64_ok_iff $ctx 0 _ ..).mpr ⟨(u64_add_0 $ctx ▸ $h1).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 8 _ ..).mpr ⟨($h2).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 16 1 ..).mpr ⟨($h3).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 24 _ ..).mpr ⟨($h4).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 32 _ ..).mpr ⟨($h5).symm, rfl⟩) ?_))))
    rw [ite_eq_left (by decide)]))

theorem slotPtr_ne_zero {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) {i : Fin n} (hnd : b.nonDup i = true) : b.slotPtr i.val ≠ 0 := by
  have hLo := (b.slot_info hnd).1
  have : 0 < ACC_MEM_LO.toNat := by decide
  exact fun h0 => by
    have : (b.slotPtr i.val).toNat = 0 := congrArg UInt64.toNat h0
    omega

/-- Freshness witness for an active open sibling leg `j ≠ idx` (in a trailing market) during `ClearDeadLeg`. -/
structure SiblingFresh (c : Chain) (mktKey : Pubkey) (trailing : List Pubkey)
    (H : PortfolioHeader) (L : Leg) : Prop where
  idxTr : ∃ r : Fin trailing.length, L.market = trailing[r.val]
  neMkt : L.market ≠ mktKey
  stamped : L.lastRefreshSlot = c.slot
  kind : ∀ m', c.accts L.market = some m' →
    let M' := Market.readBytes m'.data
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf L M' ∧ (M'.lastOracleSlot ≠ c.slot ∨ L.postOracle = 1) ∧
      L.cachedMm.toNat = newMarginNat L M' M'.mmBps ∧
      (effNat L M' * M'.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M') M'.markPrice.toNat M'.mmBps.toNat +
        adlDustNat (effNat L M') (if L.side = SIDE_LONG then M'.oiLong else M'.oiShort).toNat
          (if L.side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat < 2 ^ 64) ∨
    (L.bankruptMark ≠ 0 ∧ kSideOf L M' < L.entryK ∧
      L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M').toNat)
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
