import Percolator.Verify.AbstractWindDownTraceF

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
section Op2
open LeanSVM.Math
set_option hygiene false in
local macro "mset " f:ident v:term:max : tactic => do
  let rd := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ f.getId.toString))
  `(tactic| have I := mw (fun r => {r with $f:ident := $v}) I hvm (by decide) ($rd _ $v _ _ hvm rfl))
theorem op2_initMarket_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      let post := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { zeroMarket' with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm, fundingCfg := 0, premiumEwma := PREM_ZERO }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    TxCommitFrame.AgaveConstructiveStep.ofBounds bounds (by simpa [metas, cmMetas, mkMetas] using! distinct)
  have nd (i : Fin 4) : b.nonDup i = true := rfl
  obtain ⟨rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m := ⟨slot_acct b hd, slot_acct b hm⟩
  obtain ⟨wD, wM⟩ : metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true := by
    simp [metas, cmMetas, mkMetas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ixlen := b.ixSlice_len_toNat
  have szLe := Nat.le_of_eq dsize.symm
  have ms := Nat.le_of_eq msize.symm
  have preD := Dex.readBytes_eq_read_pre b (nd 0) szLe
  have omD := owned_magic b (i := ⟨0, by decide⟩) (nd _) hd downer dsize (by decide) dmagic (err := PErr.invalidMagic)
  have omM := owned_magic b (i := ⟨1, by decide⟩) (nd _) hm mowner msize (by decide) fresh
    (err := Err.accountAlreadyInitialized)
  have hvd : SpanValid (b.dataPtr 0) Dex.size := by simpa [dsize] using (b.slot_spanValid (nd 0)).1
  have hvm : SpanValid (b.dataPtr 1) Market.size := by simpa [msize] using (b.slot_spanValid (nd 1)).1
  have hdm := b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) szLe ms
  unfold MarketParamsOk at params
  obtain ⟨-, -, -, -, -, ⟨pA, -, pC, -⟩, -, pN⟩ := id params
  have bsp : b.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨q, s1, runQ, hqv, hSp1, _⟩ := Math.mulDiv64Ceil_succeeds maxOi initPrice POS_SCALE
    b.sPre (by decide) (Nat.lt_of_le_of_lt pN (by decide)) (bsp ▸ by decide)
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack
    (WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q b.sPre s1 (bsp ▸ by decide) (bsp ▸ Nat.le_refl _) runQ)
  have slot1 : s1.slot = b.sPre.slot := SvmMetaPres.slot (SvmMetaPres.mdc _ _ _) runQ
  have hlo1 : 48 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s1.stackSp.toNat % 8 = 0 := by
    rcases hSp1 with h | h
    all_goals rw [h, bsp]
    all_goals decide
  let D := Dex.readBytes (b.acct 0).data
  have rD1 : Dex.read s1 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr hvd frame1 (fun _ _ h => h)).trans preD.symm
  have frD := (frame1.weaken fun _ h => h.elim).trans_same ((Dex.set_nextMarketId_memStackOr_struct _
    (D.nextMarketId + 1) s1 _ hvd rfl).weaken fun _ => WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 0)
      (by decide) (nd 0) (Nat.le_trans szLe (Nat.le_add_right ..)))
  have toDirty {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size)) :
      MemStackOr b.sPre S (b.inDirtyDataSlots [0, 1]) := frD.trans_same (f.weaken fun _ =>
    WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)))
  obtain ⟨rD2, -⟩ := Dex.read_after_set_nextMarketId _ (D.nextMarketId + 1) s1 _ hvd rfl
  rw [rD1] at rD2
  obtain ⟨⟨⟩, s3, zc, sp3, -⟩ := fwd_zeroWords (b.dataPtr 1) 0 (Market.size >>> 3)
    (s1.writeU64 (b.dataPtr 0 + Dex.nextMarketIdOff) (D.nextMarketId + 1)) hvm.2
  obtain ⟨w3, -, -, -, h8, h16, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ Market.size hvm (by decide) zc.run
  have z3 : Market.read s3 (b.dataPtr 1) = zeroMarket' := by
    unfold Market.read zeroMarket' Market.readBytes
    simp (discharger := decide) only [h8, h16, h32, h64, hKey]
    rfl
  have I := mw (fun _ => zeroMarket') ⟨rfl, .refl _ _⟩ hvm (by decide) ⟨z3, w3⟩
  mset magic MAGIC_MARKET
  mset status STATUS_ACTIVE
  mset maxFrontBps 0
  mset marketId D.nextMarketId
  have key {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size))
      (i : Fin 4) : readPubkey S (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots (toDirty f) (nd i))).1
  have c0 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (nd _) (nd _)
    (off := Market.dexOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with dex := dexKey}) I hvm (by decide)
    (key I.2 ⟨0, by decide⟩ ▸ Market.read_after_copy_dex _ _ _ _ hvm c0.1 c0.2 rfl)
  have c3 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (nd _) (nd _)
    (off := Market.oracleAuthOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with oracleAuth := oracleKey}) I hvm (by decide)
    (key I.2 ⟨3, by decide⟩ ▸ Market.read_after_copy_oracleAuth _ _ _ _ hvm c3.1 c3.2 rfl)
  mset markPrice initPrice
  obtain ⟨t11, clk, I⟩ := mclock I hvm sp3 ⟨hlo1.1, hlo1.2.1⟩ hlo1.2.2 (zc.slotEq.trans slot1)
  mset lastOracleSlot b.sPre.slot
  mset maxStaleness maxStaleness
  mset imBps imBps
  mset mmBps mmBps
  mset liqFeeBps liqFeeBps
  mset tradeFeeBps 0
  mset maxMoveBps maxMoveBps
  mset maxOi maxOi
  mset adlLong ADL_ONE
  mset adlShort ADL_ONE
  mset kLong K_ZERO
  mset kShort K_ZERO
  mset minMm minMm
  mset fundingCfg 0
  mset premiumEwma PREM_ZERO
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl (toDirty I.2) (nd 0) hd szLe wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl (toDirty I.2) (nd 1) hm ms wM
  refine ⟨_, ?_, ⟨d', m', hd', hm', dOwn.trans downer, dSz.trans dsize, mOwn.trans mowner, mSz.trans msize,
    dRead.trans ((Dex.read_eq_of_memStackOr hvd I.2 fun _ hx hy => not_inSpan_of_spansDisjoint hdm hy hx).trans
    rD2), mRead.trans I.1⟩, fun key h1 h2 => commitTx_not_writable_eq _ _ _ _ (by
      simp [cmMetas, mkMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])⟩
  have ld {off v : UInt64} (h : byteArrayReadU64 ix off.toNat = v) (fit : off.toNat + 8 ≤ 81 := by decide) :
      loadU64 b.ixSlice.ptr off b.sPre = .ok v b.sPre :=
    (loadU64_ok_iff ..).mpr ⟨((readIxWord b off (Nat.le_trans fit isz)).trans h).symm, rfl⟩
  have nge (k : UInt64) (hk : 113 ≤ k := by decide) : ¬ (b.ixSlice.len ≥ k) := fun h =>
    absurd (UInt64.le_iff_toNat_le.mp (UInt64.le_trans hk h)) (show ¬ 113 ≤ b.ixSlice.len.toNat by omega)
  rw [route_serialized bounds (by omega), op]
  have unpack : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.ixSlice, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack4 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl
  refine bind_step unpack (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (ixlen ▸ isz)))) ?_)
  simp only [nge 121, nge 123, nge 113, nge 155, nge 187, ↓reduceIte]
  refine bind_step (writable b (i := ⟨0, by decide⟩) (nd _) wD) (bind_step omD ?_)
  refine bind_step (bind_step (writable b (i := ⟨1, by decide⟩) (nd _) wM) omM) ?_
  refine bind_step ((Dex.require_quoteMint_ok_iff ..).mpr ⟨(congrArg Dex.quoteMint preD.symm).trans
    (quote.trans (b.lift_read_keyPtr (i := ⟨2, by decide⟩) (nd _)).symm), rfl⟩) ?_
  iterate 9 refine bind_step (ld ‹byteArrayReadU64 ix _ = _›) ?_
  iterate 13 first
    | refine bind_step (fwd_checkedAdd64 _ _ _ (by first | exact pA | exact pC)).run ?_
    | refine bind_step (guard (by simp [params])) ?_
    | refine bind_step (guard (by decide)) ?_
    | refine bind_step rfl ?_
  refine bind_step runQ (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (hqv ▸ pN)))) ?_)
  refine bind_step (fieldRun Dex.nextMarketId rD1) (bind_step (fwd_checkedAdd64 D.nextMarketId 1 s1 room).run ?_)
  refine bind_step rfl (bind_step zc.run ?_)
  iterate 7 refine bind_step rfl ?_
  exact bind_step clk rfl
theorem op14_windDown_certified (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET) (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (hB : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) : let metas := windDownMetas mktKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
          (matcherIxGuard : ByteArray → Prop),
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [] t) []) ∧
      (∃ a', (commitTx c metas [] t).accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧ Market.readBytes a'.data = { Market.readBytes a.data with
          status := STATUS_WINDDOWN }) ∧ ∀ key, key ≠ mktKey → (commitTx c metas [] t).accts key = c.accts key := by
  obtain ⟨t, disp, acct, frame⟩ := op14_startWindDown_constructive c pid mktKey a ha ho hs hm active stale hB
  exact ⟨t, disp, fun _ _ _ _ _ => ConstructiveAuto.agaveStep_of_exec hB (by simp) disp, acct, frame⟩
/-- Reachability of the wind-down trigger from an initialized Dex and a preallocated,
zero-magic, program-owned market account: Op 2 (`CreateMarket`) succeeds, a slot advance to any
`ns` strictly past `c.slot + maxStaleness` keeps the accounts, and then the permissionless Op 14
(`StartWindDown`) succeeds on the resulting chain.  Every intermediate chain is an explicit
function of `c` (`commitTx` of the actual entrypoint post-state, then a slot update). -/
theorem dex_to_windDown_reachable
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix)
    (ns : UInt64) (hns : c.slot.toNat + maxStaleness.toNat < ns.toNat) :
    let t1 := (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).2
    let c1 := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t1
    let c2 : Chain := { c1 with slot := ns }
    (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).1 = 0 ∧
    (∃ m', c2.accts mktKey = some m' ∧ m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
      (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).dex = dexKey ∧
      (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat
        < c2.slot.toNat) ∧
    ∃ t2, Core.entrypoint ACC_MEM_LO (serializeTx c2 (windDownMetas mktKey) [] windDownIx pid) =
        (0, t2) ∧
      ∃ a', (commitTx c2 (windDownMetas mktKey) [] t2).accts mktKey = some a' ∧
        a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        (Market.readBytes a'.data).status = STATUS_WINDDOWN ∧
        (Market.readBytes a'.data).dex = dexKey := by
  obtain ⟨t, hdisp, ⟨d', m', hd', hm', _, _, mown, msz, _, mRead⟩, _⟩ :=
    op2_initMarket_constructive c pid dexKey mktKey mintKey oracleKey d m distinct hd hm downer
      mowner dsize msize dmagic fresh quote room ix isz isz' op initPrice imBps mmBps liqFeeBps
      maxMoveBps maxOi maxStaleness minMm r1 r9 r17 r25 r33 r41 r49 r65 r73 params bounds
  simp only [TypedChainComposition.entrypoint_of_dispatch_ok hdisp]
  have hlast : (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat <
      ns.toNat := mRead ▸ hns
  obtain ⟨t2, hdisp2, -, ⟨a', ha', hao, has, hread⟩, -⟩ := op14_windDown_certified
    { commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t with slot := ns } pid mktKey m' hm' mown msz
    (by rw [mRead]) (by rw [mRead]) hlast
    (agaveTxBounds_of_slot_sizes (show 1 ≤ MAX_TX_ACCOUNTS by decide) (by decide) fun _ hk => by
      simp_all +decide [windDownMetas, Chain.acctOrEmpty])
  exact ⟨trivial, ⟨m', hm', mown, msz, by rw [mRead], by rw [mRead], by rw [mRead], hlast⟩, t2,
    TypedChainComposition.entrypoint_of_dispatch_ok hdisp2, a', ha', hao, has, by rw [hread], hread ▸ by rw [mRead]⟩
end Op2
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
