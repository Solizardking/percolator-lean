import Percolator.Verify.AbstractResolvedSweepGeneral

/-!
# Unconditional Op 16 (Zero-PnL) & Op 17 (Final) Constructive Steps (Issue #146 P1 #2)

Uses `sweep_resolved_general` to discharge `Core.dispatch` for:
- `op17_claimResolved_final_general`: final `ClaimResolved` with ZERO `insuranceAuth`/`bufferAuth` premises.
- `op16_resolveMarket_zero_pnl_general`: zero-PnL `ResolveMarket` with ZERO `insuranceAuth`/`bufferAuth` premises.
-/

namespace Percolator.Verify.TypedResolvedOp1617General

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open AbstractWindDownMulti TypedGeneralLiveness AbstractWindDownZeroPnlSweep AbstractWindDownZeroPnlResolve
open AbstractResolvedSweepHelpers AbstractResolvedSweepGeneral

private theorem floor_run_g {s : SvmState} {a b d : UInt64} (room : MathSpecs.StackRoom s 8)
    (hd : d ≠ 0) (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) := by
  obtain ⟨q, t, run, eq, _, _, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, fun a h => mem a fun hs => h (Or.inl hs)⟩

private theorem read_pre_g {c metas sg ix pid n} {α : Type} (codec : TypedStructCodec α)
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (le : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  simpa only [slot_acct b ha, TxSlotBundle.dataPtr] using ((slotFacts b i.isLt nd).readStruct codec le).symm

private theorem slot_prep_g {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    {a : ChainAcct} {sz : UInt64} {magic : UInt32} (nd : b.nonDup i = true)
    (ha : c.accts (b.key i) = some a) (ho : a.owner = pid) (hs : a.data.size = sz.toNat)
    (fit : 4 ≤ sz.toNat) (hm : byteArrayReadU32 a.data 0 = magic) :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic PErr.invalidMagic b.sPre = .ok () b.sPre ∧
      SpanValid (b.dataPtr i.val) sz ∧ sz.toNat ≤ (b.acct i).data.size := by
  have om := owned_magic b nd ha ho hs fit hm (err := PErr.invalidMagic)
  obtain ⟨-, -, -, -, -, -, hsp⟩ := b.lift_checkOwnedMagic nd fit om
  exact ⟨om, hsp, slot_acct b ha ▸ Nat.le_of_eq hs.symm⟩

private theorem op17_sweep_step {d m p : Ptr} (pf : Core.Kernels.Specs.PFrame d m p) {s7 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader}
    (hD7 : Dex.read s7 d = D) (hM7 : Market.read s7 m = M) (hH7 : PortfolioHeader.read s7 p = H)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED) (hSw : SweepFits D M) :
    ∃ t, Core.Kernels.sweepResolvedDust d m s7 = .ok () t ∧
      (Dex.read t d).magic = D.magic ∧
      (Market.read t m).magic = M.magic ∧ (Market.read t m).dex = M.dex ∧
      (Market.read t m).status = STATUS_RESOLVED ∧ (Market.read t m).totalPosPnl = 0 ∧
      (Market.read t m).realizedPool = 0 ∧ PortfolioHeader.read t p = H ∧
      MemStackOr s7 t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  have hDisj : ∀ {a sa b sb}, spansDisjoint a sa b sb → ∀ x, inSpan a sa x → inSpan b sb x → False :=
    fun h _ h1 h2 => by
      unfold spansDisjoint at h
      unfold inSpan at h1 h2
      omega
  obtain ⟨t, hsw, hMagD, hMagM, hDexM, hStT, hTpT, hRpT, -, mfSw⟩ :=
    sweep_resolved_general pf.vd pf.vm (hDisj pf.dm) hD7 hM7 hP hSt hSw
  have hH8 : PortfolioHeader.read t p = H :=
    (PortfolioHeader.read_eq_of_memStackOr
      ⟨pf.vp.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) pf.vp.2⟩ mfSw fun x hx hy =>
      let hxp : inSpan p PflOff.size x := ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
      hy.elim (fun h => hDisj pf.dp x h hxp) (fun h => hDisj pf.mp x h hxp)).trans hH7
  exact ⟨t, hsw, hMagD, hMagM, hDexM, hStT, hTpT, hRpT, hH8, mfSw⟩

/-- General final `ClaimResolved` (Op 17) covering ALL 4 combinations of `insuranceAuth = 0 / ≠ 0`
    and `bufferAuth = 0 / ≠ 0` (and both `rewardRecipient = 0 / ≠ 0`). -/
theorem op17_claimResolved_final_general (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (final : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl = (Market.readBytes m.data).totalPosPnl)
    (swFits : SweepFits (Dex.readBytes d.data) (Market.readBytes m.data)) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        (Dex.readBytes d'.data).magic = MAGIC_DEX ∧ (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
        (Market.readBytes m'.data).dex = dexKey ∧ (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
        (Market.readBytes m'.data).totalPosPnl = 0 ∧ (Market.readBytes m'.data).realizedPool = 0 ∧
        PortfolioHeader.readBytes f'.data =
          { PortfolioHeader.readBytes f.data with capital := (PortfolioHeader.readBytes f.data).capital + pay }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, flat, empty, positive⟩ := target
  let S := exitSetup (ix := op17Ix) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨active, marketId, marketKey⟩
  have room := S.room (k := 8) (by decide)
  obtain ⟨s1, runQ, fr1⟩ := floor_run_g room den payFits
  have hq : (UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)).toNat =
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat :=
    Nat.mod_eq_of_lt payFits
  obtain ⟨⟨rD, rM, rH, rL1, _⟩, _⟩ := rd s1 fr1
  obtain ⟨pre, scan⟩ := rd _ (MemStackOr.refl _ _)
  have hcond : ¬ (((Market.readBytes m.data).resolvedDen == 0 ||
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl == 0) = true) := by
    simpa only [Bool.or_eq_true, beq_iff_eq, den, false_or] using
      (UInt64.pos_iff_ne_zero.mp (show (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl > 0 from positive))
  generalize Dex.readBytes d.data = D0 at *
  generalize Market.readBytes m.data = M0 at *
  generalize PortfolioHeader.readBytes f.data = H0 at *
  generalize portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  subst rD rM rH rL1
  obtain ⟨s7, run, hD7, hM7, hH7, -, -, wall7⟩ := op17_before_sweep pf idxLt _ _ positive
    (hq.symm ▸ payPool) (hq.symm ▸ payResidual) (hq.symm ▸ capFits) (hq.symm ▸ totalCapFits)
    (Nat.le_of_eq (congrArg UInt64.toNat final)) active flat empty
  let pay : UInt64 := UInt64.ofNat ((Leg.read s1 (Core.Kernels.legPtrAt (S.slots.dataPtr 2) idx)).posPnl.toNat *
    (Market.read s1 (S.slots.dataPtr 1)).resolvedNum.toNat /
    (Market.read s1 (S.slots.dataPtr 1)).resolvedDen.toNat)
  have hSw7 : SweepFits
      { Dex.read s1 (S.slots.dataPtr 0) with
        totalResidual := (Dex.read s1 (S.slots.dataPtr 0)).totalResidual - pay
        totalCapital := (Dex.read s1 (S.slots.dataPtr 0)).totalCapital + pay }
      { Market.read s1 (S.slots.dataPtr 1) with
        realizedPool := (Market.read s1 (S.slots.dataPtr 1)).realizedPool - pay
        totalPosPnl := (Market.read s1 (S.slots.dataPtr 1)).totalPosPnl -
          (Leg.read s1 (Core.Kernels.legPtrAt (S.slots.dataPtr 2) idx)).posPnl } := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := swFits
    refine ⟨?_, h2, h3, h4, ?_⟩
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payPool)),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payResidual))]
      exact Nat.sub_le_sub_right h1 _
    · dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payResidual))]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le ..) _) h5
  obtain ⟨t, hsw, hMagD, hMagM, hDexM, hStT, hTpT, hRpT, hH8, mfSw⟩ :=
    op17_sweep_step pf hD7 hM7 hH7 (final ▸ UInt64.sub_self _) resolved hSw7
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    have parse := (fwd_parseAccounts_N 3 S (of_decide_eq_true rfl) strict PErr.aliasedAccounts).run
    refine bind_step (bind_step parse rfl) ?_
    refine checks _ _ ?_
    refine bind_step (fieldRun Market.status pre.rm) (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine scan _ _ (bind_step (fieldRun Leg.side pre.rl) (bind_step (fieldRun Leg.rawBasis pre.rl) ?_))
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr flat, beq_iff_eq.mpr empty⟩)) ?_
    refine bind_step (fieldRun Leg.posPnl pre.rl) (bind_step (fieldRun Market.resolvedNum pre.rm)
      (bind_step (fieldRun Market.resolvedDen pre.rm) ?_))
    rw [ite_eq_right hcond]
    exact bind_step runQ (run _ hsw)
  have hwall : MemStackOr s1 t (Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (Core.Kernels.legPtrAt (S.slots.dataPtr 2) idx)) :=
    wall7.trans_same (mfSw.weaken fun _ hx => hx.elim Or.inl (fun h => Or.inr (Or.inl h)))
  refine ⟨t, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  apply epi s1 t fr1 hwall
  intro d' m' f' eD eM eH _ _
  exact ⟨(congrArg Dex.magic eD).trans (hMagD.trans magic.1),
    (congrArg Market.magic eM).trans (hMagM.trans magic.2.1),
    (congrArg Market.dex eM).trans (hDexM.trans linked.1),
    (congrArg Market.status eM).trans hStT,
    (congrArg Market.totalPosPnl eM).trans hTpT,
    (congrArg Market.realizedPool eM).trans hRpT,
    eH.trans hH8⟩

/-- General zero-PnL `ResolveMarket` (Op 16) covering ALL 4 combinations of `insuranceAuth = 0 / ≠ 0`
    and `bufferAuth = 0 / ≠ 0` (and both `rewardRecipient = 0 / ≠ 0`). -/
theorem op16_resolveMarket_zero_pnl_general (c : Chain) (pid dexKey mktKey : Pubkey)
    (d m : ChainAcct) (distinct : dexKey ≠ mktKey) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0) (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0) (pnl0 : (Market.readBytes m.data).totalPosPnl = 0)
    (swFits : SweepFits (Dex.readBytes d.data) (Market.readBytes m.data))
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) = .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        (Dex.readBytes d'.data).magic = MAGIC_DEX ∧ (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
        (Market.readBytes m'.data).dex = dexKey ∧ (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
        (Market.readBytes m'.data).totalPosPnl = 0 ∧ (Market.readBytes m'.data).realizedPool = 0 := by
  let b : TxSlotBundle c (resolveMetas dexKey mktKey) [] resolveIx pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [resolveMetas, distinct])
  have wk (i : Fin 2) : metaIsWritable (resolveMetas dexKey mktKey) (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem (resolveMetas dexKey mktKey) i.isLt
      (match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  obtain ⟨ownD, dspan, dsLe⟩ := slot_prep_g b 0 rfl hd do' ds (by decide) dm
  obtain ⟨ownM, mspan, msLe⟩ := slot_prep_g b 1 rfl hm mo ms (by decide) mm
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    read_pre_g (svm_codec Dex) b (i := 0) rfl hd dsLe
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    read_pre_g (svm_codec Market) b (i := 1) rfl hm msLe
  let D := Dex.readBytes d.data
  let M := Market.readBytes m.data
  have hNum : (if M.realizedPool < M.totalPosPnl then M.realizedPool else M.totalPosPnl) = 0 := by
    rw [pnl0]
    simp
  let s1 := b.sPre.writeU64 (b.dataPtr 1 + Market.resolvedNumOff) 0
  let s2 := s1.writeU64 (b.dataPtr 1 + Market.resolvedDenOff) 0
  let s3 := s2.writeU8 (b.dataPtr 1 + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (b.dataPtr 1 + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_resolvedNum (b.dataPtr 1) 0 b.sPre s1 mspan rfl
  obtain ⟨rd2, w2⟩ := Market.read_after_set_resolvedDen (b.dataPtr 1) 0 s1 s2 mspan rfl
  obtain ⟨rd3, w3⟩ := Market.read_after_set_status (b.dataPtr 1) STATUS_RESOLVED s2 s3 mspan rfl
  obtain ⟨rd4, w4⟩ := Market.read_after_set_insFronted (b.dataPtr 1) 0 s3 s4 mspan rfl
  have rM4 : Market.read s4 (b.dataPtr 1) =
      { M with status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, insFronted := 0 } := by
    rw [rd4, rd3, rd2, rd1, ← preM]
  have disjDM : ∀ x, inSpan (b.dataPtr 0) Dex.size x → inSpan (b.dataPtr 1) Market.size x → False := by
    have hAv := Avoids.clean_slot (b := b) (i := (0 : Fin 2)) (dirty := [(1 : Fin 2)])
      (slot_data_span (i := (0 : Fin 2)) rfl (Nat.le_trans dsLe (Nat.le_add_right ..))) rfl (by decide)
    intro x h0 h1
    exact hAv x h0 (in_dirtyData_base (b := b) (dirty := [(1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
      (Nat.le_trans msLe (Nat.le_add_right ..)) h1)
  have mf4M : MemStackOr b.sPre s4 (inSpan (b.dataPtr 1) Market.size) :=
    ((struct_frame_span mspan (by decide) w1 fun _ h => h).trans_same
      (struct_frame_span mspan (by decide) w2 fun _ h => h)).trans_same
      ((struct_frame_span mspan (by decide) w3 fun _ h => h).trans_same
        (struct_frame_span mspan (by decide) w4 fun _ h => h))
  have rD4 : Dex.read s4 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr dspan mf4M (fun _ hx hy => disjDM _ hx hy)).trans preD.symm
  obtain ⟨s5, hs5, hMagD, hMagM, hDexM, hSt5, hTp5, hRp5, -, mf5⟩ :=
    sweep_resolved_general dspan mspan disjDM rD4 rM4 pnl0 rfl swFits
  have dirtyF : MemStackOr b.sPre s5 (dirtyData b [(0 : Fin 2), (1 : Fin 2)]) :=
    ((mf4M.weaken fun _ hx => Or.inr hx).trans_same mf5).weaken fun _ hx => by
      rcases hx with hx | hx
      · exact in_dirtyData_base (b := b) (dirty := [(0 : Fin 2), (1 : Fin 2)]) (i := (0 : Fin 2)) (by simp) rfl
          (Nat.le_trans dsLe (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (b := b) (dirty := [(0 : Fin 2), (1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
          (Nat.le_trans msLe (Nat.le_add_right ..)) hx
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () s5 := by
    unfold Core.SimpleOps.handleResolveMarket
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run <|
      bind_step (writable b (i := 0) rfl (wk 0)) (bind_step (writable b (i := 1) rfl (wk 1)) rfl)) <|
      bind_step ownD <| bind_step ownM <| bind_step ((Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex preM).symm.trans (linked.trans (b.lift_read_keyPtr (i := 0) rfl).symm), rfl⟩) <|
      bind_step (fieldRun Market.status preM.symm) <| bind_step (guard (beq_iff_eq.mpr wind)) <|
      bind_step (fieldRun Market.oiLong preM.symm) <| bind_step (fieldRun Market.oiShort preM.symm) <|
      bind_step (fieldRun Market.rawBasisLong preM.symm) <|
      bind_step (fieldRun Market.rawBasisShort preM.symm) <|
      bind_step (fieldRun Market.activeLegs preM.symm) <|
      bind_step (guard (by simp [ol, os, rl, rs, flat])) <|
      bind_step (fieldRun Market.realizedPool preM.symm) <|
      bind_step (fieldRun Market.totalPosPnl preM.symm) ?_
    rw [hNum, pnl0]
    exact bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl hs5)))
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 0 = true) hd (Nat.le_of_eq ds.symm) (wk 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 1 = true) hm (Nat.le_of_eq ms.symm) (wk 1)
  exact ⟨s5, (route_serialized bounds (by decide)).trans hRun, d', m', hd', hm', dOwn.trans do', mOwn.trans mo,
    slot_acct b (i := 0) hd ▸ dSz, slot_acct b (i := 1) hm ▸ mSz,
    (congrArg Dex.magic dRead).trans (hMagD.trans dm),
    (congrArg Market.magic mRead).trans (hMagM.trans mm),
    (congrArg Market.dex mRead).trans (hDexM.trans linked),
    (congrArg Market.status mRead).trans hSt5,
    (congrArg Market.totalPosPnl mRead).trans hTp5,
    (congrArg Market.realizedPool mRead).trans hRp5⟩

#print axioms op17_claimResolved_final_general
#print axioms op16_resolveMarket_zero_pnl_general

end Percolator.Verify.TypedResolvedOp1617General

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedOp1617General."
