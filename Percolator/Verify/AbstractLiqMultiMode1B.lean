import Percolator.Verify.AbstractLiqMultiMode1A
namespace Percolator.Verify.AbstractLiqMultiMode1B
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers
  AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiExistsB AbstractLiqMultiExistsC
  AbstractLiqMultiExistsG AbstractLiqMultiExistsH LeanSVM.Input LeanSVM.Verify.HandlerAuto AbstractLiqMultiMode1A
theorem multiLeg_mode1_wire_prefix {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s)
    {t post : SvmState} {nM : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
      (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M H' L')
    (hc : H'.capital = 0) (hl : L'.lockedMm = 0) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode (bind_step (guard (by decide)) (bind_step h.qty
    (bind_step h.checks (bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint
    (bind_step h.distinct (bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock
    (bind_step h.oracle (bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx))) ?_))))))))))))))))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step (TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
      Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
      (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm))
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi))) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr' ?_ next
  simp (config := {decide := true}) only [multiLegMode1Next, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana, beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or,
    decide_false, UInt64.sub_self, Bool.or_self, Bool.and_self, ge_iff_le, gt_iff_lt]
  all_goals rfl
/-! ### 3. Constructive Multi-Leg Mode 1 Liquidation -/
private theorem freshSetup_below_lift {d m p lp mkt pid trail count : Ptr}
    {sIn t u : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (fT : Frame d m p lp) (roomA : StackRoom (freshSetupState mkt pid trail count t) 1944)
    (ct : Ctx sIn t d m p lp D M H L) (amem : MemStackOr t (freshSetupState mkt pid trail count t) (fun _ => False))
    (hb : Below (freshSetupState mkt pid trail count t) u (fun _ => False)) :
    MemStackOr (freshSetupState mkt pid trail count t) u (fun _ => False) ∧
      MemStackOr sIn u (Op17Wall d m p lp) ∧ Ctx sIn u d m p lp D M H L := by
  have wAu : MemStackOr (freshSetupState mkt pid trail count t) u (fun _ => False) :=
    MemBelowSpOr.to_memStackOr hb.1 roomA.2
  exact ⟨wAu, ((op17_wall_of_ctx fT ct).trans_same (amem.weaken fun _ => False.elim)).trans_same
    (wAu.weaken fun _ hf => hf.elim), (ct.stackOnly fT amem).stackOnly fT wAu⟩
private theorem freshSetup_below_cells {mkt pid trail count : Ptr} {t u : SvmState}
    (roomT : StackRoom t 208) (hb : Below (freshSetupState mkt pid trail count t) u (fun _ => False)) :
    let a := freshSetupState mkt pid trail count t
    u.readU64 a.stackSp = pid ∧ u.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    u.readU64 (a.stackSp + 16) = 1 ∧ u.readU64 (t.stackSp - 8) = mkt := by
  let a := freshSetupState mkt pid trail count t
  have r1A := roomT.1
  have r2A : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have aspEq : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
  have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (Nat.le_trans (by decide) r1A)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have aspN : a.stackSp.toNat = t.stackSp.toNat - 48 := by
    rw [aspEq, u64_sub_toNat_noWrap (by
      change 40 ≤ (t.stackSp - 8).toNat
      omega), tsp]
    omega
  have cell (c : Ptr) (hlo : a.stackSp.toNat ≤ c.toNat) (hhi : c.toNat + 8 ≤ 12884901888) :
      u.readU64 c = a.readU64 c := cell_eq hb hlo hhi (fun _ _ hf => hf)
  have off (o : UInt64) (ho : o.toNat ≤ 16) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
    have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by
      change _ + _ < 2 ^ 64
      omega)
    exact cell _ (by omega) (by omega)
  obtain ⟨r0, r1, r2, -, -, r3⟩ := freshSetup_reads_gen mkt pid trail count t roomT
  exact ⟨by simpa only [u64_add_0] using (off 0 (by decide)).trans (by simpa only [u64_add_0] using r0),
    (off 8 (by decide)).trans r1, (off 16 (by decide)).trans r2,
    (cell (t.stackSp - 8) (by
      change a.stackSp.toNat ≤ (t.stackSp - 8).toNat
      omega) (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)).trans r3⟩
/-- Shared multi-leg Mode 1 post-settle freshness + effective-qty + notional calculation,
reused by both `multiLeg_mode1_constructive_framed` and `multiLeg_mode1_general_constructive_framed`. -/
theorem multiLeg_mode1_fresh_notional_exists {dex mkt victim kp ko tokProg : AccountView}
    {pid nAcc trailStart i slot : UInt64} {sIn t : SvmState} {D1 : Dex} {M M1 : Market} {H1 : PortfolioHeader}
    {L L1 : Leg} (qf : AbstractTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp))
    (hi : i.toNat < 8) (hrm : Market.read sIn (AccountView.dataPtr mkt) = M)
    (ct : Ctx sIn t (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1)
    (roomT : StackRoom t 1992) (hnine : decide (nAcc ≥ 9) = true)
    (hguards : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
      AccountView.nextCursor tokProg u = .ok kp u ∧ AccountView.nextCursor kp u = .ok ko u ∧
      (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) u = .ok trailStart u)
    (pubkeys : ∀ u, MemStackOr sIn u (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
        (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
      u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey u (AccountView.keyPtr mkt) = L.market)
    (nonzero : mkt ≠ 0)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
        inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (hM1Fields : M1.magic = M.magic ∧ M1.marketId = M.marketId ∧ M1.dex = M.dex ∧ M1.markPrice = M.markPrice ∧
      M1.lastOracleSlot = M.lastOracleSlot ∧ M1.maxStaleness = M.maxStaleness ∧ M1.imBps = M.imBps ∧
      M1.mmBps = M.mmBps ∧ M1.liqFeeBps = M.liqFeeBps ∧ M1.minMm = M.minMm ∧ M1.oiLong = M.oiLong ∧
      M1.oiShort = M.oiShort ∧ M1.rawBasisLong = M.rawBasisLong ∧ M1.rawBasisShort = M.rawBasisShort ∧
      M1.kLong = M.kLong ∧ M1.kShort = M.kShort)
    (hL1Fields : L1.side = L.side ∧ L1.rawBasis = L.rawBasis ∧ L1.market = L.market ∧ L1.bankruptMark = 0 ∧
      L1.entryK = kSideOf L1 M1 ∧ L1.postOracle = (if M1.lastOracleSlot == slot then 1 else 0) ∧
      L1.lastRefreshSlot = slot ∧ L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps)
    (magic : M.magic = MAGIC_MARKET)
    (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (sideNe : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (hNotFit : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64) (hfitT : SyncFits L1 M1 H1)
    (h1Bound : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64)
    (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) mkt pid
        slot trailStart (if nAcc > 9 then nAcc - 9 else 0) i j sIn) :
    let tc : UInt64 := if nAcc > 9 then nAcc - 9 else 0
    let a := freshSetupState mkt pid trailStart tc t
    ∃ (b e v : SvmState) (eff notional : UInt64),
      a.stackSp ≠ 0 ∧ a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
      a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (t.stackSp - 8) = mkt ∧
      multiLegMode1Setup mkt pid tokProg nAcc t = .ok a.stackSp a ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) a.stackSp slot 0 false a = .ok () b ∧
      sideEffQty (AccountView.dataPtr mkt) L.side L.rawBasis b = .ok eff e ∧ eff.toNat = effNat L M ∧
      mulDiv64Ceil eff M.markPrice POS_SCALE e = .ok notional v ∧
      notional.toNat = (eff.toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 ∧
      Ctx sIn b (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1 ∧
      Ctx sIn v (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1 ∧
      Below a v (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) ∧ StackRoom v 1008 := by
  have pfT := qf.pfL
  have fT := pfT.leg hi
  obtain ⟨hMagic, -, -, hMark, hSlot, hStale, hImBps, hMmBps, -, hMinMm, hOiL, hOiS, hRawL, hRawS, hKL, hKS⟩ :=
    hM1Fields
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hL1Fields
  let tc : UInt64 := if nAcc > 9 then nAcc - 9 else 0
  let a := freshSetupState mkt pid trailStart tc t
  obtain ⟨-, nz, ast, amem⟩ := freshSetup_exists mkt pid trailStart tc t (roomT.mono (by omega))
  have wO : MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) := op17_wall_of_ctx fT ct
  have setup : multiLegMode1Setup mkt pid tokProg nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := ko) (kp := kp) (roomT.mono (by omega)) hnine fun X hX =>
      hguards X (wO.trans_same (hX.weaken fun _ => False.elim))
  have roomA : StackRoom a 1944 := ast.room_after (roomT.mono (by omega))
  obtain ⟨r0, r1, r2, -, -, r3⟩ := freshSetup_reads_gen mkt pid trailStart tc t (roomT.mono (by omega))
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) a.stackSp slot u) := fun u hb => by
    obtain ⟨_, wU, cu⟩ := freshSetup_below_lift fT roomA ct amem hb
    obtain ⟨own, sz, mkey⟩ := pubkeys u (quadL qf hi wU)
    obtain ⟨c0, c8, c16, cHead⟩ := freshSetup_below_cells (roomT.mono (by omega)) hb
    exact ⟨suppliedOf mkt nonzero (liveFacts cu fT.vl (pid := u.readU64 a.stackSp) (slot := slot) (c0 ▸ own) sz
      (hMagic.trans magic) (l1.symm ▸ sideNe) (l2.symm ▸ risk) l4 l5 l6 (hSlot ▸ hStale ▸ fresh) l8 hfitT)
      c16 c8 cHead (mkey.trans (l3.symm.trans (congrArg Leg.market cu.rl).symm))⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists pfT hi ct wO
    (roomT := roomT.mono (by omega)) (rem := 1500) l7 hTargetSup siblings
    (fun j hj hne hsib hmEq u hbu =>
      let ⟨_, wU, hcu⟩ := freshSetup_below_lift fT roomA ct amem hbu
      let ⟨b1, b2, b3, b4⟩ := h1Bound j hj hne
      multiLeg_sibFacts_of_settled (M := M) pfT hi hj hne hcu wU hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        hrm mktHdr mktHdrValid b1 b2 b3 b4)
    (fun j hj hne hsib _ =>
      let ⟨b1, b2, b3, b4⟩ := h1Bound j hj hne
      multiLeg_sibTrailFit_of_settled hsib b1 b2 b3 b4)
    mktHdr mktHdrValid
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L sideNe risk (roomB.mono (by omega))
  have eroom : StackRoom e 72 := effStep.1.room_after (roomB.mono (by omega))
  have effVal' : eff.toNat = effNat L M := by
    rw [effVal]
    unfold effNat
    simp only [hOiL, hOiS, hRawL, hRawS]
  obtain ⟨notional, v, notRun, notVal, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff M.markPrice POS_SCALE e (by decide) (effVal' ▸ hNotFit) (eroom.mono (by omega))
  have belowAB : Below a b (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) :=
    hb.weaken fun _ => False.elim
  exact ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, effVal', notRun, notVal, cb,
    (cb.stackOnly fT effStep.2.1).stackOnly fT (memStackOr_false_of_stack notMem),
    (belowAB.trans (sideEffQty_belowSp (roomB.mono (by omega)) effRun)).trans
      (mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun),
    (effStep.1.trans notStep).room_after (roomB.mono (by omega))⟩
theorem diff_add_le_of_sum_le {tot x y n : UInt64} (hxy : x.toNat + y.toNat ≤ tot.toNat)
    (hfit : (if tot ≥ x then tot - x else 0).toNat + n.toNat < 2 ^ 64) :
    y.toNat ≤ ((if tot ≥ x then tot - x else 0) + n).toNat := by
  have hge : tot ≥ x := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfit, ite_eq_left hge, UInt64.toNat_sub_of_le _ _ hge]
  omega
end Percolator.Verify.AbstractLiqMultiMode1B
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1B."
