import Percolator.Verify.AbstractWindDownAndLivenessB

namespace Percolator.Verify.AbstractWindDownAndLiveness
open LeanSVM LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto TxCommitFrame
open TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.ChainLiveness (serializeTx_slot_accIsWritable)
open Core.Kernels.Specs in
theorem op17_before_sweep {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s : SvmState}
    (pay posPnl : UInt64) (hpos : 0 < posPnl.toNat) (hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    (hRes : pay.toNat ≤ (Dex.read s d).totalResidual.toNat)
    (hCap : (PortfolioHeader.read s p).capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : (Dex.read s d).totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hPP : posPnl.toNat ≤ (Market.read s m).totalPosPnl.toNat)
    (act : (Leg.read s (Core.Kernels.legPtrAt p i)).active ≠ 0)
    (flat : (Leg.read s (Core.Kernels.legPtrAt p i)).side = SIDE_FLAT)
    (raw : (Leg.read s (Core.Kernels.legPtrAt p i)).rawBasis = 0) :
    ∃ post, (∀ (finish : SolanaM Unit) {t}, finish post = .ok () t → (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
        if posPnl > 0 then let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0
        Core.Kernels.freeLegIfEmpty p i
        finish) s = .ok () t) ∧
      Dex.read post d = { Dex.read s d with
        totalResidual := (Dex.read s d).totalResidual - pay, totalCapital := (Dex.read s d).totalCapital + pay } ∧
      Market.read post m = { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay, totalPosPnl := (Market.read s m).totalPosPnl - posPnl } ∧
      PortfolioHeader.read post p =
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay } ∧
      Leg.read post (Core.Kernels.legPtrAt p i) =
        (if (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
          else { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 }) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (Core.Kernels.legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨s4, c4, hk⟩ : ∃ s4, Ctx s s4 d m p (Core.Kernels.legPtrAt p i)
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay, totalCapital := (Dex.read s d).totalCapital + pay }
        { Market.read s m with realizedPool := (Market.read s m).realizedPool - pay }
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay }
        (Leg.read s (Core.Kernels.legPtrAt p i)) ∧
      ∀ {β : Type} (k : SolanaM β) {r : β} {s' : SvmState}, k s4 = .ok r s' → (if pay > 0 then (do
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
        k) else k) s = .ok r s' := by
    by_cases hp : pay > 0
    · obtain ⟨_, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.realizedPoolOff) hRP
      obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm h1
      have c1 := Ctx.init.wM f (by decide) (by decide) rd1 w1
      obtain ⟨_, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
        (c1.rd ▸ hRes : pay.toNat ≤ (Dex.read s1 d).totalResidual.toNat)
      obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
      have c2 := c1.wD f (by decide) (by decide) (c1.rd ▸ rd2) w2
      obtain ⟨_, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p) (off := PortfolioHeader.capitalOff)
        (c2.rh ▸ hCap : (PortfolioHeader.read s2 p).capital.toNat + pay.toNat < 2 ^ 64)
      obtain ⟨rd3, -, -, -, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp h3
      have c3 := c2.wH f (by decide) (by decide) (c2.rh ▸ rd3) w3
      obtain ⟨_, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalCapitalOff)
        (c3.rd ▸ hTC : (Dex.read s3 d).totalCapital.toNat + pay.toNat < 2 ^ 64)
      obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd h4
      exact ⟨s4, c3.wD f (by decide) (by decide) (by simpa only [c3.rd] using rd4) w4,
        @fun _ k _ _ h => ite_eq_left hp ▸ bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 h)))⟩
    · have hz := u64_eq_zero_of_not_pos hp
      subst hz
      exact ⟨s, by simpa using (Ctx.init : Ctx s s d m p _ _ _ _ _), @fun _ k _ _ h => ite_eq_right hp ▸ h⟩
  obtain ⟨_, s5, h5⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.totalPosPnlOff)
    (s := s4) (c4.rm ▸ hPP : posPnl.toNat ≤ (Market.read s4 m).totalPosPnl.toNat)
  obtain ⟨rd5, -, -, -, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm h5
  have c5 := c4.wM f (by decide) (by decide) (c4.rm ▸ rd5) w5
  have h6 : Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0 s5 =
      .ok () (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) := rfl
  obtain ⟨hr6, w6⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl h6
  have c6 := c5.wL f (by decide) (by decide) (c5.rl ▸ hr6) w6
  obtain ⟨s7, h7⟩ := op17_freeLeg_total p i _
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ := Core.Kernels.Specs.freeLegIfEmpty_spec pf i hi _ s7 h7
  have wall6 := op17_wall_of_ctx f c6
  refine ⟨s7, fun _ _ run => hk _ (ite_eq_left (Core.Kernels.Specs.u64_pos_iff.mpr hpos) ▸
      bind_step h5 (bind_step h6 (bind_step h7 run))),
    dd7.trans c6.rd, mm7.trans c6.rm, hh7.trans c6.rh, ?_,
    fun j hj hne => (o7 j hj hne).trans (op17_other_leg pf hi hj hne wall6),
    wall6.trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7)⟩
  by_cases hl : (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0
  · exact (ite_eq_left hl).symm ▸ z7 (c6.rl ▸ ⟨act, flat, raw, rfl, hl⟩)
  · rw [ite_eq_right hl, nz7 fun h => hl ((congrArg Leg.lockedMm c6.rl).symm.trans h.2.2.2.2), c6.rl]
/-- A resolved-market claim for a flat leg with positive PnL pays
`posPnl * resolvedNum / resolvedDen` into portfolio capital. -/
theorem op17_claimResolved_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size = Dex.size.toNat ∧
      m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat) (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Dex.readBytes d.data).totalResidual.toNat) (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := (Market.readBytes m.data).realizedPool - pay
          totalPosPnl :=
            (Market.readBytes m.data).totalPosPnl - (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := op17Ix) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ := MathSpecs.mulDiv64_succeeds_full L.posPnl M.resolvedNum M.resolvedDen
    S.slots.sPre den payFits (S.room (k := 8) (by decide))
  have frame1 : MemStackOr S.slots.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack hstk
  obtain ⟨pre, scan⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨⟨rD, rM, rH, rL, _⟩, _⟩ := rd s1 frame1
  obtain ⟨t, finish, tD, tM, tH, tL, _, tW⟩ := op17_before_sweep pf idxLt (s := s1) q L.posPnl
    target.2.2.2.2.2 (by rwa [rM, hq]) (by rwa [rD, hq]) (by rwa [rH, hq]) (by rwa [rD, hq])
    (rM ▸ Nat.le_of_lt pnlRemains) (rL ▸ target.1) (rL ▸ target.2.2.2.1) (rL ▸ target.2.2.2.2.1)
  have pnlNonzero : (Market.read t (S.slots.dataPtr 1)).totalPosPnl ≠ 0 := by
    rw [show Market.read t (S.slots.dataPtr 1) = _ from tM, rM]
    exact fun h => Nat.ne_of_gt (Nat.sub_pos_of_lt pnlRemains)
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt pnlRemains)) ▸ congrArg UInt64.toNat h)
  have sweep : Core.Kernels.sweepResolvedDust (S.slots.dataPtr 0) (S.slots.dataPtr 1) t = .ok () t :=
    bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (ite_eq_right (fun h => pnlNonzero (beq_iff_eq.mp h)) ▸ rfl)
  have hcond : ¬ ((M.resolvedDen == 0 || L.posPnl == 0) = true) := fun h => ((Bool.or_eq_true _ _).mp h).elim
    (fun h => den (beq_iff_eq.mp h)) fun h =>
      Nat.lt_irrefl 0 (congrArg UInt64.toNat (beq_iff_eq.mp h) ▸ target.2.2.2.2.2 : 0 < (0 : UInt64).toNat)
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO S.slots.sPre = .ok () t := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <| bind_step (guard (beq_iff_eq.mpr resolved)) <| scan _ _ <|
      bind_step (fieldRun Leg.side pre.rl) <| bind_step (fieldRun Leg.rawBasis pre.rl) <|
      bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1, beq_iff_eq.mpr target.2.2.2.2.1⟩)) <|
      bind_step (fieldRun Leg.posPnl pre.rl) <| bind_step (fieldRun Market.resolvedNum pre.rm) <|
      bind_step (fieldRun Market.resolvedDen pre.rm) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ (finish _ sweep)
  have hqpay : q = UInt64.ofNat (L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat) :=
    (show q.toNat = L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat from hq) ▸ UInt64.ofNat_toNat.symm
  refine ⟨t, (route_serialized bounds (by decide)).trans hrun, epi s1 t frame1 tW fun _ _ _ eD eM eH eL eO => ?_⟩
  exact ⟨by rw [eD, tD, rD, hqpay], by rw [eM, tM, rM, hqpay], by rw [eH, tH, rH, hqpay], by rw [eL, tL, rL], eO⟩
end Percolator.Verify.AbstractWindDownAndLiveness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownAndLiveness."
