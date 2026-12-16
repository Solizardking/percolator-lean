/- Three-slot preservation proofs for claimResolved, clearDeadLeg, and refreshLeg. -/
import Percolator.Verify.AbstractTradeWire1Cert
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.AbstractKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
/-- Exact credit balance of a typed DEX and portfolio pair. -/
def CreditDelta (s t : SvmState) (d p : Ptr) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
    (Dex.read s d).totalCapital.toNat =
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
    (Dex.read t d).totalCapital.toNat
theorem CreditDelta.trans {s u t : SvmState} {d p : Ptr}
    (a : CreditDelta s u d p) (b : CreditDelta u t d p) : CreditDelta s t d p := by
  unfold CreditDelta at *
  omega
theorem sync_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {slot : UInt64} {s t : SvmState}
    (room : StackRoom s 40) (run : syncLegMargins m p i slot s = .ok () t) : CreditDelta s t d p := by
  have credit := (syncLegMargins_sums pf hi slot s t room run).2.2.2.1
  have dex := (AbstractKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi slot s t room run).2.1
  unfold CreditDelta
  rw [dex]
  omega
open Lean Meta Elab Tactic in
elab "unlet_run " h:ident : tactic => withMainContext do
  let before ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
  evalTactic (← `(tactic| dsimp only at $h:ident))
  withMainContext do
    let after ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
    if before == after then throwError "unchanged run"
theorem winner_credit {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState} {pos ret : UInt64} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : CreditDelta s t d p :=
  AbstractTradeWire3.winner_credit f room h
theorem tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (slot pp r0 rr : UInt64) (h : tailK d m p i slot pp r0 s = .ok rr t) (room : StackRoom s 48) :
    CreditDelta s t d p := AbstractTradeWire3.tail_credit pf hi room h
theorem firewall_credit {d m p lp : Ptr} (f : Frame d m p lp) {s0 s t : SvmState} {D M H L}
    (c : Ctx s0 s d m p lp D M H L) {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64}
    (backed : H.capital.toNat + H.totalLockedMm.toNat ≤ D.totalCapital.toNat)
    (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) :
    CreditDelta s t d p := by
  obtain ⟨_, _, _, _, DX, MX, HX, LX, out, hH, _, hD, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s t ret c.rd c.rm c.rh c.rl h
  have freeBound := ld_le (loss - minU loss pp) H.capital
  have lockBound := ld_le (loss - minU loss pp - minU (loss - minU loss pp) H.capital) L.lockedMm
  unfold CreditDelta
  rw [c.rd, c.rh, out.rd, out.rh, hH, hD]
  dsimp only
  u64_arith
theorem fin_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (slot k pp r0 rr : UInt64) (h : finK d m p i slot k pp r0 s = .ok rr t) (room : StackRoom s 48) :
    CreditDelta s t d p := AbstractTradeWire3.fin_credit pf hi room h
theorem gain_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (slot k pp gain rr : UInt64)
    (room : StackRoom s 48) (h : (creditSatGain m pp gain >>= fun pn => finK d m p i slot k pn 0) s = .ok rr t) :
    CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn pn mid hg
  obtain ⟨_, spEq, _, cg⟩ := creditSatGain_spec f pp gain pn s mid c.rd c.rm c.rh c.rl hg
  have next := fin_credit pf hi slot k pn 0 rr h (StackRoom.of_sp_eq room spEq)
  unfold CreditDelta at next ⊢
  rwa [cg.rd, cg.rh] at next
def lossTail (d m p i slot k : Ptr) (ret : UInt64 × UInt64) : SolanaM UInt64 := do
  if ret.2 > 0 then
    if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
      Market.set_status m STATUS_WINDDOWN
  finK d m p i slot k ret.1 ret.2
theorem loss_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (slot k pp loss rr : UInt64)
    (ab : Bool) (room : StackRoom s 48) (backed : (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s
    p).totalLockedMm.toNat ≤ (Dex.read s d).totalCapital.toNat)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i slot k) s = .ok rr t) : CreditDelta s
    t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn ret mid hl
  have balance := firewall_credit f c backed locked hl
  obtain ⟨_, _, _, _, D, M, H, L, cl, _, _, _, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s mid ret c.rd c.rm c.rh c.rl hl
  unfold CreditDelta at balance
  rw [cl.rd, cl.rh] at balance
  have c := c.trans cl
  have sr : StackRoom mid 48 := StackRoom.of_sp_eq room
    ((TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1 _ _ _ _ _ hl)
  unfold lossTail at h
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    have next := fin_credit pf hi slot k ret.1 ret.2 rr h (by
      first | exact sr | exact StackRoom.of_sp_eq sr (storeU8_sp hk))
    unfold CreditDelta at next ⊢
    rw [c.rd, c.rh] at next
    omega
theorem settle_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} {slot rr : UInt64}
    {ab : Bool} (room : StackRoom s 56) (backed : (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s
    p).totalLockedMm.toNat ≤ (Dex.read s d).totalCapital.toNat)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat)
    (h : settleAndRefreshLeg d m p i slot ab s = .ok rr t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize kEq : s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
      Market.kLongOff else Market.kShortOff) = k at h
    split at h
    · bdn gain mid hm
      have step := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm).2
      have c := c.stackOnly f step.2.1
      have next := gain_credit pf hi slot k _ gain rr (StackStep.room_after room step.1) h
      unfold CreditDelta at next ⊢
      rwa [c.rd, c.rh] at next
    · split at h
      · bdn loss mid hm
        have step := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm).2
        have c := c.stackOnly f step.2.1
        have next := loss_credit pf hi slot k _ loss rr ab (StackStep.room_after room step.1)
          (by rwa [c.rd, c.rh]) (by rwa [c.rl, c.rh]) h
        unfold CreditDelta at next ⊢
        rwa [c.rd, c.rh] at next
      · exact fin_credit pf hi slot k _ 0 rr h (room.mono (by decide))
  · exact tail_credit pf hi slot _ 0 rr h (room.mono (by decide))
theorem CreditDelta.of_reads {s t : SvmState} {d p : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hp : PortfolioHeader.read t p = PortfolioHeader.read s p) :
    CreditDelta s t d p := by simp only [CreditDelta, hd, hp]
theorem stack_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : CreditDelta s t d p :=
  .of_reads (Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id))
    (PortfolioHeader.read_eq_of_memStackOr (pf.leg (i := 0) (by decide)).vp mem (fun _ _ => id))
theorem free_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) : CreditDelta s t d p := by
  obtain ⟨_, _, _, _, hp, hd, _⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact .of_reads hd hp
theorem sweep_capital_eq {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (h : sweepResolvedDust d m s = .ok () t) :
    (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : DX.totalCapital = (Dex.read s d).totalCapital) (h : tail st = .ok () t) :
        (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd]
        exact eq
    repeat' (first | ctx_peel_step h | split at h)
    all_goals exact finish c rfl h
  · fin
    rw [c.rd]
theorem sweep_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) : CreditDelta s t d p := by
  unfold CreditDelta
  rw [sweep_capital_eq pf h, (sweepResolvedDust_id pf h).2.1]
theorem claim_tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    have next := (free_credit pf hi hf).trans (sweep_credit pf h)
    unfold CreditDelta at next ⊢
    rw [c.rd, c.rh] at next
    u64_arith
theorem probe_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s sM s5 t : SvmState} (slot : UInt64)
    (mem : MemStackOr s sM (fun _ => False)) (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold CreditDelta
  rw [c.rd, c.rh]
theorem close_credit {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (long : Bool) (raw : UInt64) (wd : Bool)
    (room : StackRoom s 16) (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
    Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw
    wd) s = .ok () t) : CreditDelta s t d p := by
  have run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw wd s =
      .ok () t := by
    cases long
    all_goals exact h
  obtain ⟨_, _, _, _, writes, _⟩ := InvMkt.closeSide_effect long pf.vm room run
  exact .of_reads (Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes)
    (closeSingleLegSide_id pf long raw wd room h).2.1
theorem clear_tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) : CreditDelta s t d p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  bdn result mid hs
  have sr : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  have next := (sync_credit pf hi sr hs).trans (free_credit pf hi h)
  unfold CreditDelta at next ⊢
  rwa [c.rd, c.rh] at next
theorem clear_rest_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : CreditDelta s t d p := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    exact (close_credit pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run).trans
      (clear_tail_credit pf hi slot
        (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
          (room.mono (by decide)) run).2) tail)
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
