import Percolator.Verify.AbstractLiveRefreshA
/-! The mark-to-market prefix of `settleAndRefreshLeg` and active-market non-bankrupt settlement. -/
namespace Percolator.Verify.AbstractLiveRefresh
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiCoverA AbstractLiqMultiCoverB
open AbstractLiqMultiFinalA Percolator.Verify.AbstractWindDownAndLiveness
open AbstractLiqMultiExistsA
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiqForwardHelpers
private theorem eval_bind {α β : Type} {op : SolanaM α} {s t : SvmState} {a : α}
    (h : op s = .ok a t) (k : α → SolanaM β) : (op >>= k) s = k a t := by
  change (match op s with | .ok a u => k a u | .err e u => .err e u) = _
  rw [h]
/-- Pure state after the mark-to-market prefix, before realizing positive PnL. -/
def markedD (D : Dex) (H : PortfolioHeader) (L : Leg) (M : Market) : Dex :=
  if kSideOf L M < L.entryK then solventD D H L M else D
def markedM (H : PortfolioHeader) (L : Leg) (M : Market) : Market :=
  if kSideOf L M < L.entryK then solventM H L M
  else { M with totalPosPnl := M.totalPosPnl + winGain L M }
def markedH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  if kSideOf L M < L.entryK then solventH H L M else H
def markedL (H : PortfolioHeader) (L : Leg) (M : Market) : Leg :=
  { (if kSideOf L M < L.entryK then solventL H L M else L) with entryK := kSideOf L M }
def markedPnl (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M < L.entryK then L.posPnl - solventBurn L M else L.posPnl + winGain L M
/-- Overflow/underflow obligations for the solvent-loss waterfall. -/
structure LossFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  posTot : L.posPnl.toNat ≤ M.totalPosPnl.toNat
  locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat
  debit : (solventDebit H L M).toNat ≤ D.totalCapital.toNat
  insurance : M.insurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  totalInsurance : D.totalInsurance.toNat + (solventDebit H L M).toNat < 2 ^ 64
  pool : M.realizedPool.toNat + (solventDebit H L M).toNat < 2 ^ 64
  residual : D.totalResidual.toNat + (solventDebit H L M).toNat < 2 ^ 64
/-- The mark-to-market prefix of settlement, isolated to expose its constructive witness. -/
def markLeg (d m p i : Ptr) : SolanaM UInt64 := do
  let side ← Leg.get_side (legPtrAt p i)
  let raw ← Leg.get_rawBasis (legPtrAt p i)
  let pp ← Leg.get_posPnl (legPtrAt p i)
  if side != SIDE_FLAT && raw > 0 then
    let k ← loadU64 m (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
    let entry ← Leg.get_entryK (legPtrAt p i)
    let pp ← if k > entry then do
        let gain ← mulDiv64Sat raw (k - entry) (POS_SCALE * K_SCALE)
        creditSatGain m pp gain
      else if entry > k then do
        let loss ← mulDiv64CeilSat raw (entry - k) (POS_SCALE * K_SCALE)
        let (r, _) ← settleFirewallLoss d m p (legPtrAt p i) pp loss false
        pure r
      else pure pp
    Leg.set_entryK (legPtrAt p i) k
    pure pp
  else pure pp
theorem mark_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s0 s : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat)
    (fits : kSideOf L M < L.entryK → LossFits D M H L) :
    ∃ t, markLeg d m p i s = .ok (markedPnl L M) t ∧
      Ctx s0 t d m p (legPtrAt p i) (markedD D H L M) (markedM H L M) (markedH H L M) (markedL H L M) ∧ StackRoom t 48 ∧
      (∀ slot, settleAndRefreshLeg d m p i slot false s =
        (do
          let pp ← markLeg d m p i
          let r ← realizeWinnerPnl d m p pp
          Leg.set_posPnl (legPtrAt p i) r
          syncLegMargins m p i slot
          pure 0) s) := by
  have f := pf.leg hi
  have rs : Leg.get_side (legPtrAt p i) s = .ok L.side s := fieldRun Leg.side c.rl
  have rr : Leg.get_rawBasis (legPtrAt p i) s = .ok L.rawBasis s := fieldRun Leg.rawBasis c.rl
  have rp : Leg.get_posPnl (legPtrAt p i) s = .ok L.posPnl s := fieldRun Leg.posPnl c.rl
  have re : Leg.get_entryK (legPtrAt p i) s = .ok L.entryK s := fieldRun Leg.entryK c.rl
  have act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro side risk
  have loadK := Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
    M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  change loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
    .ok (kSideOf L M) s at loadK
  by_cases loss : kSideOf L M < L.entryK
  · obtain ⟨q, a, qr, qv, qs⟩ := mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M)
      (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
    have qe : q = coverLossU L M := by
      apply UInt64.toNat_inj.mp
      rw [coverLossU_toNat, legLossNat, ite_eq_left loss]
      exact qv
    subst qe
    have ca := c.stackOnly f qs.2.1
    have fit := fits loss
    obtain ⟨b, br, bsp, cb⟩ := solvent_firewall_exists f ca solvent fit.posTot fit.locked fit.debit
      fit.insurance fit.totalInsurance fit.pool fit.residual
    obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f cb (kSideOf L M)
    have roomT : StackRoom t 48 :=
      ((qs.1.room_after (room.mono (by omega))).of_sp_eq bsp).of_sp_eq esp
    have run : markLeg d m p i s = .ok (markedPnl L M) t := by
      unfold markLeg
      refine bind_step rs (bind_step rr (bind_step rp ?_))
      rw [ite_eq_left act]
      refine bind_step loadK (bind_step re ?_)
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt loss)), ite_eq_left loss]
      rw [eval_bind qr, eval_bind br]
      exact bind_step rfl (bind_step er (by simp [markedPnl, loss]))
    refine ⟨t, run, ?_, roomT, ?_⟩
    · simpa only [markedD, markedM, markedH, markedL, solventD, solventM, solventH, solventL, loss, ↓reduceIte] using ct
    · intro slot
      rw [eval_bind run]
      unfold settleAndRefreshLeg
      simp only [eval_bind rs, eval_bind rr, eval_bind rp, act, ↓reduceIte, eval_bind loadK, eval_bind re]
      rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt loss)), ite_eq_left loss]
      rw [eval_bind qr, eval_bind br]
      rw [ite_eq_right (by decide : ¬ (0 : UInt64) > 0), eval_bind er]
      simp only [markedPnl, loss, ↓reduceIte]
  · by_cases win : L.entryK < kSideOf L M
    · obtain ⟨g, a, gr, gs, gm⟩ := coverMulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
        (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
      obtain ⟨gv, -⟩ := mulDiv64Sat_spec (by decide) (room.mono (by omega)) gr
      have ca := c.stackOnly f gm
      obtain ⟨pp, b, br⟩ : ∃ pp b, creditSatGain m L.posPnl g a = .ok pp b := ⟨_, _, rfl⟩
      obtain ⟨rfl, bsp, -, cb⟩ := creditSatGain_spec f _ _ _ _ _ ca.rd ca.rm ca.rh ca.rl br
      have gain : winGain L M = satAddGain g L.posPnl M.totalPosPnl := by
        rw [winGain, ite_eq_left win, winRawGain, ← gv, UInt64.ofNat_toNat]
      obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f (ca.trans cb) (kSideOf L M)
      have run : markLeg d m p i s = .ok (markedPnl L M) t := by
        unfold markLeg
        refine bind_step rs (bind_step rr (bind_step rp ?_))
        rw [ite_eq_left act]
        refine bind_step loadK (bind_step re ?_)
        rw [ite_eq_left win]
        exact bind_step gr (bind_step br (bind_step er (by simp [markedPnl, loss, gain])))
      refine ⟨t, run, ?_, ((gs.room_after (room.mono (by omega))).of_sp_eq bsp).of_sp_eq esp, ?_⟩
      · simpa only [markedD, markedM, markedH, markedL, loss, ↓reduceIte, gain] using ct
      · intro slot
        rw [eval_bind run]
        unfold settleAndRefreshLeg
        simp only [eval_bind rs, eval_bind rr, eval_bind rp, act, ↓reduceIte, eval_bind loadK, eval_bind re]
        rw [ite_eq_left win]
        rw [eval_bind gr, eval_bind br, eval_bind er]
        simp only [markedPnl, loss, ↓reduceIte, gain]
    · have gain : winGain L M = 0 := by simp [winGain, win]
      obtain ⟨t, er, esp, ct⟩ := ctx_set_Leg_entryK f c (kSideOf L M)
      have run : markLeg d m p i s = .ok (markedPnl L M) t := by
        unfold markLeg
        refine bind_step rs (bind_step rr (bind_step rp ?_))
        rw [ite_eq_left act]
        refine bind_step loadK (bind_step re ?_)
        rw [ite_eq_right win, ite_eq_right loss]
        exact bind_step rfl (bind_step er (by simp [markedPnl, loss, gain]))
      refine ⟨t, run, ?_, (room.mono (by omega)).of_sp_eq esp, ?_⟩
      · simpa only [markedD, markedM, markedH, markedL, loss, ↓reduceIte, gain, UInt64.add_zero] using ct
      · intro slot
        rw [eval_bind run]
        unfold settleAndRefreshLeg
        simp only [eval_bind rs, eval_bind rr, eval_bind rp, act, ↓reduceIte, eval_bind loadK, eval_bind re]
        rw [ite_eq_right win, ite_eq_right loss]
        rw [eval_bind er]
        simp only [markedPnl, loss, ↓reduceIte, gain, UInt64.add_zero]
/-- An accepted live mark, with positive open interest on the refreshed side.
There is deliberately no bound on the age of `lastOracleSlot`. -/
structure LiveMarket (M : Market) (L : Leg) : Prop where
  active : M.status = STATUS_ACTIVE
  oi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  price : 0 < M.markPrice.toNat
  accepted : 0 < M.lastOracleSlot.toNat
/-- All premises are pure record/arithmetic facts, independent of successful execution.
The finite `Payout` relation includes all three winner branches, including deferred PnL. -/
structure LiveFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  loss : kSideOf L M < L.entryK → LossFits D M H L
  payout : PayoutFits (markedD D H L M) (markedM H L M) (markedH H L M) (markedPnl L M)
  margins : ∀ D' M' H' r, Payout (markedD D H L M) (markedM H L M) (markedH H L M) (markedPnl L M) D' M' H' r → SyncFits
    { markedL H L M with posPnl := r } M' H'
/-- Active-market non-bankrupt settlement, for solvent losses, zero delta and saturated gains.
Winner realization may pay from the pool, front insurance, or retain the entire pending PnL. -/
theorem settle_live_nonbankrupt_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 56) (live : LiveMarket M L)
    (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat) (nonbankrupt : legShortfallNat H L M = 0)
    (fits : LiveFits D M H L) :
    ∃ t D' M' H' L', settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D' M' H' L' ∧ L'.lastRefreshSlot = curSlot ∧
      L'.side = L.side ∧ L'.rawBasis = L.rawBasis ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) := by
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c room side risk solvent fits.loss
  have active : (markedM H L M).status = STATUS_ACTIVE := by
    unfold markedM
    split
    · exact live.active
    · exact live.active
  obtain ⟨r, b, D1, M1, H1, br, cb, pay⟩ := winner_exists (pf.leg hi) ca (roomA.mono (by omega))
    (markedPnl L M) active fits.payout
  have step := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p
    (markedPnl L M) (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb r
  have sideM : (markedL H L M).side = L.side := by
    unfold markedL
    split
    · rfl
    · rfl
  have rawM : (markedL H L M).rawBasis = L.rawBasis := by
    unfold markedL
    split
    · rfl
    · rfl
  obtain ⟨t, nM, nI, tr, -, -, ct, -, -⟩ := AbstractWindDownLosingLeg.syncLegMargins_act_exists pf hi curSlot cu
    (step.room_after roomA |>.of_sp_eq usp) (sideM ▸ side) (rawM ▸ risk) (fits.margins _ _ _ _ pay)
  refine ⟨t, _, _, _, _, ?_, ct, rfl, sideM, rawM, fun j hj ne => Ctx.other_leg pf hi hj ne.symm ct⟩
  rw [expand curSlot]
  exact bind_step ar (bind_step br (bind_step ur (bind_step tr rfl)))
end Percolator.Verify.AbstractLiveRefresh
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveRefresh."
