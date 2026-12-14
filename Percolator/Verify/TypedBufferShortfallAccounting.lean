import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedLiqMultiLegFinal
import Percolator.Verify.TypedCoreInsBufLink
import Percolator.Verify.TypedCoreLiveOpsDischarge

/-!
Bad-debt accounting uses an unbounded ghost counter. The on-chain counter wraps.
A charge is the capped genuine shortfall, never the gross loss or an LP withdrawal.

Cross-market settlement intentionally depends on transaction order: free capital belongs
to the portfolio and the first settlement consumes it first. Only the target's positive
PnL and locked margin enter its waterfall. A sibling's unrealized gain is unavailable
until winner realization credits shared capital. Freshness does not realize that gain.
The sibling-frame theorem below preserves its entire leg, including locked margin and PnL.

The trace theorem extracts its ledger from compiled handler executions on the tracked
market. Bankruptcy events retain the actual settlement, its computed genuine shortfall
and the committed pre-buffer. LP cash movements, dust routing and non-bankrupt operations
supply zero-charge events. Exact ghost conservation composes with the wrapping counter.
-/
namespace Percolator.Verify.TypedBufferShortfallAccounting

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- Saturating natural subtraction expresses the genuine shortfall. -/
def genuineShortfall (loss posPnl freeCapital lockedMm : Nat) : Nat :=
  loss - posPnl - freeCapital - lockedMm

/-- No arithmetic in the collateral waterfall wraps. -/
theorem waterfall_shortfall_toNat (loss pos cap lock : UInt64) :
    let pb := minU loss pos
    let fd := minU (loss - pb) cap
    let ld := minU (loss - pb - fd) lock
    (loss - pb - fd - ld).toNat = genuineShortfall loss.toNat pos.toNat cap.toNat lock.toNat := by
  dsimp only
  have pb := minU_toNat loss pos
  have r1 := UInt64.toNat_sub_of_le loss (minU loss pos)
    (UInt64.le_iff_toNat_le.mpr (pb ▸ Nat.min_le_left _ _))
  have fd := minU_toNat (loss - minU loss pos) cap
  have r2 := UInt64.toNat_sub_of_le (loss - minU loss pos) (minU (loss - minU loss pos) cap)
    (UInt64.le_iff_toNat_le.mpr (fd ▸ Nat.min_le_left _ _))
  have ld := minU_toNat (loss - minU loss pos - minU (loss - minU loss pos) cap) lock
  have r3 := UInt64.toNat_sub_of_le
    (loss - minU loss pos - minU (loss - minU loss pos) cap)
    (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock)
    (UInt64.le_iff_toNat_le.mpr (ld ▸ Nat.min_le_left _ _))
  have accounting := TypedLiqMultiLegFinal.waterfallNat_accounting
    loss.toNat pos.toNat cap.toNat lock.toNat
  dsimp [TypedLiqMultiLegFinal.waterfallNat] at accounting
  unfold genuineShortfall
  omega

/-- The exact compiled write-off projection, including the wrapping counter. -/
theorem compiled_writeOff_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (ab : Bool) {s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : writeOffShortfall d m sf ab s = .ok ret t) :
    ∃ D' N, Ctx s t d m p lp D' N H L ∧ ret = sf ∧
      N.buffer = M.buffer - minU sf M.buffer ∧
      N.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer ∧
      (sf ≠ 0 → ab = true) := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret ab s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨hn, ha, D', N, c, _, hN, _⟩
  · exact ⟨D, M, c, hr, by rw [hz, minU_zero_left, UInt64.sub_zero],
      by rw [hz, minU_zero_left, UInt64.add_zero], fun h => (h hz).elim⟩
  · exact ⟨D', N, c, hr, by rw [hN], by rw [hN], fun _ => ha⟩

/-- The firewall preserves its exact charge through the subsequent loser credit. -/
theorem compiled_firewall_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    (Market.read t m).buffer = M.buffer - minU ret.2 M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid + minU ret.2 M.buffer := by
  let pb := minU loss pos
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, _⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨D2, M2, c2, hr, hb, hc, _⟩ := compiled_writeOff_counter f _ _ ab c.rd c.rm c.rh c.rl hk
  have c := c.trans c2
  bd
  obtain ⟨D3, M3, c, _, _, hM3, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  rw [c.rm, hM3]
  cases he
  dsimp only
  rw [hr, hb, hc, hM1]
  exact ⟨rfl, rfl⟩

/-- A successful compiled bankruptcy firewall charges exactly the capped genuine
shortfall. The counter equality is UInt64 addition, hence modulo `2^64`. -/
theorem compiled_bankruptcy_firewall_buffer_charge_exact {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : settleFirewallLoss d m p lp pos loss true s = .ok ret t) :
    let sf := genuineShortfall loss.toNat pos.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min sf M.buffer.toNat
    let uncovered := sf - charge
    ret.2.toNat = sf ∧ charge + uncovered = sf ∧
      (Market.read t m).buffer.toNat + charge = M.buffer.toNat ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid + minU ret.2 M.buffer ∧
      (Market.read t m).cumBadDebtPaid.toNat = (M.cumBadDebtPaid.toNat + charge) % 2 ^ 64 := by
  dsimp only
  obtain ⟨_, hs, _⟩ := settleFirewallLoss_spec f pos loss true s t ret hD hM hH hL run
  have hsNat := congrArg UInt64.toNat hs
  rw [waterfall_shortfall_toNat] at hsNat
  obtain ⟨hb, hc⟩ := compiled_firewall_counter f pos loss true hD hM hH hL run
  have ch := minU_toNat ret.2 M.buffer
  rw [hsNat] at ch
  have le : (minU ret.2 M.buffer).toNat ≤ M.buffer.toNat := ch ▸ Nat.min_le_right _ _
  refine ⟨hsNat, by omega, ?_, hc, ?_⟩
  · rw [hb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le), ch]
    omega
  · rw [hc, UInt64.toNat_add, ch]

/-- The same compiled write-off rejects any positive shortfall when bankruptcy is disabled. -/
theorem nonbankrupt_writeOff_never_charges {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (run : writeOffShortfall d m sf false s = .ok ret t) :
    sf = 0 ∧ ret = 0 ∧ Market.read t m = M := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret false s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨_, bad, _⟩
  · exact ⟨hz, hr.trans hz, c.rm⟩
  · cases bad

/-- Winner realization preserves the bad-debt projections, including when fronting insurance. -/
theorem winner_counter_frame {d m p lp : Ptr} (f : Frame d m p lp)
    (pos ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    (Market.read t m).buffer = M.buffer ∧ (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have out := realizeWinnerPnl_spec f pos ret s t hD hM hH hL room run
  rcases out with ⟨_, c⟩ | ⟨_, _, D', M', H', c, _, _, _, _, branches⟩
  · rw [c.rm]
    exact ⟨rfl, rfl⟩
  · rw [c.rm]
    rcases branches with ⟨_, _, he, _⟩ | ⟨_, he, _⟩
    all_goals
      rw [he]
      exact ⟨rfl, rfl⟩

/-- The tail after shortfall settlement performs winner realization and margin synchronization. -/
theorem tail_counter_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p i cur pp sf s = .ok ret t) :
    ret = sf ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s1 hk
  have frame := winner_counter_frame f pp v hD hM hH hL (room.mono (by omega)) hk
  obtain ⟨D1, M1, H1, c, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s s1 hD hM hH hL (room.mono (by omega)) hk)
  rw [c.rm] at frame
  have step := hRW _ _ _ _ (room.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have room1 := StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))
  bdn v2 s2 hk2
  obtain ⟨_, _, _, _, c2, _⟩ := syncLegMargins_spec pf hi cur _ s2 c.rd c.rm c.rh c.rl room1 hk2
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, c2.rm ▸ frame⟩

/-- Updating the target's entry price cannot affect either bad-debt field. -/
theorem fin_counter_frame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur k pp sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 48)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p i cur k pp sf s = .ok ret t) :
    ret = sf ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact tail_counter_frame pf hi cur pp sf ret c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq room (storeU64_sp hk)) hRW h

/-- Exact endpoint accounting for a compiled settlement's returned genuine shortfall. -/
def ChargeEffect (M N : Market) (sf : UInt64) : Prop :=
  N.buffer = M.buffer - minU sf M.buffer ∧
    N.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer

/-- A zero-shortfall settlement preserves both projections. -/
theorem chargeEffect_zero {M N : Market}
    (hb : N.buffer = M.buffer) (hc : N.cumBadDebtPaid = M.cumBadDebtPaid) : ChargeEffect M N 0 := by
  simpa [ChargeEffect, minU_zero_left] using And.intro hb hc

/-- The two financial projections tracked by the shortfall ledger. -/
def BadDebtFieldsEq (M N : Market) : Prop :=
  N.buffer = M.buffer ∧ N.cumBadDebtPaid = M.cumBadDebtPaid

private def BdAt (m : Ptr) (s : SvmState) : UInt64 × UInt64 :=
  ((Market.read s m).buffer, (Market.read s m).cumBadDebtPaid)

private theorem bdAt_eq_iff {m : Ptr} {s t : SvmState} :
    BdAt m t = BdAt m s ↔ BadDebtFieldsEq (Market.read s m) (Market.read t m) :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

private theorem bdAt_of_stack {d m p : Ptr} (pf : PFrame d m p)
    {s s' : SvmState} (mem : MemStackOr s s' (fun _ => False)) :
    BdAt m s' = BdAt m s := by
  simp only [BdAt, Market.read_eq_of_memStackOr pf.vm mem fun _ _ h => h.elim]

private theorem raw_badDebtFields {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : TypedKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect pf hi room run
  rw [c.rm]
  exact ⟨rfl, rfl⟩

private theorem free_badDebtFields {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  rw [(TypedTradeWire3.freeLegIfEmpty_pres pf hi run).2.1]
  exact ⟨rfl, rfl⟩

private theorem dmp_commit_market {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (u : TypedTradeWire1.DMPCtx c metas sg ix pid)
    (writes : MemStackOr u.b.sPre post
      (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))) :
    ∃ m2, (commitTx c metas sg post).accts (u.b.key 1) = some m2 ∧
      TypedChainComposition.mktOf m2 = Market.read post (u.b.dataPtr 1) := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => TypedTradeWire1.dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  exact ⟨m2, hm2, read⟩

/-- The exact saturated ceiling loss computed by the compiled settlement kernel. -/
def settlementLoss (M : Market) (L : Leg) : UInt64 :=
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  if (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true ∧ L.entryK > k then
    UInt64.ofNat (min (2 ^ 64 - 1)
      ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat))
  else 0

/-- The returned shortfall retains the input leg's exact loss and collateral waterfall. -/
def SettlementExact (M : Market) (H : PortfolioHeader) (L : Leg) (ret : UInt64) : Prop :=
  ret.toNat = genuineShortfall (settlementLoss M L).toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat

/-- Full compiled settlement, including the optional wind-down and margin synchronization. -/
theorem compiled_settle_charge_effect {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases active : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [active, ↓reduceIte] at h
    ctx_peel h
    have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = k at h
    have kread : s.readU64
        (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
        (if L.side == SIDE_LONG then M.kLong else M.kShort) := by
      split
      · exact congrArg Market.kLong hM
      · exact congrArg Market.kShort hM
    have keq := hks.symm.trans kread
    by_cases gain : k > L.entryK
    · simp only [gain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, step⟩ := mulDiv64Sat_spec hd (room.mono (by omega)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨_, spB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k pn 0 ret c.rd c.rm c.rh c.rl
        (StackStep.room_after room (StackStep.of_sp step.1 spB)) hRW h
      rw [hr]
      refine ⟨chargeEffect_zero hb hc, ?_⟩
      have noLoss : ¬ L.entryK > k := by
        have gainNat := UInt64.lt_iff_toNat_lt.mp gain
        intro loss
        have lossNat := UInt64.lt_iff_toNat_lt.mp loss
        omega
      unfold SettlementExact settlementLoss
      rw [← keq]
      simp [noLoss, genuineShortfall]
    · simp only [gain, ↓reduceIte] at h
      by_cases lossBranch : L.entryK > k
      · simp only [lossBranch, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨lossNat, step⟩ := mulDiv64CeilSat_spec hd (room.mono (by omega)) hk1
        have lossEq : settlementLoss M L = loss := by
          apply UInt64.toNat_inj.mp
          have bound : min (2 ^ 64 - 1)
              ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
                (POS_SCALE * K_SCALE).toNat) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
          simpa only [settlementLoss, ← keq, active, lossBranch, and_self, ↓reduceIte,
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound] using lossNat.symm
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        have eff := compiled_firewall_counter f L.posPnl loss ab c.rd c.rm c.rh c.rl hk2
        obtain ⟨_, sfEq, _, _, D1, M1, H1, L1, cB, _⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        rw [cB.rm] at eff
        have c := c.trans cB
        have st : StackStep s sB 8 := StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2)
        have finish {sC : SvmState} {N : Market}
            (cC : Ctx s sC d m p (legPtrAt p i) D1 N H1 L1)
            (frames : N.buffer = M1.buffer ∧ N.cumBadDebtPaid = M1.cumBadDebtPaid)
            (roomC : StackRoom sC 48)
            (run : finK d m p i cur k x.1 x.2 sC = .ok ret t) :
            ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
          obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k x.1 x.2 ret
            cC.rd cC.rm cC.rh cC.rl roomC hRW run
          rw [hr]
          refine ⟨⟨hb.trans (frames.1.trans eff.1), hc.trans (frames.2.trans eff.2)⟩, ?_⟩
          unfold SettlementExact
          rw [lossEq, sfEq, waterfall_shortfall_toNat]
        by_cases positive : x.2 > 0
        · simp only [positive, ↓reduceIte] at h
          ctx_peel h
          by_cases flip : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [flip, ↓reduceIte] at h
            setM Market.read_after_set_status
            exact finish c ⟨rfl, rfl⟩
              (StackStep.room_after room (StackStep.of_sp st (storeU8_sp hk))) h
          · simp only [flip, Bool.false_eq_true, ↓reduceIte] at h
            exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
        · simp only [positive, ↓reduceIte] at h
          exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
      · simp only [lossBranch, ↓reduceIte] at h
        obtain ⟨hr, hb, hc⟩ := fin_counter_frame pf hi cur k _ 0 ret hD hM hH hL
          (room.mono (by omega)) hRW h
        rw [hr]
        refine ⟨chargeEffect_zero hb hc, ?_⟩
        unfold SettlementExact settlementLoss
        rw [← keq]
        simp [lossBranch, genuineShortfall]
  · simp only [active, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hr, hb, hc⟩ := tail_counter_frame pf hi cur _ 0 ret hD hM hH hL
      (room.mono (by omega)) hRW h
    rw [hr]
    refine ⟨chargeEffect_zero hb hc, ?_⟩
    simp [SettlementExact, settlementLoss, active, genuineShortfall]

/-- Handler provenance fixes all settlement pointers and collateral reads to the
actual serialized transaction. Its pre-state differs only in stack memory. -/
def TransactionSettlementOrigin
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n) (M : Market) (sf : UInt64) : Prop :=
  ∃ (i cur : UInt64) (ab : Bool) (s t : SvmState),
    i.toNat < 8 ∧ Market.read b.sPre (b.dataPtr 1) = M ∧
    MemStackOr b.sPre s (fun _ => False) ∧
    findLegLoop (b.dataPtr 2) (Market.read s (b.dataPtr 1)).marketId 0 s = .ok i s ∧
    settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i cur ab s = .ok sf t ∧
    SettlementExact M (PortfolioHeader.read b.sPre (b.dataPtr 2))
      (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) sf

/-- Event provenance packages the originating transaction and its actual market slot. -/
def EventSettlementOrigin (c : Chain) (key : Pubkey) (M : Market) (sf : UInt64) : Prop :=
  ∃ (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (n : Nat) (b : TxSlotBundle c metas sg ix pid n) (hs : 1 < n),
    key = b.key ⟨1, hs⟩ ∧ TransactionSettlementOrigin b M sf

/-- Exact transaction provenance is extracted at the compiled settlement boundary. -/
theorem transaction_settlement_origin
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {sf : UInt64} {M : Market}
    (preM : Market.read b.sPre (b.dataPtr 1) = M)
    (mem : MemStackOr b.sPre s (fun _ => False)) (room : StackRoom s 56)
    (find : findLegLoop (b.dataPtr 2) (Market.read s (b.dataPtr 1)).marketId 0 s = .ok i s)
    (run : settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i cur ab s = .ok sf t) :
    TransactionSettlementOrigin b M sf := by
  have exactSf := (compiled_settle_charge_effect pf hi cur ab rfl rfl rfl rfl room run).2
  have market := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ bad => bad.elim)
  obtain ⟨header, legs⟩ := TypedLiqId.pfl_read_frame pf mem (fun _ _ bad => bad.elim)
  unfold SettlementExact at exactSf
  rw [market, preM, header, legs i hi] at exactSf
  exact ⟨i, cur, ab, s, t, hi, preM, mem, find, run, exactSf⟩

/-- Full compiled bankruptcy settlement exposes its computed loss and capped charge. -/
theorem compiled_bankruptcy_settle_buffer_charge_exact {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur true s = .ok ret t) :
    let loss := settlementLoss M L
    let sf := genuineShortfall loss.toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min ret.toNat M.buffer.toNat
    let uncovered := ret.toNat - charge
    ret.toNat = sf ∧ charge = min ret.toNat M.buffer.toNat ∧
      uncovered = ret.toNat - charge ∧ charge + uncovered = ret.toNat ∧
      (loss = 0 → ret = 0) ∧ ChargeEffect M (Market.read t m) ret := by
  obtain ⟨effect, exactSf⟩ := compiled_settle_charge_effect pf hi cur true hD hM hH hL room run
  refine ⟨exactSf, rfl, rfl, ?_, ?_, effect⟩
  · have := Nat.min_le_left ret.toNat M.buffer.toNat
    omega
  · intro zero
    apply UInt64.toNat_inj.mp
    simpa [SettlementExact, zero, genuineShortfall] using exactSf

/-- All successful settlement calls with `allowBankrupt = false` preserve buffer
and counter. These are the calls used by refresh, trade, matcher trade, and takeover.
This theorem is at the shared compiled kernel boundary. -/
theorem nonbankrupt_settle_never_charges_buffer {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur false s = .ok ret t) :
    ret = 0 ∧ (Market.read t m).buffer = M.buffer ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have spec := settleAndRefreshLeg_spec pf hi cur false s t ret hD hM hH hL room hSF hRW run
  have zero : ret = 0 := by
    by_cases hz : ret = 0
    · exact hz
    · have bad := spec.2.1 hz
      cases bad
  have eff := compiled_settle_charge_effect pf hi cur false hD hM hH hL room run
  exact ⟨zero, by simpa [ChargeEffect, zero, minU_zero_left] using eff.1⟩

/-- Whole-leg isolation applies to the compiled bankruptcy firewall, independently
of how much free capital or target margin it consumes. -/
theorem compiled_firewall_sibling_frame {d m p : Ptr} (pf : PFrame d m p)
    {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨_, _, _, _, D', M', H', L', c, _⟩ :=
    settleFirewallLoss_spec (pf.leg hi) pos loss true s t ret rfl rfl rfl rfl run
  exact c.other_leg pf hi hj hne

/-- Free capital after a waterfall, using the exact Nat model of the compiled kernel. -/
def remainingCapital (loss pnl cap : Nat) : Nat := cap - min (loss - min loss pnl) cap

/-- Two identical losses, each larger than its isolated lock, compete for shared
capital. With capital 10, losses 10 and locks 2, the first shortfall is 0 and the
second is 8. Swapping transaction order swaps which market owes that shortfall.
Sibling locked margin and unrealized gains are excluded from `genuineShortfall`.
Realizing an 8-unit sibling gain first would instead cover the later shortfall. -/
theorem cross_bankruptcy_sibling_frame_and_nat_order
    {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      (genuineShortfall 10 0 10 2,
        genuineShortfall 10 0 (remainingCapital 10 0 10) 2) = (0, 8) ∧
      (genuineShortfall 10 0 (remainingCapital 10 0 10) 2,
        genuineShortfall 10 0 10 2) = (8, 0) ∧
      genuineShortfall 10 0 (remainingCapital 10 0 10 + 8) 2 = 0 := by
  have frame := compiled_firewall_sibling_frame pf hi hj hne pos loss run
  exact ⟨congrArg Leg.lockedMm frame, congrArg Leg.posPnl frame, rfl, rfl, rfl⟩

/-- An accounting event records the gross shortfall and buffer before its charge.
LP cash movements and dust routing use a zero-shortfall event. -/
structure ShortfallEvent where
  shortfall : Nat
  bufferPre : Nat

/-- The bad-debt debit, independent of other changes in buffer cash. -/
def ShortfallEvent.charge (e : ShortfallEvent) : Nat := min e.shortfall e.bufferPre

/-- Loss that the buffer cannot cover is recorded rather than silently discarded. -/
def ShortfallEvent.uncovered (e : ShortfallEvent) : Nat := e.shortfall - e.charge

/-- The unbounded ghost sum counts charges, including after the UInt64 counter wraps. -/
def ghostBadDebtPaid (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.charge).sum

/-- Sum of genuine shortfalls, before the buffer cap. -/
def sumGenuineShortfalls (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.shortfall).sum

/-- The explicit remainder in the capped waterfall. -/
def sumUncovered (events : List ShortfallEvent) : Nat := (events.map ShortfallEvent.uncovered).sum

/-- Per-step counter certificates compose independently of buffer cash movements.
This relation requires an endpoint counter certificate for every step. It is not
an unconditional refinement theorem for serialized Core handler execution. -/
inductive CounterTrace : Market → List ShortfallEvent → Market → Prop where
  | nil (M : Market) : CounterTrace M [] M
  | cons {M N P : Market} {e : ShortfallEvent} {es : List ShortfallEvent}
      (counter : N.cumBadDebtPaid = M.cumBadDebtPaid + UInt64.ofNat e.charge)
      (tail : CounterTrace N es P) : CounterTrace M (e :: es) P

/-- Exact additive waterfall conservation does not require sufficient buffer. -/
theorem event_trace_conservation (events : List ShortfallEvent) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have bound : e.charge ≤ e.shortfall := Nat.min_le_left _ _
    simp only [ghostBadDebtPaid, sumUncovered, sumGenuineShortfalls, List.map_cons, List.sum_cons] at *
    simp only [ShortfallEvent.uncovered] at *
    omega

/-- The sufficient-buffer corollary is separate from unconditional conservation. -/
theorem event_trace_sufficient_buffer (events : List ShortfallEvent)
    (enough : ∀ e ∈ events, e.shortfall ≤ e.bufferPre) :
    ghostBadDebtPaid events = sumGenuineShortfalls events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have he : e.charge = e.shortfall := Nat.min_eq_left (enough e (by simp))
    have ht := ih (fun x hx => enough x (List.mem_cons_of_mem e hx))
    simp only [ghostBadDebtPaid, sumGenuineShortfalls, List.map_cons, List.sum_cons] at *
    rw [he, ht]

/-- Modular correspondence from any initial ghost value, so traces can be concatenated. -/
theorem counterTrace_modular {M N : Market} {events : List ShortfallEvent}
    (trace : CounterTrace M events N) (initialGhost : Nat)
    (initial : M.cumBadDebtPaid.toNat = initialGhost % 2 ^ 64) :
    N.cumBadDebtPaid.toNat = (initialGhost + ghostBadDebtPaid events) % 2 ^ 64 := by
  induction trace generalizing initialGhost with
  | nil M => simpa [ghostBadDebtPaid] using initial
  | @cons M N P e es counter tail ih =>
    have step : N.cumBadDebtPaid.toNat = (initialGhost + e.charge) % 2 ^ 64 := by
      rw [counter, UInt64.toNat_add, UInt64.toNat_ofNat', initial]
      exact (Nat.add_mod _ _ _).symm
    have result := ih (initialGhost + e.charge) step
    simpa only [ghostBadDebtPaid, List.map_cons, List.sum_cons, Nat.add_assoc] using result

/-- Trace accounting with explicit per-step counter certificates. Initialization is
zero here. For an existing market use `counterTrace_modular` with its initial ghost.
The conservation and sufficient-buffer conclusions remain exact after counter wrap. -/
theorem counter_certificate_trace_conservation {M N : Market} {events : List ShortfallEvent}
    (trace : CounterTrace M events N) (initial : M.cumBadDebtPaid = 0) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      N.cumBadDebtPaid.toNat = ghostBadDebtPaid events % 2 ^ 64 ∧
      (ghostBadDebtPaid events < 2 ^ 64 → N.cumBadDebtPaid.toNat = ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) := by
  have start : M.cumBadDebtPaid.toNat = 0 % 2 ^ 64 := by simp [initial]
  have modular := counterTrace_modular trace 0 start
  simp only [Nat.zero_add] at modular
  exact ⟨event_trace_conservation events, modular,
    fun bound => modular.trans (Nat.mod_eq_of_lt bound), event_trace_sufficient_buffer events⟩

/-- Every actual compiled settlement supplies its counter certificate without any
counter-effect assumption. The returned shortfall has already passed the own-PnL,
free-capital and target-locked-margin waterfall. -/
theorem compiled_settle_counter_certificate {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {ret : UInt64} (room : StackRoom s 56) :
    settleAndRefreshLeg d m p i cur ab s = .ok ret t →
      (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid +
        UInt64.ofNat (ShortfallEvent.charge ⟨ret.toNat, (Market.read s m).buffer.toNat⟩) := by
  intro run
  have eff := compiled_settle_charge_effect pf hi cur ab rfl rfl rfl rfl room run
  have charge : UInt64.ofNat (ShortfallEvent.charge ⟨ret.toNat, (Market.read s m).buffer.toNat⟩) =
      minU ret (Market.read s m).buffer := by
    rw [← UInt64.ofNat_toNat (x := minU ret (Market.read s m).buffer), minU_toNat]
    rfl
  rw [charge]
  exact eff.1.2

/-- Unconditional equality between charges and shortfalls would be false. -/
theorem exhausted_buffer_counterexample :
    ShortfallEvent.charge ⟨10, 3⟩ = 3 ∧ ShortfallEvent.uncovered ⟨10, 3⟩ = 7 ∧
      ShortfallEvent.charge ⟨10, 3⟩ ≠ (10 : Nat) := by
  decide

open LeanSVM.Input TypedChainComposition in
/-- Buffer LP deposits change cash, but cannot increment bad-debt payments. -/
theorem compiled_depositBuffer_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, _, _, _, _, _, pre, result⟩ := TypedVaultSpecs.handleDepositBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, _, _, read⟩ := result.stateCommit
  have counter := congrArg Market.cumBadDebtPaid read
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, b.acct 1, m2, pre.stPresent, hm2, counter⟩

open LeanSVM.Input TypedChainComposition in
/-- Buffer LP withdrawals are cash exits, not bad-debt charges. -/
theorem compiled_withdrawBuffer_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, _, _, _, _, _, _, _, _, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, _, _, read⟩ := result.stateCommit
  have counter := congrArg Market.cumBadDebtPaid read
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, b.acct 1, m2, pre.stPresent, hm2, counter⟩

/-- Each compiled dust-routing stage leaves the bad-debt counter unchanged. -/
theorem dust_counter_frame (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) :
    (TypedDustRouting.dustSweepSpec hasIns hasBuf hasRew D M).2.cumBadDebtPaid = M.cumBadDebtPaid := by
  have residual (d : Dex) (m : Market) :
      (TypedDustRouting.stageResidual hasIns hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageResidual
    repeat (first | split | rfl)
  have insurance (d : Dex) (m : Market) :
      (TypedDustRouting.stageOrphanIns hasIns hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageOrphanIns
    repeat (first | split | rfl)
  have buffer (d : Dex) (m : Market) :
      (TypedDustRouting.stageOrphanBuf hasIns hasBuf hasRew d m).2.cumBadDebtPaid = m.cumBadDebtPaid := by
    unfold TypedDustRouting.stageOrphanBuf
    repeat (first | split | rfl)
  unfold TypedDustRouting.dustSweepSpec
  exact (buffer _ _).trans ((insurance _ _).trans (residual D M))

open TypedChainComposition TypedBufferNavAndBounty in
/-- The complete resolution routing record preserves the counter, even when buffer
cash is routed to insurance or rewards. -/
theorem resolved_routing_counter_frame {m1 m2 : ChainAcct} (routing : BufResolvedRouting m1 m2) :
    (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  have route := routing.2
  rw [route]
  split
  · rw [dust_counter_frame]
    dsimp only [bufPreSweep]
    split
    all_goals rfl
  · dsimp only [bufPreSweep]
    split
    all_goals rfl

open LeanSVM.Input TypedChainComposition in
/-- The compiled resolution handler supplies its counter frame from its exact routing record. -/
theorem compiled_resolveMarket_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain ⟨v, d0, m0, -, hm0, -, status, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  have tail := TypedTradeWire1.sweepResolvedDust_frame pf sweep
  have touched : MemStackOr b.tx.sPre t (fun x =>
      inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (writes.weaken fun _ => Or.inr).trans_same (tail.weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply touched.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 hx
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨-, buf⟩ := TypedCoreLiveOpsDischarge.resolution_sweep_records pf status read postRead sweep
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 2) b.tx.hLen, m, m2, hm, hm2,
    resolved_routing_counter_frame buf.2.2.2.2⟩

/-- Two distinct markets share one portfolio, with capital 10 and a lock of 2 per leg.
Each market starts with buffer 20. Both losses are 10 and both own PnLs are zero. -/
def orderWitnessState : SvmState :=
  { stackSp := STACK_MEM_HI
    mem := fun x =>
      if x = ACC_MEM_LO + Dex.totalCapitalOff then 14
      else if x = ACC_MEM_LO + Dex.totalBufferOff then 40
      else if x = ACC_MEM_LO + 1000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 2000 + Market.bufferOff then 20
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.capitalOff then 10
      else if x = ACC_MEM_LO + 3000 + PortfolioHeader.totalLockedMmOff then 4
      else if x = legPtrAt (ACC_MEM_LO + 3000) 0 + Leg.lockedMmOff then 2
      else if x = legPtrAt (ACC_MEM_LO + 3000) 1 + Leg.lockedMmOff then 2
      else 0 }

/-- Execute the actual compiled waterfall twice and inspect the two market counters.
Errors in either settlement make the witness false. The first market pays zero,
the second pays eight, and the first settlement preserves the sibling's lock. -/
def compiledOrderProbe (reverse : Bool) : Bool :=
  let d := ACC_MEM_LO
  let a := d + 1000
  let b := d + 2000
  let p := d + 3000
  let la := legPtrAt p 0
  let lb := legPtrAt p 1
  let first := if reverse then b else a
  let second := if reverse then a else b
  let lf := if reverse then lb else la
  let ls := if reverse then la else lb
  match settleFirewallLoss d first p lf 0 10 true orderWitnessState with
  | .err _ _ => false
  | .ok r1 s1 =>
    match settleFirewallLoss d second p ls 0 10 true s1 with
    | .err _ _ => false
    | .ok r2 s2 =>
      r1 == (0, 0) && r2 == (0, 8) &&
        s1.readU64 (ls + Leg.lockedMmOff) == 2 &&
        s2.readU64 (p + PortfolioHeader.capitalOff) == 0 &&
        s2.readU64 (first + Market.cumBadDebtPaidOff) == 0 &&
        s2.readU64 (second + Market.cumBadDebtPaidOff) == 8 &&
        s2.readU64 (first + Market.bufferOff) == 20 &&
        s2.readU64 (second + Market.bufferOff) == 12

/-- A concrete two-market execution witness checked by the Lean kernel. -/
theorem compiled_order_witness : compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  decide +kernel

/-- The sibling's locked margin and PnL are strictly isolated in compiled execution.
The concrete two-market runs demonstrate transaction-order dependence: A then B
charges B by 8, while B then A charges A by 8. Shared capital is consumed first.
The sibling's gain is unavailable until actually realized into that shared capital. -/
theorem cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness
    {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    (run : settleFirewallLoss d m p (legPtrAt p i) pos loss true s = .ok ret t) :
    (Leg.read t (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm ∧
      (Leg.read t (legPtrAt p j)).posPnl = (Leg.read s (legPtrAt p j)).posPnl ∧
      compiledOrderProbe false = true ∧ compiledOrderProbe true = true := by
  have frame := compiled_firewall_sibling_frame pf hi hj hne pos loss run
  exact ⟨congrArg Leg.lockedMm frame, congrArg Leg.posPnl frame, compiled_order_witness⟩

section BdIdK
open TypedTradeWire1 TypedTradeWire3 TypedLiqPhases TypedLiqMode1

private def RBd (m x : Ptr) : Prop :=
  inSpan (m + Market.bufferOff) 8 x ∨ inSpan (m + Market.cumBadDebtPaidOff) 8 x

private def QBd (m : Ptr) (s t : SvmState) : Prop := BdAt m t = BdAt m s

private theorem rBd_in_mkt {m x : Ptr} (vm : SpanValid m Market.size) (h : RBd m x) :
    inSpan m Market.size x :=
  h.elim (vm.inSpan_sub (off := Market.bufferOff) (w := 8) (by decide))
    (vm.inSpan_sub (off := Market.cumBadDebtPaidOff) (w := 8) (by decide))

private theorem clBd {m : Ptr} (vm : SpanValid m Market.size) : Cl (RBd m) (QBd m) where
  ofMem h := by
    have r1 := readU64_eq_of_mem_agree (vm.field_noWrap (off := Market.bufferOff) (w := 8) (by decide)).2.1
      fun x hx => h x (Or.inl hx)
    have r2 := readU64_eq_of_mem_agree
      (vm.field_noWrap (off := Market.cumBadDebtPaidOff) (w := 8) (by decide)).2.1
      fun x hx => h x (Or.inr hx)
    exact Prod.ext r1 r2
  trans h1 h2 := h2.trans h1
  nstack x hx := Nat.le_trans vm.1 (rBd_in_mkt vm hx).1

private theorem qBd_of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s t : SvmState} (f : MemStackOr s t W) (avoid : ∀ x, RBd m x → ¬ W x) : QBd m s t :=
  (clBd vm).ofMem fun x hx => f x (not_or.mpr ⟨Nat.not_lt_of_ge ((clBd vm).nstack x hx), avoid x hx⟩)

private def NonBdOff (o w : UInt64) : Prop :=
  o.toNat + w.toNat ≤ Market.size.toNat ∧
  (o.toNat + w.toNat ≤ 400 ∨ 408 ≤ o.toNat) ∧
  (o.toNat + w.toNat ≤ 456 ∨ 464 ≤ o.toNat)

private def SfBd (d m pL pS lp b o w : UInt64) : Prop :=
  (b = d ∧ o.toNat + w.toNat ≤ Dex.size.toNat) ∨
  (b = m ∧ NonBdOff o w) ∨
  (b = pL ∧ o.toNat + w.toNat ≤ PflOff.size.toNat) ∨
  (b = pS ∧ o.toNat + w.toNat ≤ PflOff.size.toNat) ∨
  (b = lp ∧ o.toNat + w.toNat ≤ Leg.size.toNat)

private theorem safeBd_disj {m b sz o w : UInt64} (vm : SpanValid m Market.size)
    (vb : SpanValid b sz) (hd : spansDisjoint b sz m Market.size) (hf : o.toNat + w.toNat ≤ sz.toNat) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ RBd m x :=
  ⟨(vb.field_noWrap hf).2.1, fun _ hx hr =>
    not_inSpan_of_spansDisjoint hd (rBd_in_mkt vm hr) (vb.inSpan_sub hf hx)⟩

private theorem safeBd {d m pL pS lp b o w : UInt64} (pfL : PFrame d m pL)
    (pfS : PFrame d m pS) (fL : Frame d m pL lp) (h : SfBd d m pL pS lp b o w) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ RBd m x := by
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · exact safeBd_disj pfL.vm pfL.vd pfL.dm hf
  · have nw := pfL.vm.field_noWrap hf.1
    have n1 := (pfL.vm.field_noWrap (off := Market.bufferOff) (w := 8) (by decide)).1
    have n2 := (pfL.vm.field_noWrap (off := Market.cumBadDebtPaidOff) (w := 8) (by decide)).1
    have c400 : Market.bufferOff.toNat = 400 := rfl
    have c456 : Market.cumBadDebtPaidOff.toNat = 456 := rfl
    have c8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := hf.2.1
    have h2 := hf.2.2
    refine ⟨nw.2.1, fun x hx hr => ?_⟩
    unfold inSpan at hx
    rcases hr with hr | hr
    · unfold inSpan at hr
      omega
    · unfold inSpan at hr
      omega
  · exact safeBd_disj pfL.vm pfL.vp pfL.mp.symm hf
  · exact safeBd_disj pfS.vm pfS.vp pfS.mp.symm hf
  · exact safeBd_disj pfL.vm fL.vl fL.ml.symm hf

private theorem idk_bd_s64 {d m pL pS lp b o v : UInt64} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (fL : Frame d m pL lp) (h : SfBd d m pL pS lp b o 8) : IdK (QBd m) 0 (storeU64 b o v) :=
  IdK.store64 (clBd pfL.vm) (safeBd pfL pfS fL h).1 (safeBd pfL pfS fL h).2

private theorem idk_bd_a64 {d m pL pS lp b o dd e : UInt64} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (fL : Frame d m pL lp) (h : SfBd d m pL pS lp b o 8) : IdK (QBd m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 (clBd pfL.vm) (safeBd pfL pfS fL h).1 (safeBd pfL pfS fL h).2

private theorem idk_bd_b64 {d m pL pS lp b o dd e : UInt64} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (fL : Frame d m pL lp) (h : SfBd d m pL pS lp b o 8) : IdK (QBd m) 0 (subU64At b o dd e) :=
  IdK.sub64 (clBd pfL.vm) (safeBd pfL pfS fL h).1 (safeBd pfL pfS fL h).2

private theorem idk_bd_s8 {d m pL pS lp b o : UInt64} {v : UInt8} (pfL : PFrame d m pL)
    (pfS : PFrame d m pS) (fL : Frame d m pL lp) (h : SfBd d m pL pS lp b o 1) :
    IdK (QBd m) 0 (storeU8 b o v) :=
  IdK.store8 (clBd pfL.vm) (safeBd pfL pfS fL h).2

end BdIdK

local macro "sfBd" : tactic => `(tactic| (
  unfold SfBd NonBdOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))))

set_option hygiene false in
local macro "ikBds" : tactic => `(tactic| first
  | with_reducible exact idk_bd_s64 pfL pfS fL (by sfBd)
  | with_reducible exact idk_bd_a64 pfL pfS fL (by sfBd)
  | with_reducible exact idk_bd_b64 pfL pfS fL (by sfBd)
  | with_reducible exact idk_bd_s8 pfL pfS fL (by sfBd)
  | ik_step (clBd pfL.vm))

section BdIdK2
open TypedTradeWire1 TypedTradeWire3 TypedLiqPhases TypedLiqMode1

private theorem idk_bd_of_stack {m : Ptr} (vm : SpanValid m Market.size) {α : Type} {k : Nat}
    {act : SolanaM α}
    (h : ∀ s a s', (0 < k → StackRoom s k) → act s = .ok a s' →
      StackStep s s' k ∧ MemStackOr s s' (fun _ => False)) :
    IdK (QBd m) k act := by
  unfold IdK
  intro s a s' hr hok
  obtain ⟨st, mem⟩ := h s a s' hr hok
  exact ⟨st, qBd_of_memStackOr vm mem fun _ _ bad => bad⟩

private theorem idk_bd_getClock {m : Ptr} (vm : SpanValid m Market.size) :
    IdK (QBd m) 41 Core.Kernels.getClockSlot :=
  idk_bd_of_stack vm fun _ _ _ hr h =>
    have ⟨mem, st⟩ := o13_clock (hr (by decide)) h
    ⟨st.mono (by decide), mem⟩

private theorem idk_bd_requireIm {m p fc cur : Ptr} (vm : SpanValid m Market.size) :
    IdK (QBd m) 320 (requirePortfolioIm p fc cur) :=
  idk_bd_of_stack vm fun _ _ _ hr h =>
    have ⟨mem, st⟩ := requirePortfolioIm_stack p fc cur (hr (by decide)) h
    ⟨st, mem⟩

private theorem idk_bd_freeLeg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    IdK (QBd m) 0 (freeLegIfEmpty p i) := by
  unfold IdK
  intro s _ s' _ hok
  exact ⟨StackStep.of_sp_eq 0 (freeLegIfEmpty_pres pf hi hok).2.2.2.2.2.2.1,
    bdAt_eq_iff.mpr (free_badDebtFields pf hi hok)⟩

private theorem idk_bd_settle_nb {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur : UInt64) : IdK (QBd m) 56 (settleAndRefreshLeg d m p i cur false) := by
  unfold IdK
  intro s _ s' hr hok
  have rm := hr (by decide)
  exact ⟨(settleAndRefreshLeg_frame pf hi rm hok).stack,
    bdAt_eq_iff.mpr (nonbankrupt_settle_never_charges_buffer pf hi cur rfl rfl rfl rfl rm hok).2⟩

private theorem idk_bd_debit {d m p i raw cur : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) :
    IdK (QBd m) 40 (debitLegRaw m p i raw cur) := by
  unfold IdK
  intro s ⟨⟩ s' hr hok
  have rm := hr (by decide)
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := none) pf hi rm hok).stack,
    bdAt_eq_iff.mpr (raw_badDebtFields (side := none) pf hi rm hok)⟩

private theorem idk_bd_credit {d m p i : Ptr} {side : UInt8} {raw cur : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) : IdK (QBd m) 40 (creditLegRaw m p i side raw cur) := by
  unfold IdK
  intro s ⟨⟩ s' hr hok
  have rm := hr (by decide)
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := some side) pf hi rm hok).stack,
    bdAt_eq_iff.mpr (raw_badDebtFields (side := some side) pf hi rm hok)⟩

private theorem idk_bd_sync {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur : UInt64) : IdK (QBd m) 40 (syncLegMargins m p i cur) := by
  unfold IdK
  intro s _ s' hr hok
  have rm := hr (by decide)
  have hfr := syncLegMargins_frame pf hi hok rm
  refine ⟨hfr.2, qBd_of_memStackOr pf.vm (hfr.1.to_memStackOr rm.2) fun _ hx hw => ?_⟩
  rcases hw with hp | hl | hfalse
  · exact not_inSpan_of_spansDisjoint pf.mp hp (rBd_in_mkt pf.vm hx)
  · exact not_inSpan_of_spansDisjoint (pf.leg hi).ml hl (rBd_in_mkt pf.vm hx)
  · exact hfalse

private theorem idk_bd_findLegLoop {m : Ptr} (vm : SpanValid m Market.size) (p mid idx : UInt64) :
    IdK (QBd m) 0 (findLegLoop p mid idx) :=
  IdK.of_pure (clBd vm) (findLegLoop_pureM p mid idx)

private theorem idk_bd_legCloseCapU64 {m p : Ptr} (vm : SpanValid m Market.size) (mid : UInt64)
    (side : UInt8) : IdK (QBd m) 8 (legCloseCapU64 m p mid side) := by
  apply IdK.mono
  · unfold legCloseCapU64
    ikunf
    repeat (first | exact idk_bd_findLegLoop vm _ _ _ | ik_step (clBd vm))
  · omega

private theorem idk_bd_updatePremium {d m pL : Ptr} (pfL : PFrame d m pL) (qty px mark oi : UInt64) :
    IdK (QBd m) 0 (updatePremiumEwma m qty px mark oi) := by
  have pfS := pfL
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold updatePremiumEwma
    ikunf
    repeat (first | ikBds | dsimp only)
  · omega

private theorem idk_bd_creditFee {d m pL : Ptr} (pfL : PFrame d m pL) (tot : UInt64) :
    IdK (QBd m) 0 (creditTradeFee d m tot) := by
  have pfS := pfL
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold creditTradeFee
    ikunf
    repeat ikBds
  · omega

private theorem idk_bd_applySpread {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (qty px : UInt64) (clamp : Bool) : IdK (QBd m) 16 (applyExecSpread m pL pS qty px clamp) := by
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold applyExecSpread
    ikunf
    repeat ikBds
  · omega

private theorem idk_bd_bilat {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    {slotL slotS : UInt64} (hL : slotL.toNat < 8) (hS : slotS.toNat < 8)
    (qty redL redS cur : UInt64) (clamp : Bool) :
    IdK (QBd m) 128 (bilateralReduceCore m pL pS slotL slotS qty redL redS cur clamp) := by
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold bilateralReduceCore deriveAdlU64 legCloseCap
    ikunf
    repeat (first
      | with_reducible exact idk_bd_debit pfL hL
      | with_reducible exact idk_bd_debit pfS hS
      | ikBds
      | dsimp only)
  · omega

private theorem idk_bd_closeSide_long {d m p : Ptr} (pfL : PFrame d m p) (raw : UInt64) (wd : Bool) :
    IdK (QBd m) 16 (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd) := by
  have pfS := pfL
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64
    ikunf
    repeat ikBds
  · omega

private theorem idk_bd_closeSide_short {d m p : Ptr} (pfL : PFrame d m p) (raw : UInt64) (wd : Bool) :
    IdK (QBd m) 16 (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) := by
  have pfS := pfL
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold closeSingleLegSide deriveAdlU64
    ikunf
    repeat ikBds
  · omega

private theorem idk_bd_adlActive {d m p : Ptr} (pfL : PFrame d m p) (side : UInt8) (raw : UInt64) :
    IdK (QBd m) 64 (adlActive m side raw) := by
  have pfS := pfL
  have fL := pfL.leg (i := 0) (by decide)
  apply IdK.mono
  · unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat (first
      | with_reducible exact idk_bd_closeSide_long pfL _ _
      | with_reducible exact idk_bd_closeSide_short pfL _ _
      | ikBds)
  · omega

private theorem idk_bd_bind_findOrAlloc {d m p : Ptr} (pf : PFrame d m p) (key : Ptr) (mid : UInt64)
    {β : Type} {k : Nat} {f : UInt64 → SolanaM β}
    (hf : ∀ i : UInt64, i.toNat < 8 → IdK (QBd m) k (f i)) :
    IdK (QBd m) k (findOrAllocLegSlot p key mid >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  obtain ⟨i, s1, h1, h2⟩ := (bind_ok_iff ..).mp hok
  have alloc := TypedKernelInvPfl.allocation_effect pf h1
  have hst1 : StackStep s s1 0 := StackStep.of_sp_eq 0 alloc.stack
  have hq1 : QBd m s s1 := (clBd pf.vm).ofMem fun x hx =>
    alloc.memory x (not_inSpan_of_spansDisjoint pf.mp.symm (rBd_in_mkt pf.vm hx))
  have hres2 := hf i alloc.bound s1 r t (fun hk => StackRoom.of_sp_eq (hr hk) alloc.stack) h2
  exact ⟨(hst1.trans hres2.1).mono (by omega), (clBd pf.vm).trans hq1 hres2.2⟩

private theorem idk_bd_bind_require {m : Ptr} {P : Bool} {e : UInt64} {β : Type} {k : Nat}
    {f : Unit → SolanaM β} (hf : P = true → IdK (QBd m) k (f ())) :
    IdK (QBd m) k (SolanaM.require P e >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  obtain ⟨hP, h2⟩ := SvmPeel.bind_require_ok hok
  exact hf hP s r t hr h2

private theorem idk_bd_stack64 {m p o v : Ptr} (vm : SpanValid m Market.size)
    (hp : p.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat) : IdK (QBd m) 0 (storeU64 p o v) := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hnw := u64_add_toNat_noWrap (a := p) (b := o) (by omega)
  refine IdK.store64 (clBd vm) (by omega) fun x hx hm => ?_
  have h1 := vm.1
  have hIn := rBd_in_mkt vm hm
  unfold inSpan at hx hIn
  omega

private theorem idk_bd_stack8 {m p o : Ptr} {v : UInt8} (vm : SpanValid m Market.size)
    (hp : p.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat) : IdK (QBd m) 0 (storeU8 p o v) := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hnw := u64_add_toNat_noWrap (a := p) (b := o) (by omega)
  refine IdK.store8 (clBd vm) fun x hx hm => ?_
  have hv := vm.1
  have hIn := rBd_in_mkt vm hm
  unfold inSpan at hx hIn
  omega

private theorem idk_bd_bind_stackAlloc40 {m : Ptr} (_vm : SpanValid m Market.size)
    {β : Type} {k : Nat} {f : Ptr → SolanaM β}
    (hf : ∀ p : Ptr, p.toNat + 40 ≤ STACK_MEM_HI.toNat → IdK (QBd m) k (f p)) :
    IdK (QBd m) (k + 40) (stackAlloc TradeArgs.size >>= f) := by
  unfold IdK at hf ⊢
  intro s r t hr hok
  have hroom := hr (by omega)
  obtain ⟨p, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp hok
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hAligned : (TradeArgs.size + 7 &&& (18446744073709551608 : UInt64)) = 40 := by decide
  rw [hAligned] at hRest
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hLe : 40 ≤ s.stackSp.toNat := by
    have := hroom.1
    have : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  have hHi : (s.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := hroom.2
    omega
  have hst1 : StackStep s { s with stackSp := s.stackSp - 40 } 40 := by
    refine ⟨?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  have hres2 := hf (s.stackSp - 40) hHi { s with stackSp := s.stackSp - 40 } r t
    (fun _ => StackStep.room_after (hroom.mono (by omega)) hst1) hRest
  exact ⟨(hst1.trans hres2.1).mono (by omega), hres2.2⟩

end BdIdK2

section RefreshHandler
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Input
open TypedTradeWire1 TypedChainComposition

local instance (base other err : Ptr) : PureOp (Leg.require_market base other err) :=
  ⟨LeanSVM.Verify.PureM.requireKeyEq _ _ _⟩

/-- Both actual refresh branches preserve buffer and bad-debt counter. -/
theorem refreshLeg_counter_fields
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧ ∀ {m1 m2 : ChainAcct},
      mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
      mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
      (mktOf m2).buffer = (mktOf m1).buffer ∧
        (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  unfold Core.TradeAndLiqOps.handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf := u.pf
  have pfL := pf
  have pfS := pf
  svm_peel_step h
  refine ⟨u, u.hM, ?_⟩
  intro m1 m2 hm1 hm2
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 96) (by omega)
  have clock := o13_clock (room.mono (by omega)) hClk
  have hSp : StackRoom sC 56 := StackStep.room_after (need := 56) (k := 40) room clock.2
  have clockM : Market.read sC (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clock.1 (fun _ _ h => h.elim)
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, _⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  have fL := pf.leg hi
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        have f := pf.leg hi
        have c1 := (Ctx.init : Ctx sC sC _ _ _ _ _ _ _ _).stackOnly f hstep.2.1
        obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl
          ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl)
        have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
        have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
        have eqBd : BdAt (u.b.dataPtr 1) sPost = BdAt (u.b.dataPtr 1) u.b.sPre := by
          simp only [BdAt, c3.rm, clockM]
        rw [hm2, hm1]
        exact bdAt_eq_iff.mp eqBd
    · svm_peel_step h
      obtain ⟨rr, settled, settle, free⟩ := (bind_ok_iff ..).mp h
      have q1 := (idk_bd_settle_nb pf hi slot).run (fun _ => hSp) settle
      have q2 := (idk_bd_freeLeg pf hi).run (fun k => absurd k (by omega)) free
      have eqBd : BdAt (u.b.dataPtr 1) sPost = BdAt (u.b.dataPtr 1) u.b.sPre :=
        q2.2.trans (q1.2.trans (by simp only [BdAt, clockM]))
      rw [hm2, hm1]
      exact bdAt_eq_iff.mp eqBd

/-- Serialized refresh execution supplies a committed-market counter certificate. -/
theorem compiled_refreshLeg_counter_frame
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨u, _, fields⟩ := refreshLeg_counter_fields bounds run
  obtain ⟨v, cert⟩ := TypedCoreLiveOpsDischarge.refreshLeg_cert bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_market u cert.1
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 3) u.b.hLen, u.oM, m2, u.hM, hm2, fields u.rdM read⟩

end RefreshHandler

open LeanSVM.Input LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open TypedChainComposition TypedCoreInsBufLink TypedTradeWire1
open TypedInsuranceSpecs TypedInsCoreLiveOpsLaw TypedBufferNavAndBounty

namespace CounterTrade

/-- Financial fields preserved by matching stages, before adding the counter frame. -/
def MarketInsBufEq (M N : Market) : Prop :=
  N.insurance = M.insurance ∧ N.insFronted = M.insFronted ∧ N.buffer = M.buffer ∧
    N.status = M.status ∧ N.maxFrontBps = M.maxFrontBps

open TypedTradeWire3 Core.TradeAndLiqOps
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.MathSpecs
open TypedKernelInvPfl (closeCap_frame)
open TypedCoreLiveOpsDischarge

def FinancialEffect (s t : SvmState) (_d m : Ptr) : Prop :=
  SettleEffect (Market.read s m) (Market.read t m) ∧
    (Market.read t m).buffer = (Market.read s m).buffer ∧
    (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid

theorem FinancialEffect.of_fields {s t : SvmState} {d m : Ptr}
    (fields : MarketInsBufEq (Market.read s m) (Market.read t m) ∧
      (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid) : FinancialEffect s t d m := by
  obtain ⟨⟨cash, front, buffer, status, bps⟩, counter⟩ := fields
  exact ⟨TypedCoreInsBufLink.effect_keep cash front status buffer bps, buffer, counter⟩

private theorem FinancialEffect.of_reads {s t : SvmState} {d m : Ptr}
    (_dex : Dex.read t d = Dex.read s d) (market : Market.read t m = Market.read s m) :
    FinancialEffect s t d m := by
  apply FinancialEffect.of_fields
  rw [market]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem FinancialEffect.trans {s t u : SvmState} {d m : Ptr}
    (a : FinancialEffect s t d m) (b : FinancialEffect t u d m) : FinancialEffect s u d m :=
  ⟨TypedCoreInsBufLink.effect_trans a.1 b.1,
    b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem financial_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : FinancialEffect s t d m :=
  FinancialEffect.of_reads
    (Dex.read_eq_of_memStackOr pf.vd mem fun _ _ h => h.elim)
    (Market.read_eq_of_memStackOr pf.vm mem fun _ _ h => h.elim)

variable {d m p q : Ptr} {s s' t : SvmState}
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
/-- `FinancialEffect` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := FinancialEffect s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

private theorem idk_bd_postAdl {m : Ptr} (vm : SpanValid m Market.size) (oi raw q : UInt64) :
    IdK (QBd m) 8 (postAdlRawAddU64 oi raw q) := by
  apply IdK.mono
  · unfold postAdlRawAddU64
    repeat (first | ik_step (clBd vm) | dsimp only)
  · omega
private theorem idk_bd_deriveAdl {m : Ptr} (vm : SpanValid m Market.size) (oi raw : UInt64) :
    IdK (QBd m) 8 (deriveAdlU64 oi raw) := by
  apply IdK.mono
  · unfold deriveAdlU64
    repeat (first | ik_step (clBd vm) | dsimp only)
  · omega
private theorem idk_bd_legCloseCap {m : Ptr} (vm : SpanValid m Market.size) (r oi raw : UInt64) :
    IdK (QBd m) 8 (legCloseCap r oi raw) := by
  apply IdK.mono
  · unfold legCloseCap
    repeat (first | ik_step (clBd vm) | dsimp only)
  · omega
private theorem idk_bd_marginReq {m : Ptr} (vm : SpanValid m Market.size) (q p b : UInt64) :
    IdK (QBd m) 16 (computeMarginReq q p b) := by
  apply IdK.mono
  · unfold computeMarginReq
    repeat (first | ik_step (clBd vm) | dsimp only)
  · omega
private theorem idk_bd_sideCap {m : Ptr} (vm : SpanValid m Market.size) (oi rM rL q : UInt64) :
    IdK (QBd m) 16 (sideCapAndRedU64 oi rM rL q) := by
  apply IdK.mono
  · unfold sideCapAndRedU64 proportionalRawRedU64
    repeat (first | ik_step (clBd vm) | dsimp only)
  · omega

private theorem tradeCore_bd_idk {d m pL pS args : Ptr}
    (pfL : PFrame d m pL) (pfS : PFrame d m pS) : IdK (QBd m) 1024 (tradeCore d m pL pS args) := by
  have fL := pfL.leg (i := 0) (by decide)
  have c := clBd pfL.vm
  apply IdK.mono
  · unfold tradeCore TradeArgs.get_mktKey TradeArgs.get_mode TradeArgs.get_allowWideClose
      TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx
      Market.get_status Market.get_marketId Market.get_oiLong Market.get_oiShort
      Market.get_rawBasisLong Market.get_rawBasisShort Market.get_maxOi Market.get_markPrice
      Market.get_tradeFeeBps Market.set_oiLong Market.set_oiShort Market.set_rawBasisLong
      Market.set_rawBasisShort Market.set_adlLong Market.set_adlShort
      Leg.get_side Leg.get_rawBasis Leg.require_market
      PortfolioHeader.get_capital PortfolioHeader.set_capital
    repeat (first
      | (with_reducible apply idk_bd_bind_findOrAlloc pfL
         intro _ _)
      | (with_reducible apply idk_bd_bind_findOrAlloc pfS
         intro _ _)
      | (with_reducible apply idk_bd_bind_require
         intro hReq
         try simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hReq)
      | with_reducible apply IdK.bind' c
      | with_reducible apply IdK.ite'
      | intro _
      | with_reducible exact IdK.of_pure c (TypedLiqMode1.oracleFresh_pure _ _)
      | with_reducible exact IdK.of_pure c (TypedLiqMode1.legRequireMarket_pure _ _ _)
      | with_reducible exact idk_bd_postAdl pfL.vm _ _ _
      | with_reducible exact idk_bd_deriveAdl pfL.vm _ _
      | with_reducible exact idk_bd_legCloseCap pfL.vm _ _ _
      | with_reducible exact idk_bd_marginReq pfL.vm _ _ _
      | with_reducible exact idk_bd_sideCap pfL.vm _ _ _ _
      | with_reducible exact idk_bd_getClock pfL.vm
      | with_reducible exact idk_bd_findLegLoop pfL.vm _ _ _
      | with_reducible exact idk_bd_creditFee pfL _
      | with_reducible exact idk_bd_updatePremium pfL _ _ _ _
      | with_reducible exact idk_bd_applySpread pfL pfS _ _ _
      | with_reducible exact idk_bd_applySpread pfS pfL _ _ _
      | with_reducible exact idk_bd_requireIm pfL.vm
      | (with_reducible apply idk_bd_settle_nb pfL
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_settle_nb pfS
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_credit pfL
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_credit pfS
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_debit pfL
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_bilat pfL pfS
         · have : MAX_LEGS.toNat = 8 := rfl
           omega
         · have : MAX_LEGS.toNat = 8 := rfl
           omega)
      | (with_reducible apply idk_bd_freeLeg pfL
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | (with_reducible apply idk_bd_freeLeg pfS
         have : MAX_LEGS.toNat = 8 := rfl
         omega)
      | ikBds
      | dsimp only)
  · omega

private theorem tradeNettedCore_bd_idk {d m pL pS args : Ptr}
    (pfL : PFrame d m pL) (pfS : PFrame d m pS) :
    IdK (QBd m) 3200 (tradeNettedCore d m pL pS args) := by
  have c := clBd pfL.vm
  apply IdK.mono
  · unfold tradeNettedCore TradeArgs.get_mktKey TradeArgs.get_allowWideClose
      TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx
      TradeArgs.set_mktKey TradeArgs.set_execPrice TradeArgs.set_freshCtx
      TradeArgs.set_mode TradeArgs.set_allowWideClose TradeArgs.set_qty
      Market.get_marketId
    repeat (first
      | (with_reducible apply idk_bd_bind_stackAlloc40 pfL.vm
         intro _ _)
      | with_reducible exact idk_bd_stack64 pfL.vm (by
          have : TradeArgs.mktKeyOff.toNat = 0 := rfl
          have : TradeArgs.qtyOff.toNat = 16 := rfl
          have : TradeArgs.execPriceOff.toNat = 24 := rfl
          have : TradeArgs.freshCtxOff.toNat = 32 := rfl
          omega)
      | with_reducible exact idk_bd_stack8 pfL.vm (by
          have : TradeArgs.modeOff.toNat = 8 := rfl
          have : TradeArgs.allowWideCloseOff.toNat = 9 := rfl
          omega)
      | with_reducible exact idk_bd_legCloseCapU64 pfL.vm _ _
      | with_reducible exact tradeCore_bd_idk pfL pfS
      | with_reducible exact tradeCore_bd_idk pfS pfL
      | ik_step c
      | dsimp only)
  · omega

theorem owned_valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FinancialTrade.owned_valid o
theorem owned_quad {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) :=
  FinancialTrade.owned_quad dex mkt left right dm dl dr ml mr lr
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  have f := FinancialTrade.core_top qf hlo hHi h
  have bd := bdAt_eq_iff.mp ((tradeCore_bd_idk qf.pfL qf.pfS).run
    (fun _ => ⟨by omega, hHi⟩) h).2
  ⟨f.1, ⟨f.2.1, bd.1, bd.2⟩, f.2.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  have f := FinancialTrade.netted_top qf hlo hHi h
  have bd := bdAt_eq_iff.mp ((tradeNettedCore_bd_idk qf.pfL qf.pfS).run
    (fun _ => ⟨by omega, hHi⟩) h).2
  ⟨f.1, ⟨f.2.1, bd.1, bd.2⟩, f.2.2⟩
theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    FinancialEffect ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  have base := FinancialTrade.trade_md w hB hRun qf
  obtain ⟨_, sMid, args, _, _, _, _, _, _, hMem, hSt, _, hBody⟩ :=
    TypedTradeWire3.handleTrade_unpacked w.progId hB hRun
  have hBd0 : BdAt (b.dataPtr 1) sMid = BdAt (b.dataPtr 1) (b.sPreCpi hCpi) := by
    have hPre := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
    have eqM := bdAt_of_stack qf.pfL (hMem.to_memStackOr (Nat.le_refl _))
    exact eqM.trans (by rw [BdAt, BdAt, hPre])
  have room : MathSpecs.StackRoom sMid 3368 :=
    ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, hSt.2⟩
  have hBd : BdAt (b.dataPtr 1) sPost = BdAt (b.dataPtr 1) (b.sPreCpi hCpi) := by
    rcases hBody with hBody | hBody
    · exact ((tradeNettedCore_bd_idk qf.pfL qf.pfS).run (fun _ => room.mono (by decide)) hBody).2.trans hBd0
    · exact ((tradeCore_bd_idk qf.pfL qf.pfS).run (fun _ => room.mono (by decide)) hBody).2.trans hBd0
  have eqBd := bdAt_eq_iff.mp hBd
  exact ⟨⟨base.1, eqBd.1, eqBd.2⟩, base.2⟩

theorem qf_cond {d m pL pS : Ptr} (tl : Bool) (qf : QuadFrame d m pL pS) :
    QuadFrame d m (cond tl pL pS) (cond tl pS pL) := FinancialTrade.qf_cond tl qf
theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : Md s s' d m := by
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2
private theorem settleDelta_bd {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr) (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → BdAt (b.dataPtr (6 + j)) sEnd = BdAt (b.dataPtr (6 + j)) s := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have md := md_dispatch _ qfBase (by omega) (by omega) run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      intro j hj
      refine (recH j hj).trans ?_
      by_cases eq : j = i.toNat
      · subst j
        have first := md.1
        unfold FinancialEffect at first
        rw [hQuad16.2.1] at first
        exact bdAt_eq_iff.mpr first.2
      · have o := hMkt j hj
        have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
          fun x hx => cleanSlotData b
            ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
            o.nd (by simp +arith [eq]) o.fits hx
        have eqM := Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) (owned_valid o)
          fun x hx => (clean x hx).symm
        simp only [BdAt, eqM]
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      intro _ _
      rfl
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    intro _ _
    rfl
theorem settleDelta {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → FinancialEffect s sEnd (b.dataPtr 0) (b.dataPtr (6 + j)) := by
  have eff := FinancialTrade.settleDelta b hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
    hCtx1 hCtx3 hCtx4 dex left right hMkt hRd hOk
  have bd := settleDelta_bd b hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
    hCtx1 hCtx3 hCtx4 dex left right hMkt hRd hOk
  intro j hj
  have hbd := bdAt_eq_iff.mp (bd j hj)
  exact ⟨eff j hj, hbd.1, hbd.2⟩

open LeanSVM.Math LeanSVM.CPI CpiInvokeAuto Classical

theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧
      u.readU64 (ctxBuf + 32) = reqBuf ∧ u.readU64 (ctxBuf + 40) = k8.toUInt64 :=
  FinancialTrade.op23_setup' hSp h

theorem matcher_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas signers sPost).accts
          ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        (mktOf m2).buffer = (mktOf m1).buffer ∧
          (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨k8, _, mktArr, _, ctxBuf, argsBuf, _, _, settlePre,
    hkByte, hk1Nat, hk8Nat, hMLen, dex, taker, lp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi, _, hSettleMemPre, hSettleC1, hSettleC3, hSettleC4,
    mkts, hSettleMktArr, hTail⟩ := FinancialTrade.matcher_prefix hB hPol run
  let b := fullBundle hB w.progId
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) hMktHi)))) hLoopMem
  have loop := settleDelta_bd b (i := 0) (k := k8.toUInt64) (s := settlePre)
    (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
    hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hkEq : k8.toUInt64.toNat = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)).toNat :=
    (UInt8.toNat_toUInt64 k8).trans (congrArg UInt8.toNat hkByte)
  have hkPos : 0 < k8.toUInt64.toNat := by omega
  refine ⟨k8.toUInt64.toNat, hMLen, hkEq, hkPos, hk8Nat, ?_⟩
  intro j hj
  have hjLen : 6 + j < metas.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) hMLen
  have market : Owned b ⟨6 + j, hjLen⟩ Market.size MAGIC_MARKET := mkts j hj
  have hNe5 : (6 + j : Nat) ∉ [5] := fun h => absurd (List.mem_singleton.mp h) (by omega)
  have memory := hSettleMemPre.trans_union hLoopStack
  have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd hNe5
  have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
  have after := rb.readStruct (svm_codec Market) market.fits
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  have sm : AccMemUnchanged b.sPre settlePre (b.dataPtr (6 + j)) Market.size :=
    fun _ hx => (cleanSlotData b hSettleMemPre market.nd hNe5 market.fits hx).symm
  have ov := owned_valid market
  have sameM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
    Market.read_eq_of_mem_agree (s1 := b.sPre) (s2 := settlePre) ov sm
  have sameBd : BdAt (b.dataPtr (6 + j)) settlePre = BdAt (b.dataPtr (6 + j)) b.sPre := by
    simp only [BdAt, sameM]
  have bd := bdAt_eq_iff.mp ((loop j hj).trans sameBd)
  change Market.readBytes _ = Market.read _ _ at after
  change Market.read _ _ = Market.readBytes _ at before
  exact ⟨b.acct ⟨6 + j, hjLen⟩, (commitTx c metas signers sPost).acctOrEmpty (b.key ⟨6 + j, hjLen⟩),
    market.old, rb.lookup,
    (congrArg Market.buffer after).trans (bd.1.trans (congrArg Market.buffer before)),
    (congrArg Market.cumBadDebtPaid after).trans (bd.2.trans (congrArg Market.cumBadDebtPaid before))⟩

theorem compiled_trade_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (TypedTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  unfold FinancialEffect at effect
  rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at effect
  refine ⟨by omega, b.acct ⟨1, by omega⟩, m2, market.old, hm2, ?_⟩
  change (Market.readBytes m2.data).buffer = (Market.readBytes _).buffer ∧
    (Market.readBytes m2.data).cumBadDebtPaid = (Market.readBytes _).cumBadDebtPaid
  change Market.read _ _ = Market.readBytes _ at before
  rw [read, ← before]
  exact effect.2

end CounterTrade

section ClearHandler
local instance clear_requireMarket (base other err : Ptr) :
    LeanSVM.Verify.SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨LeanSVM.Verify.PureM.requireKeyEq _ _ _⟩
open LeanSVM.Input LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open TypedTradeWire1 TypedChainComposition

private theorem clear_rest_badDebtFields {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) :
    BadDebtFieldsEq (Market.read s m) (Market.read t m) := by
  have pfL := pf
  have pfS := pf
  have fL := pf.leg hi
  have hId : IdK (QBd m) 56 (o13Rest m p i slot raw side wd) := by
    apply IdK.mono
    · unfold o13Rest Leg.set_side Leg.set_rawBasis Market.sub_activeLegs
      repeat (first
        | with_reducible exact idk_bd_closeSide_long pf _ _
        | with_reducible exact idk_bd_closeSide_short pf _ _
        | with_reducible exact idk_bd_sync pf hi _
        | with_reducible exact idk_bd_freeLeg pf hi
        | ikBds)
    · omega
  exact bdAt_eq_iff.mp (hId.run (fun _ => room) h).2

theorem clearDeadLeg_charge_effect
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ u : DMPCtx c metas sg ix pid, c.accts (u.b.key 1) = some u.oM ∧
      ∃ sf : UInt64, ChargeEffect (Market.read u.b.sPre (u.b.dataPtr 1))
        (Market.read post (u.b.dataPtr 1)) sf ∧
        TransactionSettlementOrigin u.b (Market.read u.b.sPre (u.b.dataPtr 1)) sf := by
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  have pf := u.pf
  refine ⟨u, u.hM, ?_⟩
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sc, clock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨clockM, clockS⟩ := o13_clock (room.mono (by omega)) clock
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec _ _ _ _ _ _ find
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  obtain ⟨rr, settled, settle, h⟩ := (bind_ok_iff ..).mp h
  have shape := compiled_settle_charge_effect (s := sc) (t := settled) (ret := rr) pf hi slot true rfl rfl rfl rfl
    (o13_room room clockS (by omega)) settle
  have cert := o13_settle_cert pf hi (o13_room room clockS (by omega)) (o10_first first hi) settle
  obtain ⟨fresh, mem, stack, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (curSlot := slot)
    (o13_room room (clockS.trans cert.2.1) (by omega)) h
  have fields := clear_rest_badDebtFields pf hi slot _ _ _
    (o13_room room ((clockS.trans cert.2.1).trans stack) (by omega)) rest
  have freshM := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h)
  have preM : Market.read sc (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockM (fun _ _ h => h)
  obtain ⟨buffer, counter⟩ := fields
  rw [freshM] at buffer counter
  refine ⟨rr, ?_, ?_⟩
  · rw [← preM]
    exact ⟨buffer.trans shape.1.1, counter.trans shape.1.2⟩
  · exact transaction_settlement_origin u.b pf hi slot true rfl clockM
      (o13_room room clockS (by omega)) find settle

/-- Actual dead-leg clearing supplies a capped shortfall certificate on committed accounts. -/
theorem compiled_clearDeadLeg_charge_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 3) (m1 m2 : ChainAcct) (sf : UInt64) (bufferPre : Nat),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
      ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf := by
  obtain ⟨u, _, sf, effect, origin⟩ := clearDeadLeg_charge_effect bounds run
  obtain ⟨v, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_market u cert.1
  refine ⟨u.b, u.oM, m2, sf, (mktOf u.oM).buffer.toNat, u.hM, hm2, ?_, rfl, ?_, ?_⟩
  · change (mktOf u.oM).buffer.toNat = (mktOf (c.acctOrEmpty (u.b.key 1))).buffer.toNat
    rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup u.hM]
  · change ChargeEffect (Market.readBytes u.oM.data) (Market.readBytes m2.data) sf
    change Market.readBytes m2.data = Market.read post (u.b.dataPtr 1) at read
    rw [u.rdM, read]
    exact effect
  · change TransactionSettlementOrigin u.b (Market.readBytes u.oM.data) sf
    rw [u.rdM]
    exact origin

end ClearHandler

/-- Decode liquidation mode through the actual compiled parser and optional-byte load. -/
def liquidationInputMode (input : Ptr) (s : SvmState) : Option UInt8 :=
  match Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s with
  | .err _ _ => none
  | .ok (_, _, _, _, _, _, _, ix, _) parsed =>
    match loadOptU8 ix.ptr ix.len 1 parsed with
    | .err _ _ => none
    | .ok mode _ => some mode

open TypedLiqMode1 TypedLiqPhases TypedKernelInvPfl Core.TradeAndLiqOps
open TypedLiqMeta (MPq mp_clock mp_settle mp_cafl)

theorem liq_prefix_state_with_mode {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      liquidationInputMode input s = some mode ∧
      Market.get_marketId mkt.dataPtr sIn = .ok mid sIn := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, modeRead, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  have modeValue : liquidationInputMode input s = some mode := by
    simp only [liquidationInputMode, hParse, modeRead]
  obtain ⟨hMode, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨reqQty, _, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP ‹_› ‹_›
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, midRead, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨fee, feeIn, feeOut, mathStep, meta', out⟩ :=
      liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) rest
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, sIn, sSettle, u, ⟨hParse, hn, hDMP, ‹_›, ‹_›, hVM, hKN, of_decide_eq_true hMode,
      hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, ⟨cm, cs⟩, hLoc, hSettle, total, steps,
      (LiqKeeps.of_stk pf ⟨cm, cs⟩).trans (hKS.trans (LiqKeeps.of_stk pf total)), fee, feeIn, feeOut, mathStep,
      (((MPq.of_pres mp_clock TypedLiqMeta.pp_clock hClock).trans
        (MPq.of_pres (mp_settle _ _ _ _ _ _) (TypedLiqMeta.pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans
        meta', out⟩, modeValue, midRead⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => tail freshCtx) sSettle₈ =
      .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) (TypedLiqMeta.pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩
namespace CounterLiquidation
open CounterTrade TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4 TypedKernelInvPfl
open Core.TradeAndLiqOps LeanSVM.Math LeanSVM.CPI LeanSVM.Verify.TxCommitAuto
open TypedCoreLiveOpsDischarge.FinancialLiquidation
open TypedTradeWire2 (DirtyData size_le slot_avoid)

theorem adl_step {a b r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : deriveAdlU64 a b s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  TypedCoreLiveOpsDischarge.FinancialLiquidation.adl_step room h
theorem prop_step {a b c r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  TypedCoreLiveOpsDischarge.FinancialLiquidation.prop_step room h
theorem mode0_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : MathSpecs.StackRoom s 128)
    (live : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN)
    (h : mode0Phase m p i side raw cur s = .ok () t) : FinancialEffect s t d m := by
  have eff := TypedCoreLiveOpsDischarge.FinancialLiquidation.mode0_effect pf hi side raw cur room live h
  have pfL := pf
  have pfS := pf
  have fL := pf.leg hi
  have hId : IdK (QBd m) 104 (mode0Phase m p i side raw cur) := by
    apply IdK.mono
    · unfold mode0Phase
      repeat (first
        | with_reducible exact idk_bd_closeSide_long pf _ _
        | with_reducible exact idk_bd_closeSide_short pf _ _
        | with_reducible exact idk_bd_adlActive pf _ _
        | with_reducible exact idk_bd_debit pf hi
        | with_reducible exact idk_bd_freeLeg pf hi
        | ikBds)
    · omega
  have bd := bdAt_eq_iff.mp (hId.run (fun _ => room.mono (by omega)) h).2
  exact ⟨eff, bd.1, bd.2⟩
theorem mode1_effect {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    FinancialEffect s t dex.dataPtr mkt.dataPtr := by
  have eff := TypedCoreLiveOpsDischarge.FinancialLiquidation.mode1_effect pf hi tf room h
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, _, _, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)).2
  have b6 := (nonbankrupt_settle_never_charges_buffer tf.pf hj cur rfl rfl rfl rfl
    (room4.mono (by omega)) settle).2
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_badDebtFields (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  have b8 := bdAt_of_stack pf mem8
  have b9 := bdAt_eq_iff.mpr (raw_badDebtFields (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit)
  have b10 := bdAt_eq_iff.mpr (free_badDebtFields pf hi free)
  have b4 : BdAt mkt.dataPtr s4 = BdAt mkt.dataPtr s := by simp only [BdAt, mk4]
  have bd := bdAt_eq_iff.mp (b10.trans (b9.trans (b8.trans ((bdAt_eq_iff.mpr b7).trans
    ((bdAt_eq_iff.mpr b6).trans b4)))))
  exact ⟨eff, bd.1, bd.2⟩

theorem compiled_liquidation_charge_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      ∃ (sf : UInt64) (bufferPre : Nat),
        bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
        ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf ∧
        (liquidationInputMode ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1 → sf = 0) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed, modeValue, midRead⟩ := liq_prefix_state_with_mode room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have midEq : mid = (Market.read sIn (b.dataPtr 1)).marketId :=
    ((pure_ok_iff ..).mp midRead).1
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have balance := effect_trans (effect_trans (financial_stack pf input.1).1
      (settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle))
    (feeEq ▸ (financial_stack pf mem).1)
  have debit := compiled_settle_charge_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  rw [Market.read_eq_of_memStackOr pf.vm input.1 (fun _ _ h => h.elim)] at debit
  have middle : Market.read feeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h.elim)
  have charge : ChargeEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (Market.read feeOut (b.dataPtr 1)) shortfall := by
    rw [feeEq, middle]
    exact debit.1
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1)) :
      ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
        ∃ (sf : UInt64) (bufferPre : Nat),
        bufferPre = (mktOf (b.acct 1)).buffer.toNat ∧ bufferPre = (mktOf m1).buffer.toNat ∧
        ChargeEffect (mktOf m1) (mktOf m2) sf ∧
        TransactionSettlementOrigin b (mktOf m1) sf ∧
        (liquidationInputMode ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1 → sf = 0) := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := by
      intro x hx
      have len1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen
      have pre := mem_clean FS.foot len1 (b.hNonDup 1 (hnd 1))
        (fun hit => by
          rcases FS.hdsS 1 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx
      have last := mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        len1 (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx
      exact (last.trans pre).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have read := rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
    have result : ChargeEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (Market.read post (b.dataPtr 1)) shortfall :=
      ⟨effect.2.1.trans charge.1, effect.2.2.trans charge.2⟩
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at result
    change Market.readBytes _ = Market.read _ _ at read
    refine ⟨b, P.oM, _, P.hM, rb.lookup, shortfall, (mktOf P.oM).buffer.toNat, ?_, rfl, ?_, ?_, ?_⟩
    · change (mktOf P.oM).buffer.toNat = (mktOf (c.acctOrEmpty (b.key 1))).buffer.toNat
      have oldM : c.accts (b.key 1) = some P.oM := P.hM
      rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup oldM]
    · change ChargeEffect (Market.readBytes _) (Market.readBytes _) shortfall
      rw [P.rdM, read]
      exact result
    · change TransactionSettlementOrigin b (Market.readBytes P.oM.data) shortfall
      rw [P.rdM]
      exact transaction_settlement_origin b pf hi cur (mode == 0) rfl input.1 roomIn
        (by rw [← midEq]
            exact loc) settle
    · intro one
      have modeOne : mode = 1 := Option.some.inj (modeValue.symm.trans one)
      subst mode
      have settleFalse : settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
          i cur false sIn = .ok shortfall sSettle := settle
      exact (nonbankrupt_settle_never_charges_buffer pf hi cur rfl rfl rfl rfl roomIn settleFalse).1
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : TypedKernelInvPfl.PflFoot
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    exact finish [7] (fun _ => List.mem_singleton.mp) tailMem (mode1_effect pf hi ts.frame FS.room rest)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
      rcases status with same | flip
      · exact Or.inl (same.trans active0)
      · exact Or.inr flip.2
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (mode0_effect pf hi side _ cur (FS.room.mono (by omega)) live tail)

end CounterLiquidation

open TypedTradeWire3 in
/-- Mode 1, decoded through the compiled parser, makes the victim and takeover
settlements non-bankrupt. Fee transfer and all subsequent phases preserve the counter. -/
theorem compiled_takeover_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (takeover : liquidationInputMode ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (m1 m2 : ChainAcct),
      c.accts (b.key 1) = some m1 ∧ (commitTx c metas sg post).accts (b.key 1) = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨b, m1, m2, old, new, sf, _, _, _, effect, _, zero⟩ :=
    CounterLiquidation.compiled_liquidation_charge_effect w bounds inv policy h22 signer scope run
  have hs := zero takeover
  refine ⟨b, m1, m2, old, new, ?_⟩
  simpa only [ChargeEffect, hs, minU_zero_left, UInt64.sub_zero, UInt64.add_zero] using effect

/-- Every compiled matcher market, including the first, preserves bad-debt fields. -/
theorem compiled_matcher_first_counter_frame (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
    (run : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (hs : 6 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[6].key = some m1 ∧ (commitTx c metas sg post).accts metas[6].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  obtain ⟨k, len, _, positive, _, markets⟩ := CounterTrade.matcher_counter_frame w bounds policy run
  obtain ⟨m1, m2, old, new, fields⟩ := markets 0 positive
  exact ⟨by omega, m1, m2, old, new, fields⟩

open TypedTradeWire3

/-- Every market in the actual transaction batch preserves both bad-debt fields.
Matcher markets start at zero-based index 6 in the compiled six-account prefix. -/
theorem nonbankrupt_ops_never_charge_buffer (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp) (allowed : op ∈ [.refreshLeg, .trade, .tradeWithMatcher, .liquidate])
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : op = .liquidate → w.VaultSeedScope .liquidate metas)
    (takeover : op = .liquidate → liquidationInputMode ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    if op = .tradeWithMatcher then
      ∃ (k : Nat) (len : 6 + k ≤ metas.length),
        k = ((serializeTxWithCpi c metas sg ix w.progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (fullBundle bounds w.progId).specs + 8 + 1)).toNat ∧
        0 < k ∧ k ≤ 8 ∧ ∀ (i : Nat) (hi : i < k), ∃ m1 m2 : ChainAcct,
          c.accts metas[6 + i].key = some m1 ∧
          (commitTx c metas sg post).accts metas[6 + i].key = some m2 ∧
          (mktOf m2).buffer = (mktOf m1).buffer ∧
          (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid
    else ∃ (hs : 1 < metas.length) (m1 m2 : ChainAcct),
      c.accts metas[1].key = some m1 ∧ (commitTx c metas sg post).accts metas[1].key = some m2 ∧
      (mktOf m2).buffer = (mktOf m1).buffer ∧
      (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid := by
  cases op
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at allowed
  all_goals simp only [reduceCtorEq, ↓reduceIte]
  all_goals first
    | contradiction
    | exact compiled_refreshLeg_counter_frame bounds run
    | exact CounterTrade.compiled_trade_counter_frame w bounds run
    | exact CounterTrade.matcher_counter_frame w bounds policy run
    | obtain ⟨b, m1, m2, old, new, fields⟩ :=
        compiled_takeover_counter_frame w bounds inv policy h22 signer (scope rfl) (takeover rfl) run
      exact ⟨Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen, m1, m2, old, new, fields⟩

/-- The market account at the tracked key, read from each committed chain state. -/
def trackedMarket (c : Chain) (key : Pubkey) : Market := mktOf (c.acctOrEmpty key)

/-- Selection is tied to the actual transaction market, or an actual matcher batch member. -/
def TrackedNonbankruptSlot (op : LiveOp) (metas : List TxAccMeta) (s : SvmState)
    (ixPtr : Ptr) (key : Pubkey) : Prop :=
  if op = .tradeWithMatcher then
    ∃ (i : Nat) (hi : 6 + i < metas.length),
      i < (s.readU8 (ixPtr + 1)).toNat ∧ key = metas[6 + i].key
  else ∃ (hi : 1 < metas.length), key = metas[1].key

/-- A step contains a successful compiled handler execution, never an assumed counter law. -/
inductive CompiledBufferStep (w : TypedWorld) (mktKey : Pubkey) : Chain → Chain → Type where
  | liquidate {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
      (policy : CpiPolicyAgave w.progId hCpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
      (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (scope : w.VaultSeedScope .liquidate metas)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (mode : liquidationInputMode ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 0)
      (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | clearDeadLeg {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | depositBuffer {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
      (hNe22 : w.progId ≠ splToken2022ProgId)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | withdrawBuffer {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
      (hNe22 : w.progId ≠ splToken2022ProgId)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | resolveMarket {c metas sg ix hCpi post}
      (bounds : AgaveTxBounds c metas sg ix)
      (hs : 1 < metas.length) (key : mktKey = metas[1].key)
      (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)
  | nonbankrupt {c metas sg ix hCpi post}
      (op : LiveOp) (allowed : op ∈ [.refreshLeg, .trade, .tradeWithMatcher, .liquidate])
      (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
      (policy : CpiPolicyAgave w.progId hCpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
      (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (scope : op = .liquidate → w.VaultSeedScope .liquidate metas)
      (takeover : op = .liquidate → liquidationInputMode ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = some 1)
      (tracked : TrackedNonbankruptSlot op metas (serializeTxWithCpi c metas sg ix w.progId hCpi)
        (afterAccsPtr ACC_MEM_LO (fullBundle bounds w.progId).specs + 8) mktKey)
      (run : op.handler ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
      CompiledBufferStep w mktKey c (commitTx c metas sg post)

/-- Per-step shortfall provenance: bankruptcy steps bind strictly to the exact
transaction's `TransactionSettlementOrigin` (never permitting a zero fallback
when the buffer is exhausted, and never referencing a different transaction),
while non-bankrupt / LP / resolution steps strictly record zero shortfall. -/
def StepOriginSpec {w : TypedWorld} {key : Pubkey} :
    {c c' : Chain} → CompiledBufferStep w key c c' → ShortfallEvent → Prop
  | c, _, .liquidate (metas := metas) (sg := sg) (ix := ix) .., e =>
    ∃ (b : TxSlotBundle c metas sg ix w.progId 7) (sf : UInt64),
      e.shortfall = sf.toNat ∧ TransactionSettlementOrigin b (trackedMarket c key) sf
  | c, _, .clearDeadLeg (metas := metas) (sg := sg) (ix := ix) .., e =>
    ∃ (b : TxSlotBundle c metas sg ix w.progId 3) (sf : UInt64),
      e.shortfall = sf.toNat ∧ TransactionSettlementOrigin b (trackedMarket c key) sf
  | _, _, .depositBuffer .., e => e.shortfall = 0
  | _, _, .withdrawBuffer .., e => e.shortfall = 0
  | _, _, .resolveMarket .., e => e.shortfall = 0
  | _, _, .nonbankrupt .., e => e.shortfall = 0

/-- Execution-indexed event specification tying pre-buffer, counter increment,
and exact per-step shortfall provenance directly to `step`. -/
def StepExtractedEvent {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') (e : ShortfallEvent) : Prop :=
  e.bufferPre = (trackedMarket c key).buffer.toNat ∧
    (trackedMarket c' key).cumBadDebtPaid =
      (trackedMarket c key).cumBadDebtPaid + UInt64.ofNat e.charge ∧
    StepOriginSpec step e

/-- Convert actual committed bankruptcy reads into an exact charge update. -/
private theorem extract_bankruptcy_charge {c c' : Chain} {key k2 : Pubkey} {m1 m2 : ChainAcct}
    {sf : UInt64} (hk : key = k2) (old : c.accts k2 = some m1) (new : c'.accts k2 = some m2)
    (bufferPre : Nat) (preBuffer : bufferPre = (mktOf m1).buffer.toNat)
    (effect : ChargeEffect (mktOf m1) (mktOf m2) sf) :
    (ShortfallEvent.mk sf.toNat bufferPre).bufferPre = (trackedMarket c key).buffer.toNat ∧
      (trackedMarket c' key).cumBadDebtPaid =
        (trackedMarket c key).cumBadDebtPaid +
          UInt64.ofNat (ShortfallEvent.mk sf.toNat bufferPre).charge ∧
      trackedMarket c key = mktOf m1 := by
  subst hk
  have pre := LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup old
  have post := LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup new
  rw [preBuffer]
  unfold trackedMarket
  rw [pre, post]
  refine ⟨rfl, ?_, rfl⟩
  have charge : UInt64.ofNat (ShortfallEvent.charge ⟨sf.toNat, (mktOf m1).buffer.toNat⟩) =
      minU sf (mktOf m1).buffer := by
    rw [← UInt64.ofNat_toNat (x := minU sf (mktOf m1).buffer), minU_toNat]
    rfl
  rw [charge]
  exact effect.2

/-- LP cash movements, dust routing and non-bankrupt operations produce zero charges. -/
private theorem extract_zero_step {w : TypedWorld} {key k2 : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (step : CompiledBufferStep w key c (commitTx c metas sg post))
    {m1 m2 : ChainAcct} (hk : key = k2) (old : c.accts k2 = some m1)
    (new : (commitTx c metas sg post).accts k2 = some m2)
    (counter : (mktOf m2).cumBadDebtPaid = (mktOf m1).cumBadDebtPaid)
    (hspec : StepOriginSpec step ⟨0, (mktOf m1).buffer.toNat⟩) :
    ∃ e, StepExtractedEvent step e := by
  subst hk
  unfold StepExtractedEvent trackedMarket
  rw [LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup old,
    LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup new]
  exact ⟨⟨0, (mktOf m1).buffer.toNat⟩, rfl,
    by simpa [ShortfallEvent.charge] using counter, hspec⟩

/-- Extract every event directly from its specific compiled execution at the tracked market key. -/
theorem CompiledBufferStep.extract {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : ∃ e, StepExtractedEvent step e := by
  cases step with
  | liquidate bounds inv policy h22 signer scope hs keyEq mode run =>
    obtain ⟨b, m1, m2, old, new, sf, bufferPre, _, preBuffer, effect, origin, -⟩ :=
      CounterLiquidation.compiled_liquidation_charge_effect w bounds inv policy h22 signer scope run
    have hq := extract_bankruptcy_charge keyEq old new bufferPre preBuffer effect
    exact ⟨⟨sf.toNat, bufferPre⟩, hq.1, hq.2.1, b, sf, rfl, hq.2.2.symm ▸ origin⟩
  | clearDeadLeg bounds hs keyEq run =>
    obtain ⟨b, m1, m2, sf, bufferPre, old, new, _, preBuffer, effect, origin⟩ :=
      compiled_clearDeadLeg_charge_effect w bounds run
    have hq := extract_bankruptcy_charge keyEq old new bufferPre preBuffer effect
    exact ⟨⟨sf.toNat, bufferPre⟩, hq.1, hq.2.1, b, sf, rfl, hq.2.2.symm ▸ origin⟩
  | depositBuffer bounds policy hNe22 hs keyEq run =>
    obtain ⟨_, _, _, old, new, counter⟩ := compiled_depositBuffer_counter_frame bounds policy hNe22 run
    exact extract_zero_step _ keyEq old new counter rfl
  | withdrawBuffer bounds policy hNe22 hs keyEq run =>
    obtain ⟨_, _, _, old, new, counter⟩ := compiled_withdrawBuffer_counter_frame bounds policy hNe22 run
    exact extract_zero_step _ keyEq old new counter rfl
  | resolveMarket bounds hs keyEq run =>
    obtain ⟨_, _, _, old, new, counter⟩ := compiled_resolveMarket_counter_frame bounds run
    exact extract_zero_step _ keyEq old new counter rfl
  | nonbankrupt op allowed bounds inv policy h22 signer scope takeover tracked run =>
    have fields := nonbankrupt_ops_never_charge_buffer w op allowed bounds inv policy h22
      signer scope takeover run
    have tracked' := tracked
    unfold TrackedNonbankruptSlot at tracked'
    split at fields
    · rename_i matcher
      rw [ite_eq_left matcher] at tracked'
      obtain ⟨i, hi, inBatch, keyEq⟩ := tracked'
      obtain ⟨k, len, count, -, -, markets⟩ := fields
      have inside : i < k := by simpa only [count] using inBatch
      obtain ⟨_, _, old, new, -, counter⟩ := markets i inside
      exact extract_zero_step _ keyEq old new counter rfl
    · rename_i other
      rw [ite_eq_right other] at tracked'
      obtain ⟨hi, keyEq⟩ := tracked'
      obtain ⟨_, _, _, old, new, -, counter⟩ := fields
      exact extract_zero_step _ keyEq old new counter rfl

/-- The event is uniquely pinned to this specific compiled execution. -/
noncomputable def CompiledBufferStep.event {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : ShortfallEvent := Classical.choose step.extract

/-- Event values are fixed strictly by this step's execution extraction, including the actual
pre-buffer and exact `TransactionSettlementOrigin` on bankruptcy steps. -/
theorem CompiledBufferStep.event_spec {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    (step : CompiledBufferStep w key c c') : StepExtractedEvent step step.event :=
  Classical.choose_spec step.extract

/-- A trace consists exclusively of actual compiled executions on one tracked market. -/
inductive CompiledBufferTrace (w : TypedWorld) (key : Pubkey) :
    Chain → List ShortfallEvent → Chain → Prop where
  | nil (c : Chain) : CompiledBufferTrace w key c [] c
  | cons {c c' c'' : Chain} {events : List ShortfallEvent}
      (step : CompiledBufferStep w key c c') (tail : CompiledBufferTrace w key c' events c'') :
      CompiledBufferTrace w key c (step.event :: events) c''

/-- The arithmetic certificate is derived from compiled execution at every step. -/
theorem CompiledBufferTrace.counterTrace {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    {events : List ShortfallEvent} (trace : CompiledBufferTrace w key c events c') :
    CounterTrace (trackedMarket c key) events (trackedMarket c' key) := by
  induction trace with
  | nil c => exact .nil _
  | cons step tail ih => exact .cons step.event_spec.2.1 ih

/-- Every recorded shortfall and pre-buffer is strictly tied to its specific execution step. -/
theorem CompiledBufferTrace.provenance {w : TypedWorld} {key : Pubkey} {c c' : Chain}
    {events : List ShortfallEvent} (trace : CompiledBufferTrace w key c events c') :
    ∀ e ∈ events, ∃ (pre post : Chain) (step : CompiledBufferStep w key pre post),
      e = step.event ∧ StepExtractedEvent step e := by
  induction trace with
  | nil c => simp
  | @cons c mid last events step tail ih =>
    intro e member
    rcases List.mem_cons.mp member with same | later
    · subst e
      exact ⟨c, mid, step, rfl, step.event_spec⟩
    · exact ih e later

/-- End-to-end compiled trace accounting, with arbitrary initial debt and exact
unbounded conservation even after the on-chain counter wraps. -/
theorem buffer_shortfall_trace_conservation {w : TypedWorld} {mktKey : Pubkey}
    {c final : Chain} {events : List ShortfallEvent}
    (trace : CompiledBufferTrace w mktKey c events final) (initBadDebt : Nat)
    (initial : (trackedMarket c mktKey).cumBadDebtPaid.toNat = initBadDebt % 2 ^ 64) :
    ghostBadDebtPaid events + sumUncovered events = sumGenuineShortfalls events ∧
      (trackedMarket final mktKey).cumBadDebtPaid.toNat =
        (initBadDebt + ghostBadDebtPaid events) % 2 ^ 64 ∧
      (initBadDebt + ghostBadDebtPaid events < 2 ^ 64 →
        (trackedMarket final mktKey).cumBadDebtPaid.toNat = initBadDebt + ghostBadDebtPaid events) ∧
      ((∀ e ∈ events, e.shortfall ≤ e.bufferPre) →
        ghostBadDebtPaid events = sumGenuineShortfalls events) ∧
      (∀ e ∈ events, ∃ (pre post : Chain) (step : CompiledBufferStep w mktKey pre post),
        e = step.event ∧ StepExtractedEvent step e) := by
  have modular := counterTrace_modular trace.counterTrace initBadDebt initial
  exact ⟨event_trace_conservation events, modular,
    fun bound => modular.trans (Nat.mod_eq_of_lt bound),
    event_trace_sufficient_buffer events, trace.provenance⟩

end Percolator.Verify.TypedBufferShortfallAccounting

#print axioms Percolator.Verify.TypedBufferShortfallAccounting.compiled_bankruptcy_settle_buffer_charge_exact
#print axioms Percolator.Verify.TypedBufferShortfallAccounting.nonbankrupt_ops_never_charge_buffer
#print axioms Percolator.Verify.TypedBufferShortfallAccounting.buffer_shortfall_trace_conservation
open Percolator.Verify.TypedBufferShortfallAccounting in
#print axioms cross_bankruptcy_sibling_lockedMm_isolated_and_order_witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufferShortfallAccounting."
