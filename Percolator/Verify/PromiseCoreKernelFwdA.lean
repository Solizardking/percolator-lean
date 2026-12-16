/-
  Percolator.Verify.PromiseCoreKernelFwdA
  Core kernel forward layer, part A: SUCCESS (`.ok`) of the compiled leg kernels from typed premises, each with
  its typed post-state, write footprint (`Ctx.w`) and a `StackStep` bound on the real post-state.
  * `seq` / `seqK` / `seqQ` and the tactics `ka` / `ks`: run one action forward, then reuse the backward
    `ctx_peel_step` rules on the exact run to carry the typed context `Ctx`.
  * `freeLegIfEmpty_fwd`, `syncLegMargins_fwd` (general: all three lock-rebalance branches) and
    `settleAndRefreshLeg_fwd` (a settled leg: `entryK = kSide` when open, `posPnl = 0`). `SyncFits` lists the
    arithmetic side conditions. `findLegLoop_fwd` lives in part C (`PromiseCoreKernelFwdC`) for the 290-line cap.
-/
import Percolator.Verify.AbstractKernelSpecs

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs

/-! ## 1. Forward stepping kit -/
/-- Continue after a prefix with a proved postcondition. -/
theorem seqQ {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {R : α → SvmState → Prop}
    {Q : β → SvmState → Prop} (run : ∃ a t, m s = .ok a t ∧ R a t)
    (next : ∀ a t, R a t → ∃ b u, f a t = .ok b u ∧ Q b u) : ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  let ⟨a, t, h, r⟩ := run
  let ⟨b, u, k, q⟩ := next a t r
  ⟨b, u, (bind_ok_iff ..).mpr ⟨a, t, h, k⟩, q⟩
/-- Run `m`, then continue from its exact run (stated on `m >>= pure` so the backward peel rules apply). -/
theorem seq {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {Q : β → SvmState → Prop}
    (run : ∃ a t, m s = .ok a t) (next : ∀ a t, (m >>= pure) s = .ok a t → ∃ b u, f a t = .ok b u ∧ Q b u) :
    ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  let ⟨a, t, h⟩ := run
  seqQ ⟨a, t, h, (bind_ok_iff ..).mpr ⟨a, t, h, rfl⟩⟩ next
/-- Continue after a known run. -/
theorem seqK {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α}
    {Q : β → SvmState → Prop} (run : m s = .ok a t) (next : ∃ b u, f a t = .ok b u ∧ Q b u) :
    ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  seqQ (R := fun x y => x = a ∧ y = t) ⟨a, t, run, rfl, rfl⟩ fun _ _ e => e.1 ▸ e.2 ▸ next
set_option hygiene false in
/-- Run one action with the success proof `run`, then transport the context `c` (frame `f`) across it. -/
macro "ka " run:term : tactic => `(tactic| (
  refine seq $run fun _ _ h => ?_
  ctx_peel_step h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  clear h))
/-- A total action (typed getter or setter, raw load). -/
macro "ks" : tactic => `(tactic| ka ⟨_, _, rfl⟩)
/-- A checked in-place subtraction succeeds when the stored word covers `d`. -/
theorem subOk {p off d err sz : UInt64} {s : SvmState} (v : SpanValid p sz) (fit : off.toNat + 8 ≤ sz.toNat)
    (h : d.toNat ≤ (s.readU64 (p + off)).toNat) : ∃ a t, subU64At p off d err s = .ok a t :=
  ⟨_, _, (TxForward.fwd_subU64AtErr p off d err s h (v.field_noWrap fit).2.1).run⟩
/-- A checked in-place addition succeeds when the sum fits in `u64`. -/
theorem addOk {p off d err sz : UInt64} {s : SvmState} (v : SpanValid p sz) (fit : off.toNat + 8 ≤ sz.toNat)
    (h : (s.readU64 (p + off)).toNat + d.toNat < 2 ^ 64) : ∃ a t, addU64AtErr p off d err s = .ok a t :=
  ⟨_, _, (TxForward.fwd_addU64AtErr p off d err s h (v.field_noWrap fit).2.1).run⟩
/-- Transport a bound to a word read through a typed-record equation. -/
theorem leRead {a b c : Nat} (h : a ≤ b) (e : c = b) : a ≤ c := e ▸ h
theorem ltRead {a b c : Nat} (e : a = b) (h : b < c) : a < c := e ▸ h
/-- A stack bound measured from a state with the same stack pointer. -/
theorem stepFrom {s x u : SvmState} {k : Nat} (e : x.stackSp = s.stackSp) (h : StackStep x u k) : StackStep s u k := by
  unfold StackStep at *
  rwa [← e]

/-! ## 2. `freeLegIfEmpty` -/
/-- `freeLegIfEmpty` always succeeds: it zeroes a releasable slot, else is a no-op (`ReleaseEffect`). -/
theorem freeLegIfEmpty_fwd {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8) (s : SvmState) :
    ∃ t, freeLegIfEmpty p i s = .ok () t ∧ ReleaseEffect p i s t := by
  have f := pf.leg hi
  suffices h : ∃ b t, freeLegIfEmpty p i s = .ok b t ∧ True from
    let ⟨⟨⟩, t, run, _⟩ := h
    ⟨t, run, release_effect f.vl run⟩
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have fit : (legPtrAt p i).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := f.vl.2
  unfold freeLegIfEmpty
  ks
  split
  · repeat ks
    split
    · rw [zeroWordsLoop_eq _ _ _ _ rfl]
      obtain ⟨_, t, cert, -⟩ := TxForward.fwd_zeroWords (legPtrAt p i) 0 (Leg.size >>> 3) _ fit
      exact ⟨_, t, cert.run, trivial⟩
    · exact ⟨_, _, rfl, trivial⟩
  · exact ⟨_, _, rfl, trivial⟩

/-! ## 3. `syncLegMargins` (general) -/
abbrev oiOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.oiLong else M.oiShort
abbrev rawOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
/-- No-wrap side conditions of one sync: notional, requirements, new totals, lock ≤ total, capital + locks. -/
def SyncFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  (∀ bps : UInt64, bps = M.mmBps ∨ bps = M.imBps → marginReqNat (effNat L M) M.markPrice.toNat bps.toNat +
    adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64) ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 ∧
  L.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
/-- `effQtyCeil` always succeeds: its ceiling quotient is at most `rawB`. -/
theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, effQtyCeil rawB oi raw s = .ok r t := by
  unfold effQtyCeil
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i nz ge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ge)))
  obtain ⟨q, t, h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using nz)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) room
  exact ⟨q, t, h⟩
theorem activeEff_ok (b : Bool) (rawB oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, activeEffQty b rawB oi raw s = .ok r t := by
  cases b
  · exact ⟨_, _, rfl⟩
  · exact effQtyCeil_ok rawB oi raw room
/-- `computeMarginWithAdlFloor` succeeds when the notional and the requirement plus ADL dust fit in `u64`. -/
theorem marginAdlFloor_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (room : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h2 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, congrFun (ite_eq_left he) s⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (room.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) room hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact (bind_ok_iff ..).mpr ⟨_, _, r1, r2⟩
  have hq2 := (computeMarginReq_spec room hReq).1
  exact ⟨_, s2, (bind_ok_iff ..).mpr ⟨_, _, hReq, (bind_ok_iff ..).mpr ⟨_, _, checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2]), rfl⟩⟩⟩
private theorem sync_ok {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H) :
    ∃ b u, syncLegMargins m p i cur s = .ok b u ∧ True := by
  obtain ⟨fN, fR, fMm, fIm, fLk, fCap⟩ := fit
  have f := pf.leg hi
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  unfold syncLegMargins
  repeat ks
  rw [e1, e2]
  obtain ⟨eff, a, runE⟩ := activeEff_ok (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) L.rawBasis (oiOf L M)
    (rawOf L M) (room.mono (by omega))
  obtain ⟨vE, stE⟩ := activeEffQty_spec (room.mono (by omega)) runE
  have hE : eff.toNat = effNat L M := by grind [effNat, UInt64.pos_iff_ne_zero]
  refine seqK runE ?_
  have c := c.stackOnly f stE.2.1
  repeat ks
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stE.1
  obtain ⟨n0, b, runM⟩ := marginAdlFloor_ok eff (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm roomA
    (hE ▸ fN) (hE ▸ fR _ (.inl rfl))
  obtain ⟨vM, stM⟩ := computeMarginWithAdlFloor_spec roomA runM
  refine seqK runM ?_
  have c := c.stackOnly f stM.2.1
  repeat ks
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stE.1.trans stM.1)
  obtain ⟨n1, b', runI⟩ := marginAdlFloor_ok eff (oiOf L M) (rawOf L M) M.markPrice M.imBps M.minMm roomB
    (hE ▸ fN) (hE ▸ fR _ (.inr rfl))
  obtain ⟨vI, -, stI, -⟩ := computeMarginWithAdlFloor_spec roomB runI
  refine seqK runI ?_
  have c := c.stackOnly f stI
  repeat ks
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
    then M.minMm else n0) = nM
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
    then M.minMm else n1) = nI
  have vNM := newMargin_toNat hE vM hNM
  have vNI := newMargin_toNat hE vI hNI
  ka ⟨_, _, checkedAdd64_succeeds _ _ _ (vNM ▸ fMm)⟩
  ka ⟨_, _, checkedAdd64_succeeds _ _ _ (vNI ▸ fIm)⟩
  repeat ks
  dsimp only
  by_cases hA : L.lockedMm > nM
  · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    rw [ite_eq_left hA]
    ks
    ka subOk f.vp (by decide) (leRead (b := H.totalLockedMm.toNat) (by omega)
      (congrArg (fun h : PortfolioHeader => h.totalLockedMm.toNat) c.rh))
    ka addOk f.vp (by decide) (ltRead (b := H.capital.toNat + (L.lockedMm - nM).toNat)
      (congrArg (fun h : PortfolioHeader => h.capital.toNat + (L.lockedMm - nM).toNat) c.rh) (by omega))
    exact ⟨_, _, rfl, trivial⟩
  rw [ite_eq_right hA]
  by_cases hB : nM > L.lockedMm
  · rw [ite_eq_left hB]
    ks
    dsimp only
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0
    · rw [ite_eq_left hT]
      ks
      ka addOk f.vp (by decide) (ltRead (b := H.totalLockedMm.toNat + tu.toNat)
        (congrArg (fun h : PortfolioHeader => h.totalLockedMm.toNat + tu.toNat) c.rh) (by omega))
      exact ⟨_, _, rfl, trivial⟩
    · rw [ite_eq_right hT]
      exact ⟨_, _, rfl, trivial⟩
  · rw [ite_eq_right hB]
    exact ⟨_, _, rfl, trivial⟩
/-- Header and leg after a margin sync to `(nM, nI)` at slot `cur` (the lock rebalance is `lockRebal`). -/
def syncHdr (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
def syncLeg (H : PortfolioHeader) (L : Leg) (M : Market) (cur nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := cur, bankruptMark := 0,
           postOracle := (if (M.lastOracleSlot == cur) = true then 1 else 0),
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }
/-- Post-state of a sync `s → t`: exact margins, totals and lock move, footprint `Ctx.w`, stack within 40 bytes. -/
def Synced (d m p i cur : UInt64) (s0 s t : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  ∃ nM nI : UInt64, StackStep s t 40 ∧ nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
    Ctx s0 t d m p (legPtrAt p i) D M (syncHdr H L nM nI) (syncLeg H L M cur nM nI) ∧
    LockFacts L.lockedMm nM H.capital H.totalLockedMm
/-- **`syncLegMargins`, forward.** Under `SyncFits` it SUCCEEDS in every lock-rebalance branch, ending `Synced`. -/
theorem syncLegMargins_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H) :
    ∃ t, syncLegMargins m p i cur s = .ok () t ∧ Synced d m p i cur s0 s t D M H L := by
  obtain ⟨⟨⟩, t, run, -⟩ := sync_ok pf hi cur c room fit
  obtain ⟨nM, nI, hM, hI, cs, lf, -⟩ := syncLegMargins_spec pf hi cur s t c.rd c.rm c.rh c.rl room run
  exact ⟨t, run, nM, nI, (syncLegMargins_frame pf hi run room).2, hM, hI, c.trans cs, lf⟩

/-! ## 4. `settleAndRefreshLeg` on a settled leg -/
/-- A typed leg write that restores the record `L` (the written field already had that value). -/
private theorem set_same {d m p lp : Ptr} (f : Frame d m p lp) {s0 s t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L L' : Leg} {off v : UInt64} {sp : FieldSpan} (c : Ctx s0 s d m p lp D M H L)
    (run : storeU64 lp off v s = .ok () t) (fit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat)
    (mem : sp ∈ Leg.fieldSpans) (post : Leg.read t lp = L' ∧ StructMemWrites lp [sp] s t) (e : L' = L)
    (room : StackRoom s 40) : Ctx s0 t d m p lp D M H L ∧ StackRoom t 40 ∧ t.stackSp = s.stackSp :=
  ⟨c.wL f fit mem (post.1.trans e) post.2, StackRoom.of_sp_eq room (storeU64_sp run), storeU64_sp run⟩
/-- **`settleAndRefreshLeg`, forward, settled case.** A leg with `posPnl = 0` whose open position (if any) sits
    at the live side index (`entryK = kSide`) settles nothing: the kernel SUCCEEDS with shortfall `0` for either
    `allowBankrupt`, and its post-state is exactly that of the margin sync (`Synced`). -/
theorem settleAndRefreshLeg_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H)
    (hK : L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → L.entryK = kSideOf M L.side) (hP : L.posPnl = 0) :
    ∃ t, settleAndRefreshLeg d m p i cur ab s = .ok 0 t ∧ Synced d m p i cur s0 s t D M H L := by
  have f := pf.leg hi
  have tail : ∀ x : SvmState, Ctx s0 x d m p (legPtrAt p i) D M H L → StackRoom x 40 → x.stackSp = s.stackSp →
      ∃ b u, (do
        let y ← realizeWinnerPnl d m p L.posPnl
        Leg.set_posPnl (legPtrAt p i) y
        syncLegMargins m p i cur
        pure (0 : UInt64)) x = .ok b u ∧ b = 0 ∧ Synced d m p i cur s0 s u D M H L := by
    intro x cx rx ex
    rw [hP]
    refine seqK (a := 0) (t := x) rfl ?_
    obtain ⟨x1, h1⟩ : ∃ x1, Leg.set_posPnl (legPtrAt p i) 0 x = .ok () x1 := ⟨_, rfl⟩
    obtain ⟨c1, r1, e1⟩ := set_same f cx h1 (by decide) (by decide)
      (Leg.read_after_set_posPnl _ _ _ _ f.vl h1) (by rw [cx.rl, ← hP]) rx
    obtain ⟨u, run, nM, nI, st, hM, hI, cu, lf⟩ := syncLegMargins_fwd pf hi cur c1 r1 fit
    exact seqK h1 (seqK run ⟨0, u, rfl, rfl, nM, nI, stepFrom (e1.trans ex) st, hM, hI, cu, lf⟩)
  suffices h : ∃ b u, settleAndRefreshLeg d m p i cur ab s = .ok b u ∧ b = 0 ∧ Synced d m p i cur s0 s u D M H L from
    let ⟨_, u, run, e, post⟩ := h
    ⟨u, e ▸ run, post⟩
  have ek : s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      kSideOf M L.side := by
    rw [← c.rm]
    delta kSideOf
    by_cases hl : (L.side == SIDE_LONG) = true
    all_goals simp only [hl, ↓reduceIte]
    all_goals rfl
  unfold settleAndRefreshLeg
  by_cases act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · have eK := hK (bne_iff_ne.mp (Bool.and_eq_true_iff.mp act).1)
      (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp act).2))
    repeat ks
    rw [ite_eq_left act]
    repeat ks
    rw [ek, ← eK, ite_eq_right (UInt64.lt_irrefl _), ite_eq_right (UInt64.lt_irrefl _)]
    refine seqQ (R := fun _ x1 => Ctx s0 x1 d m p (legPtrAt p i) D M H L ∧ StackRoom x1 40 ∧ x1.stackSp = _)
      ⟨(), _, rfl, set_same f c rfl (by decide) (by decide) (Leg.read_after_set_entryK _ _ _ _ f.vl rfl)
        (by rw [c.rl]) room⟩ fun _ x1 r => tail x1 r.1 r.2.1 r.2.2
  · repeat ks
    rw [ite_eq_right act]
    exact tail _ c room rfl

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
