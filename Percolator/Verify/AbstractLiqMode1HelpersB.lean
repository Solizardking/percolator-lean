import Percolator.Verify.AbstractLiqMode1HelpersA
namespace Percolator.Verify.AbstractLiqMode1HelpersB
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto
  Percolator.Verify.AbstractLiqMode1HelpersA
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)
local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n
/-- Mode 1 target-side full close: the debited leg is freed to `zeroLeg`, the market loses one active leg,
and the header drops the leg's cached margins. Siblings, DEX and OI/rawBasis fields are untouched. -/
theorem debitFreeK_settled_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40) (active : L.active ≠ 0) (pnl : L.posPnl = 0) (lock : L.lockedMm = 0)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im
    (by simpa only [lock, UInt64.toNat_zero] using Nat.zero_le H.totalLockedMm.toNat) cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  refine ⟨t, ?_, dex.trans cu.rd, mkt.trans cu.rm, ?_, zero (cu.rl ▸ by simp [active, pnl, lock, lockRebal]),
    fun j hj ne => ?_, ?_⟩
  · refine bind_step (a := ()) (t := u) ?_ free
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
    simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
    exact bind_step raw (bind_step side (bind_step debit sync))
  · simp [hdr, cu.rh, lock, lockRebal]
  · exact (other j hj ne).trans (Ctx.other_leg pf hi hj (Ne.symm ne) cu ▸ rfl)
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)
/-- Settling a freshly allocated flat leg is a no-op on balances: zero shortfall, and only the freshness
stamp, bankrupt mark and post-oracle flag change. -/
theorem settleAndRefreshLeg_flat_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48) (flat : L.side = SIDE_FLAT) (pnl : L.posPnl = 0)
    (lock : L.lockedMm = 0) (cm : L.cachedMm = 0) (ci : L.cachedIm = 0) (mm : H.totalMm.toNat + M.minMm.toNat < 2 ^ 64)
    (im : H.totalIm.toNat + M.minMm.toNat < 2 ^ 64) (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D M H
        { L with lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧ t.stackSp = s.stackSp := by
  have f := pf.leg hi
  obtain ⟨v, put, spv, cv⟩ := ctx_set_Leg_posPnl f c 0
  obtain ⟨u, nM, nI, sync, spu, _, _, zero, cu, _⟩ := sync_run pf hi curSlot cv (room.mono (by omega) |>.of_sp_eq spv)
    (Or.inl flat) (by simpa [cm] using mm) (by simpa [ci] using im) (by simp [lock]) cap
  obtain ⟨rfl, rfl⟩ := zero flat
  refine ⟨u, ?_, by simpa [lock, cm, ci, pnl, lockRebal] using cu, spu.trans spv⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  simp only [flat, pnl, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact bind_step (rfl : realizeWinnerPnl d m p 0 s = .ok 0 s) (bind_step put (bind_step sync rfl))
/-- With no active leg of market `mid` at or after `idx`, the lookup scan returns `MAX_LEGS`. -/
theorem findLegLoop_miss (p mid idx : UInt64) (s : SvmState)
    (miss : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid) :
    findLegLoop p mid idx s = .ok MAX_LEGS s := by
  rw [findLegLoop]
  by_cases hi : idx ≥ MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte]
  · rfl
  · have h8 := lt8_of_not_ge hi
    have _hn := succ_toNat h8
    have next := findLegLoop_miss p mid (idx + 1) s (fun j hj hj8 => miss j (by omega) hj8)
    by_cases hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · have hmb : ¬ (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true :=
        fun h => (miss idx (Nat.le_refl _) h8).resolve_left (bne_iff_ne.mp hab) (beq_iff_eq.mp h)
      svm_fwd using [fwd_of_eq next]
    · svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by omega
/-- With every slot below `k` occupied and slot `k` free, the free-slot scan returns `k`. -/
theorem findEmptySlotLoop_hit (p k idx : UInt64) (s : SvmState) (le : idx.toNat ≤ k.toNat) (hk : k.toNat < 8)
    (occ : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < k.toNat → (Leg.read s (legPtrAt p j)).active ≠ 0)
    (free : (Leg.read s (legPtrAt p k)).active = 0) : findEmptySlotLoop p idx s = .ok k s := by
  rw [findEmptySlotLoop]
  have hi : ¬ idx ≥ MAX_LEGS := fun h => absurd (ge8_of_ge h) (by omega)
  simp only [hi, ↓reduceDIte]
  by_cases eq : idx = k
  · subst eq
    have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) == 0) = true := beq_iff_eq.mpr free
    svm_fwd
  · have lt : idx.toNat < k.toNat := Nat.lt_of_le_of_ne le (fun h => eq (UInt64.toNat_inj.mp h))
    have _hn := succ_toNat (show idx.toNat < 8 by omega)
    have next := findEmptySlotLoop_hit p k (idx + 1) s (by omega) hk (fun j hj hjk => occ j (by omega) hjk) free
    have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) == 0) = true :=
      fun h => occ idx (Nat.le_refl _) lt (beq_iff_eq.mp h)
    svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by omega
/-- The freshly initialised leg written by `findOrAllocLegSlot`, keeping `bankruptMark` and `postOracle`. -/
def allocLeg (L : Leg) (mid : UInt64) (key : Pubkey) : Leg :=
  { L with active := 1, side := SIDE_FLAT, marketId := mid, market := key, rawBasis := 0, entryK := K_ZERO,
           posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
theorem legFieldFits {lp : Ptr} (vl : SpanValid lp Leg.size) (o : UInt64) (n : Nat) (h : o.toNat + n ≤ 104) :
    (lp + o).toNat + n ≤ 2 ^ 64 := by
  have := vl.2
  have h1 : Leg.size.toNat = 104 := rfl
  rw [UInt64.toNat_add]
  omega
/-- Allocation branch: with no leg of market `mid`, slots below `k` occupied and slot `k` free, the first free
slot is initialised (including the market-key copy) and all header, market, DEX and sibling state is kept. -/
theorem findOrAllocLegSlot_alloc_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p k) D M H L)
    (key : Ptr) (mid : UInt64) (valid : SpanValid key 32) (disj : spansDisjoint key 32 p PflOff.size)
    (miss : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).marketId ≠ mid)
    (occ : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read s (legPtrAt p j)).active ≠ 0) (free : L.active = 0) :
    ∃ t, findOrAllocLegSlot p key mid s = .ok k t ∧
      Ctx s0 t d m p (legPtrAt p k) D M H (allocLeg L mid (readPubkey s key)) ∧ t.stackSp = s.stackSp := by
  have f := pf.leg hk
  have scan := findLegLoop_miss p mid 0 s (fun j _ hj => miss j hj)
  have empty := findEmptySlotLoop_hit p k 0 s (Nat.zero_le _) hk (fun j _ hj => occ j hj) (c.rl ▸ free)
  have b2 := legFieldFits f.vl Leg.marketOff 32 (by decide)
  have dj := AbstractKernelInvPfl.legMarket_disj pf hk disj
  have djl : spansDisjoint (legPtrAt p k) Leg.size key 32 := by
    rw [← legLayout_ptr]
    exact (legLayout.elemSpan_within_totalSpan pf.vp hk).disjoint
      (spansDisjoint_symm disj : (legLayout.totalSpan p).Disjoint (key, 32))
  have step {a : SvmState} {X : Leg} {g : FieldSpan} (set : SolanaM Unit) (F : Leg → Leg)
      (ca : Ctx s0 a d m p (legPtrAt p k) D M H X) (run : ∃ b, set a = .ok () b ∧ b.stackSp = a.stackSp)
      (rd : ∀ b, set a = .ok () b → Leg.read b (legPtrAt p k) = F (Leg.read a (legPtrAt p k)) ∧
        StructMemWrites (legPtrAt p k) [g] a b) (h : g.off.toNat + g.size.toNat ≤ 104) (hm : g ∈ Leg.fieldSpans) :
      ∃ b, set a = .ok () b ∧ b.stackSp = a.stackSp ∧ Ctx s0 b d m p (legPtrAt p k) D M H (F X) ∧
        readPubkey b key = readPubkey a key :=
    have ⟨b, r, e⟩ := run
    have ⟨u, w⟩ := rd b r
    ⟨b, r, e, ca.wL f h hm (u.trans (congrArg F ca.rl)) w,
      readPubkey_eq_of_structWrites_disj valid f.vl (fit1 h) (spansDisjoint_symm djl) w⟩
  obtain ⟨s1, r1, p1, c1, k1⟩ := step (Leg.set_active (legPtrAt p k) 1) (fun l => { l with active := 1 }) c
    ⟨_, rfl, rfl⟩ (fun _ => Leg.read_after_set_active _ _ _ _ f.vl) (by decide) (by decide)
  obtain ⟨s2, r2, p2, c2, k2⟩ := step (Leg.set_side (legPtrAt p k) SIDE_FLAT) (fun l => { l with side := SIDE_FLAT })
    c1 ⟨_, rfl, rfl⟩ (fun _ => Leg.read_after_set_side _ _ _ _ f.vl) (by decide) (by decide)
  obtain ⟨s3, r3, p3, c3, k3⟩ := step (Leg.set_marketId (legPtrAt p k) mid) (fun l => { l with marketId := mid })
    c2 ⟨_, rfl, rfl⟩ (fun _ => Leg.read_after_set_marketId _ _ _ _ f.vl) (by decide) (by decide)
  obtain ⟨_, s4, copy, -⟩ : ExecAuto.ExecOk (pubkeyCopy (legPtrAt p k + Leg.marketOff) key) s3 (fun _ _ => True) := by
    svm_fwd
  have ⟨u4, w4⟩ := Leg.read_after_copy_market (legPtrAt p k) key s3 s4 f.vl dj (Nat.le_of_lt valid.2) copy
  have c4 := c3.wL f (by decide) (by decide) (u4.trans (congrArg (fun l : Leg => { l with market := readPubkey s3 key })
    c3.rl)) w4
  obtain ⟨s5, r5, p5, c5⟩ := ctx_set_Leg_rawBasis f c4 0
  obtain ⟨s6, r6, p6, c6⟩ := ctx_set_Leg_entryK f c5 K_ZERO
  obtain ⟨s7, r7, p7, c7⟩ := ctx_set_Leg_posPnl f c6 0
  obtain ⟨s8, r8, p8, c8⟩ := ctx_set_Leg_cachedMm f c7 0
  obtain ⟨s9, r9, p9, c9⟩ := ctx_set_Leg_cachedIm f c8 0
  obtain ⟨s10, r10, p10, c10⟩ := ctx_set_Leg_lastRefreshSlot f c9 0
  obtain ⟨s11, r11, p11, c11⟩ := ctx_set_Leg_lockedMm f c10 0
  refine ⟨s11, ?_, by simpa only [(k3.trans k2).trans k1, allocLeg] using c11,
    by rw [p11, p10, p9, p8, p7, p6, p5, PeelFrameAuto.pubkeyCopy_stackSp copy, p3, p2, p1]⟩
  unfold findOrAllocLegSlot
  refine bind_step scan ?_
  rw [ite_eq_right (by decide)]
  refine bind_step empty (bind_step (guard (by simpa [UInt64.lt_iff_toNat_lt, MAX_LEGS] using hk)) ?_)
  exact bind_step r1 (bind_step r2 (bind_step r3 (bind_step copy (bind_step r5 (bind_step r6 (bind_step r7
    (bind_step r8 (bind_step r9 (bind_step r10 (bind_step r11 rfl))))))))))
end Percolator.Verify.AbstractLiqMode1HelpersB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1HelpersB."
