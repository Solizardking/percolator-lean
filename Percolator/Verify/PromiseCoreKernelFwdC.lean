/-
  Percolator.Verify.PromiseCoreKernelFwdC
  Core kernel forward layer, part C (namespace of part A): SUCCESS of the lookup, spread and IM-gate kernels.
  * `findLegLoop_fwd` (first hit) and `sideCapAndRed_full` (whole-leg close on an unreduced side).
  * `applyExecSpread_fwd`: the UNCLAMPED spread (`clampSpread = false`), both payment directions, via
    `transfer_fwd`. The clamped variant is NOT proved here.
  * `requirePortfolioIm_fwd`: the gate when every slot is inactive or flat (`freshLoop_skip`), and
    `payer_gate`, its instance for the spread payer after a full close (`PayerOk`).
  * Glue for the trade composition: `clock_eq`, `closed_facts`, `legMatch_stack`, `wall2_sub`.
-/
import Percolator.Verify.PromiseCoreKernelFwdB

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs

/-! ## 8. `findLegLoop` (hit) and the full-close cap -/
private theorem find_from (p mid i : UInt64) (s : SvmState) (hi : i.toNat < 8) (hit : LegMatch s p mid i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch s p mid j) (idx : UInt64) (le : idx.toNat ≤ i.toNat) :
    findLegLoop p mid idx s = .ok i s := by
  have lt : ¬ idx ≥ MAX_LEGS := fun h => absurd (ge8_of_ge h) (by omega)
  rw [findLegLoop, dite_eq_right lt]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  by_cases e : idx = i
  · subst e
    refine (congrFun (ite_eq_left (bne_iff_ne.mpr hit.1)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
    exact congrFun (ite_eq_left (beq_iff_eq.mpr hit.2)) s
  have ne : idx.toNat ≠ i.toNat := fun h => e (UInt64.toNat_inj.mp h)
  have next := find_from p mid i s hi hit first (idx + 1)
    (Nat.le_trans (Nat.le_of_eq (succ_toNat (by omega))) (by omega))
  have miss := first idx (by omega)
  by_cases act : (Leg.read s (legPtrAt p idx)).active = 0
  · exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h act)) s).trans next
  refine (congrFun (ite_eq_left (bne_iff_ne.mpr act)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
  exact (congrFun (ite_eq_right (fun h => miss ⟨act, beq_iff_eq.mp h⟩)) s).trans next
termination_by 8 - idx.toNat
decreasing_by
  rw [succ_toNat (by omega)]
  omega
/-- `findLegLoop` returns slot `i` when it is the FIRST active leg of market `mid`. The state is unchanged. -/
theorem findLegLoop_fwd (p mid i : UInt64) (s : SvmState) (hi : i.toNat < 8) (hit : LegMatch s p mid i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch s p mid j) : findLegLoop p mid 0 s = .ok i s :=
  find_from p mid i s hi hit first 0 (Nat.zero_le _)
/-- `sideCapAndRedU64` on an unreduced side (`oi = raw`), closing the WHOLE leg: the reduction is the leg's basis. -/
theorem sideCapAndRed_full (oi rLeg : UInt64) (s : SvmState) (pos : 0 < rLeg) (le : rLeg ≤ oi) :
    sideCapAndRedU64 oi oi rLeg rLeg s = .ok rLeg s := by
  have pos' : 0 < oi := UInt64.lt_of_lt_of_le pos le
  have hc : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) le
  have nz : (oi == 0 || oi == 0) = false := by simpa using UInt64.pos_iff_ne_zero.mp pos'
  unfold sideCapAndRedU64 proportionalRawRedU64
  refine (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s (by simp [le, pos, pos']), ?_⟩
  simp only [beq_self_eq_true, ↓reduceIte, nz, Bool.false_eq_true, hc, UInt64.lt_irrefl]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s (by simp), ?_⟩⟩
  exact (bind_ok_iff ..).mpr ⟨rLeg, s, rfl, (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s
    (by simp [pos, le]), by simp⟩⟩

/-! ## 9. `applyExecSpread` (unclamped, both directions) -/
theorem QFrame.swap {d m pL pS : Ptr} (q : QFrame d m pL pS) : QFrame d m pS pL :=
  ⟨q.s, q.l, spansDisjoint_symm q.ls⟩
theorem Duo.swap {d m pL pS iL iS : UInt64} {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Duo d m pS pL iS iL s0 s D M HS LS HL LL :=
  ⟨u.rd, u.rm, u.hs, u.ls, u.hl, u.ll, u.w.weaken fun _ => Or.symm, u.os, u.ol⟩
/-- Move `a` of free capital from the first portfolio to the second (the write tail of `applyExecSpread`). -/
theorem transfer_fwd {d m pP pR iP iR : UInt64} (q : QFrame d m pP pR) (hiP : iP.toNat < 8) (hiR : iR.toNat < 8)
    (a : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HP HR : PortfolioHeader} {LP LR : Leg} {k : Nat}
    (u : Duo d m pP pR iP iR s0 s D M HP LP HR LR) (room : StackRoom s k) (le : a.toNat ≤ HP.capital.toNat)
    (fit : HR.capital.toNat + a.toNat < 2 ^ 64) :
    ∃ b t, (do
      let c ← PortfolioHeader.get_capital pP
      SolanaM.require (c >= a) PErr.insufficientFunds
      PortfolioHeader.set_capital pP (c - a)
      let _ ← PortfolioHeader.add_capital pR a
      pure ()) s = .ok b t ∧ t.stackSp = s.stackSp ∧
      Duo d m pP pR iP iR s0 t D M { HP with capital := HP.capital - a } LP { HR with capital := HR.capital + a }
        LR := by
  have f := q.l.leg hiP
  have fR := q.s.leg hiR
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  have c := u.cl
  kt
  ktr (decide_eq_true (UInt64.le_iff_toNat_le.mpr le))
  kt
  have u2 := u.onL q hiP hiR c
  refine seq (addOk fR.vp (by decide) (ltRead (congrArg (fun h : PortfolioHeader => h.capital.toNat + a.toNat)
    u2.hs) fit)) fun r t h => ?_
  obtain ⟨_, _, run, hp⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
  obtain ⟨rd, -, -, -, wr⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ fR.vp run
  exact ⟨(), _, rfl, (kAddU64AtErr_sp run).trans (sp0.trans spE.symm),
    u2.onS q hiP hiR (u2.cs.wH fR (by decide) (by decide) (u2.hs ▸ rd) wr)⟩
/-- The spread of `qty` at `px` against the mark: `⌈qty · |px − mark| / 10^6⌉`, zero when no price is given. -/
def spreadNat (qty px mark : UInt64) : Nat :=
  if px = 0 then 0 else ceilMulDiv qty.toNat (if px > mark then px - mark else mark - px).toNat 1000000
theorem applyExecSpread_fwd {d m pA pB iA iB : UInt64} (q : QFrame d m pA pB) (hiA : iA.toNat < 8)
    (hiB : iB.toNat < 8) (qty px : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HA HB : PortfolioHeader}
    {LA LB : Leg} (u : Duo d m pA pB iA iB s0 s D M HA LA HB LB) (room : StackRoom s 8)
    (fit : spreadNat qty px M.markPrice < 2 ^ 64)
    (pay : if px > M.markPrice then spreadNat qty px M.markPrice ≤ HA.capital.toNat ∧
        HB.capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64
      else spreadNat qty px M.markPrice ≤ HB.capital.toNat ∧
        HA.capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64) :
    ∃ t a, applyExecSpread m pA pB qty px false s = .ok () t ∧ StackStep s t 8 ∧
      a.toNat = spreadNat qty px M.markPrice ∧
      Duo d m pA pB iA iB s0 t D M
        (if px > M.markPrice then { HA with capital := HA.capital - a } else { HA with capital := HA.capital + a }) LA
        (if px > M.markPrice then { HB with capital := HB.capital + a } else { HB with capital := HB.capital - a })
        LB := by
  have c := u.cl
  conv =>
    arg 1
    ext t
    rw [exists_and_left]
  refine unitRun ?_
  have noop : ∀ {x : SvmState}, Duo d m pA pB iA iB s0 x D M HA LA HB LB → Duo d m pA pB iA iB s0 x D M
      (if px > M.markPrice then { HA with capital := HA.capital - 0 } else { HA with capital := HA.capital + 0 }) LA
      (if px > M.markPrice then { HB with capital := HB.capital + 0 } else { HB with capital := HB.capital - 0 })
      LB := fun h => by
    simp only [UInt64.sub_zero, UInt64.add_zero, ite_self]
    exact h
  unfold applyExecSpread
  by_cases p0 : px = 0
  · exact ⟨(), s, congrFun (ite_eq_left (beq_iff_eq.mpr p0)) s, 0, StackStep.refl _ _, by simp [spreadNat, p0], noop u⟩
  rw [ite_eq_right (fun h => p0 (beq_iff_eq.mp h))]
  ks
  by_cases pm : px = M.markPrice
  · exact ⟨(), _, congrFun (ite_eq_left (beq_iff_eq.mpr pm)) _, 0, StackStep.refl _ _,
      by simp [spreadNat, pm, ceilMulDiv, ceilDiv], noop u⟩
  rw [ite_eq_right (fun h => pm (beq_iff_eq.mp h))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsn : spreadNat qty px M.markPrice = ceilMulDiv qty.toNat
      (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat 1000000 := by
    rw [spreadNat, ite_eq_right p0]
  rw [hsn] at fit pay ⊢
  obtain ⟨a, s1, run, ha, -, st, mem, -⟩ := mulDiv64Ceil_succeeds_full qty _ POS_SCALE _ (by decide) fit room
  refine seqK run ?_
  have u1 := u.stack q hiA hiB (memStackOr_false_of_stack mem)
  have r1 := StackStep.room_after (need := 0) (k := 8) room st
  have ha' : a.toNat = ceilMulDiv qty.toNat
      (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat 1000000 := ha
  by_cases pos : a > 0
  · rw [ite_eq_left pos]
    by_cases dir : px > M.markPrice
    · simp only [dir, ↓reduceIte] at pay ha' ⊢
      obtain ⟨b, t, runT, spT, uT⟩ := transfer_fwd q hiA hiB a u1 r1 (ha' ▸ pay.1) (ha' ▸ pay.2)
      exact ⟨b, t, runT, a, StackStep.of_sp st spT, ha', uT⟩
    · simp only [dir, ↓reduceIte] at pay ha' ⊢
      obtain ⟨b, t, runT, spT, uT⟩ := transfer_fwd q.swap hiB hiA a u1.swap r1 (ha' ▸ pay.1) (ha' ▸ pay.2)
      exact ⟨b, t, runT, a, StackStep.of_sp st spT, ha', uT.swap⟩
  · rw [ite_eq_right pos]
    obtain rfl := u64_eq_zero_of_not_pos pos
    exact ⟨(), s1, rfl, 0, st, ha', noop u1⟩

/-! ## 10. `requirePortfolioIm` with no open leg -/
/-- The freshness loop is a no-op when every slot is inactive or flat (it never reaches the market lookup). -/
theorem freshLoop_skip (p fc cur : UInt64) (rl : Bool) (s : SvmState)
    (flat : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) (idx : UInt64) :
    checkAllLegsFreshLoop p fc cur idx rl s = .ok () s := by
  rw [checkAllLegsFreshLoop]
  split
  · rfl
  · have h8 := lt8_of_not_ge ‹_›
    have next := freshLoop_skip p fc cur rl s flat (idx + 1)
    refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
    by_cases act : (Leg.read s (legPtrAt p idx)).active = 0
    · exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h act)) s).trans next
    refine (congrFun (ite_eq_left (bne_iff_ne.mpr act)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
    exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h ((flat idx h8).resolve_left act))) s).trans next
termination_by 8 - idx.toNat
decreasing_by
  rw [succ_toNat (lt8_of_not_ge ‹_›)]
  have := lt8_of_not_ge ‹_›
  omega
/-- **`requirePortfolioIm`, forward, no open leg.** With every slot inactive or flat the gate reduces to
    `capital + totalLockedMm ≥ totalIm`. It SUCCEEDS and leaves the state untouched (no `FreshCtx` is read). -/
theorem requirePortfolioIm_fwd (p fc cur : UInt64) (s : SvmState) {H : PortfolioHeader}
    (hH : PortfolioHeader.read s p = H)
    (flat : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (fit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (im : H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) : requirePortfolioIm p fc cur s = .ok () s := by
  subst hH
  unfold requirePortfolioIm
  refine (bind_ok_iff ..).mpr ⟨(), s, freshLoop_skip p fc cur true s flat 0, (bind_ok_iff ..).mpr ⟨_, s, rfl,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, checkedAdd64_succeeds _ _ s fit,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))⟩⟩⟩⟩⟩
  exact leRead im (u64_add_toNat fit)
/-- Post-close IM premise of the spread payer: the IM left after the closed leg fits under total capital net of
    the spread, and every other slot of that portfolio is inactive or flat (so the freshness loop reads no market). -/
def PayerOk (p i : UInt64) (s : SvmState) (H : PortfolioHeader) (L : Leg) (sp : Nat) : Prop :=
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + sp ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT
/-- The Core clock kernel runs exactly like the library `getClockSlot` (they differ only in the error code). -/
theorem clock_eq {s t : SvmState} {r : UInt64} (h : LeanSVM.getClockSlot s = .ok r t) :
    Core.Kernels.getClockSlot s = .ok r t := by
  unfold LeanSVM.getClockSlot at h
  obtain ⟨buf, s1, h1, k1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, h2, k2⟩ := (bind_ok_iff ..).mp k1
  obtain ⟨_, s3, h3, k3⟩ := (bind_ok_iff ..).mp k2
  obtain ⟨hc, rfl⟩ := (require_ok_iff ..).mp h3
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp k3
  exact (bind_ok_iff ..).mpr ⟨buf, s1, h1, (bind_ok_iff ..).mpr ⟨rc, _, h2, (bind_ok_iff ..).mpr ⟨(), _,
    require_succeeds _ _ _ hc, by
      show SvmStep.ok _ _ = _
      rw [u64_add_0]⟩⟩⟩
/-- Stack room left after the 40-byte clock buffer. -/
theorem room_sub40 {s t : SvmState} (room : StackRoom s 256) (e : t.stackSp = s.stackSp - 40) : StackRoom t 216 := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  unfold StackRoom at *
  rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
  omega
/-- Header of a leg's portfolio after sync-then-full-close, in terms of the ORIGINAL records: the capital gains the
    leg's original lock, the lock total loses it, and `totalIm` drops the leg's cached IM. -/
theorem closed_facts {H : PortfolioHeader} {L : Leg} {M : Market} {cur nM nI : UInt64}
    (lf : LockFacts L.lockedMm nM H.capital H.totalLockedMm) (fit : SyncFits L M H)
    (hI : nI.toNat = newMarginNat L M M.imBps) {H2 : PortfolioHeader}
    (e : H2 = closedHdr (syncHdr H L nM nI) (syncLeg H L M cur nM nI)) :
    H2.capital.toNat = H.capital.toNat + L.lockedMm.toNat ∧
      H2.totalLockedMm.toNat = H.totalLockedMm.toNat - L.lockedMm.toNat ∧
      H2.totalIm = (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) := by
  subst e
  have k := lock_ok lf fit.2.2.2.2.1 fit.2.2.2.2.2
  have fi := fit.2.2.2.1
  have fl := fit.2.2.2.2.1
  unfold LockFacts at lf
  rw [← hI] at fi
  simp only [closedHdr, syncHdr, syncLeg]
  generalize lockRebal L.lockedMm nM H.capital H.totalLockedMm = r at lf k ⊢
  refine ⟨(u64_add_toNat (by omega)).trans (by omega), (u64_sub_toNat k.1).trans (by omega), ?_⟩
  exact (ite_eq_left (UInt64.le_iff_toNat_le.mpr (leRead (Nat.le_add_left _ _)
    (u64_add_toNat fi)))).trans (UInt64.add_sub_cancel _ _)
/-- Leg matching only reads account memory. -/
theorem legMatch_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (hs : MemStackOr s t (fun _ => False))
    (mid : UInt64) {j : UInt64} (hj : j.toNat < 8) : LegMatch t p mid j ↔ LegMatch s p mid j := by
  unfold LegMatch
  rw [Leg.read_eq_of_memStackOr (pf.leg hj).vl hs (fun _ _ h => h)]
/-- The joint typed-record wall lies inside the four account spans. -/
theorem wall2_sub {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (x : Ptr) (h : Wall2 d m pL pS iL iS x) :
    inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x := by
  rcases h with h | h
  · rcases wall_sub q.l hiL h with k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inl k))
  · rcases wall_sub q.s hiS h with k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inr k))
/-- The IM gate of the spread payer after its leg is closed: no open leg is left, and the IM kept by the other
    slots fits under total capital net of the spread. -/
theorem payer_gate (p i fc cur : UInt64) (s t : SvmState) {H H2 : PortfolioHeader} {L : Leg} {a : UInt64} {sp : Nat}
    (hH : PortfolioHeader.read t p = { H2 with capital := H2.capital - a })
    (cap : H2.capital.toNat = H.capital.toNat + L.lockedMm.toNat)
    (tlm : H2.totalLockedMm.toNat = H.totalLockedMm.toNat - L.lockedMm.toNat)
    (im : H2.totalIm = (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0)) (ha : a.toNat = sp)
    (le : sp ≤ H.capital.toNat + L.lockedMm.toNat) (fl : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (fc' : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) (ok : PayerOk p i s H L sp)
    (flat : (Leg.read t (legPtrAt p i)).side = SIDE_FLAT)
    (os : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    requirePortfolioIm p fc cur t = .ok () t := by
  have sub : (H2.capital - a).toNat = H2.capital.toNat - a.toNat := u64_sub_toNat (by omega)
  have ok1 := ok.1
  refine requirePortfolioIm_fwd p fc cur t hH (fun j hj => ?_) ?_ ?_
  · by_cases e : j = i
    · exact .inr (e ▸ flat)
    · exact (os j hj e).symm ▸ ok.2 j hj e
  · show (H2.capital - a).toNat + H2.totalLockedMm.toNat < 2 ^ 64
    omega
  · show H2.totalIm.toNat ≤ (H2.capital - a).toNat + H2.totalLockedMm.toNat
    rw [im]
    omega

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
