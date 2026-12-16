/-
  Percolator.Verify.PromiseCoreKernelFwdB
  Core kernel forward layer, part B (namespace of part A): SUCCESS of the leg-debit and bilateral kernels.
  * `kt` / `ktr` / `ktx`: the stepping tactics of part A that also carry the stack pointer (`sp0`, `room`).
  * `debitLegRaw_fwd` (general) and `closeLeg_fwd`: a full close flattens the leg, drops one active leg and
    releases the leg's whole `lockedMm` into `capital` (`closedHdr`, `closedLeg`).
  * Two portfolios: `other_of` (a run on one portfolio leaves the other), the joint typed state `Duo`, and
    `bilateralReduceCore_fwd`: a FULL close of both legs on unreduced sides (`oi' = rawBasis'`, so
    `deriveAdlU64` is `ADL_ONE` and no remainder check runs). A partial or ADL-reduced close is NOT proved here.
-/
import Percolator.Verify.PromiseCoreKernelFwdA

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs

/-! ## 6. Stack-tracking step and the pure close-cap kernels -/
/-- The stack pointer is unchanged by one stack-neutral action. -/
theorem spOf {α : Type} {m : SolanaM α} {s t : SvmState} {a : α} (h : (m >>= pure) s = .ok a t)
    (k : ∀ a t, m s = .ok a t → t.stackSp = s.stackSp) : t.stackSp = s.stackSp := by
  obtain ⟨b, u, hm, hp⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hp
  exact k _ _ hm
/-- `seq` for an action that runs by computation, also exporting its (computed) stack neutrality. -/
theorem seqT {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t0 : SvmState} {a0 : α}
    {Q : β → SvmState → Prop} (run : m s = .ok a0 t0) (sp : t0.stackSp = s.stackSp)
    (next : ∀ a t, (m >>= pure) s = .ok a t → t.stackSp = s.stackSp → ∃ b u, f a t = .ok b u ∧ Q b u) :
    ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  seqQ (R := fun a t => (m >>= pure) s = .ok a t ∧ t.stackSp = s.stackSp)
    ⟨a0, t0, run, (bind_ok_iff ..).mpr ⟨a0, t0, run, rfl⟩, sp⟩ fun a t r => next a t r.1 r.2
set_option hygiene false in
/-- Shared tail of the stack-tracking steps: transport `c`, `sp0 : _.stackSp = _` and `room : StackRoom _ _`. -/
macro "ktail" : tactic => `(tactic| (
  ctx_peel_step h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  replace sp0 := sp.trans sp0
  replace room := StackRoom.of_sp_eq room sp
  clear h sp))
set_option hygiene false in
/-- A total typed getter, setter or raw load, with stack tracking. -/
macro "kt" : tactic => `(tactic| (
  refine seqT rfl rfl fun _ _ h sp => ?_
  ktail))
set_option hygiene false in
/-- A `require` whose condition holds by `pf`, with stack tracking. -/
macro "ktr " pf:term : tactic => `(tactic| (
  refine seqT (require_succeeds _ _ _ $pf) rfl fun _ _ h sp => ?_
  ktail))
set_option hygiene false in
/-- A checked action with success proof `run` and stack-neutrality lemma `k`, with stack tracking. -/
macro "ktx " run:term " with " k:term : tactic => `(tactic| (
  refine seq $run fun _ _ h => ?_
  have sp := spOf h fun _ _ e => $k e
  ktail))
/-- Leg and market after `debitLegRaw` by `rawSub`: the leg flattens (and leaves the market's active-leg count)
    exactly when its raw basis reaches zero. -/
def debitLeg (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis - rawSub = 0 then { L with rawBasis := L.rawBasis - rawSub, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }
def debitMkt (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  if L.rawBasis - rawSub = 0 then { M with activeLegs := M.activeLegs - 1 } else M
/-- The raw `activeLegs` word of a market record. -/
theorem rdActive {m : Ptr} {x : SvmState} {M : Market} (h : Market.read x m = M) :
    x.readU64 (m + Market.activeLegsOff) = M.activeLegs := h ▸ ((Market.get_activeLegs_ok_iff m _ x x).mp rfl).1
/-- A `Unit` run found with an existential result. -/
theorem unitRun {m : SolanaM Unit} {s : SvmState} {Q : SvmState → Prop} (h : ∃ b u, m s = .ok b u ∧ Q u) :
    ∃ u, m s = .ok () u ∧ Q u :=
  let ⟨⟨⟩, u, r⟩ := h
  ⟨u, r⟩
/-- **`debitLegRaw`, forward (general).** -/
theorem debitLegRaw_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur rawSub : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (hA : L.rawBasis - rawSub = 0 → 1 ≤ M.activeLegs.toNat)
    (fit : SyncFits (debitLeg L rawSub) (debitMkt M L rawSub) H) :
    ∃ t, debitLegRaw m p i rawSub cur s = .ok () t ∧
      Synced d m p i cur s0 s t D (debitMkt M L rawSub) H (debitLeg L rawSub) := by
  have f := pf.leg hi
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  refine unitRun ?_
  unfold debitLegRaw
  kt
  kt
  unfold debitLeg debitMkt at fit ⊢
  by_cases z : L.rawBasis - rawSub = 0
  · rw [ite_eq_left z, ite_eq_left z] at fit ⊢
    rw [ite_eq_left (beq_iff_eq.mpr z)]
    kt
    ktx subOk f.vm (by decide) (leRead (hA z) (congrArg UInt64.toNat (rdActive c.rm))) with kSubU64At_sp
    obtain ⟨u, run, nM, nI, st, hM, hI, cu, lf⟩ := syncLegMargins_fwd pf hi cur c room fit
    exact ⟨(), u, run, nM, nI, stepFrom (sp0.trans spE.symm) st, hM, hI, cu, lf⟩
  · rw [ite_eq_right z, ite_eq_right z] at fit ⊢
    rw [ite_eq_right (fun h => z (beq_iff_eq.mp h))]
    obtain ⟨u, run, nM, nI, st, hM, hI, cu, lf⟩ := syncLegMargins_fwd pf hi cur c room fit
    exact ⟨(), u, run, nM, nI, stepFrom (sp0.trans spE.symm) st, hM, hI, cu, lf⟩
/-- A flat leg has no effective quantity and no margin requirement. -/
theorem flat_margin {L : Leg} (h : L.side = SIDE_FLAT) (K : Market) (b : UInt64) :
    effNat L K = 0 ∧ newMarginNat L K b = 0 := by simp [effNat, newMarginNat, marginAdlFloorNat, h]
/-- Header and leg after a FULL close of the leg: flat, no basis, no margin, its whole lock back in capital. -/
def closedHdr (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
           totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0,
           capital := H.capital + L.lockedMm, totalLockedMm := H.totalLockedMm - L.lockedMm }
def closedLeg (L : Leg) (M : Market) (cur : UInt64) : Leg :=
  { L with rawBasis := 0, side := SIDE_FLAT, cachedMm := 0, cachedIm := 0, lastRefreshSlot := cur, bankruptMark := 0,
           postOracle := (if (M.lastOracleSlot == cur) = true then 1 else 0), lockedMm := 0 }
/-- **Full close of one leg** (`debitLegRaw` by the whole raw basis): the kernel SUCCEEDS, the market loses one
    active leg, and the leg's whole `lockedMm` is released into `capital` (`closedHdr`, `closedLeg`). -/
theorem closeLeg_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (hA : 1 ≤ M.activeLegs.toNat)
    (hl : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hc : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, debitLegRaw m p i L.rawBasis cur s = .ok () t ∧ StackStep s t 40 ∧
      Ctx s0 t d m p (legPtrAt p i) D { M with activeLegs := M.activeLegs - 1 } (closedHdr H L)
        (closedLeg L M cur) := by
  have z : L.rawBasis - L.rawBasis = 0 := UInt64.sub_self _
  have fl : (debitLeg L L.rawBasis).side = SIDE_FLAT := by simp [debitLeg, z]
  have nm := fun (K : Market) (b : UInt64) => flat_margin fl K b
  obtain ⟨t, run, nM, nI, st, hM, hI, ct, -⟩ := debitLegRaw_fwd pf hi cur L.rawBasis c room (fun _ => hA)
    ⟨by simp [(nm _ 0).1], fun b _ => by simp [(nm _ 0).1, marginReqNat, adlDustNat],
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _),
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _), by simpa [debitLeg, z] using hl, hc⟩
  refine ⟨t, run, st, ?_⟩
  obtain rfl : nM = 0 := UInt64.toNat_inj.mp (hM.trans (nm _ _).2)
  obtain rfl : nI = 0 := UInt64.toNat_inj.mp (hI.trans (nm _ _).2)
  have e : (lockRebal L.lockedMm 0 H.capital H.totalLockedMm) =
      (0, H.capital + L.lockedMm, H.totalLockedMm - L.lockedMm) := by
    by_cases h : L.lockedMm > 0
    · simp [lockRebal, h]
    · simp [lockRebal, u64_eq_zero_of_not_pos h]
  simpa [syncHdr, syncLeg, debitLeg, debitMkt, z, e, closedHdr, closedLeg] using ct

/-! ## 7. Two portfolios -/
/-- A leg slot lies inside its portfolio account. -/
theorem leg_in_pfl {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) {x : Ptr}
    (h : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x :=
  legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ h)
/-- The typed-record wall of portfolio `p` (leg `i`) stays inside the three account spans. -/
theorem wall_sub {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x := by
  have f := pf.leg hi
  rcases h with h | h | h | h
  · exact .inl (inFieldSpans_inSpan f.vd (by decide) h)
  · exact .inr (.inl (inFieldSpans_inSpan f.vm (by decide) h))
  · have k := inFieldSpans_inSpan f.vp (by decide) h
    exact .inr (.inr ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_left (by decide) _)⟩)
  · exact .inr (.inr (leg_in_pfl pf hi (inFieldSpans_inSpan f.vl (by decide) h)))
/-- A run whose footprint `W` lies in the DEX, the market and portfolio `p` leaves the header and every leg of a
    disjoint portfolio `q`. -/
theorem other_of {d m p q : Ptr} (qf : PFrame d m q)
    (dis : spansDisjoint p PflOff.size q PflOff.size) {W : Ptr → Prop} {s t : SvmState}
    (sub : ∀ x, W x → inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x)
    (w : MemStackOr s t W) : PortfolioHeader.read t q = PortfolioHeader.read s q ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt q j) = Leg.read s (legPtrAt q j) := by
  have out : ∀ x, inSpan q PflOff.size x → ¬ W x := fun x hq hW => by
    rcases sub x hW with h | h | h
    · exact not_inSpan_of_spansDisjoint qf.dp hq h
    · exact not_inSpan_of_spansDisjoint qf.mp hq h
    · exact not_inSpan_of_spansDisjoint dis hq h
  have hi0 : (0 : UInt64).toNat < 8 := by decide
  exact ⟨PortfolioHeader.read_eq_of_memStackOr (qf.leg hi0).vp w fun x hx hW => out x
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩ hW, fun j hj =>
    Leg.read_eq_of_memStackOr (qf.leg hj).vl w fun x hx hW => out x (leg_in_pfl qf hj hx) hW⟩
/-- `other_of` for the typed-record wall of portfolio `p`. -/
theorem other_pfl {d m p q : Ptr} (pf : PFrame d m p) (qf : PFrame d m q)
    (dis : spansDisjoint p PflOff.size q PflOff.size) {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (w : MemStackOr s t (Wall d m p (legPtrAt p i))) : PortfolioHeader.read t q = PortfolioHeader.read s q ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt q j) = Leg.read s (legPtrAt q j) :=
  other_of qf dis (fun _ => wall_sub pf hi) w
/-- Frames of a two-portfolio trade: both portfolios framed against the DEX and market, and disjoint. -/
structure QFrame (d m pL pS : Ptr) : Prop where
  l : PFrame d m pL
  s : PFrame d m pS
  ls : spansDisjoint pL PflOff.size pS PflOff.size
/-- Joint write footprint of the two sides. -/
def Wall2 (d m pL pS iL iS : UInt64) (x : Ptr) : Prop :=
  Wall d m pL (legPtrAt pL iL) x ∨ Wall d m pS (legPtrAt pS iS) x
/-- Typed state of both sides of a trade at `s`, with the joint write footprint since `s0`. -/
structure Duo (d m pL pS iL iS : UInt64) (s0 s : SvmState) (D : Dex) (M : Market) (HL : PortfolioHeader) (LL : Leg)
    (HS : PortfolioHeader) (LS : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  hl : PortfolioHeader.read s pL = HL
  ll : Leg.read s (legPtrAt pL iL) = LL
  hs : PortfolioHeader.read s pS = HS
  ls : Leg.read s (legPtrAt pS iS) = LS
  w : MemStackOr s0 s (Wall2 d m pL pS iL iS)
  ol : ∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s (legPtrAt pL j) = Leg.read s0 (legPtrAt pL j)
  os : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s (legPtrAt pS j) = Leg.read s0 (legPtrAt pS j)
namespace Duo
variable {d m pL pS iL iS : UInt64} {s0 s t : SvmState} {D D' : Dex} {M M' : Market} {HL HS H' : PortfolioHeader}
  {LL LS L' : Leg}
theorem cl (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Ctx s s d m pL (legPtrAt pL iL) D M HL LL :=
  ⟨u.rd, u.rm, u.hl, u.ll, MemStackOr.refl _ _⟩
theorem cs (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Ctx s s d m pS (legPtrAt pS iS) D M HS LS :=
  ⟨u.rd, u.rm, u.hs, u.ls, MemStackOr.refl _ _⟩
/-- Advance the long side by a run confined to its wall. -/
theorem onL (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (c : Ctx s t d m pL (legPtrAt pL iL) D' M' H' L') :
    Duo d m pL pS iL iS s0 t D' M' H' L' HS LS :=
  let o := other_pfl q.l q.s q.ls hiL c.w
  ⟨c.rd, c.rm, c.rh, c.rl, o.1.trans u.hs, (o.2 iS hiS).trans u.ls, u.w.trans_same (c.w.weaken fun _ => .inl),
    fun j hj ne => (Ctx.other_leg q.l hiL hj ne.symm c).trans (u.ol j hj ne),
    fun j hj ne => (o.2 j hj).trans (u.os j hj ne)⟩
/-- Advance the short side by a run confined to its wall. -/
theorem onS (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (c : Ctx s t d m pS (legPtrAt pS iS) D' M' H' L') :
    Duo d m pL pS iL iS s0 t D' M' HL LL H' L' :=
  let o := other_pfl q.s q.l (spansDisjoint_symm q.ls) hiS c.w
  ⟨c.rd, c.rm, o.1.trans u.hl, (o.2 iL hiL).trans u.ll, c.rh, c.rl, u.w.trans_same (c.w.weaken fun _ => .inr),
    fun j hj ne => (o.2 j hj).trans (u.ol j hj ne),
    fun j hj ne => (Ctx.other_leg q.s hiS hj ne.symm c).trans (u.os j hj ne)⟩
/-- A stack-only run keeps the typed state. -/
theorem stack (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (hs : MemStackOr s t (fun _ => False)) :
    Duo d m pL pS iL iS s0 t D M HL LL HS LS := u.onL q hiL hiS (u.cl.stackOnly (q.l.leg hiL) hs)
end Duo
/-- `deriveAdlU64` on an unreduced side is `ADL_ONE` and leaves the state. -/
theorem deriveAdl_one (oi raw : UInt64) (s : SvmState) (h : raw = 0 ∨ oi ≥ raw) :
    deriveAdlU64 oi raw s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  exact congrFun (ite_eq_left (by simpa using h)) s
/-- After a sync the leg's lock is covered by the portfolio total, and capital plus locks still fit. -/
theorem lock_ok {o n c t : UInt64} (lf : LockFacts o n c t) (h1 : o.toNat ≤ t.toNat) (h2 : c.toNat + t.toNat < 2 ^ 64) :
    (lockRebal o n c t).1.toNat ≤ (lockRebal o n c t).2.2.toNat ∧
      (lockRebal o n c t).2.1.toNat + (lockRebal o n c t).2.2.toNat < 2 ^ 64 := by
  unfold LockFacts at lf
  omega
/-- Market record after a full bilateral close of `qty` (unreduced sides stay unreduced). -/
def bilatMkt (M : Market) (LL LS : Leg) (qty : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty, rawBasisLong := M.rawBasisLong - LL.rawBasis,
           rawBasisShort := M.rawBasisShort - LS.rawBasis, adlLong := ADL_ONE, adlShort := ADL_ONE,
           activeLegs := M.activeLegs - 1 - 1 }
theorem bilateralReduceCore_fwd {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) (cur qty : UInt64) (rp : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg} {redL redS : UInt64} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS)
    (room : StackRoom s 80) (eRL : redL = LL.rawBasis) (eRS : redS = LS.rawBasis)
    (hq : qty ≤ M.oiLong ∧ qty ≤ M.oiShort) (pos : 0 < LL.rawBasis ∧ 0 < LS.rawBasis)
    (hr : LL.rawBasis ≤ M.rawBasisLong ∧ LS.rawBasis ≤ M.rawBasisShort)
    (eL : M.oiLong - qty = M.rawBasisLong - LL.rawBasis) (eS : M.oiShort - qty = M.rawBasisShort - LS.rawBasis)
    (act : 2 ≤ M.activeLegs.toNat)
    (lkL : LL.lockedMm.toNat ≤ HL.totalLockedMm.toNat ∧ HL.capital.toNat + HL.totalLockedMm.toNat < 2 ^ 64)
    (lkS : LS.lockedMm.toNat ≤ HS.totalLockedMm.toNat ∧ HS.capital.toNat + HS.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, bilateralReduceCore m pL pS iL iS qty redL redS cur rp s = .ok () t ∧ StackStep s t 80 ∧
      Duo d m pL pS iL iS s0 t D (bilatMkt M LL LS qty) (closedHdr HL LL) (closedLeg LL M cur) (closedHdr HS LS)
        (closedLeg LS M cur) := by
  subst eRL eRS
  have f := q.l.leg hiL
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  have c := u.cl
  have ls := u.ls
  refine unitRun ?_
  have rS : s.readU64 (legPtrAt pS iS + Leg.rawBasisOff) = LS.rawBasis :=
    ((Leg.get_rawBasis_ok_iff _ _ s s).mp rfl).1.trans (congrArg Leg.rawBasis ls)
  have z0 : ∀ x : UInt64, ¬ (x - x > 0) := fun x => by simp
  unfold bilateralReduceCore
  repeat kt
  ktr (by simp [hq.1, hq.2, pos.1, pos.2, hr.1, hr.2])
  kt
  refine seqK rfl ?_
  rw [rS]
  ktr (by simp)
  ktr (by simp [eL, eS])
  refine seqK (deriveAdl_one _ _ _ (.inr (eL ▸ UInt64.le_refl _))) ?_
  refine seqK (deriveAdl_one _ _ _ (.inr (eS ▸ UInt64.le_refl _))) ?_
  simp only [z0, ↓reduceIte, ite_self]
  repeat kt
  obtain ⟨t1, run1, st1, c1⟩ := closeLeg_fwd q.l hiL cur c (room.mono (by omega))
    (Nat.le_trans (by omega) act) lkL.1 lkL.2
  refine seqK run1 ?_
  have u1 := u.onL q hiL hiS c1
  have hA : 1 ≤ (M.activeLegs - 1).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) act))]
    exact Nat.le_sub_of_add_le act
  obtain ⟨t2, run2, st2, c2⟩ := closeLeg_fwd q.s hiS cur u1.cs
    (StackStep.room_after (need := 40) (k := 40) room st1) hA lkS.1 lkS.2
  exact ⟨(), t2, run2, stepFrom (sp0.trans spE.symm) (st1.trans st2), u1.onS q hiL hiS c2⟩

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
