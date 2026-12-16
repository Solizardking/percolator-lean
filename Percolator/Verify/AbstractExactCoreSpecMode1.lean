import Percolator.Verify.AbstractExactCoreSpecMode1Alloc
import Percolator.Verify.AbstractExactCoreSpecMode1Leg
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the liquidation `mode = 1` takeover phase `mode1Rest` (Issue #171)

`mode1Rest` is the kernel text of `handleLiquidate` after the `oiSide` load of a keeper takeover: slot
lookup or allocation on the takeover portfolio, settlement of the takeover leg, credit of the closed raw
size onto it, the takeover initial-margin gate, then the victim debit and slot release.

`Mode1State` bundles the six records involved. `allocM` is the exact effect of the slot allocation and
`mode1TailM` the exact effect of everything after the settlement. `settleAndRefreshLeg` has no exact
model in this leaf: `mode1Rest_exact` exposes it as an explicit intermediate run `s4 -> s6`, with the
victim records framed across it, so a consumer composes the settle spec between `allocM` and `mode1TailM`.
-/
namespace Percolator.Verify.AbstractExactCoreSpecMode1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecLiqLeg
open Percolator.Verify.AbstractExactCoreSpecLiqClear (debitFreeK_exact)
open Percolator.Verify.AbstractExactCoreSpecMode1Alloc Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractExactCoreSpecMode1Leg
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqId

/-- The six records `mode1Rest` reads and writes: victim leg `i`, takeover (liquidator) leg `j`. -/
structure Mode1State where
  dex : Dex
  mkt : Market
  hdrV : PortfolioHeader
  legV : Leg
  hdrT : PortfolioHeader
  legT : Leg

/-- The record tuple SVM state `s` reads at `(d, m, p[i], q[j])` (`p` victim, `q` takeover). -/
def Mode1State.ofState (s : SvmState) (d m p q : Ptr) (i j : UInt64) : Mode1State :=
  ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s (legPtrAt p i),
    PortfolioHeader.read s q, Leg.read s (legPtrAt q j)⟩

/-- Exact records after `findOrAllocLegSlot` returns takeover slot `j`: only that leg can change. -/
def allocM (T : Mode1State) (mid : UInt64) (key : Pubkey) : Mode1State :=
  { T with legT := allocL T.legT mid key }

/-- Market after the takeover credit (one more active leg when the takeover slot was flat). -/
def creditMkt (T : Mode1State) : Market := creditM T.mkt T.legT

/-- Market after the takeover credit and the victim debit. -/
def tailMkt (T : Mode1State) (raw : UInt64) : Market := debitM (creditMkt T) T.legV raw

/-- Exact records after the post-settlement part of `mode1Rest`, as a function of the settled records:
    credit `raw` onto the takeover leg, margin sync, then victim debit, margin sync, slot release. -/
def mode1TailM (side : UInt8) (raw cur : UInt64) (T : Mode1State) : Mode1State where
  dex := T.dex
  mkt := tailMkt T raw
  hdrV := syncH (tailMkt T raw) T.hdrV (debitL T.legV raw)
  legV := freeL (syncL cur (tailMkt T raw) T.hdrV (debitL T.legV raw))
  hdrT := syncH (creditMkt T) T.hdrT (creditL T.mkt T.legT side raw)
  legT := syncL cur (creditMkt T) T.hdrT (creditL T.mkt T.legT side raw)

/-- Every leg slot of `p` other than `i` reads the same in `t` as in `s`. -/
def OtherLegs (s t : SvmState) (p : Ptr) (i : UInt64) : Prop :=
  ∀ k : UInt64, k.toNat < 8 → k ≠ i → Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k)

/-- Exact effect of the slot allocation `s -> s4` and of the takeover side gate. -/
structure AllocPost (d m p q key : Ptr) (i j mid : UInt64) (side : UInt8) (s s4 : SvmState) : Prop where
  bound : j.toNat < 8
  reads : Mode1State.ofState s4 d m p q i j = allocM (Mode1State.ofState s d m p q i j) mid (readPubkey s key)
  active : (Leg.read s4 (legPtrAt q j)).active ≠ 0
  marketId : (Leg.read s4 (legPtrAt q j)).marketId = mid
  market : (Leg.read s4 (legPtrAt q j)).market = readPubkey s key
  sideOk : (Leg.read s4 (legPtrAt q j)).side = SIDE_FLAT ∨ (Leg.read s4 (legPtrAt q j)).side = side
  othersT : OtherLegs s s4 q j
  othersV : OtherLegs s s4 p i
  stack : s4.stackSp = s.stackSp

/-- Exact effect of the post-settlement tail `s6 -> t`, with the no-wrap facts the kernel checked. -/
structure TailPost (d m p q : Ptr) (i j : UInt64) (side : UInt8) (raw cur : UInt64) (s6 t : SvmState) :
    Prop where
  reads : Mode1State.ofState t d m p q i j = mode1TailM side raw cur (Mode1State.ofState s6 d m p q i j)
  creditFits : (Leg.read s6 (legPtrAt q j)).rawBasis.toNat + raw.toNat < 2 ^ 64
  imOk : (mode1TailM side raw cur (Mode1State.ofState s6 d m p q i j)).hdrT.totalIm.toNat ≤
    (mode1TailM side raw cur (Mode1State.ofState s6 d m p q i j)).hdrT.capital.toNat +
    (mode1TailM side raw cur (Mode1State.ofState s6 d m p q i j)).hdrT.totalLockedMm.toNat
  creditLegs : (Leg.read s6 (legPtrAt q j)).side = SIDE_FLAT → (Market.read s6 m).activeLegs.toNat + 1 < 2 ^ 64
  debitLegs : (Leg.read s6 (legPtrAt p i)).rawBasis - raw = 0 →
    1 ≤ (creditMkt (Mode1State.ofState s6 d m p q i j)).activeLegs.toNat
  lockT : SyncLock (creditMkt (Mode1State.ofState s6 d m p q i j)) (PortfolioHeader.read s6 q)
    (creditL (Market.read s6 m) (Leg.read s6 (legPtrAt q j)) side raw)
  lockV : SyncLock (tailMkt (Mode1State.ofState s6 d m p q i j) raw) (PortfolioHeader.read s6 p)
    (debitL (Leg.read s6 (legPtrAt p i)) raw)
  othersT : OtherLegs s6 t q j
  othersV : OtherLegs s6 t p i

/-- **`mode1Rest` exact spec.** A successful takeover phase is: the slot allocation with record effect
    `allocM`, the takeover settlement `s4 -> s6` (exposed, victim header and legs framed across it), and
    a tail whose record effect is exactly `mode1TailM` of the records at `s6`. -/
theorem mode1Rest_exact {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    ∃ (j rr : UInt64) (s4 s6 : SvmState), 0 < oi.toNat ∧
      findOrAllocLegSlot takeover.dataPtr mkt.keyPtr mid s = .ok j s4 ∧
      AllocPost dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr i j mid side s s4 ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr takeover.dataPtr j cur false s4 = .ok rr s6 ∧
      StackRoom s4 456 ∧ StackStep s4 s6 56 ∧
      PortfolioHeader.read s6 victim.dataPtr = PortfolioHeader.read s4 victim.dataPtr ∧
      (∀ k : UInt64, k.toNat < 8 →
        Leg.read s6 (legPtrAt victim.dataPtr k) = Leg.read s4 (legPtrAt victim.dataPtr k)) ∧
      TailPost dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr i j side raw cur s6 t ∧
      StackStep s t 456 := by
  have total := (mode1_rest pf hi tf room h).2.2.1
  obtain ⟨hoi, h⟩ := bind_require_ok h
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨alloc, legA, midA, keyA⟩ := findOrAllocLegSlot_exact tf.pf tf.keyDisj tf.keyNW find
  have hj := alloc.bound
  have vic4 := pfl_read_frame pf (W := PflFoot dex.dataPtr mkt.dataPtr takeover.dataPtr)
    (fun x hx => alloc.memory x fun hw => hx (.inr (.inr (.inr hw)))) (pflFoot_disj pf tf.disj)
  have room4 := room.of_sp_eq alloc.stack
  obtain ⟨hside, h⟩ := bind_require_ok (SvmPeel.bind_loadU8_ok h)
  obtain ⟨rr, s6, settle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cert6, step6, _⟩ :=
    AbstractTradeWire1.o13_settle_cert tf.pf hj (room4.mono (by omega)) alloc.active settle
  have vic6 := pfl_read_frame pf cert6.1 (pflFoot_disj pf tf.disj)
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, credit, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c7, fits, step7⟩ := creditLegRaw_exact tf.pf hj side raw cur Ctx.init (room6.mono (by omega)) credit
  have factsT := creditLegRaw_facts tf.pf hj side raw cur Ctx.init (room6.mono (by omega)) credit
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have c8 := c7.stackOnly (tf.pf.leg hj) mem8
  have imOk := (AbstractTradeAndLiqSpecs.requirePortfolioIm_header im).2
  rw [c8.rh] at imOk
  have vic8 := pfl_read_frame pf (c8.w.weaken fun x hx => wall_pflFoot tf.pf hj hx) (pflFoot_disj pf tf.disj)
  have room8 := step8.room_after (need := 40) room7
  have cV : Ctx s8 s8 dex.dataPtr mkt.dataPtr victim.dataPtr (legPtrAt victim.dataPtr i) _ _ _ _ :=
    ⟨c8.rd, c8.rm, vic8.1, vic8.2 i hi, MemStackOr.refl _ _⟩
  obtain ⟨q9, legs9⟩ := debitFreeK_exact pf hi raw cur cV room8 h
  obtain ⟨_, s9, debit, _⟩ := (bind_ok_iff ..).mp h
  have lockV := debitLegRaw_lock pf hi raw cur cV room8 debit
  have tk9 := pfl_read_frame tf.pf (debitFree_id_frame_gsum pf hi raw cur room8 h).2.2.1
    (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))
  refine ⟨j, rr, s4, s6, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hoi), find, ?_, settle, room4, step6,
    vic6.1, vic6.2, ?_, total.mono (by omega)⟩
  · refine ⟨hj, ?_, alloc.active, midA, keyA, ((Bool.or_eq_true _ _).mp hside).imp eq_of_beq eq_of_beq,
      alloc.others, fun k hk _ => vic4.2 k hk, alloc.stack⟩
    simp only [Mode1State.ofState, allocM, alloc.dex, alloc.market, alloc.header, vic4.1, vic4.2 i hi, legA]
  · refine ⟨?_, fits, imOk, factsT.1, legs9, factsT.2, lockV, fun k hk ne => ?_, fun k hk ne => ?_⟩
    · simp only [Mode1State.ofState, mode1TailM, tailMkt, creditMkt, q9.rd, q9.rm, q9.rh, q9.rl, tk9.1,
        tk9.2 j hj, c8.rh, c8.rl]
    · exact (tk9.2 k hk).trans (Ctx.other_leg tf.pf hj hk (Ne.symm ne) c8)
    · exact (q9.others k hk ne).trans (vic8.2 k hk)

end Percolator.Verify.AbstractExactCoreSpecMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecMode1."
