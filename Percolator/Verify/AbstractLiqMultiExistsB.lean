import Percolator.Verify.AbstractLiqMultiExistsA
namespace Percolator.Verify.AbstractLiqMultiExistsB
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness AbstractLiqForwardHelpers AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB LeanSVM.Verify.HandlerAuto
/-- Generalized `freshSetup_reads` reading all six stack-allocated `freshSetup` cells. -/
theorem freshSetup_reads_gen (mkt pid trail count : Ptr) (t : SvmState) (room : StackRoom t 208) :
    let a := freshSetupState mkt pid trail count t
    a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (a.stackSp + 24) = trail ∧
    a.readU64 (a.stackSp + 32) = count ∧ a.readU64 (t.stackSp - 8) = mkt := by
  let arr := t.stackSp - 8
  let ctx := arr - 40
  have lo := room.1
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : arr.toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : ctx.toNat = arr.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat := u64_add_toNat_noWrap (by omega)
  have disj (s : SvmState) (v x y : UInt64) (hx : x.toNat ≤ 32 := by decide) (hy : y.toNat ≤ 40 := by decide)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat := by decide) :
      (s.writeU64 (ctx + x) v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    have ox := off x (by omega)
    have oy := off y hy
    exact readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (show (ctx + x).toNat + 8 ≤ (ctx + y).toNat ∨ (ctx + y).toNat + 8 ≤ (ctx + x).toNat by omega)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp ((off 40 (by decide)).trans (by omega)).symm
  let b := { ({ t with stackSp := arr }).writeU64 arr mkt with stackSp := ctx }
  let a := ((((b.writeU64 ctx pid).writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) trail).writeU64
    (ctx + 32) count
  dsimp only
  change a.readU64 ctx = pid ∧ a.readU64 (ctx + 8) = arr ∧ a.readU64 (ctx + 16) = 1 ∧
    a.readU64 (ctx + 24) = trail ∧ a.readU64 (ctx + 32) = count ∧ a.readU64 arr = mkt
  have rz (s : SvmState) (v x : UInt64) (hx : x.toNat ≤ 32 := by decide) (ne : 8 ≤ x.toNat := by decide) :
      (s.writeU64 (ctx + x) v).readU64 ctx = s.readU64 ctx := by
    simpa only [u64_add_0] using disj s v x 0 hx (by decide) (Or.inr ne)
  have sz (s : SvmState) (v y : UInt64) (hy : y.toNat ≤ 40 := by decide) (ne : 8 ≤ y.toNat := by decide) :
      (s.writeU64 ctx v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj s v 0 y (by decide) hy (Or.inl ne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rz _ _ 32, rz _ _ 24, rz _ _ 16, rz _ _ 8, SvmState.readU64_writeU64_same]
  · rw [disj _ _ 32 8, disj _ _ 24 8, disj _ _ 16 8, SvmState.readU64_writeU64_same]
  · rw [disj _ _ 32 16, disj _ _ 24 16, SvmState.readU64_writeU64_same]
  · rw [disj _ _ 32 24, SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
  · rw [arrEq, disj _ _ 32 40, disj _ _ 24 40, disj _ _ 16 40, disj _ _ 8 40, sz _ _ 40, ← arrEq]
    exact SvmState.readU64_writeU64_same _ _ _
theorem freshSetup_below_reads {mkt pid trail count : Ptr} {t u : SvmState} (room : StackRoom t 208)
    (hb : Below (freshSetupState mkt pid trail count t) u (fun _ => False)) :
    let a := freshSetupState mkt pid trail count t
    u.readU64 a.stackSp = pid ∧ u.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    u.readU64 (a.stackSp + 16) = 1 ∧ u.readU64 (a.stackSp + 24) = trail ∧
    u.readU64 (a.stackSp + 32) = count ∧ u.readU64 (t.stackSp - 8) = mkt ∧ MemStackOr a u (fun _ => False) := by
  let a := freshSetupState mkt pid trail count t
  have hb' : Below a u (fun _ => False) := hb
  have hsp : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
  have r1 : 208 ≤ t.stackSp.toNat := room.1
  have r2 : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
  have hSm : STACK_MEM_HI.toNat = 12884901888 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h8 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have h40 : a.stackSp.toNat = (t.stackSp - 8).toNat - 40 := hsp ▸ u64_sub_toNat_noWrap (by omega)
  have cell (o : UInt64) (ho : o.toNat + 8 ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) :=
    have := u64_add_toNat_noWrap (a := a.stackSp) (b := o) (by omega)
    cell_eq hb' (by omega) (by omega) fun _ _ hf => hf
  obtain ⟨r0, r8, r16, r24, r32, rh⟩ := freshSetup_reads_gen mkt pid trail count t room
  exact ⟨by simpa only [u64_add_0] using (cell 0 (by decide)).trans (by simpa only [u64_add_0] using r0),
    (cell 8 (by decide)).trans r8, (cell 16 (by decide)).trans r16, (cell 24 (by decide)).trans r24,
    (cell 32 (by decide)).trans r32, (cell_eq hb' (by omega) (by omega) fun _ _ hf => hf).trans rh,
    MemBelowSpOr.to_memStackOr (s := a) hb'.1 (by omega)⟩
theorem memStackOr_readPubkey {s t : SvmState} {W : Ptr → Prop} (hfr : MemStackOr s t W) {p : Ptr}
    (hv : SpanValid p 32) (hd : ∀ x, inSpan p 32 x → ¬ W x) : readPubkey t p = readPubkey s p := by
  simpa only [u64_add_0] using hfr.readPubkey_outside hv (off := 0) (by decide)
    fun x hx => hd x (by rwa [u64_add_0] at hx)
theorem memStackOr_readU64 {s t : SvmState} {W : Ptr → Prop} (hfr : MemStackOr s t W) {p : Ptr}
    (hv : SpanValid p 8) (hd : ∀ x, inSpan p 8 x → ¬ W x) : t.readU64 p = s.readU64 p := by
  simpa only [u64_add_0] using hfr.readU64_outside hv (off := 0) (by decide)
    fun x hx => hd x (by rwa [u64_add_0] at hx)
private theorem load_head {arr mkt : Ptr} {s : SvmState} (hhead : s.readU64 arr = mkt) :
    loadU64 arr (0 * 8) s = .ok mkt s := by
  simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x s) hhead
theorem findMktInArrLoop_one_eq (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt) (heq : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok mkt s := by
  rw [findMktInArrLoop, dite_eq_left (by decide)]
  exact bind_step (load_head hhead) (bind_step (fwd_pubkeyEq_true _ _ s heq).run rfl)
theorem findMktInArrLoop_one_ne (arr lpKey mkt : Ptr) (s : SvmState)
    (hhead : s.readU64 arr = mkt) (hne : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    findMktInArrLoop arr lpKey 0 1 s = .ok 0 s := by
  rw [findMktInArrLoop, dite_eq_left (by decide)]
  refine bind_step (load_head hhead) (bind_step ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_false hne).symm, rfl⟩) ?_)
  rw [findMktInArrLoop, dite_eq_right (by decide)]
  rfl
/-- Trailing account cursors stay above `STACK_MEM_HI`, do not wrap `UInt64`, and have headers disjoint from `Wall`. -/
def TrailCursorsSafe (s : SvmState) (Wall : Ptr → Prop) : Ptr → Nat → Prop
  | _, 0 => True
  | cur, r + 1 =>
    STACK_MEM_HI.toNat ≤ cur.toNat ∧ cur.toNat + 88 ≤ 2 ^ 64 ∧ (∀ x, inSpan cur 88 x → ¬ Wall x) ∧
    ∃ nxt, AccountView.nextCursor cur s = .ok nxt s ∧ TrailCursorsSafe s Wall nxt r
theorem nextCursor_congr {s t : SvmState} {Wall : Ptr → Prop} (hfr : MemStackOr s t Wall) {cur nxt : Ptr}
    (hlo : STACK_MEM_HI.toNat ≤ cur.toNat) (hnw : cur.toNat + 88 ≤ 2 ^ 64) (hdisj : ∀ x, inSpan cur 88 x → ¬ Wall x)
    (hrun : AccountView.nextCursor cur s = .ok nxt s) : AccountView.nextCursor cur t = .ok nxt t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hmem : ∀ x, inSpan cur 88 x → t.mem x = s.mem x := fun x hx =>
    hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans hlo hx.1)) (hdisj x hx))
  have hb0 : t.mem cur = s.mem cur := hmem cur ⟨Nat.le_refl _, by omega⟩
  have h80 : t.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) :=
    have hdl : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap
      (show cur.toNat + 80 < 2 ^ 64 by omega)
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hmem x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  unfold AccountView.nextCursor at hrun ⊢
  simp only [Bind.bind, SolanaM.bind, pure, rawLoadU8, SvmState.readU8] at hrun ⊢
  rw [hb0]
  by_cases hd : (s.mem cur == ABI.nonDupMarker) = true
  all_goals simp only [hd, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, rawLoadU64] at hrun ⊢
  case' pos => rw [h80]
  all_goals exact congrArg (fun v => SvmStep.ok v t) (SvmStep.ok.inj hrun).1
theorem findMktInTrailLoop_congr {s t : SvmState} {Wall : Ptr → Prop} (hfr : MemStackOr s t Wall)
    (cur lpKey m : Ptr) (rem : UInt64) (hsafe : TrailCursorsSafe s Wall cur rem.toNat)
    (hlpLo : STACK_MEM_HI.toNat ≤ lpKey.toNat) (hlpNW : lpKey.toNat + 32 ≤ 2 ^ 64)
    (hlpDisj : ∀ x, inSpan lpKey 32 x → ¬ Wall x) (hrun : findMktInTrailLoop cur lpKey rem s = .ok m s) :
    findMktInTrailLoop cur lpKey rem t = .ok m t := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  induction hn : rem.toNat generalizing cur rem with
  | zero =>
    have hrem : ¬ rem > 0 := fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (by omega)
    rw [findMktInTrailLoop, dite_eq_right hrem] at hrun ⊢
    exact ((pure_ok_iff ..).mp hrun).1 ▸ rfl
  | succ r ih =>
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hsub : (rem - 1).toNat = r :=
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))).trans (by omega)
    rw [hn] at hsafe
    obtain ⟨hlo, hnw, hdisj, nxt, hnxt, hsafeNxt⟩ := hsafe
    have hmemCur : t.mem cur = s.mem cur :=
      hfr cur (not_or_intro (Nat.not_lt.mpr hlo) (hdisj cur ⟨Nat.le_refl _, by omega⟩))
    have hkeyCur : readPubkey t (AccountView.keyPtr cur) = readPubkey s (AccountView.keyPtr cur) :=
      have hk8 : (AccountView.keyPtr cur).toNat = cur.toNat + 8 :=
        u64_add_toNat_noWrap (show cur.toNat + 8 < 2 ^ 64 by omega)
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1))
          (hdisj x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩))
    have hkeyLp : readPubkey t lpKey = readPubkey s lpKey :=
      readPubkey_eq_of_memEqRange hlpNW fun x hx =>
        hfr x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans hlpLo hx.1)) (hlpDisj x hx))
    have hnxtT := nextCursor_congr hfr hlo hnw hdisj hnxt
    rw [findMktInTrailLoop, dite_eq_left hpos] at hrun ⊢
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, SvmState.readU8] at hrun ⊢
    rw [hmemCur]
    by_cases hd : (s.mem cur == ABI.nonDupMarker) = true
    · simp only [hd, ↓reduceIte] at hrun ⊢
      obtain ⟨_, _, hpeq, hrest2⟩ := (bind_ok_iff ..).mp hrun
      by_cases hpeqB : readPubkey s (AccountView.keyPtr cur) = readPubkey s lpKey
      · obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj
          (((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hpeqB).symm, rfl⟩).symm.trans hpeq)
        exact bind_step ((pubkeyEq_ok_iff ..).mpr
          ⟨(decide_eq_true (hkeyCur.trans (hpeqB.trans hkeyLp.symm))).symm, rfl⟩)
          (((pure_ok_iff ..).mp hrest2).1 ▸ rfl)
      · obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj
          (((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hpeqB).symm, rfl⟩).symm.trans hpeq)
        obtain ⟨_, _, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrest2
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hnxt.symm.trans hnxt')
        exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false fun e =>
          hpeqB (hkeyCur.symm.trans (e.trans hkeyLp))).symm, rfl⟩)
          (bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub))
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
      obtain ⟨_, _, hnxt', hrest3⟩ := (bind_ok_iff ..).mp hrun
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hnxt.symm.trans hnxt')
      exact bind_step hnxtT (ih nxt (rem - 1) (hsub ▸ hsafeNxt) hrest3 hsub)
theorem legPtrAt_disj_op17Wall {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i) {x : Ptr}
    (hx : inSpan (legPtrAt p j) Leg.size x) : ¬ Op17Wall d m p (legPtrAt p i) x := by
  have hp := AbstractTradeWire3.legPtrAt_inSpan_pfl pf hj hx
  have := legPtrAt_toNat pf hj
  change (legPtrAt p j).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p j).toNat + 104 at hx
  rintro (hd | hm | hh | hl)
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hd hp
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hm hp
  · exact absurd (show p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 144 from hh) (by omega)
  · have := legPtrAt_toNat pf hi
    have : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    change (legPtrAt p i).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt p i).toNat + 104 at hl
    omega
/-- Market resolution & liveness data for an active open sibling leg `j ≠ i` on a multi-leg portfolio, either on the
target market `mkt` or on a separate market supplied in trailing accounts (`trailStart, trailCnt`). -/
structure SiblingMarketAt (d m p : Ptr) (mkt : AccountView) (pid slot trailStart trailCnt : UInt64) (i j : UInt64)
    (s : SvmState) where
  mkt_j : AccountView
  nz : mkt_j ≠ 0
  route : (mkt_j = mkt ∧ readPubkey s (AccountView.keyPtr mkt) = readPubkey s (legPtrAt p j + Leg.marketOff)) ∨
    (mkt_j ≠ mkt ∧ readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s (legPtrAt p j + Leg.marketOff) ∧
      0 < trailCnt.toNat ∧ findMktInTrailLoop trailStart (legPtrAt p j + Leg.marketOff) trailCnt s = .ok mkt_j s ∧
      TrailCursorsSafe s (Op17Wall d m p (legPtrAt p i)) trailStart trailCnt.toNat ∧
      ∀ x, (inSpan (AccountView.dataPtr mkt_j) Market.size x ∨ inSpan (AccountView.keyPtr mkt_j) 32 x ∨
        inSpan (AccountView.ownerPtr mkt_j) 32 x ∨ inSpan (mkt_j + ABI.accDataLenOffset) 8 x) →
        ¬ Op17Wall d m p (legPtrAt p i) x)
  mktValid : SpanValid (AccountView.dataPtr mkt_j) Market.size
  keyValid : SpanValid (AccountView.keyPtr mkt_j) 32
  ownValid : SpanValid (AccountView.ownerPtr mkt_j) 32
  lenValid : SpanValid (mkt_j + ABI.accDataLenOffset) 8
  stamp : (Leg.read s (legPtrAt p j)).lastRefreshSlot = slot
  facts : LiveMarketFacts p (legPtrAt p j) mkt_j pid slot s
  cachedImEq : (Leg.read s (legPtrAt p j)).cachedIm.toNat = newMarginNat (Leg.read s (legPtrAt p j))
    (Market.read s (AccountView.dataPtr mkt_j)) (Market.read s (AccountView.dataPtr mkt_j)).imBps
end Percolator.Verify.AbstractLiqMultiExistsB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsB."
