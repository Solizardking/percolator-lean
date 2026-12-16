/-
  Percolator.Verify.AbstractKernelInvPfl (part A)
  Portfolio-side shared-kernel invariants proved directly on `Percolator.Core.Kernels`:
  `PflMmExactRead`, `InactiveLegsClean`, the leg-slot allocation effect, the raw-leg credit / debit frames
  and their `syncLegMargins` stack budgets.
-/
import Percolator.Verify.AbstractKernelSpecs
namespace Percolator.Verify.AbstractKernelInvPfl
open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)
abbrev legSumRead (s : SvmState) (p : Ptr) : Nat := sumLockedMm s p
def PflMmExactRead (s : SvmState) (p : Ptr) : Prop := (PortfolioHeader.read s p).totalLockedMm.toNat = legSumRead s p
def InactiveLegsClean (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 → (Leg.read s (legPtrAt p j)).lockedMm = 0
def PflFoot (d m p : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨ inSpan p PflOff.size x
theorem wall_pflFoot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : PflFoot d m p x :=
  h.imp_right (Or.imp_right fun hp => hp.elim
    (fun hh => legLayout.hdrSpan_sub_totalSpan (inFieldSpans_inSpan (pf.leg hi).vp (by decide) hh))
    fun hl => legLayout.elemSpan_sub_totalSpan pf.vp hi
      ((legLayout_ptr p i).symm ▸ inFieldSpans_inSpan (pf.leg hi).vl (by decide) hl))
/-! ## 1. `syncLegMargins` -/
theorem syncLegMargins_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40) (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (PflFoot d m p) :=
  let ⟨_, _, _, _, c, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  let ⟨_, _, hLk, _, hoth⟩ := syncLegMargins_sums pf hi curSlot s s' hSp h
  ⟨hLk, c.rd, c.rm, hoth, MemStackOr.weaken (fun _ hx => wall_pflFoot pf hi hx) c.w⟩
/-! ## 2. `freeLegIfEmpty` -/
theorem legSum_congr (f : Leg → UInt64) {s s' : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → f (Leg.read s' (legPtrAt p j)) = f (Leg.read s (legPtrAt p j))) :
    legSum f s' p = legSum f s p :=
  congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg UInt64.toNat (h (UInt64.ofNat j) (Specs.ofNat_lt8 (List.mem_range.mp hj))))
theorem freeLegIfEmpty_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ (InactiveLegsClean s p → InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (inSpan (legPtrAt p i) Leg.size) := by
  have release := release_effect (pf.leg hi).vl h
  obtain ⟨other, header, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites release.memory)
  by_cases empty : releasable (Leg.read s (legPtrAt p i))
  · refine ⟨?_, ?_, dex, mkt, header, other, fun x hx => release.memory x fun hw => hx (.inr hw)⟩
    · have sum := legSum_congr (s := s) (s' := s') (p := p) Leg.lockedMm fun j hj =>
        if e : j = i then e ▸ (release.clear empty ▸ empty.2.2.2.2.symm) else congrArg Leg.lockedMm (other j hj e)
      simp only [PflMmExactRead, legSumRead, sumLockedMm, header, sum, imp_self]
    · intro clean j hj inactive
      by_cases eq : j = i
      · exact eq ▸ congrArg Leg.lockedMm (release.clear empty)
      · simpa only [other j hj eq] using clean j hj (other j hj eq ▸ inactive)
  · rw [release.keep empty]
    exact ⟨id, id, rfl, rfl, rfl, fun _ _ _ => rfl, MemStackOr.refl _ _⟩
/-! ## 3. `findOrAllocLegSlot` -/
theorem findLegLoop_pure (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' → s' = s ∧ r.toNat ≤ 8 :=
  fun _ idx r s s' _ h => match findLegLoop_spec p mid idx r s s' h with
  | ⟨hs, .inl ⟨h8, _⟩⟩ => ⟨hs, Nat.le_of_lt h8⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide)⟩
theorem findEmptySlotLoop_pure (p : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findEmptySlotLoop p idx s = .ok r s' →
    s' = s ∧ r.toNat ≤ 8 ∧ (r.toNat < 8 → (Leg.read s (legPtrAt p r)).active = 0) :=
  fun _ idx r s s' _ h => match findEmptySlotLoop_spec p idx r s s' h with
  | ⟨hs, .inl ⟨h8, _, ha, _⟩⟩ => ⟨hs, Nat.le_of_lt h8, fun _ => ha⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide), fun hh => absurd hh (hr ▸ (by decide))⟩
theorem legMarket_disj {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {k : Ptr}
    (hK : spansDisjoint k 32 p PflOff.size) : spansDisjoint (legPtrAt p i + Leg.marketOff) 32 k 32 := by
  apply spansDisjoint_sub_left (pf.leg hi).vl (by decide)
  rw [← legLayout_ptr]
  have external : (legLayout.totalSpan p).Disjoint (k, 32) := spansDisjoint_symm hK
  exact (legLayout.elemSpan_within_totalSpan pf.vp hi).disjoint external
structure AllocatedSlot (d m p i : Ptr) (s t : SvmState) : Prop where
  bound : i.toNat < 8
  active : (Leg.read t (legPtrAt p i)).active ≠ 0
  locked : (Leg.read t (legPtrAt p i)).lockedMm =
    if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm
  others : ∀ j : Ptr, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)
  header : PortfolioHeader.read t p = PortfolioHeader.read s p
  dex : Dex.read t d = Dex.read s d
  market : Market.read t m = Market.read s m
  memory : memEqOutside t.mem s.mem (inSpan p PflOff.size)
  stack : t.stackSp = s.stackSp
  slot : t.slot = s.slot
theorem allocation_effect {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (run : findOrAllocLegSlot p key mid s = .ok i t) : AllocatedSlot d m p i s t := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hs, result⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  split at rest
  · rename_i hit
    svm_peel_body rest
    subst i t
    have active := result.active hit
    exact ⟨UInt64.lt_iff_toNat_lt.mp hit, active, (ite_eq_right active).symm, fun _ _ _ => rfl, rfl, rfl, rfl,
      memEqOutside_refl _ _, rfl, rfl⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hs, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    have mem : memEqOutside t.mem s.mem (inSpan (legPtrAt p empty) Leg.size) := by svm_frame_close
    obtain ⟨other, hdr, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites mem)
    have ⟨act, lock⟩ : (Leg.read t (legPtrAt p empty)).active = 1 ∧
        (Leg.read t (legPtrAt p empty)).lockedMm = 0 := by svm_pres_close
    refine ⟨hi, act ▸ (by decide : (1 : UInt8) ≠ 0), (ite_eq_left (unused hi)).symm ▸ lock, other, hdr, dex, mkt,
      fun x hx => mem x fun hw => hx (legLayout.elemSpan_sub_totalSpan pf.vp hi ((legLayout_ptr p empty).symm ▸ hw)),
      UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 (by simpa only [Nat.sub_zero] using hstack.1)), hframe.slotEq⟩
/-- A disjoint market key remains readable across allocation, even when a fresh leg copies it. -/
theorem allocation_key_effect {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (disj : spansDisjoint key 32 p PflOff.size) (valid : key.toNat + 32 ≤ 2 ^ 64)
    (run : findOrAllocLegSlot p key mid s = .ok i t) :
    AllocatedSlot d m p i s t ∧ readPubkey t key = readPubkey s key :=
  let alloc := allocation_effect pf run
  ⟨alloc, readPubkey_eq_of_memEqRange valid fun x hx => alloc.memory x
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hx)⟩
theorem findOrAllocLegSlot_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64) {mid slot : UInt64}
    (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ (PflMmExactRead s p → InactiveLegsClean s p → PflMmExactRead s' p ∧ InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) := by
  have ⟨alloc, _⟩ := allocation_key_effect pf hK hKnw h
  have locked (clean : InactiveLegsClean s p) := (ite_eq_right_iff.mpr fun ha => (clean slot alloc.bound ha).symm)
  refine ⟨alloc.bound, fun exactPre clean => ⟨?_, fun j hj ha => ?_⟩, alloc.dex, alloc.market,
    fun x hx => alloc.memory x fun hw => hx (.inr (.inr (.inr hw)))⟩
  · have sum := legSum_congr (s := s) (s' := s') (p := p) Leg.lockedMm fun j hj =>
      if e : j = slot then e ▸ alloc.locked.trans (locked clean) else congrArg Leg.lockedMm (alloc.others j hj e)
    simpa only [PflMmExactRead, legSumRead, sumLockedMm, alloc.header, sum] using exactPre
  · by_cases eq : j = slot
    · exact (alloc.active (eq ▸ ha)).elim
    · rw [alloc.others j hj eq] at ha ⊢
      exact clean j hj ha
/-! ## 4. `creditLegRaw` / `debitLegRaw` -/
theorem addU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kAddU64AtErr_sp h
theorem subU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kSubU64At_sp h
set_option hygiene false
macro "stL_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, w⟩ := $t
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stM_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, rv, rn, ro, w⟩ := $t
    rw [c.rm] at r rv rn ro
    have c := c.wM f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stL8 " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU8_sp)
macro "stL " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU64_sp)
macro "aM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.AbstractKernelInvPfl.addU64AtErr_sp)
macro "sM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.AbstractKernelInvPfl.subU64At_sp)
set_option hygiene true
theorem pflMm_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D M H L')
    (hHt : H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl, hL] at hs
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh, hHt]
  omega
def PflKernelInv (d m p : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
  (∃ a, Market.read s' m = { Market.read s m with activeLegs := a }) ∧ MemStackOr s s' (PflFoot d m p)
theorem PflKernelInv.refl (d m p : Ptr) (s : SvmState) : PflKernelInv d m p s s :=
  ⟨id, rfl, ⟨_, rfl⟩, MemStackOr.refl _ _⟩
theorem PflKernelInv.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : PflKernelInv d m p s1 s2)
    (h2 : PflKernelInv d m p s2 s3) : PflKernelInv d m p s1 s3 :=
  let ⟨a1, d1, ⟨_, m1⟩, w1⟩ := h1
  let ⟨a2, d2, ⟨_, m2⟩, w2⟩ := h2
  ⟨fun h => a2 (a1 h), d2.trans d1, ⟨_, by rw [m2, m1]⟩, MemStackOr.trans_same w1 w2⟩
theorem mkt_activeLegs_inv (M : Market) (a : UInt64) :
    (MktGlobalInv M → MktGlobalInv { M with activeLegs := a }) ∧
    mktFrozenFields { M with activeLegs := a } = mktFrozenFields M := ⟨id, rfl⟩
theorem PflKernelInv.mkt {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) :=
  let ⟨_, _, ⟨_, ha⟩, _⟩ := h
  ha ▸ mkt_activeLegs_inv _ _
theorem PflKernelInv.dex {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    DexBucketsConserved (Dex.read s d) → DexBucketsConserved (Dex.read s' d) := h.2.1 ▸ id
/-- Credit selects a side when opening a leg. Debit can flatten the side when its raw basis reaches zero. -/
def rawLegOp (m p i raw cur : Ptr) : Option UInt8 → SolanaM Unit
  | some side => creditLegRaw m p i side raw cur
  | none => debitLegRaw m p i raw cur
section RawLeg
variable {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
theorem rawLeg_effect (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    ∃ a H L, Ctx s t d m p (legPtrAt p i) (Dex.read s d) { Market.read s m with activeLegs := a } H L ∧
      LockMove (PortfolioHeader.read s p) H (Leg.read s (legPtrAt p i)) L := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side
  all_goals simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h
    all_goals ctx_peel h
    all_goals
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      exact ⟨_, _, _, c.trans finish, rfl, fun _ => lock.2⟩
theorem rawLeg_frame (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    AccountFrameAuto.StepFrame (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) 40 s t := by
  have vm := pf.vm
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  cases side
  all_goals simp only [rawLegOp, creditLegRaw, debitLegRaw] at run
  all_goals
    svm_symexec +split run using [syncLegMargins_frame]
    all_goals svm_step_compose
theorem rawLeg_inv (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : PflKernelInv d m p s t :=
  let ⟨a, _, _, c, move⟩ := rawLeg_effect pf hi room run
  ⟨fun h => by simpa only [PflMmExactRead, c.rh] using move.sum pf hi c h, c.rd, ⟨a, c.rm⟩,
    c.w.weaken (fun _ => wall_pflFoot pf hi)⟩
end RawLeg
theorem creditLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : PflKernelInv d m p s s' :=
  rawLeg_inv (side := some targetSide) pf hi hSp h
theorem debitLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : PflKernelInv d m p s s' :=
  rawLeg_inv (side := none) pf hi hSp h
/-! ## 5. Stack budget of `syncLegMargins` -/
theorem syncLegMargins_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') : StackStep s s' 40 := (syncLegMargins_frame pf hi h hSp).2
theorem StackStep.of_eq {a s b : SvmState} {k : Nat} (e : a.stackSp = s.stackSp) (h : StackStep a b k) :
    StackStep s b k := by
  unfold StackStep at *
  rwa [← e]
theorem debitLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : StackStep s s' 40 :=
  (rawLeg_frame (side := none) pf hi hSp h).stack
theorem creditLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : StackStep s s' 40 :=
  (rawLeg_frame (side := some targetSide) pf hi hSp h).stack
end Percolator.Verify.AbstractKernelInvPfl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractKernelInvPfl."
