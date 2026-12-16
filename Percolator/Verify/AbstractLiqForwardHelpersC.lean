import Percolator.Verify.AbstractLiqForwardHelpersB
namespace Percolator.Verify.AbstractLiqForwardHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
private theorem freshSetupState_sp (mkt pid trail count : Ptr) (s : SvmState) :
    (freshSetupState mkt pid trail count s).stackSp = s.stackSp - 8 - 40 := by
  simp only [freshSetupState, writeU64_stackSp]
theorem freshSetup_exists (mkt pid trail count : Ptr) (s : SvmState) (room : StackRoom s 49) :
    let t := freshSetupState mkt pid trail count s
    freshSetup mkt pid trail count s = .ok t.stackSp t ∧ t.stackSp ≠ 0 ∧
      StackStep s t 48 ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨lo, hi⟩ : _ ∧ s.stackSp.toNat ≤ 12884901888 := room
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : (s.stackSp - 8 - 40).toNat = (s.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have wr {st : SvmState} {a v x : Ptr} (ha : a.toNat + 8 ≤ 12884901888) (hx : 12884901888 ≤ x.toNat) :
      (st.writeU64 a v).mem x = st.mem x :=
    mem_writeU64_outside_span st a x v (by omega) fun h => by
      have : x.toNat < a.toNat + 8 := h8 ▸ h.2
      omega
  have off (n : UInt64) (hn : n.toNat ≤ 32) : (s.stackSp - 8 - 40 + n).toNat + 8 ≤ 12884901888 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  dsimp only
  rw [freshSetupState_sp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [freshSetup, freshSetupState, storeU64, u64_add_0]
    rfl
  · intro hz
    have : (s.stackSp - 8 - 40).toNat = 0 := congrArg UInt64.toNat hz
    omega
  · unfold StackStep
    rw [freshSetupState_sp]
    change s.stackSp.toNat - 48 ≤ (s.stackSp - 8 - 40).toNat ∧ (s.stackSp - 8 - 40).toNat ≤ s.stackSp.toNat
    omega
  · refine WireAuto.CpiBufAuto.stackOnly_of_forall fun x hx => ?_
    change (12884901888 : Nat) ≤ x.toNat at hx
    dsimp only [freshSetupState]
    rw [wr (off 32 (by decide)) hx, wr (off 24 (by decide)) hx, wr (off 16 (by decide)) hx,
      wr (off 8 (by decide)) hx, wr (by omega) hx, wr (by omega) hx]
/-- Read back the temporary one-market freshness context and its array. -/
theorem freshSetup_reads (mkt pid : Ptr) (t : SvmState) (room : StackRoom t 208) :
    let a := freshSetupState mkt pid 0 0 t
    a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (t.stackSp - 8) = mkt := by
  let arr := t.stackSp - 8
  let ctx := arr - 40
  obtain ⟨lo, hi⟩ : _ ∧ t.stackSp.toNat ≤ 12884901888 := room
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : arr.toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : ctx.toNat = arr.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have disj (s : SvmState) (v x y : UInt64) (hx : x.toNat ≤ 40) (hy : y.toNat ≤ 40)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    apply readU64_writeU64_disjoint_span
    · rw [off x hx]
      omega
    · rw [off y hy]
      omega
    · unfold spansDisjoint
      rw [off x hx, off y hy, h8]
      omega
  have d0 (s : SvmState) (v x : UInt64) (hx : x.toNat ≤ 40) (ne : 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 ctx = s.readU64 ctx := by
    simpa only [u64_add_0] using disj s v x 0 hx (by decide) (Or.inr ne)
  have s0 (s : SvmState) (v y : UInt64) (hy : y.toNat ≤ 40) (ne : 8 ≤ y.toNat) :
      (s.writeU64 ctx v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj s v 0 y (by decide) hy (Or.inl ne)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by
    rw [off 40 (by decide), h40]
    omega)
  dsimp only
  rw [freshSetupState_sp]
  let b := ({ ({ t with stackSp := arr }).writeU64 arr mkt with stackSp := ctx }).writeU64 ctx pid
  let a := (((b.writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) 0).writeU64 (ctx + 32) 0
  change a.readU64 ctx = pid ∧ a.readU64 (ctx + 8) = arr ∧ a.readU64 (ctx + 16) = 1 ∧ a.readU64 arr = mkt
  refine ⟨?_, ?_, ?_, arrEq ▸ ?_⟩
  all_goals
    dsimp only [a]
    repeat first
      | rw [disj _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [d0 _ _ _ (by decide) (by decide)]
      | rw [s0 _ _ _ (by decide) (by decide)]
      | rw [← arrEq]
    exact SvmState.readU64_writeU64_same _ _ _
/-- Live-context existence from supplied market data for every active open leg. The indexed
invariant accounts for each check's arithmetic stack writes. No successful check is assumed:
`preserve` only transports the invariant after the independently constructed check. Flat or
inactive siblings make the supplied-market obligation vacuous, including single-leg portfolios. -/
theorem checkAllLegsFreshLoop_live_exists (p ctx slot idx : Ptr) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : ctx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (room : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → StackRoom t 40)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = slot)
    (supplied : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → Nonempty (SuppliedLiveLeg p (legPtrAt p j) ctx slot t))
    (preserve : ∀ (j : UInt64) t u, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      verifyLegMktFresh p (legPtrAt p j) ctx slot false t = .ok () u →
      StepOK t u 24 → P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p ctx slot idx false s = .ok () t ∧ P (max idx.toNat 8) t :=
  checkAllLegsFreshLoop_live_compose p ctx slot idx s P initial nonzero skip fresh fun j t lo hi ht ha hs =>
    (supplied j t lo hi ht ha hs).elim fun data =>
      (verifyLegMktFresh_supplied_exists data (room j t lo hi ht)).elim fun u ⟨run, step⟩ =>
        ⟨u, run, preserve j t u lo hi ht run step⟩
/-- Clean portfolio specialization: only the selected live leg needs a supplied market.
The verifier is constructed from live account data and exact margin arithmetic. -/
theorem checkAllLegsFreshLoop_single_live_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (ctx slot : Ptr) (nonzero : ctx ≠ 0)
    (room : StackRoom s 104) (stamp : L.lastRefreshSlot = slot)
    (other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s0 (legPtrAt p j)).active = 0 ∨ (Leg.read s0 (legPtrAt p j)).side = SIDE_FLAT)
    (supplied : SuppliedLiveLeg p (legPtrAt p i) ctx slot s) :
    ∃ t, checkAllLegsFreshLoop p ctx slot 0 false s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D M H L ∧ StackRoom t 80 := by
  let P (n : Nat) (t : SvmState) := Ctx s0 t d m p (legPtrAt p i) D M H L ∧
    (n ≤ i.toNat → t = s) ∧ StackRoom t (if n ≤ i.toNat then 104 else 80)
  have initial : P 0 s := ⟨c, fun _ => rfl, by simpa only [Nat.zero_le, ↓reduceIte] using room⟩
  have only (j : UInt64) (t : SvmState) (hj : j.toNat < 8) (ct : Ctx s0 t d m p (legPtrAt p i) D M H L)
      (ha : (Leg.read t (legPtrAt p j)).active ≠ 0)
      (hs : (Leg.read t (legPtrAt p j)).side ≠ SIDE_FLAT) : j = i := Classical.byContradiction fun ne =>
    (other j hj ne).elim (fun a => ha (Ctx.other_leg pf hi hj (Ne.symm ne) ct ▸ a))
      fun b => hs (Ctx.other_leg pf hi hj (Ne.symm ne) ct ▸ b)
  obtain ⟨t, run, post⟩ := checkAllLegsFreshLoop_live_compose p ctx slot 0 s P initial nonzero
    (fun j t _ _ ht => ⟨ht.1, fun le => ht.2.1 (by omega), ht.2.2.mono (by
      split
      all_goals split
      all_goals omega)⟩)
    (fun j t _ hj ht ha hs => only j t hj ht.1 ha hs ▸ ht.1.rl ▸ stamp)
    (fun j t _ hj ht ha hs => by
      obtain rfl := (only j t hj ht.1 ha hs).symm
      obtain rfl := ht.2.1 (Nat.le_refl _)
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_supplied_exists supplied (room.mono (by omega))
      refine ⟨u, check, c.stackOnly (pf.leg hi) step.2.1, fun le => by omega, ?_⟩
      have le : ¬ i.toNat + 1 ≤ i.toNat := by omega
      simpa only [le, ↓reduceIte] using step.1.room_after room)
  have past : ¬ 8 ≤ i.toNat := by omega
  exact ⟨t, run, post.1, by simpa only [(show (0 : UInt64).toNat = 0 from rfl),
    (Nat.max_eq_right (Nat.zero_le 8)), past, ↓reduceIte] using post.2.2⟩
def settledHeader (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := 0 }
def settledLeg (L : Leg) (M : Market) (slot nM nI : UInt64) : Leg :=
  { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
           lockedMm := 0, lastRefreshSlot := slot, bankruptMark := 0,
           postOracle := if M.lastOracleSlot == slot then 1 else 0 }
/-- Sufficient Mode 0 inputs for an exhausted-capital/buffer liquidation. The wire fields are
read-only ABI/account validations. No signer, successful liquidation, settlement, or tail is assumed.
The clean-portfolio alternative requires live supplied data only for the selected leg. -/
structure Mode0Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok 7 s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 256
  activeMarket : M.status = STATUS_ACTIVE
  activeLeg : L.active ≠ 0
  openLeg : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  loss : kSideOf L M < L.entryK
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noBuffer : M.buffer = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  positiveLoss : 0 < min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).side = SIDE_FLAT
  supplied : ∀ t nM nI, StackRoom t 208 →
    Ctx sIn t (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) D { M with status := STATUS_WINDDOWN }
      (settledHeader H L nM nI) (settledLeg L M slot nM nI) →
    nM.toNat = newMarginNat L M M.mmBps → nI.toNat = newMarginNat L M M.imBps →
    let a := freshSetupState mkt pid 0 0 t
    Nonempty (SuppliedLiveLeg (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)
      a.stackSp slot a)
  parse : Input.parseIxOnly input s = .ok (7, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12
end Percolator.Verify.AbstractLiqForwardHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqForwardHelpers."
