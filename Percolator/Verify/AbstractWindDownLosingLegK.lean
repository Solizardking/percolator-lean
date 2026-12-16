import Percolator.Verify.AbstractWindDownLosingLegJ

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
local macro "peel_verify_mkt_fresh " ctx:ident h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg : tactic =>
  `(tactic| (
    unfold Core.Kernels.verifyLegMktFresh
    refine bind_step ((loadU64_ok_iff $ctx 0 _ ..).mpr ⟨(u64_add_0 $ctx ▸ $h1).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 8 _ ..).mpr ⟨($h2).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 16 1 ..).mpr ⟨($h3).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 24 _ ..).mpr ⟨($h4).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 32 _ ..).mpr ⟨($h5).symm, rfl⟩) ?_))))
    rw [ite_eq_left (by decide)]))
theorem verifyLegMktFresh_mem {p lp ctx arr : Ptr} {mktKey : Pubkey} {trailing : List Pubkey}
    {s : SvmState} {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n)
    (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
    (hMktKey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hTra : ∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
      Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size)
    (hCtx : s.readU64 ctx = b.progIdPtr ∧ s.readU64 (ctx + 8) = arr ∧
      s.readU64 (ctx + 16) = 1 ∧
      s.readU64 (ctx + 24) = (if 0 < trailing.length then b.slotPtr 3 else 0) ∧
      s.readU64 (ctx + 32) = UInt64.ofNat trailing.length ∧
      s.readU64 arr = b.slotPtr 1)
    {L : Leg} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid p PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hH : PortfolioHeader.read s p = H)
    (hSib : SiblingFresh c mktKey trailing H L) (hNeM : L.market ≠ mktKey)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' ∧
      AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  obtain ⟨r, hrEq⟩ := hSib.idxTr
  obtain ⟨a, ha, -, -, haMag⟩ := (hTr trailing[r.val] (List.getElem_mem r.isLt)).acct
  obtain ⟨hMr, hOwnR, hLenR⟩ := hTra r a ha
  have hLpKey : readPubkey s (lp + Leg.marketOff) = trailing[r.val] :=
    (congrArg Leg.market hL).trans hrEq
  have hArr := findMktInArrLoop_miss0 (lpKey := lp + Leg.marketOff) hCtx.2.2.2.2.2 (by
    rw [hMktKey, hLpKey, ← hrEq]
    exact Ne.symm hNeM)
  have hLen64 := b.validInput.lenLt64
  rw [TxSlotBundle.specs, txAccSpecs_length, hmLen, hLen] at hLen64
  have hTrPos : 0 < trailing.length := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hrPos : (0 : UInt64) < UInt64.ofNat trailing.length := u64_ofNat_pos hTrPos (by omega)
  have hTrLoop := findMktInTrailLoop_mem trailing hLen hmLen hNd hHdr hKeys hTrailNd (lp + Leg.marketOff) r hLpKey
  have hSlNe0 := slotPtr_ne_zero b (hNd ⟨3 + r.val, by omega⟩)
  obtain ⟨s', hVf⟩ : ∃ s',
      Core.Kernels.verifyLegFreshAgainstMkt p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot false s = .ok () s' := by
    rcases hSib.kind a (hrEq ▸ ha) with ⟨hbk, hK, hOrac, hCm, hE1, hDm⟩ | ⟨hbk, hLt, hAv⟩
    · obtain ⟨s', run, _, _⟩ := verifyLegFreshAgainstMkt_solvent_exists p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot
        hvL hL hMr hOwnR hLenR haMag hs hr hbk hK hOrac hCm hSp hE1 hDm
      exact ⟨s', run⟩
    · obtain ⟨s', run, _, _⟩ := verifyLegFreshAgainstMkt_bankrupt_exists p lp
        (b.slotPtr (3 + r.val)) b.progIdPtr c.slot hvL hvH hL hMr hH hOwnR hLenR haMag hbk hLt hAv hSp
      exact ⟨s', run⟩
  have hRun : Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' := by
    peel_verify_mkt_fresh ctx hCtx.1 hCtx.2.1 hCtx.2.2.1 (hCtx.2.2.2.1.trans (ite_eq_left hTrPos)) hCtx.2.2.2.2.1
    refine bind_step hArr ?_
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left hrPos]
    exact bind_step hTrLoop (bind_step (guard (bne_iff_ne.mpr hSlNe0)) hVf)
  exact ⟨s', hRun, verifyLegMktFresh_stepFrame hRun hSp⟩

theorem sync_flat_zero_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (_hSp : StackRoom s 40)
    (hFlat : L.side = SIDE_FLAT) (_hRaw : L.rawBasis = 0)
    (hLock : L.lockedMm = 0) (_hCap : H.capital = 0) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 }
        { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
  have hBneFlat : (L.side != SIDE_FLAT) = false := by simp [hFlat]
  have hAdd0 (x : UInt64) : x.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    simpa only [UInt64.toNat_zero, Nat.add_zero] using UInt64.toNat_lt x
  obtain ⟨_, s', r, eq⟩ := syncLegMargins_rebal_exec pf hi curSlot c false 0 0 0 (by simp [hBneFlat])
    (by simp [Core.Kernels.activeEffQty]) (MemStackOr.refl _ _)
    (by simp [Core.Kernels.computeMarginWithAdlFloor]) (MemStackOr.refl _ _)
    (by simp [Core.Kernels.computeMarginWithAdlFloor]) (MemStackOr.refl _ _)
    (by simpa using hAdd0 _) (by simpa using hAdd0 _)
    (Q := fun _ s' => s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 }
        { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 })
    fun _ c hsp => by
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero] at c ⊢
      rw [ite_eq_right (by simp [hLock]), ite_eq_right (by simp [hLock])]
      refine ⟨(), _, rfl, hsp, c.cc rfl rfl ?_ ?_⟩
      · cases H
        rfl
      · cases L
        rfl
  exact ⟨s', r, eq⟩

private theorem u64_not_lt_zero (x : UInt64) : ¬ (x < 0) :=
  fun h => Nat.not_lt_zero _ (UInt64.toNat_zero ▸ UInt64.lt_iff_toNat_lt.mp h)

theorem lockRebal_zero_cap (nM tl : UInt64) : lockRebal 0 nM 0 tl = (0, 0, tl) := by
  unfold lockRebal
  rw [ite_eq_right (u64_not_lt_zero nM)]
  by_cases h : nM > 0
  · rw [ite_eq_left h, show minU (nM - 0) 0 = 0 from ite_eq_right (u64_not_lt_zero _)]
    exact ite_eq_right (by decide)
  · rw [ite_eq_right h]

theorem freshSetup_fields (p1 p2 ts tc arr ctx : UInt64) (sA : SvmState)
    (hArr : sA.stackSp - 8 = arr) (hCtx : arr - 40 = ctx) (hSp : StackRoom sA 49) :
    let sCtx := freshSetupState p1 p2 ts tc sA
    sCtx.readU64 ctx = p2 ∧ sCtx.readU64 (ctx + 8) = arr ∧ sCtx.readU64 (ctx + 16) = 1 ∧
      sCtx.readU64 (ctx + 24) = ts ∧ sCtx.readU64 (ctx + 32) = tc ∧ sCtx.readU64 arr = p1 := by
  have ⟨hLo, hHi⟩ := hSp
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hArrToNat : arr.toNat = sA.stackSp.toNat - 8 := hArr ▸ u64_sub_toNat_noWrap (by omega)
  have hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48 := by
    rw [← hCtx, u64_sub_toNat_noWrap (by omega), hArrToNat]
    omega
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have disj {st : SvmState} {v x y : UInt64} (hx : x.toNat ≤ 32 := by decide) (hy : y.toNat ≤ 40 := by decide)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat := by decide) :
      (st.writeU64 (ctx + x) v).readU64 (ctx + y) = st.readU64 (ctx + y) :=
    readU64_writeU64_disjoint_span st (ctx + x) (ctx + y) v
      (by
        rw [off x (by omega)]
        omega)
      (by
        rw [off y hy]
        omega)
      (by
        unfold spansDisjoint
        rw [off x (by omega), off y hy]
        omega)
  have r0 {st : SvmState} {v x : UInt64} (hx : x.toNat ≤ 32 := by decide) (ne : 8 ≤ x.toNat := by decide) :
      (st.writeU64 (ctx + x) v).readU64 ctx = st.readU64 ctx := by
    simpa only [u64_add_0] using disj (st := st) (v := v) (x := x) (y := 0) hx (by decide) (Or.inr ne)
  have s0 {st : SvmState} {v y : UInt64} (hy : y.toNat ≤ 40 := by decide) (ne : 8 ≤ y.toNat := by decide) :
      (st.writeU64 ctx v).readU64 (ctx + y) = st.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj (st := st) (v := v) (x := 0) (y := y) (by decide) hy (Or.inl ne)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by
    rw [off 40 (by decide)]
    omega)
  dsimp only [freshSetupState]
  rw [hArr, hCtx]
  refine ⟨by rw [r0, r0, r0, r0, SvmState.readU64_writeU64_same],
    by rw [disj, disj, disj, SvmState.readU64_writeU64_same],
    by rw [disj, disj, SvmState.readU64_writeU64_same],
    by rw [disj, SvmState.readU64_writeU64_same], SvmState.readU64_writeU64_same ..,
    by
      rw [arrEq, disj, disj, disj, disj, s0, ← arrEq]
      exact SvmState.readU64_writeU64_same ..⟩

theorem legWrites_wall {d m p lp : Ptr} {s t : SvmState}
    (writes : StructMemWrites lp [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (Op17Wall d m p lp) := MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
  cases List.mem_singleton.mp hg
  exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes

theorem freshSetup_bind_run (accLo p0 p1 p2 pid ts tc n curSlot : UInt64)
    (sA sEnd sFin : SvmState) (k : SolanaM Unit)
    (hNum : LeanSVM.Input.numAccounts accLo sA = .ok n sA)
    (hTc : (if n > 3 then n - 3 else 0) = tc)
    (hNextPos : tc > 0 → AccountView.nextCursor p2
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1) =
      .ok ts (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1))
    (hNextNeg : ¬ (tc > 0) → ts = 0)
    (hLoop : Core.Kernels.checkAllLegsFreshLoop p0 (freshSetupState p1 pid ts tc sA).stackSp curSlot 0 false
        (freshSetupState p1 pid ts tc sA) = .ok () sEnd)
    (hk : k sEnd = .ok () sFin) :
    (do let n ← LeanSVM.Input.numAccounts accLo
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 p1
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor p2 else pure 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        Core.Kernels.checkAllLegsFreshLoop p0 freshCtx curSlot 0 false
        k) sA = .ok () sFin := by
  let a := sA.stackSp - 8
  let s1 := { sA with stackSp := a }.writeU64 a p1
  have hTs : (if tc > 0 then AccountView.nextCursor p2 else pure 0) s1 = .ok ts s1 := by
    by_cases htcPos : tc > 0
    · exact ite_eq_left htcPos ▸ hNextPos htcPos
    · rw [ite_eq_right htcPos, hNextNeg htcPos]
      rfl
  refine bind_step hNum (bind_step ((stackAlloc_ok_iff 8 a sA _).mpr ⟨rfl, rfl⟩)
    (bind_step ((storeU64_ok_iff a 0 p1 () _ _).mpr (by rw [u64_add_0])) ?_))
  rw [hTc]
  refine HandlerStepAuto.step_if_bind (bind_step hTs
    (bind_step ((stackAlloc_ok_iff 40 (a - 40) s1 { s1 with stackSp := a - 40 }).mpr
      ⟨by
        rfl, rfl⟩)
    (bind_step ((storeU64_ok_iff (a - 40) 0 pid () _ _).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 8 a () _ _).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 16 1 () _ _).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 24 ts () _ _).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 32 tc () _ _).mpr rfl) ?_)))))))
  have hCtxSp : (freshSetupState p1 pid ts tc sA).stackSp = a - 40 := by
    simp only [freshSetupState, writeU64_stackSp, a]
  have hEq : (((((({ s1 with stackSp := a - 40 }).writeU64 (a - 40 + 0) pid).writeU64 (a - 40 + 8) a).writeU64
      (a - 40 + 16) 1).writeU64 (a - 40 + 24) ts).writeU64 (a - 40 + 32) tc) = freshSetupState p1 pid ts tc sA := by
    simp only [freshSetupState, s1, a, u64_add_0]
  rw [hEq, ← hCtxSp]
  exact bind_step hLoop hk

theorem lt_of_shortfall_pos {L : Leg} {M : Market} {H : PortfolioHeader}
    (hSf : 0 < (shortfallOf L M H).toNat) :
    L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat := by
  have := shortfallOf_toNat L M H
  omega

theorem readU64_of_belowBound {ctx : Ptr} {sCtx t : SvmState}
    (hBelow : SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False))
    {p : Ptr} (hp1 : ctx.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = sCtx.readU64 p :=
  readU64_eq_of_mem_agree hp2 fun x hx => hBelow x fun hlt =>
    hlt.elim (fun h => absurd (Nat.lt_of_lt_of_le h hp1) (Nat.not_lt.mpr hx.1)) False.elim

theorem op13_tc_eq {m : Nat} (hm : m ≤ 8) :
    (if UInt64.ofNat (3 + m) > 3 then UInt64.ofNat (3 + m) - 3 else 0) = UInt64.ofNat m := by
  have hNn : (UInt64.ofNat (3 + m)).toNat = 3 + m := u64_ofNat_toNat_of_lt (by omega)
  have h3 : (3 : UInt64).toNat = 3 := rfl
  by_cases hp : 0 < m
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by omega))]
    simpa using u64_ofNat_sub_eq (a := 3 + m) (b := 3) (by omega) (by omega)
  · obtain rfl : m = 0 := by omega
    rfl

theorem op13_unpack3 {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n) (hNd : ∀ i : Fin n, b.nonDup i = true) :
    Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.ixSlice, b.progIdPtr) b.sPre :=
  bind_step (fwd_unpack3 b _ hn fun j hj => match j with
    | ⟨0, _⟩ => hNd ⟨0, by omega⟩
    | ⟨1, _⟩ => hNd ⟨1, by omega⟩
    | ⟨2, _⟩ => hNd ⟨2, by omega⟩
    | ⟨k + 3, _⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 k))).run rfl

theorem fresh_step_next {ctx : Ptr} {sCtx t u : SvmState} {j : UInt64}
    (hLe : t.stackSp.toNat ≤ ctx.toNat)
    (hBelow : SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False))
    (hRoom : StackRoom t (56 + (8 - j.toNat) * 24)) (hj : j.toNat < 8)
    (hFr : AccountFrameAuto.StepFrame (fun _ => False) 24 t u) :
    u.stackSp.toNat ≤ ctx.toNat ∧
    SymExec.MemBelowBoundOr ctx.toNat sCtx u (fun _ => False) ∧
    StackRoom u (56 + (8 - (j.toNat + 1)) * 24) :=
  ⟨Nat.le_trans hFr.spLe hLe,
    fun x hx => (hFr.mem x fun h => h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt hLe))) False.elim).trans
      (hBelow x hx),
    (hFr.stack.room_after (need := 56 + (8 - (j.toNat + 1)) * 24) (hRoom.mono (by omega))).mono (by omega)⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
