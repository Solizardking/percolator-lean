import Percolator.Verify.TypedLiqMode1Helpers
namespace Percolator.Verify.TypedLiqMode1StackFrame
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.TxForward LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
open Percolator.Verify.TypedLiqMode1Helpers (sync_act)
theorem syncLegMargins_belowSp {d m p i cur : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : syncLegMargins m p i cur s = .ok () t) :
    MemBelowSpOr s t (inSpan p PflOff.size) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨frame, stack⟩ := syncLegMargins_frame pf hi run room
  refine ⟨MemBelowBoundOr.weaken ?_ frame.mem, stack.2⟩
  intro x hx
  simp only [AccountFrameAuto.WallOf, or_false] at hx
  rcases hx with hx | hx
  · exact hx
  · exact TypedTradeWire3.legPtrAt_inSpan_pfl pf hi hx
theorem findOrAllocLegSlot_belowSp {d m p key mid r : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (run : findOrAllocLegSlot p key mid s = .ok r t) :
    MemBelowSpOr s t (inSpan p PflOff.size) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have a := TypedKernelInvPfl.allocation_effect pf run
  exact ⟨MemBelowSpOr.of_acc a.memory, Nat.le_of_eq (congrArg UInt64.toNat a.stack)⟩
theorem creditLegRaw_belowSp {d m p i raw cur : Ptr} {side : UInt8} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : creditLegRaw m p i side raw cur s = .ok () t) :
    MemBelowSpOr s t (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  have f := TypedKernelInvPfl.rawLeg_frame (side := some side) pf hi room run
  exact ⟨f.mem, f.spLe⟩
private theorem creditMarketFrame {d m cap : Ptr} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : creditMarketFromLoser d m cap s = .ok () t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  svm_symexec +split run using [creditMarketFromLoser]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem writeOffFrame {d m sf r : Ptr} {ab : Bool} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : Core.Kernels.writeOffShortfall d m sf ab s = .ok r t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  unfold Core.Kernels.writeOffShortfall at run
  svm_symexec +split run using [creditMarketFrame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem capFrame {d m cap : Ptr} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : capStep d m cap s = .ok () t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  svm_symexec +split run using [capStep, creditMarketFrame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem firewallFrame {d m p i pp loss : Ptr} {ab : Bool} {s t : SvmState}
    {r : UInt64 × UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    (run : settleFirewallLoss d m p (legPtrAt p i) pp loss ab s = .ok r t) :
    SymExec.SymFrame (TypedTradeWire3.TriWall d m p) s t ∧ StackStep s t 0 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  rw [sfl_eq_model] at run
  svm_symexec +split run using [sflModel, burnStep, freeStep, lockStep, writeOffFrame, capFrame]
  all_goals
    unfold TypedTradeWire3.TriWall
    exact ⟨hframe.weaken (by svm_wall_sub), hstack⟩
private theorem winnerFrame {d m p pp r : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pp s = .ok r t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s t ∧
      StackStep s t 8 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  svm_symexec +split run using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
theorem settleAndRefreshLeg_belowSp {d m p i cur r : Ptr} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur ab s = .ok r t) :
    MemBelowSpOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  unfold settleAndRefreshLeg at run
  svm_symexec +split run using [mulDiv64Sat, ceilSat_frame, creditSatGain, firewallFrame,
    winnerFrame, syncLegMargins_frame]
  all_goals
    have f : AccountFrameAuto.StepFrame (TypedTradeWire3.TriWall d m p) 56 s t := by
      unfold TypedTradeWire3.TriWall
      svm_step_compose
      all_goals exact fun _ => id
    exact ⟨f.mem, f.spLe⟩
/-- A settled ACTIVE open leg has no funding delta or winner payout. Only margin refresh remains. -/
theorem settleAndRefreshLeg_open_settled_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40) (_active : M.status = STATUS_ACTIVE)
    (side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (raw : 0 < L.rawBasis.toNat)
    (entry : L.entryK = kSideOf L M) (pnl : L.posPnl = 0) (fits : SyncFits L M H) :
    ∃ t nM nI, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if M.lastOracleSlot == curSlot then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } := by
  have openSide : L.side ≠ SIDE_FLAT := by
    rcases side with h | h
    all_goals simp [h, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have f := pf.leg hi
  obtain ⟨a, putEntry, spa, ca⟩ := ctx_set_Leg_entryK f c L.entryK
  have ca : Ctx s0 a d m p (legPtrAt p i) D M H L := by simpa using ca
  obtain ⟨b, putPnl, spb, cb⟩ := ctx_set_Leg_posPnl f ca L.posPnl
  have cb : Ctx s0 b d m p (legPtrAt p i) D M H L := by simpa using cb
  have roomB := room.of_sp_eq (spb.trans spa)
  obtain ⟨_, t, sync, -⟩ := sync_act pf hi curSlot cb roomB openSide raw fits
  obtain ⟨nM, nI, mm, im, ct, -⟩ :=
    syncLegMargins_spec pf hi curSlot b t cb.rd cb.rm cb.rh cb.rl roomB sync
  refine ⟨t, nM, nI, ?_, mm, im, cb.trans ct⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro openSide raw)]
  have k := TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
    M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  have ke : (if L.side = SIDE_LONG then M.kLong else M.kShort) = L.entryK := by
    simpa [TypedGeneralLiveness.kSideOf] using entry.symm
  rw [ke] at k
  refine bind_step k (bind_step (fieldRun Leg.entryK c.rl) ?_)
  simp only [UInt64.lt_irrefl, ↓reduceIte]
  refine bind_step putEntry ?_
  rw [pnl] at putPnl ⊢
  exact bind_step (rfl : realizeWinnerPnl d m p 0 a = .ok 0 a)
    (bind_step putPnl (bind_step sync rfl))
/-- Transport through a one-market caller frame. The protected regions include the live leg,
header, market data and ownership metadata, so changes to other portfolios are allowed. -/
theorem SuppliedLiveLeg_transport_belowSp {p lp ctx slot arr : Ptr} {s t : SvmState} {W : Ptr → Prop}
    (h : SuppliedLiveLeg p lp ctx slot s) (frame : MemBelowSpOr s t W)
    (vp : SpanValid p PortfolioHeader.size) (vm : SpanValid (AccountView.dataPtr h.market) Market.size)
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market)
    (key : readPubkey t (AccountView.keyPtr h.market) = readPubkey t (lp + Leg.marketOff))
    (safe : ∀ a n, (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (lp, Leg.size), (p, PortfolioHeader.size), (AccountView.dataPtr h.market, Market.size),
      (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ W x) :
    Nonempty (SuppliedLiveLeg p lp ctx slot t) := by
  have mem a n (ha : (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (lp, Leg.size), (p, PortfolioHeader.size), (AccountView.dataPtr h.market, Market.size),
      (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.read_eq_of_disj (safe a n ha).2.1 (safe a n ha).2.2
  have word a (ha) := frame.readU64_eq_of_disj (safe a 8 ha).2.1 (safe a 8 ha).1
    (safe a 8 ha).2.2
  have pid := word ctx (by simp)
  have rarr := (word (ctx + 8) (by simp)).trans array
  have rcnt := (word (ctx + 16) (by simp)).trans count
  have rhead := (word arr (by simp)).trans head
  have rl : Leg.read t lp = Leg.read s lp := frame.readStruct_eq_of_disj (svm_codec Leg)
    h.facts.legSpan (safe lp Leg.size (by simp)).2.1 (safe lp Leg.size (by simp)).2.2
  have rh : PortfolioHeader.read t p = PortfolioHeader.read s p :=
    frame.readStruct_eq_of_disj (svm_codec PortfolioHeader) vp (safe p PortfolioHeader.size (by simp)).2.1
      (safe p PortfolioHeader.size (by simp)).2.2
  have rm : Market.read t (AccountView.dataPtr h.market) = Market.read s (AccountView.dataPtr h.market) :=
    frame.readStruct_eq_of_disj (svm_codec Market) vm (safe _ Market.size (by simp)).2.1
      (safe _ Market.size (by simp)).2.2
  have owner := (readPubkey_eq_of_memEqRange (safe (AccountView.ownerPtr h.market) 32 (by simp)).1
    (mem (AccountView.ownerPtr h.market) 32 (by simp))).symm
  have prog := (readPubkey_eq_of_memEqRange (safe (s.readU64 ctx) 32 (by simp)).1
    (mem (s.readU64 ctx) 32 (by simp))).symm
  have size := word (h.market + ABI.accDataLenOffset) (by simp)
  refine ⟨⟨h.market, h.market, ?_, Or.inl ⟨h.nonzero, rfl⟩, h.nonzero, ?_⟩⟩
  · rw [rcnt, rarr, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := h.market) (t := t) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
        congrArg (fun x => SvmStep.ok x t) rhead
    · exact bind_step (fwd_pubkeyEq_true _ _ t key).run rfl
  · rcases h.facts with ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩
    rw [pid]
    constructor
    all_goals try simp only [rl, rh, rm]
    all_goals first | assumption | exact owner.trans (own.trans prog.symm) | exact size.trans sz
end Percolator.Verify.TypedLiqMode1StackFrame
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1StackFrame."
