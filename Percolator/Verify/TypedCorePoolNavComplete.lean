import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.TypedBufferMintExact

/-!
Compiled tracked-market insurance and buffer laws for all 21 Core LiveOps.
Inductive Core/module interleavings retain existing shares and exact loss accounting.

The fronting-event bound below is unconditional on any pre-state fronting cap.
Insurance NAV is monotone before resolution. Resolution writes off outstanding
fronting, and buffer charges reduce buffer NAV with shares unchanged. These
losses must be accounted for rather than described as NAV-preserving steps.
-/
namespace Percolator.Verify.TypedCorePoolNavComplete

open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition TypedInsuranceSpecs TypedInsCoreLiveOpsLaw
open TypedBufferNavAndBounty TypedBufferExitLiveness TypedCoreLiveOpsDischarge
open TypedModuleMathAndIns TypedCoreInsBufLink

/-- Active markets satisfy the initial invariant independently of their other fields. -/
theorem resolvedFrontedZero_of_active {m : ChainAcct}
    (active : acctMktStatus m = STATUS_ACTIVE) : ResolvedFrontedZero m := by
  intro resolved
  exact absurd (active.symm.trans resolved) (by decide)

/-- Successful compiled creation establishes the invariant on the newly committed market. -/
theorem compiled_createMarket_resolvedFrontedZero
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m, (commitTx c metas sg post).accts key = some m ∧
      acctMktStatus m = STATUS_ACTIVE ∧ ResolvedFrontedZero m := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .createMarket) (by simp) run
  obtain ⟨b, d, m, hd, hm, dex, size, -, -, writable, frame, -, -, -, fields⟩ :=
    TypedSimpleSpecs.createMarket_effect bounds defaultRun
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply frame.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm size hx
  obtain ⟨created, lookup, -, -, -, read⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (size ▸ Nat.le_refl _) writable
  have activeRead : (Market.read t b.mktData).status = STATUS_ACTIVE :=
    congrArg (fun f => f.2.1) fields
  have active : acctMktStatus created = STATUS_ACTIVE :=
    (congrArg Market.status read).trans activeRead
  rw [committed] at lookup
  exact ⟨b.mktKey, created, lookup, active, resolvedFrontedZero_of_active active⟩

private def mkMktBytes (f : Nat → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn fun j : Fin 464 =>
    match j.val with | 0 => 0x4D | 1 => 0x4B | 2 => 0x54 | 3 => 0x50 | 6 => 0x88 | 7 => 0x13 | k => f k)

private def resolvedFrontingFixture : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 0, mkMktBytes fun | 4 => STATUS_RESOLVED | 360 => 1 | _ => 0, false⟩

/-- Live typing, the global market invariant, and both reflexive step laws do not imply
zero resolved fronting. An initial zero-fronting invariant is a separate premise. -/
theorem live_market_laws_do_not_imply_resolved_fronting_zero :
    ∃ m : ChainAcct, isLiveMktAcct Pubkey.zero m ∧ MktGlobalInv (mktOf m) ∧
      MktInsStepLaw Pubkey.zero [] m m ∧ MktBufStepLaw Pubkey.zero [] m m ∧
      ¬ ResolvedFrontedZero m := by
  have live : isLiveMktAcct Pubkey.zero resolvedFrontingFixture := by
    unfold isLiveMktAcct
    decide +kernel
  have inv : MktGlobalInv (mktOf resolvedFrontingFixture) := by
    unfold MktGlobalInv
    decide +kernel
  have nonzero : ¬ ResolvedFrontedZero resolvedFrontingFixture := by
    unfold ResolvedFrontedZero
    decide +kernel
  have laws := ins_buf_laws_of_data_eq (perc := Pubkey.zero) (sg := [])
    (m1 := resolvedFrontingFixture) (m2 := resolvedFrontingFixture) rfl
  exact ⟨resolvedFrontingFixture, live, inv, laws.1, laws.2, nonzero⟩

/-- Every LiveOp's opcode selects its own compiled handler. -/
theorem route_liveOp_code (op : LiveOp) (input : Ptr) :
    route op.code input = op.handler input := by
  cases op
  all_goals rfl

/-- Recover dispatch execution from a handler run and the actual parsed opcode. -/
theorem dispatch_of_liveOp_handler
    (op : LiveOp) {input : Ptr} {pre post : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input pre = .ok (n, first, ix, pid) pre)
    (length : 1 ≤ ix.len.toNat) (code : pre.readU8 ix.ptr = op.code)
    (run : op.handler input pre = .ok () post) : Core.dispatch input pre = .ok () post := by
  rw [dispatch_eq_route parse length, code, route_liveOp_code]
  exact run

/-- Discharge the execution predicate using dispatch and the exact parsed market slot.
The market reads refer to the same execution as the handler run. -/
theorem coreBufExecution_of_liveOp_handler
    (op : LiveOp) {input : Ptr} {pre post : SvmState}
    {n index : UInt64} {first market : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {m1 m2 : ChainAcct}
    (parse : parseIxOnly input pre = .ok (n, first, ix, pid) pre)
    (length : 1 ≤ ix.len.toNat) (code : pre.readU8 ix.ptr = op.code)
    (run : op.handler input pre = .ok () post)
    (slot : CoreMktSlotOk op pre ix index)
    (before : Market.read pre market.dataPtr = mktOf m1)
    (after : Market.read post market.dataPtr = mktOf m2)
    (bound : index < n) (account : skipAccounts first index pre = .ok market pre) :
    CoreBufExecution op m1 m2 := by
  exact ⟨input, pre, post, n, first, market, ix, pid, index,
    dispatch_of_liveOp_handler op parse length code run, parse, code, slot, before, after, bound, account⟩

/-- A net increase in fronting in a settlement shape carries the post-state cap.
There is no hypothesis about the pre-state fronting ratio. -/
theorem insSettleShape_fronting_event_cap {m1 m2 : ChainAcct}
    (shape : InsSettleShape m1 m2)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  obtain ⟨R, A, -, net, -, -, -, cap⟩ := shape
  rcases cap with noFront | capped
  · omega
  · exact capped

/-- The compiled winner-realization kernel enforces the cap on every new fronting event. -/
theorem compiled_realizeWinnerPnl_fronting_event_cap
    {d m p lp : Ptr} (frame : Core.Kernels.Specs.Frame d m p lp)
    (pos ret : UInt64) {s post : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (readD : Dex.read s d = D) (readM : Market.read s m = M)
    (readH : PortfolioHeader.read s p = H) (readL : Leg.read s lp = L)
    (room : MathSpecs.StackRoom s 8)
    (run : Core.Kernels.realizeWinnerPnl d m p pos s = .ok ret post)
    {m1 m2 : ChainAcct} (before : mktOf m1 = M) (after : mktOf m2 = Market.read post m)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  have shape := TypedCoreInsBufLink.compiled_realizeWinnerPnl_insBufShape
    frame pos ret readD readM readH readL room run before after
  exact insSettleShape_fronting_event_cap shape.1 fronting

/-- The market law also gives the unconditional event cap when resolved fronting starts at zero. -/
theorem mktInsStepLaw_fronting_event_cap
    {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  obtain ⟨-, resolved, authorized | other⟩ := law live1 live2
  · omega
  · have nonresolved : acctMktStatus m2 ≠ STATUS_RESOLVED := by
      intro status
      have pre : acctMktStatus m1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted m1).toNat = 0 := by
        by_cases oldStatus : acctMktStatus m1 = STATUS_RESOLVED
        · exact Or.inr (congrArg UInt64.toNat (zero oldStatus))
        · exact Or.inl oldStatus
      have noFront := resolved status pre
      omega
    obtain ⟨-, monotone | capped⟩ := other.1 nonresolved
    · omega
    · exact capped.2

/-- Any existing share count is carried unchanged by an unsigned Core insurance step. -/
theorem mktInsStepLaw_combinedInsStep
    {pid insPoolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (S : Nat) (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktInsuranceAuth m1 = insPoolKey)
    (nonzero : insPoolKey ≠ Pubkey.zero) (unsigned : insPoolKey ∉ sg) :
    CombinedInsStep pid insPoolKey (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) :=
  .coreMktStep law live1 live2 authority nonzero unsigned rfl

/-- All nine financial frame opcodes discharge the laws for every tracked live market. -/
theorem compiled_frame_tracked_market_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (trackedKey : Pubkey) {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts trackedKey = some m1)
    (new : (commitTx c metas sg post).accts trackedKey = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  exact ins_buf_laws_of_fields_eq
    (compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2) zero

/-- The canonical buffer accounting endpoint: increases are inflows, decreases are charges.
This is an abstract accounting endpoint, not evidence of a compiled buffer execution. -/
def bufferLawPost (b : BufferState) (cash : Nat) : BufferState :=
  { b with
    cash := cash
    cumIn := b.cumIn + (cash - b.cash)
    cumCharged := b.cumCharged + (b.cash - cash) }

/-- Every cash endpoint has an exact donation-or-charge accounting trace. -/
theorem bufferLawPost_trace (b : BufferState) (cash : Nat) :
    BufferTrace b (bufferLawPost b cash) := by
  by_cases increase : b.cash ≤ cash
  · have endpoint : bufferLawPost b cash =
        { b with cash := b.cash + (cash - b.cash), cumIn := b.cumIn + (cash - b.cash) } := by
      simp only [bufferLawPost, Nat.sub_eq_zero_of_le increase, Nat.add_zero,
        Nat.add_sub_cancel' increase]
    rw [endpoint]
    exact .step (.refl b) (.donate _)
  · have decrease : cash ≤ b.cash := by omega
    have endpoint : bufferLawPost b cash =
        { b with
          cash := b.cash - min (b.cash - cash) b.cash
          cumCharged := b.cumCharged + min (b.cash - cash) b.cash } := by
      simp only [bufferLawPost, Nat.sub_eq_zero_of_le decrease, Nat.add_zero,
        Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_sub_self decrease]
    rw [endpoint]
    exact .step (.refl b) (.charge _)

/-- Unsigned buffer withdrawals are excluded by the law's actual buffer authority. -/
theorem mktBufStepLaw_unsigned_cases
    {pid bufPoolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktBufStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktBufferAuth m1 = bufPoolKey) (unsigned : bufPoolKey ∉ sg) :
    ((acctMktBuffer m1).toNat ≤ (acctMktBuffer m2).toNat ∧
      (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat ∧
      acctMktStatus m2 = acctMktStatus m1) ∨
    ((acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧
      (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat ≤
        (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat ∧ BufStatusMono m1 m2) ∨
    BufResolvedSweep m1 m2 := by
  rcases (law live1 live2).2.2 with signed | other
  · exact (unsigned (authority ▸ signed.2.1)).elim
  · exact other

/-- An arbitrary existing buffer state retains its shares and exact endpoint market cash. -/
theorem buffer_law_accounting (b : BufferState) (m2 : ChainAcct) :
    BufferTrace b (bufferLawPost b (acctMktBuffer m2).toNat) ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).cash = (acctMktBuffer m2).toNat ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).totalShares = b.totalShares ∧
      b.cash + ((bufferLawPost b (acctMktBuffer m2).toNat).cumIn - b.cumIn) =
        (acctMktBuffer m2).toNat +
          ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) := by
  refine ⟨bufferLawPost_trace b _, rfl, rfl, ?_⟩
  simp only [bufferLawPost, Nat.add_sub_cancel_left]
  omega

/-- Existing compiled insurance traces preserve arbitrary positive shares and pre-resolution NAV. -/
theorem combined_insurance_trace_nav
    {pid poolKey : Pubkey} {cap I F S : Nat} {last : Nat × Nat × Nat × Bool}
    (positive : 0 < S)
    (trace : CombinedInsTrace pid poolKey cap (I, F, S, false) last) :
    0 < last.2.2.1 ∧
      (last.2.2.2 = false → (I + F) * last.2.2.1 ≤ (last.1 + last.2.1) * S) := by
  have abstractTrace := combinedInsTrace_refines_insPoolTrace trace (by simp)
  exact insPoolTrace_nav_nondecreasing positive abstractTrace

/-- Existing compiled buffer traces preserve exact cash accounting from any initial state. -/
theorem combined_buffer_trace_accounting
    {pid poolKey : Pubkey} {b b' : BufferState} (trace : CombinedBufTrace pid poolKey b b') :
    b.cash + (b'.cumIn - b.cumIn) =
      b'.cash + (b'.cumOut - b.cumOut) + (b'.cumCharged - b.cumCharged) :=
  bufferTrace_cash_conservation (combinedBufTrace_refines_bufferTrace trace)

/-- Unsigned insurance laws act on arbitrary existing shares and preserve the inductive invariant.
The event cap is conditional only on an actual increase in fronting. -/
theorem unsigned_insurance_law_endpoints
    {pid poolKey : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (S : Nat) (law : MktInsStepLaw pid sg m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (authority : acctMktInsuranceAuth m1 = poolKey)
    (nonzero : poolKey ≠ Pubkey.zero) (unsigned : poolKey ∉ sg)
    (hResZero : ResolvedFrontedZero m1) :
    CombinedInsStep pid poolKey (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
    ResolvedFrontedZero m2 ∧
    ((acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat →
      (acctMktInsFronted m2).toNat * 10000 ≤
        ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
          (acctMktMaxFrontBps m1).toNat) := by
  refine ⟨mktInsStepLaw_combinedInsStep S law live1 live2 authority nonzero unsigned, ?_,
    resolvedFrontedZero_of_ins_law law live1 live2 hResZero,
    mktInsStepLaw_fronting_event_cap law live1 live2 hResZero⟩
  apply core_mktInsStepLaw_refines_insPoolTrace law live1 live2
  · exact authority ▸ nonzero
  · exact authority ▸ unsigned
  · intro resolved
    exact congrArg UInt64.toNat (hResZero resolved)

/-- Exact endpoint cash and loss accounting retain any existing positive buffer share count. -/
theorem positive_share_buffer_endpoint
    (b : BufferState) (m1 m2 : ChainAcct)
    (cash : b.cash = (acctMktBuffer m1).toNat) (positive : 0 < b.totalShares) :
    BufferTrace b (bufferLawPost b (acctMktBuffer m2).toNat) ∧
    0 < (bufferLawPost b (acctMktBuffer m2).toNat).totalShares ∧
    (bufferLawPost b (acctMktBuffer m2).toNat).cash = (acctMktBuffer m2).toNat ∧
    (acctMktBuffer m1).toNat +
        ((bufferLawPost b (acctMktBuffer m2).toNat).cumIn - b.cumIn) =
      (acctMktBuffer m2).toNat +
        ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) := by
  obtain ⟨trace, endpoint, shares, accounting⟩ := buffer_law_accounting b m2
  exact ⟨trace, shares ▸ positive, endpoint, cash ▸ accounting⟩

/-- The compiled shortfall witness has strictly falling buffer NAV with 100 positive shares.
Both endpoint cash balances agree exactly with their market projections. -/
theorem compiled_shortfall_positive_share_buffer_nav_loss :
    ∃ (m1 m2 : ChainAcct) (b b' : BufferState),
      MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      BufferTrace b b' ∧ b.cash = (acctMktBuffer m1).toNat ∧
      b'.cash = (acctMktBuffer m2).toNat ∧
      b.totalShares = 100 ∧ b'.totalShares = 100 ∧
      b.cash = 400 ∧ b'.cash = 250 ∧
      b'.cash * b.totalShares < b.cash * b'.totalShares := by
  obtain ⟨m1, m2, ins, buf, before, after, -, -⟩ :=
    TypedCoreInsBufLink.compiled_core_settle_ins_buf_witness.2
  let b : BufferState := ⟨400, 100, 0, 0, 0⟩
  let b' : BufferState := ⟨250, 100, 0, 0, 150⟩
  have charge := BufferStep.charge (s := b) 150
  have amount : 400 - min 150 400 = 250 := by omega
  have step : BufferStep b b' := by
    simpa only [b, b', amount, Nat.zero_add, Nat.min_eq_left (show 150 ≤ 400 by omega)] using charge
  exact ⟨m1, m2, b, b', ins, buf, .step (.refl b) step,
    before.symm, after.symm, rfl, rfl, rfl, rfl, by decide⟩

/-- Unconditional non-decreasing buffer NAV is incompatible with permitted shortfall charges. -/
theorem buffer_trace_nav_monotonicity_false :
    ¬ (∀ b b' : BufferState, 0 < b.totalShares → BufferTrace b b' →
      b.cash * b'.totalShares ≤ b'.cash * b.totalShares) := by
  intro monotone
  obtain ⟨-, -, b, b', -, -, trace, -, -, shares, -, -, -, loss⟩ :=
    compiled_shortfall_positive_share_buffer_nav_loss
  have positive : 0 < b.totalShares := by omega
  exact Nat.not_le_of_lt loss (monotone b b' positive trace)

/-- Positive-share abstract fronting, repayment, then proportional insurance withdrawal. -/
theorem positive_share_front_repay_withdraw :
    InsPoolTrace 5000 (900, 100, 100, false) (900, 0, 90, false) ∧
      (900 + 100) * 90 ≤ (900 + 0) * 100 := by
  have front : InsPoolStep 5000 (900, 100, 100, false) (800, 200, 100, false) :=
    .fronting 900 100 100 100 (by decide) (by decide)
  have repay : InsPoolStep 5000 (800, 200, 100, false) (1000, 0, 100, false) :=
    .repay 800 200 100 200 false (by decide)
  have withdraw : InsPoolStep 5000 (1000, 0, 100, false) (900, 0, 90, false) :=
    .withdraw 1000 0 100 10 100 false (by decide) (by decide)
  have trace := Star.snoc (Star.snoc (InsPoolTrace.single front) repay) withdraw
  exact ⟨trace, (insPoolTrace_nav_nondecreasing (by decide) trace).2 rfl⟩

open LeanSVM.Verify.AgaveAuto Percolator.TypedAccounts TypedVaultSpecs


/-- Transfer selected-market laws, using the financial frame for every other tracked key. -/
theorem tracked_laws_of_selected
    {c c' : Chain} {pid key selected : Pubkey} {sg : List Pubkey}
    {m1 m2 a1 a2 : ChainAcct}
    (old : c.accts key = some m1) (new : c'.accts key = some m2)
    (oldSelected : c.accts selected = some a1) (newSelected : c'.accts selected = some a2)
    (ins : MktInsStepLaw pid sg a1 a2) (buf : MktBufStepLaw pid sg a1 a2)
    (frame : key ≠ selected → InsBufFieldsEq m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  by_cases same : key = selected
  · have before : a1 = m1 := Option.some.inj (oldSelected.symm.trans (same ▸ old))
    have after : a2 = m2 := Option.some.inj (newSelected.symm.trans (same ▸ new))
    subst a1
    subst a2
    exact ⟨ins, buf, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (frame same) zero

private theorem tracked_key_ne_of_size
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {m : ChainAcct} {sz : Nat}
    (old : c.accts key = some m) (size : (b.acct i).data.size = sz)
    (live : isLiveMktAcct pid m) (different : MktOff.size.toNat ≠ sz) : key ≠ b.key i := by
  intro same
  have account : b.acct i = m := by
    change c.acctOrEmpty (b.key i) = m
    rw [← same]
    exact acctOrEmpty_eq_of_lookup old
  exact different (live.2.1.symm.trans (account ▸ size))

/-- A vault transfer preserves every live market other than its checked state slot. -/
theorem vault_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market} {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (result : PostGen (svm_codec Market) b src dst mint amount du mu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ b.key 1) : InsBufFieldsEq m1 m2 := by
  have d := tracked_key_ne_of_size b old pre.dexSize live (by decide)
  exact vault_transfer_other_fields result hNe22 old new live d other

private theorem vault_gen_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market} {hCpi : VerifyCpiHandler} {post : SvmState}
    {tracked1 tracked2 : ChainAcct}
    (op : LiveOp) (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (result : PostGen (svm_codec Market) b src dst mint amount du mu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some tracked1) (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1)
    (records : ∀ {m2 : ChainAcct},
      Market.readBytes m2.data = mu (Market.readBytes (b.acct 1).data) →
      CoreLiveOpRecord op sg (b.acct 1) m2 ∧ CoreBufLiveOpRecord op sg (b.acct 1) m2) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  obtain ⟨ins, buf⟩ := records read
  exact tracked_laws_of_selected old new pre.stPresent hm2
    (mktInsStepLaw_of_any_core_liveOp op ins) (mktBufStepLaw_of_any_core_buf_liveOp op buf)
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero

/-- The compiled depositInsurance handler discharges both laws for any tracked live market. -/
theorem compiled_depositInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    TypedVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy hNe22 run
  refine vault_gen_tracked_laws .depositInsurance pre result hNe22 old new live1 live2 zero
    fun {m2} read => ?_
  have eqCash := congrArg UInt64.toNat (congrArg Market.insurance read)
  rw [u64_add_toNat_noWrap noWrap] at eqCash
  exact ⟨⟨congrArg Market.status read, congrArg UInt64.toNat (congrArg Market.insFronted read),
    by change (Market.readBytes (b.acct 1).data).insurance.toNat ≤ (Market.readBytes m2.data).insurance.toNat
       omega⟩,
    ⟨congrArg Market.status read, congrArg UInt64.toNat (congrArg Market.buffer read),
      congrArg UInt64.toNat (congrArg Market.insFronted read), congrArg Market.maxFrontBps read⟩⟩

/-- The compiled withdrawBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_withdrawBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, auth, -, nonzero, authority, positive, funded, -, -, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  have preRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← preRead] at nonzero authority funded
  refine vault_gen_tracked_laws .withdrawBuffer pre result hNe22 old new live1 live2 zero
    fun {m2} read => ?_
  have status := congrArg Market.status read
  have front := congrArg Market.insFronted read
  have cash := congrArg Market.insurance read
  have eqBuf := congrArg UInt64.toNat (congrArg Market.buffer read)
  rw [UInt64.toNat_sub_of_le _ _ funded] at eqBuf
  have leBuf := UInt64.le_iff_toNat_le.mp funded
  dsimp only at eqBuf leBuf
  have net : (acctMktBuffer m2).toNat + (byteArrayReadU64 ix 1).toNat =
      (acctMktBuffer (b.acct 1)).toNat := by
    change (Market.readBytes m2.data).buffer.toNat + _ = (Market.readBytes (b.acct 1).data).buffer.toNat
    omega
  have signer : acctMktBufferAuth (b.acct 1) ∈ sg :=
    (show acctMktBufferAuth (b.acct 1) = b.key 2 from authority) ▸ auth.signer
  exact ⟨⟨status, congrArg UInt64.toNat front, Nat.le_of_eq (congrArg UInt64.toNat cash.symm),
    congrArg Market.maxFrontBps read⟩,
    ⟨nonzero, signer, status, congrArg UInt64.toNat cash, congrArg UInt64.toNat front,
      (byteArrayReadU64 ix 1).toNat, UInt64.lt_iff_toNat_lt.mp positive, net⟩⟩

/-- The compiled depositBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_depositBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨_, noWrap⟩ := depositBuffer_checked bounds policy hNe22 run
  obtain ⟨b, -, -, -, -, -, pre, result⟩ := handleDepositBuffer_gen bounds policy hNe22 run
  have noWrap : (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := noWrap
  refine vault_gen_tracked_laws .depositBuffer pre result hNe22 old new live1 live2 zero
    fun {m2} read => ?_
  have status := congrArg Market.status read
  have front := congrArg Market.insFronted read
  have cash := congrArg Market.insurance read
  have buffer : (acctMktBuffer m2).toNat = (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat :=
    (congrArg UInt64.toNat (congrArg Market.buffer read)).trans (u64_add_toNat_noWrap noWrap)
  exact ⟨⟨status, congrArg UInt64.toNat front, Nat.le_of_eq (congrArg UInt64.toNat cash.symm),
    congrArg Market.maxFrontBps read⟩,
    ⟨⟨(byteArrayReadU64 ix 1).toNat, buffer⟩, status, congrArg UInt64.toNat cash, congrArg UInt64.toNat front⟩⟩

/-- Insurance withdrawals preserve buffer cash on every tracked live market. -/
theorem compiled_withdrawInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  have ins := (core_withdrawInsurance_mktInsStepLaw bounds policy hNe22 run).1 key m1 m2 old new
  refine ⟨ins, ?_, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ := handleWithdrawInsurance_gen bounds policy hNe22 run
  by_cases same : key = b.key 1
  · obtain ⟨a, lookup, -, -, read⟩ := result.stateCommit
    have before : b.acct 1 = m1 := Option.some.inj (pre.stPresent.symm.trans (same ▸ old))
    have after : a = m2 := Option.some.inj (lookup.symm.trans (same ▸ new))
    rw [before, after] at read
    exact mktBufStepLaw_of_withdrawInsuranceRecord (congrArg Market.status read)
      (congrArg UInt64.toNat (congrArg Market.buffer read))
      (congrArg UInt64.toNat (congrArg Market.insFronted read))
  · exact (ins_buf_laws_of_fields_eq
      (vault_other_market_fields pre result hNe22 old new live1 same) zero).2.1

open TypedTradeWire1 TypedTradeWire3

private theorem other_market_fields_of_dirtyData
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {ds : List Nat} {post : SvmState}
    {m1 m2 : ChainAcct}
    (frame : MemStackOr b.sPre post (b.inDirtyDataSlots ds))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (hAvoid : ∀ i : Fin n, key = b.key i → i.val ∉ ds) : InsBufFieldsEq m1 m2 := by
  have untouched := b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (key := key) (fun i _ hit member => hAvoid i hit.symm member) (by simp [old])
  rw [new] at untouched
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data)
    (Option.some.inj (untouched.trans old)))

private theorem other_market_fields_of_dirtyData_nonMkt
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {ds : List Nat} {post : SvmState}
    {m1 m2 : ChainAcct}
    (frame : MemStackOr b.sPre post (b.inDirtyDataSlots ds))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1)
    (avoid : ∀ i : Fin n, i.val ∈ ds → (b.acct i).data.size ≠ MktOff.size.toNat ∨ key ≠ b.key i) :
    InsBufFieldsEq m1 m2 := by
  refine other_market_fields_of_dirtyData frame old new fun i hit mem => ?_
  rcases avoid i mem with neSz | neKey
  · exact tracked_key_ne_of_size b old rfl live neSz.symm hit
  · exact neKey hit

/-- The three-slot frame excludes all other live markets, including extra transaction accounts. -/
theorem dmp_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    (u : DMPCtx c metas sg ix pid) {post : SvmState} {m1 m2 : ChainAcct}
    (frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ u.b.key 1) : InsBufFieldsEq m1 m2 := by
  refine other_market_fields_of_dirtyData_nonMkt frame old new live fun i mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (u.b.acct k).data.size)
      (Fin.ext h)).trans (dmp_acct_eq u.b u.hD ▸ u.szD))) (by decide))
  · exact Or.inr fun eq => other (eq.trans (congrArg u.b.key (Fin.ext h)))
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (u.b.acct k).data.size)
      (Fin.ext h)).trans (dmp_acct_eq u.b u.hP ▸ u.szP))) (by decide))

private theorem dmp_laws_of_writes
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {post : SvmState} {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (u : DMPCtx c metas sg ix pid)
    (writes : MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1)
    (laws : ∀ {m2 : ChainAcct}, Market.readBytes m2.data = Market.read post (u.b.dataPtr 1) →
      ResolvedFrontedZero u.oM →
      MktInsStepLaw pid sg u.oM m2 ∧ MktBufStepLaw pid sg u.oM m2) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  by_cases same : key = u.b.key 1
  · have before : u.oM = tracked1 := Option.some.inj (u.hM.symm.trans (same ▸ old))
    have after : m2 = tracked2 := Option.some.inj (hm2.symm.trans (same ▸ new))
    obtain ⟨ins, buf⟩ := laws read (before ▸ zero)
    rw [before, after] at ins buf
    exact ⟨ins, buf, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (dmp_other_market_fields u frame old new live1 same) zero

private theorem dmp_settle_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {post : SvmState} {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (u : DMPCtx c metas sg ix pid)
    (writes : MemStackOr u.b.sPre post (TypedKernelInvPfl.PflFoot
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (shapes : ∀ {m2 : ChainAcct}, Market.readBytes u.oM.data = Market.read u.b.sPre (u.b.dataPtr 1) →
      Market.readBytes m2.data = Market.read post (u.b.dataPtr 1) →
      InsSettleShape u.oM m2 ∧ BufChargeShape u.oM m2)
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 :=
  dmp_laws_of_writes u writes old new live1 live2 zero fun read _ =>
    let ⟨ins, buf⟩ := shapes u.rdM read
    ⟨mktInsStepLaw_of_insSettleShape ins, mktBufStepLaw_of_settleChargeRecord ins buf⟩

/-- The compiled refreshLeg handler covers any tracked live market. -/
theorem compiled_refreshLeg_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, _, shapes⟩ := refreshLeg_shapes bounds run
  obtain ⟨_, cert⟩ := refreshLeg_cert bounds run
  exact dmp_settle_tracked_laws u cert.1 shapes old new live1 live2 zero

/-- The compiled clearDeadLeg handler covers any tracked live market. -/
theorem compiled_clearDeadLeg_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, -, effect⟩ := clearDeadLeg_effect bounds run
  obtain ⟨_, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  exact dmp_settle_tracked_laws u cert.1 (effect_shapes effect) old new live1 live2 zero

/-- The compiled claimResolved handler covers any tracked live market. -/
theorem compiled_claimResolved_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨u, idx, -, hi, res, bodyRun⟩ := claimResolved_prefix bounds run
  obtain ⟨_, cert⟩ := handleClaimResolved_cert w bounds run
  refine dmp_laws_of_writes u cert.1 old new live1 live2 zero fun read zeroM => ?_
  have room : MathSpecs.StackRoom (u.b.sPreCpi hCpi) 8 :=
    TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 8) (by omega)
  obtain ⟨ins, buf⟩ := claimResolved_body_records (m1 := u.oM) (m2 := _) (s := u.b.sPreCpi hCpi)
    u.pf hi room (u.rdM.trans (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)).symm)
    read ((congrArg Market.status u.rdM).trans res) zeroM bodyRun
  exact ⟨mktInsStepLaw_of_any_core_liveOp .claimResolved ins,
    mktBufStepLaw_of_any_core_buf_liveOp .claimResolved buf⟩

/-- Wind-down preserves every other tracked market. -/
theorem compiled_startWindDown_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .startWindDown) (by simp) run
  obtain ⟨b, active, -, ⟨m2, hm2, -, -, read⟩, others⟩ :=
    TypedSimpleSpecs.handleStartWindDown_spec bounds defaultRun
  rw [committed] at hm2
  have status : acctMktStatus m2 = STATUS_WINDDOWN := congrArg Market.status read
  have front : acctMktInsFronted m2 = acctMktInsFronted b.mktAcct := congrArg Market.insFronted read
  have cash : acctMktInsurance m2 = acctMktInsurance b.mktAcct := congrArg Market.insurance read
  have buffer : acctMktBuffer m2 = acctMktBuffer b.mktAcct := congrArg Market.buffer read
  have bps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps b.mktAcct := congrArg Market.maxFrontBps read
  have insRecord : InsSettleShape b.mktAcct m2 := insSettleShape_flip active status
    (congrArg UInt64.toNat cash) (congrArg UInt64.toNat front) bps
  have bufRecord : CoreBufLiveOpRecord .startWindDown sg b.mktAcct m2 :=
    ⟨insRecord, 0, by rw [congrArg UInt64.toNat buffer, Nat.add_zero], Or.inr ⟨active, status⟩, bps⟩
  apply tracked_laws_of_selected old new b.mkt_some hm2
    (mktInsStepLaw_of_any_core_liveOp .startWindDown insRecord)
    (mktBufStepLaw_of_any_core_buf_liveOp .startWindDown bufRecord) _ live1 live2 zero
  intro other
  have unchanged := others key other (by simp [old])
  rw [committed, new] at unchanged
  have equal := Option.some.inj (unchanged.trans old)
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data) equal)

open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open Percolator.Core.Kernels.Specs

/-- The compiled trade handler covers arbitrary tracked live markets. -/
theorem compiled_trade_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := FinancialTrade.owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := FinancialTrade.trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (TypedTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  change SettleEffect _ _ at effect
  rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at effect
  obtain ⟨ins, buf⟩ := effect_shapes effect before.symm read
  refine tracked_laws_of_selected old new market.old hm2
    (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
    (fun other => other_market_fields_of_dirtyData_nonMkt memory old new live1 fun i mem => ?_)
    live1 live2 zero
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (b.acct k).data.size)
      (Fin.ext h)).trans dex.is.2.1)) (by decide))
  · exact Or.inr fun eq => other (eq.trans (congrArg b.key (Fin.ext h)))
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (b.acct k).data.size)
      (Fin.ext h)).trans left.is.2.1)) (by decide))
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (b.acct k).data.size)
      (Fin.ext h)).trans right.is.2.1)) (by decide))

/-- The compiled resolveMarket handler covers arbitrary tracked live markets. -/
theorem compiled_resolveMarket_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain ⟨v, d0, m0, -, hm0, -, status, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  have tail := sweepResolvedDust_frame pf sweep
  have touched : MemStackOr b.tx.sPre t (fun x =>
      inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (writes.weaken fun _ => Or.inr).trans_same (tail.weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply touched.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 hx
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨ins, buf⟩ := resolution_sweep_records pf status read postRead sweep
  refine tracked_laws_of_selected old new hm hm2
    (mktInsStepLaw_of_any_core_liveOp (sg := sg) .resolveMarket ins)
    (mktBufStepLaw_of_any_core_buf_liveOp (sg := sg) .resolveMarket ⟨status, buf⟩)
    (fun other => other_market_fields_of_dirtyData_nonMkt dirty old (committed ▸ new) live1 fun i mem => ?_)
    live1 live2 zero
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h
  · exact Or.inl (fun e => absurd (e.symm.trans ((congrArg (fun k => (b.tx.acct k).data.size)
      (Fin.ext h)).trans (acctOrEmpty_eq_of_lookup hd ▸ dex.2.1))) (by decide))
  · exact Or.inr fun eq => other (eq.trans (congrArg b.tx.key (Fin.ext h)))

open TypedCoreLiveOpsDischarge.FinancialTrade Core.TradeAndLiqOps
open LeanSVM.Math LeanSVM.CPI CpiInvokeAuto Classical

/-- Every matcher market and every other tracked live market obey both laws. -/
theorem compiled_tradeWithMatcher_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas signers sPost).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (_live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId signers tracked1 tracked2 ∧ MktBufStepLaw w.progId signers tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨k8, mcAcct, mktArr, reqBuf, ctxBuf, argsBuf, sPrepCpi, afterCpi, settlePre, ctx⟩ :=
    matcher_prefix hB hPol run
  let b := fullBundle hB w.progId
  have hMLen := ctx.hMLen
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) ctx.hk8Nat hMLen ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo ctx.hSpHi
      ctx.hSettleC1 ctx.hSettleC3 ctx.hSettleC4 ctx.dex ctx.taker ctx.lp ctx.mkts
      (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans ctx.hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans ctx.hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) ctx.hMktHi)))) hLoopMem
  have memory := ctx.hSettleMemPre.trans_union hLoopStack
  by_cases hit : ∃ (j : Nat) (hj : j < k8.toUInt64.toNat), key = b.key ⟨6 + j, by omega⟩
  · obtain ⟨j, hj, same⟩ := hit
    have market := ctx.mkts j hj
    have hNe5 : (6 + j : Nat) ∉ [5] := fun h => absurd (List.mem_singleton.mp h) (by omega)
    have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd hNe5
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
    have after := rb.readStruct (svm_codec Market) market.fits
    have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
    have sm : AccMemUnchanged b.sPre settlePre (b.dataPtr (6 + j)) Market.size :=
      fun _ hx => (cleanSlotData b ctx.hSettleMemPre market.nd hNe5 market.fits hx).symm
    have ov := owned_valid market
    have sameM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
      Market.read_eq_of_mem_agree (s1 := b.sPre) (s2 := settlePre) ov sm
    have effect := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _)
      ctx.hk8Nat hMLen ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo ctx.hSpHi
      ctx.hSettleC1 ctx.hSettleC3 ctx.hSettleC4 ctx.dex ctx.taker ctx.lp ctx.mkts
      (fun j _ => ctx.hSettleMktArr j) ctx.hTail j hj
    change SettleEffect _ _ at effect
    rw [sameM] at effect
    obtain ⟨ins, buf⟩ := effect_shapes effect before.symm after
    exact tracked_laws_of_selected old new market.old rb.lookup
      (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
      (fun other => absurd same other) live1 _live2 zero
  · have dirtyMem : MemStackOr b.sPre sPost
        (b.inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·))) := by
      refine memory.weaken fun x hx => ?_
      rcases hx with ⟨j, hj, nd, lo, hi⟩ | hx
      · exact ⟨j, by simp [List.mem_singleton.mp hj], nd, lo, hi⟩
      · obtain ⟨j, hj, nd, lo, hi⟩ := b.inDirtyDataSlots_sub_inDirtySlots hx
        exact ⟨j, List.mem_cons_of_mem 5 hj, nd, lo, hi⟩
    have untouched := b.commitTx_untouched_of_memStackOr rfl dirtyMem (key := key) (fun i _ hEq mem => by
      simp only [List.mem_cons] at mem
      rcases mem with h | h | h | h | h
      · have h5 : b.key ⟨5, by omega⟩ = key := (congrArg b.key (Fin.ext h).symm).trans hEq
        exact ctx.hProg4Ne (ctx.hMcOwnEq.symm.trans
          ((Option.some.inj (ctx.hMcSome.symm.trans (h5 ▸ old))) ▸ live1.1))
      · exact tracked_key_ne_of_size b old ctx.dex.is.2.1 live1 (by decide)
          ((congrArg b.key (Fin.ext h).symm).trans hEq).symm
      · exact tracked_key_ne_of_size b old ctx.taker.is.2.1 live1 (by decide)
          ((congrArg b.key (Fin.ext h).symm).trans hEq).symm
      · exact tracked_key_ne_of_size b old ctx.lp.is.2.1 live1 (by decide)
          ((congrArg b.key (Fin.ext h).symm).trans hEq).symm
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        exact hit ⟨j, List.mem_range.mp hj, hEq.symm.trans (congrArg b.key (Fin.ext eq.symm))⟩)
      (by simp [old])
    rw [new] at untouched
    exact ins_buf_laws_of_fields_eq (insBufFieldsEq_of_market_eq
      (congrArg (fun a : ChainAcct => Market.readBytes a.data) (Option.some.inj (untouched.trans old)))) zero

open Percolator.Core.Kernels
open TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4 TypedKernelInvPfl
open TypedCoreLiveOpsDischarge.FinancialLiquidation

private theorem slotsAvoid_nat_data
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {ds : List Nat} {dirty : Pubkey → Prop}
    (keys : ∀ j (hj : j < metas.length), j ∈ ds → dirty (metas[j]'hj).key) :
    SlotsAvoid c metas sg dirty (DirtyData b ds) := by
  intro j hj nd clean x hx hw
  have info := serializeTx_slot_info c metas sg ix pid b.hB hj nd
  have full := inSlotHeaderOrData_sub_inSlotFull info.2.1 hx
  have dsClean : j ∉ ds := fun mem => clean (keys j hj mem)
  exact slot_avoid b (ds0 := ds) (ds1 := []) hj nd nofun full (.inl dsClean) (.inl (.inl hw))

private theorem slotsAvoid_below_accounts
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (dirty : Pubkey → Prop) :
    SlotsAvoid c metas sg dirty (fun x => x.toNat < ACC_MEM_LO.toNat) := by
  intro j hj nd _ x hx low
  have info := serializeTx_slot_info c metas sg ix pid bounds hj nd
  have full := inSlotHeaderOrData_sub_inSlotFull info.2.1 hx
  exact Nat.not_lt_of_ge (Nat.le_trans info.1 full.1) low

/-- Compiled liquidation also frames every other live market. -/
theorem compiled_liquidate_tracked_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct w.progId tracked1) (live2 : isLiveMktAcct w.progId tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := FinancialLiquidation.liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := FinancialLiquidation.fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEffect : FinancialTrade.FinancialEffect feeIn feeOut (b.dataPtr 0) (b.dataPtr 1) := by
    apply FinancialTrade.FinancialEffect.of_fields
    rw [feeEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have settlement : FinancialTrade.FinancialEffect sIn sSettle (b.dataPtr 0) (b.dataPtr 1) :=
    settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have balance := FinancialTrade.FinancialEffect.trans
    (FinancialTrade.FinancialEffect.trans
      (FinancialTrade.financial_stack pf input.1) settlement)
    (FinancialTrade.FinancialEffect.trans
      (FinancialTrade.financial_stack pf mem) feeEffect)
  have feePreHdr (i : Fin 7) (hne : i.val ≠ 3 ∧ i.val ≠ 5) :
      AccMemUnchanged feeOut b.sPre (b.slotPtr i.val) 88 := fun _ hx =>
    mem_clean FS.foot (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))
      (fun hit => (FS.hdsS i.val hit).elim hne.1 hne.2)
      (Or.inr rfl) (Nat.le_add_right _ _) hx
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialTrade.FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1))
      (extra : ∀ j (hj : j < metas.length), j ∈ ex →
        (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat) :
      MktInsStepLaw w.progId sg tracked1 tracked2 ∧ MktBufStepLaw w.progId sg tracked1 tracked2 ∧
        ResolvedFrontedZero tracked2 := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := fun x hx =>
      ((mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen) (b.hNonDup 1 (hnd 1))
        nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).trans (feePreHdr 1 (by decide) x hx)).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have read := rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
    have total := FinancialTrade.FinancialEffect.trans balance effect
    change SettleEffect (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (Market.read post (b.dataPtr 1)) at total
    rw [dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)] at total
    obtain ⟨ins, buf⟩ := effect_shapes total P.rdM read
    apply tracked_laws_of_selected old new P.hM rb.lookup
      (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf) _ live1 live2 zero
    intro other
    have tailSlot (j : Fin 7) (hj : j = 3 ∨ j = 5) (x : Ptr)
        (hx : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x) : post.mem x = feeOut.mem x := by
      apply mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl ?_) (Nat.le_refl _) hx
      intro hit
      rcases List.mem_append.mp hit with hit | hit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hj with rfl | rfl
        all_goals rcases hit with hit | hit | hit
        all_goals omega
      · have eq := exSlots j.val hit
        rcases hj with rfl | rfl
        all_goals omega
    by_cases tokenSlot : key = b.key 3 ∨ key = b.key 5
    · have kept (j : Fin 7) (hj : j = 3 ∨ j = 5) (same : key = b.key j) : InsBufFieldsEq tracked1 tracked2 := by
        obtain ⟨a, lookup, data⟩ := FinancialLiquidation.fee_token_slot_keep P pf hnd policy hi roomFee cert
          (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
          j hj tracked1 (same ▸ old) live1 (tailSlot j hj)
        have equal : a = tracked2 := Option.some.inj (lookup.symm.trans (same ▸ new))
        exact insBufFieldsEq_of_market_eq (by rw [← equal, data])
      exact tokenSlot.elim (kept 3 (Or.inl rfl)) (kept 5 (Or.inr rfl))
    let dirty (k : Pubkey) : Prop :=
      (k = b.key 1 ∨ ∃ a, c.accts k = some a ∧ ¬ isLiveMktAcct w.progId a) ∨ k = b.key 3 ∨ k = b.key 5
    have notMkt (j : Nat) (hj : j < metas.length) {sz : Nat}
        (size : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz)
        (different : sz ≠ MktOff.size.toNat) (positive : 0 < sz) : dirty (metas[j]'hj).key := by
      obtain ⟨a, lookup⟩ : ∃ a, c.accts (metas[j]'hj).key = some a :=
        Option.ne_none_iff_exists'.mp fun missing => by
          simp only [Chain.acctOrEmpty, missing] at size
          exact absurd size.symm (Nat.ne_of_gt positive)
      exact .inl (.inr ⟨a, lookup, fun live =>
        different ((acctOrEmpty_eq_of_lookup lookup ▸ size).symm.trans live.2.1)⟩)
    have dataKeys (j : Nat) (hj : j < metas.length) (member : j ∈ [0, 1, 2] ++ ex) :
        dirty (metas[j]'hj).key := by
      rcases List.mem_append.mp member with member | member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact notMkt 0 hj (acctOrEmpty_eq_of_lookup P.hD ▸ P.szD) (by decide) (by decide)
        · exact .inl (.inl rfl)
        · exact notMkt 2 hj (acctOrEmpty_eq_of_lookup P.hP ▸ P.szP) (by decide) (by decide)
      · exact notMkt j hj (extra j hj member) (by decide) (by decide)
    have frame := accountFrame_of_avoid bounds (b.sPreCpi_mem hCpi) (FS.foot.trans_union tailMem)
      ((((slotsAvoid_nat_data (b := b) fun j hj m => dataKeys j hj (List.mem_append_left ex m)).union
        (SlotsAvoid.of_dirtySlots fun j m => (FS.hdsS j.val m).elim
          (fun e => Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
          (fun e => Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))).union
        (slotsAvoid_below_accounts (pid := w.progId) bounds dirty)).union (slotsAvoid_nat_data (b := b) dataKeys))
    have clean : ¬ dirty key := by
      rintro ((selected | ⟨a, lookup, nonlive⟩) | source | dest)
      · exact other selected
      · exact nonlive ((Option.some.inj (lookup.symm.trans old)) ▸ live1)
      · exact tokenSlot (Or.inl source)
      · exact tokenSlot (Or.inr dest)
    obtain ⟨a, lookup, -, data, -⟩ := frame.present key tracked1 clean old
    have equal : a = tracked2 := Option.some.inj (lookup.symm.trans new)
    exact insBufFieldsEq_of_market_eq (by rw [← equal, data])
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun x hx =>
      (feePreHdr 0 (by decide) x hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : TypedKernelInvPfl.PflFoot
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    exact finish [7] (fun _ => List.mem_singleton.mp) tailMem
      (FinancialLiquidation.mode1_effect pf hi ts.frame FS.room rest)
      (fun j hj member => by
        have eq : j = 7 := List.mem_singleton.mp member
        subst j
        exact acctOrEmpty_eq_of_lookup oldQ ▸ zQ)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
      rcases status with same | flip
      · exact Or.inl (same.trans active0)
      · exact Or.inr flip.2
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (FinancialLiquidation.mode0_effect pf hi side _ cur
        (FS.room.mono (by omega)) live tail) (fun _ _ member => nomatch member)

/-- All 21 compiled handlers satisfy both laws for every tracked live market.
No Core financial record or buffer execution certificate is a premise. -/
theorem compiled_core_liveOp_tracked_market_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (trackedKey : Pubkey) {m1 m2 : ChainAcct}
    (op : LiveOp) (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope op metas)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (old : c.accts trackedKey = some m1)
    (new : (commitTx c metas sg post).accts trackedKey = some m2)
    (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  cases op with
  | depositInsurance =>
    exact compiled_depositInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | withdrawInsurance =>
    exact compiled_withdrawInsurance_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | refreshLeg => exact compiled_refreshLeg_tracked_laws bounds run old new live1 live2 zero
  | trade => exact compiled_trade_tracked_laws w bounds run old new live1 live2 zero
  | liquidate =>
    exact compiled_liquidate_tracked_laws w bounds inv policy h22 signer scope run old new live1 live2 zero
  | clearDeadLeg => exact compiled_clearDeadLeg_tracked_laws w bounds run old new live1 live2 zero
  | startWindDown => exact compiled_startWindDown_tracked_laws bounds run old new live1 live2 zero
  | resolveMarket => exact compiled_resolveMarket_tracked_laws bounds run old new live1 live2 zero
  | claimResolved => exact compiled_claimResolved_tracked_laws w bounds run old new live1 live2 zero
  | tradeWithMatcher =>
    exact compiled_tradeWithMatcher_tracked_laws w bounds policy run old new live1 live2 zero
  | depositBuffer =>
    exact compiled_depositBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | withdrawBuffer =>
    exact compiled_withdrawBuffer_tracked_laws bounds policy w.hProgNe2022 run old new live1 live2 zero
  | _ =>
    exact compiled_frame_tracked_market_ins_buf_laws trackedKey _ (by simp)
      bounds policy h22 w.hProgNe2022 run old new live1 live2 zero

open InsuranceModule LeanSVM.Verify.MathSpecs

/-- Existing kind-one shares receive the compiled floor-priced mint without dilution. -/
theorem compiled_bufferDeposit_fair {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ∧
        (0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat →
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat *
              (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
            ((s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat +
              (s.readU64 (a.ix.ptr + 1)).toNat) *
                (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)) := by
  obtain ⟨a, parsed, minted, newTotal, facts, post⟩ :=
    TypedBufferMintExact.compiled_bufferDeposit_pricing_and_cpi room hi kind run
  refine ⟨a, parsed, fun hL hLink hCore => ?_⟩
  obtain ⟨hBuf, hTot, -, -⟩ := post hL hLink hCore
  refine ⟨hBuf, ?_, ?_⟩
  · rw [hTot]
    by_cases h0 : s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = 0
    · rw [h0]
      exact Nat.zero_le _
    · rw [(facts.totalPos h0).2.2]
      exact Nat.le_add_right _ _
  · intro hPos
    have hNe : s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) ≠ 0 := fun h0 => by
      simp [h0] at hPos
    obtain ⟨_, hMint, hNew⟩ := facts.totalPos hNe
    rw [hTot, hNew, hMint, Nat.mul_add, Nat.add_mul]
    refine Nat.add_le_add_left ?_ _
    rw [Nat.mul_comm (s.readU64 (a.ix.ptr + 1)).toNat]
    exact Nat.mul_div_le _ _

/-- The InsuranceModule projection reads cash, fronting, exact shares and resolution status. -/
def moduleInsState (s : SvmState) (market pool : AccountView) : Nat × Nat × Nat × Bool :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat,
    (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))

/-- Compiled kind-zero module operations, including delayed withdrawal claims. -/
inductive PoolInsuranceStep (percProgId poolKey trackedKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (marketKey : accKey s a.market = trackedKey)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      PoolInsuranceStep percProgId poolKey trackedKey maxFrontBps
        (moduleInsState s a.market a.pool) (moduleInsState s' a.market a.pool)

/-- Module execution refines to the exact insurance trace and never changes fronting. -/
theorem poolInsuranceStep_refines {pid pool key : Pubkey} {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : PoolInsuranceStep pid pool key cap a b) : InsPoolTrace cap a b ∧ b.2.1 = a.2.1 := by
  cases step with
  | @modDeposit input s post a room hi kind run parse _ core _ init layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    have facts := ref layout link contract
    obtain ⟨_, _, _, _, front, _, _, _, _, _, hM⟩ := facts
    exact ⟨.single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 cap), front⟩
  | @modWithdraw input s post a room hi kind run parse _ core _ own len magic mktId burn layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    exact ⟨.single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 cap), facts.2.2.2.2.2.2.2.2.1⟩

/-- Compiled kind-one deposits and exact-share withdrawals, including queued claims. -/
inductive PoolBufferStep (percProgId poolKey trackedKey : Pubkey) : BufferState → BufferState → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleDeposit input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (layout : InsDepositLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufDepositCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleWithdraw input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId) (marketKey : accKey s v.market = trackedKey)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
        s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufWithdrawCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (retain : (s.readU64 (v.ix.ptr + 1)).toNat < a.totalShares) :
      PoolBufferStep percProgId poolKey trackedKey a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)

/-- A compiled module buffer step has fair NAV and preserves its charge counter. -/
theorem poolBufferStep_refines {pid pool key : Pubkey} {a b : BufferState}
    (step : PoolBufferStep pid pool key a b) (positive : 0 < a.totalShares) :
    BufferTrace a b ∧ 0 < b.totalShares ∧
      a.cash * b.totalShares ≤ b.cash * a.totalShares ∧ b.cumCharged = a.cumCharged := by
  cases step with
  | @modDeposit input s post v a dispatch room hi kind run parse poolEq core _ own layout link contract cash shares =>
    have combined : CombinedBufStep pid pool a
        (moduleBufPost post v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a) :=
      .modDeposit dispatch room hi kind run parse poolEq core own layout link contract cash shares
    obtain ⟨w, parsed, facts⟩ := compiled_bufferDeposit_fair room hi kind run
    cases parse.unique parsed
    subst core
    obtain ⟨hCash, hShares, fair⟩ := facts layout link contract
    refine ⟨combinedBufStep_refines_bufferTrace combined, ?_, ?_, rfl⟩
    · dsimp only [moduleBufPost]
      omega
    · dsimp only [moduleBufPost]
      rw [hCash, ← cash]
      rw [← shares, ← cash] at fair
      exact fair positive
  | @modWithdraw input s post v a dispatch room hi kind run parse poolEq core _ own len magic mktId
      layout link contract cash shares retain =>
    have combined : CombinedBufStep pid pool a
        (moduleBufPost post v.pool v.market 0
          (a.cash - (post.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a) :=
      .modWithdraw dispatch room hi kind run parse poolEq core own len magic mktId
        layout link contract cash shares
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    dsimp only at cash shares
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    obtain ⟨_, hb, hr, hS, _, price, pay, hcash, _, hshares, _⟩ := facts
    dsimp only at retain
    have burn : (s.readU64 (ix.ptr + 1)).toNat ≤ a.totalShares := by omega
    have prop : payout.toNat * a.totalShares ≤ (s.readU64 (ix.ptr + 1)).toNat * a.cash := by
      rw [shares, cash]
      exact Nat.le_trans (Nat.mul_le_mul_right _ price.1) (Nat.div_mul_le_self _ _)
    have funded : payout.toNat ≤ a.cash := by omega
    refine ⟨combinedBufStep_refines_bufferTrace combined, ?_, ?_, rfl⟩
    · dsimp only [moduleBufPost]
      rw [hshares, ← shares]
      omega
    · dsimp only [moduleBufPost]
      rw [hshares, hcash, ← cash, ← shares]
      exact bufferTrace_withdraw_nav_monotone (.refl a)
        (.withdraw _ _ burn funded prop) _ _ burn funded prop

/-- A tracked compiled execution contains only transaction and account evidence. -/
structure CompiledMarketRun (w : TypedWorld) (key : Pubkey) (m1 m2 : ChainAcct) where
  chain : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  post : SvmState
  op : LiveOp
  bounds : AgaveTxBounds chain metas signers ix
  inv : w.Inv chain
  policy : CpiPolicyAgave w.progId cpi
  token2022 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi
  signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  scope : w.VaultSeedScope op metas
  run : op.handler ACC_MEM_LO (serializeTxWithCpi chain metas signers ix w.progId cpi) = .ok () post
  old : chain.accts key = some m1
  new : (commitTx chain metas signers post).accts key = some m2
  live1 : isLiveMktAcct w.progId m1
  live2 : isLiveMktAcct w.progId m2

/-- Both pools track the same market, with independent share ledgers. -/
structure PoolNavState where
  market : ChainAcct
  insuranceShares : Nat
  buffer : BufferState

/-- The kind-zero accounting projection uses all existing shares. -/
def PoolNavState.insurance (a : PoolNavState) : Nat × Nat × Nat × Bool :=
  ((acctMktInsurance a.market).toNat, (acctMktInsFronted a.market).toNat, a.insuranceShares,
    decide (acctMktStatus a.market = STATUS_RESOLVED))

/-- The node invariant binds the buffer ledger to the actual market cash. -/
def PoolNavState.Good (a : PoolNavState) : Prop :=
  ResolvedFrontedZero a.market ∧ a.buffer.cash = (acctMktBuffer a.market).toNat ∧
    0 < a.insuranceShares ∧ 0 < a.buffer.totalShares

/-- Interleaving uses compiled unsigned Core executions and compiled pool-side executions.
A module's unaffected ledger is linked explicitly to the same endpoint market. -/
inductive CompiledCorePoolStep (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → PoolNavState → Prop
  | core {a b : PoolNavState} (execution : CompiledMarketRun w key a.market b.market)
      (authority : acctMktInsuranceAuth a.market = insPool) (nonzero : insPool ≠ Pubkey.zero)
      (unsigned : insPool ∉ execution.signers)
      (bufferAuthority : acctMktBufferAuth a.market = bufPool) (bufferNonzero : bufPool ≠ Pubkey.zero)
      (bufferUnsigned : bufPool ∉ execution.signers)
      (bps : (acctMktMaxFrontBps a.market).toNat = cap)
      (shares : b.insuranceShares = a.insuranceShares)
      (buffer : b.buffer = bufferLawPost a.buffer (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | insuranceModule {a b : PoolNavState}
      (execution : PoolInsuranceStep w.progId insPool key cap a.insurance b.insurance)
      (buffer : b.buffer = a.buffer)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b
  | bufferModule {a b : PoolNavState} (execution : PoolBufferStep w.progId bufPool key a.buffer b.buffer)
      (insurance : b.insurance = a.insurance)
      (cash : b.buffer.cash = (acctMktBuffer b.market).toNat) :
      CompiledCorePoolStep w key insPool bufPool cap a b

/-- Every edge is retained in the trace, so the theorem can quantify over every intermediate market. -/
inductive CompiledCorePoolTrace (w : TypedWorld) (key insPool bufPool : Pubkey) (cap : Nat) :
    PoolNavState → List (PoolNavState × PoolNavState) → PoolNavState → Prop
  | refl (a : PoolNavState) : CompiledCorePoolTrace w key insPool bufPool cap a [] a
  | snoc {a b c : PoolNavState} {log : List (PoolNavState × PoolNavState)}
      (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
      (step : CompiledCorePoolStep w key insPool bufPool cap b c) :
      CompiledCorePoolTrace w key insPool bufPool cap a (log ++ [(b, c)]) c

/-- A single insurance accounting step preserves arbitrary positive shares. -/
theorem insPoolStep_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (step : InsPoolStep cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  cases step
  all_goals first
    | exact positive
    | exact Nat.sub_pos_of_lt (by assumption)
    | exact Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)

/-- Exact insurance traces preserve positive shares across resolution as well. -/
theorem insPoolTrace_positive {cap : Nat} {a b : Nat × Nat × Nat × Bool}
    (trace : InsPoolTrace cap a b) (positive : 0 < a.2.2.1) : 0 < b.2.2.1 := by
  induction trace with
  | refl => exact positive
  | snoc trace step ih => exact insPoolStep_positive step ih

private theorem insurance_view_zero {a b : PoolNavState} {cap : Nat}
    (trace : InsPoolTrace cap a.insurance b.insurance) (zero : ResolvedFrontedZero a.market) :
    ResolvedFrontedZero b.market := by
  intro resolved
  have initial : a.insurance.2.2.2 = true → a.insurance.2.1 = 0 := by
    intro status
    exact congrArg UInt64.toNat (zero (of_decide_eq_true status))
  have final := insPoolTrace_res_implies_f_zero trace initial (decide_eq_true resolved)
  exact UInt64.toNat_inj.mp final

/-- Each edge has exact loss accounting, fair non-charge buffer NAV, and the Core fronting-event cap. -/
def PoolNavEdgeFacts (cap : Nat) (a b : PoolNavState) : Prop :=
  InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
    (b.buffer.cumCharged = a.buffer.cumCharged →
      a.buffer.cash * b.buffer.totalShares ≤ b.buffer.cash * a.buffer.totalShares) ∧
    ((acctMktInsFronted a.market).toNat < (acctMktInsFronted b.market).toNat →
      (acctMktInsFronted b.market).toNat * 10000 ≤
        ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * cap)

/-- All financial evidence on a Core edge is derived from its actual compiled execution. -/
theorem compiledCorePoolStep_facts
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    (step : CompiledCorePoolStep w key insPool bufPool cap a b) (good : a.Good) :
    b.Good ∧ PoolNavEdgeFacts cap a b := by
  obtain ⟨zero, cash, positive, bufferPositive⟩ := good
  cases step with
  | core e authority nonzero unsigned bufferAuthority bufferNonzero bufferUnsigned bps shares buffer =>
    obtain ⟨ins, buf, zero2⟩ := compiled_core_liveOp_tracked_market_ins_buf_laws w key e.op
      e.bounds e.inv e.policy e.token2022 e.signer e.scope e.run e.old e.new e.live1 e.live2 zero
    have result := unsigned_insurance_law_endpoints a.insuranceShares ins e.live1 e.live2
      authority nonzero unsigned zero
    have insurance : InsPoolTrace cap a.insurance b.insurance := by
      simpa only [PoolNavState.insurance, shares, bps] using result.2.1
    have accounting := buffer_law_accounting a.buffer b.market
    refine ⟨⟨zero2, congrArg BufferState.cash buffer, shares ▸ positive, buffer ▸ bufferPositive⟩,
      insurance, buffer ▸ accounting.1, fun noCharge => ?_, by simpa only [bps] using result.2.2.2⟩
    rw [buffer] at noCharge ⊢
    have increase : a.buffer.cash ≤ (acctMktBuffer b.market).toNat := by
      dsimp only [bufferLawPost] at noCharge
      omega
    exact Nat.mul_le_mul_right a.buffer.totalShares increase
  | insuranceModule execution buffer endpoint =>
    obtain ⟨insurance, front⟩ := poolInsuranceStep_refines execution
    refine ⟨⟨insurance_view_zero insurance zero, endpoint, insPoolTrace_positive insurance positive,
      buffer ▸ bufferPositive⟩, insurance, buffer ▸ .refl _, fun _ => buffer ▸ Nat.le_refl _, fun inc => ?_⟩
    change (acctMktInsFronted b.market).toNat = (acctMktInsFronted a.market).toNat at front
    omega
  | bufferModule execution insurance endpoint =>
    have insTrace : InsPoolTrace cap a.insurance b.insurance := insurance ▸ .refl _
    obtain ⟨bufferTrace, bufferPositive2, fair, -⟩ := poolBufferStep_refines execution bufferPositive
    refine ⟨⟨insurance_view_zero insTrace zero, endpoint,
      insPoolTrace_positive insTrace positive, bufferPositive2⟩, insTrace, bufferTrace, fun _ => fair, ?_⟩
    intro increase
    have front := congrArg (fun p : Nat × Nat × Nat × Bool => p.2.1) insurance
    change (acctMktInsFronted b.market).toNat = (acctMktInsFronted a.market).toNat at front
    omega

/-- Compiled interleavings refine both exact accounting traces for arbitrary existing positive shares.
Every logged endpoint retains zero resolved fronting and exact buffer cash.
Each non-charge edge preserves buffer NAV, while cumulative charges telescope exactly. -/
theorem compiled_core_and_pool_trace_nav
    {w : TypedWorld} {key insPool bufPool : Pubkey} {cap : Nat} {a b : PoolNavState}
    {log : List (PoolNavState × PoolNavState)}
    (trace : CompiledCorePoolTrace w key insPool bufPool cap a log b)
    (zero : ResolvedFrontedZero a.market)
    (cash : a.buffer.cash = (acctMktBuffer a.market).toNat)
    (positive : 0 < a.insuranceShares) (bufferPositive : 0 < a.buffer.totalShares) :
    InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧ b.Good ∧
      (∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2) ∧
      (acctMktStatus a.market ≠ STATUS_RESOLVED → acctMktStatus b.market ≠ STATUS_RESOLVED →
        ((acctMktInsurance a.market).toNat + (acctMktInsFronted a.market).toNat) * b.insuranceShares ≤
          ((acctMktInsurance b.market).toNat + (acctMktInsFronted b.market).toNat) * a.insuranceShares) ∧
      a.buffer.cash + (b.buffer.cumIn - a.buffer.cumIn) =
        b.buffer.cash + (b.buffer.cumOut - a.buffer.cumOut) +
          (b.buffer.cumCharged - a.buffer.cumCharged) := by
  have initial : a.Good := ⟨zero, cash, positive, bufferPositive⟩
  have composition : InsPoolTrace cap a.insurance b.insurance ∧ BufferTrace a.buffer b.buffer ∧
      b.Good ∧ ∀ edge ∈ log, edge.1.Good ∧ edge.2.Good ∧ PoolNavEdgeFacts cap edge.1 edge.2 := by
    induction trace with
    | refl => exact ⟨.refl _, .refl _, initial, by simp⟩
    | @snoc mid last log trace step ih =>
      obtain ⟨ins, buf, good, edges⟩ := ih
      obtain ⟨lastGood, facts⟩ := compiledCorePoolStep_facts step good
      refine ⟨ins.trans facts.1, bufferTrace_trans buf facts.2.1, lastGood, ?_⟩
      intro edge member
      rcases List.mem_append.mp member with old | new
      · exact edges edge old
      · have equal : edge = (mid, last) := List.mem_singleton.mp new
        subst edge
        exact ⟨good, lastGood, facts⟩
  obtain ⟨ins, buf, good, edges⟩ := composition
  refine ⟨ins, buf, good, edges, ?_, bufferTrace_cash_conservation buf⟩
  intro active1 active2
  have insurance : InsPoolTrace cap
      ((acctMktInsurance a.market).toNat, (acctMktInsFronted a.market).toNat, a.insuranceShares, false)
      ((acctMktInsurance b.market).toNat, (acctMktInsFronted b.market).toNat, b.insuranceShares, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false active1, decide_eq_false active2] using ins
  exact (insPoolTrace_nav_nondecreasing positive insurance).2 rfl

/-- The compiled insurance withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_insurance_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 0 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    exact facts.2.2.2.2.2.2.2.2.2.1

/-- The compiled buffer withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_buffer_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreBufWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨payout, facts⟩ := ref own len magic mktId layout link contract
    exact facts.2.2.2.2.2.2.2.2.2.1

private def positivePoolMarket : ChainAcct :=
  ⟨Pubkey.zero, concreteTypedWorld.progId, 0,
    mkMktBytes fun | 184 => 100 | 368 => 1 | 400 => 7 | 408 => 2 | _ => 0, false⟩

/-- A concrete live market starts both kinds with 100 existing shares and exact buffer cash seven.
This instantiates the trace theorem at its reflexive base, without a zero-share genesis premise. -/
theorem compiled_core_and_pool_trace_nav_positive_witness :
    ∃ a : PoolNavState, isLiveMktAcct concreteTypedWorld.progId a.market ∧
      a.insuranceShares = 100 ∧ a.buffer.totalShares = 100 ∧ a.buffer.cash = 7 ∧
      0 < a.insuranceShares ∧ 0 < a.buffer.totalShares ∧
      acctMktInsuranceAuth a.market ≠ Pubkey.zero ∧ acctMktBufferAuth a.market ≠ Pubkey.zero ∧
      CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
        (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a ∧
      InsPoolTrace 5000 a.insurance a.insurance ∧ BufferTrace a.buffer a.buffer ∧ a.Good := by
  let a : PoolNavState := ⟨positivePoolMarket, 100, ⟨7, 100, 0, 0, 0⟩⟩
  have live : isLiveMktAcct concreteTypedWorld.progId a.market := by
    unfold isLiveMktAcct
    decide +kernel
  have zero : ResolvedFrontedZero a.market := resolvedFrontedZero_of_active (by decide +kernel)
  have cash : a.buffer.cash = (acctMktBuffer a.market).toNat := by decide +kernel
  have trace : CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
      (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a :=
    .refl a
  have result := compiled_core_and_pool_trace_nav trace zero cash (by decide) (by decide)
  exact ⟨a, live, rfl, rfl, rfl, by decide, by decide, by decide +kernel, by decide +kernel,
    trace, result.1, result.2.1, result.2.2.1⟩

end Percolator.Verify.TypedCorePoolNavComplete

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCorePoolNavComplete."
