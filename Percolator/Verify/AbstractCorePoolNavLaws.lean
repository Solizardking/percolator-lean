import Percolator.Verify.AbstractCoreLiveOps
import Percolator.Verify.TypedBufferMintExact
import LeanSVM.Verify.SharePoolAuto
/-!
Compiled tracked-market insurance and buffer laws for all 21 Core LiveOps.
Inductive Core/module interleavings retain existing shares and exact loss accounting.

The fronting-event bound below is unconditional on any pre-state fronting cap.
Insurance NAV is monotone before resolution. Resolution writes off outstanding
fronting, and buffer charges reduce buffer NAV with shares unchanged. These
losses must be accounted for rather than described as NAV-preserving steps.
-/
namespace Percolator.Verify.AbstractCorePoolNav
open LeanSVM LeanSVM.Verify LeanSVM.Input TypedChainComposition AbstractInsuranceSpecs
open TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf
open AbstractCoreLiveRefresh
/-- Active markets satisfy the initial invariant independently of their other fields. -/
theorem resolvedFrontedZero_of_active {m : ChainAcct}
    (active : acctMktStatus m = STATUS_ACTIVE) : ResolvedFrontedZero m :=
  fun resolved => absurd (active.symm.trans resolved) (by decide)
theorem simple_dexMkt_dirty {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {tx : TxSlotBundle c metas sg ix pid n}
    {d m : ChainAcct} {t : SvmState} {i0 i1 : Fin n}
    (h0 : i0.val = 0) (h1 : i1.val = 1)
    (nd0 : tx.nonDup i0 = true) (nd1 : tx.nonDup i1 = true)
    (hd : c.accts (tx.key i0) = some d) (hm : c.accts (tx.key i1) = some m)
    (sd : d.data.size = Dex.size.toNat) (sm : m.data.size = Market.size.toNat)
    (frame : MemStackOr tx.sPre t fun x =>
      inSpan (tx.dataPtr i0.val) Dex.size x ∨ inSpan (tx.dataPtr i1.val) Market.size x) :
    MemStackOr tx.sPre t (tx.inDirtyDataSlots [0, 1]) :=
  frame.weaken fun _ hx => hx.elim
    (TypedSimpleWire.in_slot_dirty nd0 (by simp [h0]) hd sd)
    (TypedSimpleWire.in_slot_dirty nd1 (by simp [h1]) hm sm)
/-- Successful compiled creation establishes the invariant on the newly committed market. -/
theorem compiled_createMarket_resolvedFrontedZero
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m, (commitTx c metas sg post).accts key = some m ∧
      acctMktStatus m = STATUS_ACTIVE ∧ ResolvedFrontedZero m := by
  obtain ⟨t, defaultRun, committed⟩ := TypedSimpleWire.simple_default_run (o := .createMarket) (by simp) run
  obtain ⟨b, d, m, hd, hm, dex, size, -, -, writable, frame, -, -, -, fields⟩ :=
    AbstractSimpleSpecs.createMarket_effect bounds defaultRun
  obtain ⟨created, lookup, -, -, -, read⟩ := Market.readBytes_commitTx b.tx rfl
    (simple_dexMkt_dirty rfl rfl (b.allNonDup 0) (b.allNonDup 1) hd hm dex.2.1 size frame)
    (b.allNonDup 1) hm (size ▸ Nat.le_refl _) writable
  have active : acctMktStatus created = STATUS_ACTIVE :=
    (congrArg Market.status read).trans (congrArg (fun f => f.2.1) fields)
  exact ⟨b.mktKey, created, committed ▸ lookup, active, resolvedFrontedZero_of_active active⟩
def mkMktBytes (f : Nat → UInt8) : ByteArray :=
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
  refine ⟨resolvedFrontingFixture, ?_, ?_, (ins_buf_laws_of_data_eq rfl).1, (ins_buf_laws_of_data_eq rfl).2, ?_⟩
  all_goals first | unfold isLiveMktAcct | unfold MktGlobalInv | unfold ResolvedFrontedZero
  all_goals decide +kernel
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
  rwa [dispatch_eq_route parse length, code, route_liveOp_code]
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
    CoreBufExecution op m1 m2 :=
  ⟨input, pre, post, n, first, market, ix, pid, index,
    dispatch_of_liveOp_handler op parse length code run, parse, code, slot, before, after, bound, account⟩
/-- A net increase in fronting in a settlement shape carries the post-state cap.
There is no hypothesis about the pre-state fronting ratio. -/
theorem insSettleShape_fronting_event_cap {m1 m2 : ChainAcct}
    (shape : InsSettleShape m1 m2)
    (fronting : (acctMktInsFronted m1).toNat < (acctMktInsFronted m2).toNat) :
    (acctMktInsFronted m2).toNat * 10000 ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat := by
  obtain ⟨_, _, -, _, -, -, -, cap⟩ := shape
  exact cap.elim (fun _ => by omega) id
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
        (acctMktMaxFrontBps m1).toNat :=
  insSettleShape_fronting_event_cap (AbstractCoreInsBufLink.compiled_realizeWinnerPnl_insBufShape
    frame pos ret readD readM readH readL room run before after).1 fronting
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
  · have nonresolved : acctMktStatus m2 ≠ STATUS_RESOLVED := fun status => by
      have noFront := resolved status ((Decidable.em (acctMktStatus m1 = STATUS_RESOLVED)).symm.imp_right
        fun oldStatus => congrArg UInt64.toNat (zero oldStatus))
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
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 :=
  ins_buf_laws_of_fields_eq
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
  rcases Nat.le_total b.cash cash with increase | decrease
  · simpa only [bufferLawPost, Nat.sub_eq_zero_of_le increase, Nat.add_zero, Nat.add_sub_cancel' increase]
      using BufferTrace.step (.refl b) (.donate (cash - b.cash))
  · simpa only [bufferLawPost, Nat.sub_eq_zero_of_le decrease, Nat.add_zero,
      Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_sub_self decrease]
      using BufferTrace.step (.refl b) (.charge (b.cash - cash))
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
    BufResolvedSweep m1 m2 :=
  (law live1 live2).2.2.elim (fun signed => (unsigned (authority ▸ signed.2.1)).elim) id
/-- An arbitrary existing buffer state retains its shares and exact endpoint market cash. -/
theorem buffer_law_accounting (b : BufferState) (m2 : ChainAcct) :
    BufferTrace b (bufferLawPost b (acctMktBuffer m2).toNat) ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).cash = (acctMktBuffer m2).toNat ∧
      (bufferLawPost b (acctMktBuffer m2).toNat).totalShares = b.totalShares ∧
      b.cash + ((bufferLawPost b (acctMktBuffer m2).toNat).cumIn - b.cumIn) =
        (acctMktBuffer m2).toNat +
          ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) := by
  refine ⟨bufferLawPost_trace b _, rfl, rfl, ?_⟩
  grind [bufferLawPost]
/-- Existing compiled insurance traces preserve arbitrary positive shares and pre-resolution NAV. -/
theorem combined_insurance_trace_nav
    {pid poolKey : Pubkey} {cap I F S : Nat} {last : Nat × Nat × Nat × Bool}
    (positive : 0 < S)
    (trace : CombinedInsTrace pid poolKey cap (I, F, S, false) last) :
    0 < last.2.2.1 ∧
      (last.2.2.2 = false → (I + F) * last.2.2.1 ≤ (last.1 + last.2.1) * S) :=
  insPoolTrace_nav_nondecreasing positive (combinedInsTrace_refines_insPoolTrace trace (by simp))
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
          (acctMktMaxFrontBps m1).toNat) :=
  ⟨mktInsStepLaw_combinedInsStep S law live1 live2 authority nonzero unsigned,
    core_mktInsStepLaw_refines_insPoolTrace law live1 live2 (authority ▸ nonzero) (authority ▸ unsigned)
      fun resolved => congrArg UInt64.toNat (hResZero resolved),
    resolvedFrontedZero_of_ins_law law live1 live2 hResZero,
    mktInsStepLaw_fronting_event_cap law live1 live2 hResZero⟩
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
        ((bufferLawPost b (acctMktBuffer m2).toNat).cumCharged - b.cumCharged) :=
  let ⟨trace, endpoint, shares, accounting⟩ := buffer_law_accounting b m2
  ⟨trace, shares ▸ positive, endpoint, cash ▸ accounting⟩
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
