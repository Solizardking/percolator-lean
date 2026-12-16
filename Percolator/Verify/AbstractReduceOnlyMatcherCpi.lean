import Percolator.Verify.AbstractReduceOnlyMatcherFront

/-! Compiled Op 23 offer decoding, CPI syscall execution, and writable-window agreement. -/

namespace Percolator.Verify.AbstractReduceOnlyMatcherCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI Percolator Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractReduceOnlyMultiFresh

structure MatcherOffer where
  k : UInt64
  ixPtr : Ptr
  mktArr : Ptr
  mcData : Ptr
  argsBuf : Ptr
  mkt : AccountView
  mode : UInt8
  takerIsLong : UInt8
  maxQty : UInt64
  limitPrice : UInt64
def matcherOfferRead (ctx : Ptr) (i : UInt64) : SolanaM MatcherOffer := do
  let k ← loadU64 ctx 24
  let ixPtr ← loadU64 ctx 0
  let mktArr ← loadU64 ctx 8
  let mcData ← loadU64 ctx 16
  let argsBuf ← loadU64 ctx 32
  let mkt ← loadU64 mktArr (i * 8)
  let ixOff := 2 + i * 18
  let mode ← loadU8 ixPtr ixOff
  let takerIsLong ← loadU8 ixPtr (ixOff + 1)
  let maxQty ← loadU64 ixPtr (ixOff + 2)
  let limitPrice ← loadU64 ixPtr (ixOff + 10)
  pure ⟨k, ixPtr, mktArr, mcData, argsBuf, mkt, mode, takerIsLong, maxQty, limitPrice⟩
def matcherOfferWrite (o : MatcherOffer) (px fq : UInt64) : SolanaM Unit := do
  storeU64 o.argsBuf 0 (AccountView.keyPtr o.mkt)
  storeU64 o.argsBuf 8 o.mode.toUInt64
  storeU8 o.argsBuf 9 (if o.limitPrice != 0 then 1 else 0)
  storeU64 o.argsBuf 16 fq
  storeU64 o.argsBuf 24 px
def matcherInvocation (s : SvmState) (wire : Ptr × Ptr × UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem wire.1 wire.2.1 wire.2.2 0 0 s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
structure MatcherCpiReady (s : SvmState) (wire : Ptr × Ptr × UInt64) (proposal : Ptr → UInt8) : Prop where
  ix : wire.1 ≠ 0
  infos : wire.2.2 = 0 ∨ wire.2.1 ≠ 0
  len : wire.2.2 ≤ 255
  privileges : cpiPrivilegesValid s.mem (matcherInvocation s wire) = true
  accounts : cpiAccountInfosValid (matcherInvocation s wire) = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  committed : cpiModeOf s (matcherInvocation s wire) = .committed →
    cpiCommittedWritebackOk s.mem proposal (matcherInvocation s wire) = true
  lens : cpiDataLensValid s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos = true
  noWrap : s.txDataAllocated ≤ s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos
  budget : s.txDataAllocated +
    cpiTotalDataIncrease s.mem proposal (matcherInvocation s wire) (matcherInvocation s wire).infos ≤ MAX_TX_DATA_ALLOC
theorem matcherCpi_exists {s : SvmState} {wire : Ptr × Ptr × UInt64} {proposal : Ptr → UInt8}
    (ready : MatcherCpiReady s wire proposal) (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal)) :
    ∃ t, sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 t :=
  ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds _ _ _ _ _ s _ proposal ready.ix ready.infos ready.len rfl
    ready.privileges ready.accounts ready.baseline call ready.committed ready.lens ready.noWrap ready.budget⟩
theorem matcherCpi_writeback_agree {s tM sC : SvmState} {wire : Ptr × Ptr × UInt64} {ctx pfl m : Ptr}
    (run : sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0 s = .ok 0 sC)
    (call : s.cpiHandler s.mem (matcherInvocation s wire) = (0, tM.mem))
    (frame : MemStackOr s tM (inSpan ctx AmmOff.size))
    (outside : ∀ x, (inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
        inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) →
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ inSpan ctx AmmOff.size x)
    (window : ∀ off : UInt64, off.toNat < 32 → cpiAddrWritable s.mem tM.mem (matcherInvocation s wire)
      (ctx + off) (cpiModeOf s (matcherInvocation s wire)) = true) : MatcherCoreAgree ctx ctx pfl m tM sC := by
  obtain ⟨_, _, _, proposal, handler, _, _, _, _, writeback, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ s sC run
  have eq := (Prod.mk.inj ((handler : s.cpiHandler s.mem (matcherInvocation s wire) = (0, proposal)).symm.trans
    call)).2
  subst proposal
  have preserved (x : Ptr) (hx : inSpan pfl PflOff.size x ∨ inSpan m MktOff.size x ∨
      inSpan (AccountView.keyPtr (pfl - ABI.accDataOffset)) 32 x) : sC.mem x = tM.mem x := by
    obtain ⟨above, disjoint⟩ := outside x hx
    rw [writeback]
    split
    · rfl
    · exact (frame x (not_or.mpr ⟨Nat.not_lt.mpr above, disjoint⟩)).symm
  exact ⟨fun x hx => preserved x (Or.inl hx), fun x hx => preserved x (Or.inr (Or.inl hx)),
    fun x hx => preserved x (Or.inr (Or.inr hx)),
    fun off hoff => (writeback (ctx + off)).trans (ite_eq_left (window off hoff))⟩
def oracleQuoteResult (quote : SolanaM Unit) (s : SvmState) : UInt64 × (Ptr → UInt8) :=
  match quote s with | .ok () t => (0, t.mem) | .err e _ => (e, s.mem)
def oracleMatcherCpiHandler (quote : SolanaM Unit) (seed : SvmState) (mem : Ptr → UInt8) (_ : CpiInvocation) :
    UInt64 × (Ptr → UInt8) := oracleQuoteResult quote { seed with mem := mem }
theorem matcher_key_preserved {s t : SvmState} {key ctx : Ptr} (valid : SpanValid key 32)
    (mem : MemStackOr s t (inSpan ctx AmmOff.size)) (outside : ∀ x, inSpan key 32 x → ¬ inSpan ctx AmmOff.size x) :
    readPubkey t key = readPubkey s key := by
  simpa only [u64_add_0] using mem.readPubkey_outside valid (off := 0) (by decide)
    fun x hx => outside x (by simpa only [u64_add_0] using hx)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMatcherCpi."

end Percolator.Verify.AbstractReduceOnlyMatcherCpi
