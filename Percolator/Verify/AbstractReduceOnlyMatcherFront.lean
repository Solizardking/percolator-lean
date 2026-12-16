import Percolator.Verify.AbstractReduceOnlyMultiFresh
import LeanSVM.Verify.ConstructiveCpiFwd

/-! Compiled Op 23 front-end marshaling, CPI wire setup, stack setup, and handler factorization. -/

namespace Percolator.Verify.AbstractReduceOnlyMatcherFront

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeWire3

def matcherCpiWire (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) :
    SolanaM (Ptr × Ptr × UInt64) := do
  let nInfos := packedMeta &&& 3
  let reqLen := packedMeta >>> 8
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 88
  writeMeta metas matcherCtx 1 0
  writeAccountInfo infos matcherCtx
  if nInfos >= 2 then
    writeMeta (metas + 16) extraAcc 0 0
    writeAccountInfo (infos + 56) extraAcc
  if nInfos == 3 then
    writeMeta (metas + 32) lpPfl 0 0
    writeAccountInfo (infos + 112) lpPfl
  writeInstruction buf (AccountView.keyPtr matcherProg) metas nInfos reqPtr reqLen
  pure (buf, infos, nInfos)
structure MatcherFront where
  dData : Ptr
  takerData : Ptr
  lpData : Ptr
  mcData : Ptr
  reqSeq : UInt64
  n : UInt64
  k : UInt64
  ixPtr : Ptr
  progId : Ptr
  mktArr : Ptr
  afterMkts : Ptr
  ctxBuf : Ptr
  wire : Ptr × Ptr × UInt64
def matcherFront (input : Ptr) : SolanaM MatcherFront := do
  let (n, _, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
  let k8 ← loadU8 ix.ptr 1
  let k := k8.toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData
  let (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, _, _) ← TradeWithMatcherPrefixAccs.unpack input
  let mkt0 ← AccountView.nextCursor matcherCtx
  requireSigner takerOwner
  requireWritable dex
  requireWritable takerPfl
  requireWritable lpPfl
  requireWritable matcherCtx
  requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let takerData := AccountView.dataPtr takerPfl
  let lpData := AccountView.dataPtr lpPfl
  PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex lpData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch
  SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
  PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
  SolanaM.require (← AccountView.isExecutable matcherProg) PErr.invalidMatcher
  requireKeyNe (AccountView.keyPtr matcherProg) progId PErr.invalidMatcher
  requireKeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) PErr.invalidMatcher
  SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher
  let mcData := AccountView.dataPtr matcherCtx
  let preSeq ← MatcherRetHeader.get_seq mcData
  let reqSeq := preSeq + 1
  let curSlot ← Core.Kernels.getClockSlot
  let mktArr ← stackAlloc 64
  let reqBuf ← stackAlloc 416
  let ctxBuf ← stackAlloc 56
  storeU8 reqBuf 0 2
  storeU8 reqBuf 1 k8
  storeU64 reqBuf 8 (← PortfolioHeader.get_capital lpData)
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 reqSeq
  storeU64 ctxBuf 0 (AccountView.keyPtr dex)
  storeU64 ctxBuf 8 progId
  storeU64 ctxBuf 16 ix.ptr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k
  storeU64 ctxBuf 48 curSlot
  let afterMkts ← _root_.Percolator.Core.TradeAndLiqOps.prepMatcherOffersLoop mkt0 ctxBuf 0
  let reqLen := 32 + k * 48
  let wire ← if n >= 7 + k then do
      SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
      matcherCpiWire matcherProg matcherCtx afterMkts lpPfl reqBuf ((reqLen <<< 8) ||| 3)
    else matcherCpiWire matcherProg matcherCtx 0 0 reqBuf ((reqLen <<< 8) ||| 1)
  pure ⟨dData, takerData, lpData, mcData, reqSeq, n, k, ix.ptr, progId, mktArr, afterMkts, ctxBuf, wire⟩
def matcherBackSetup (f : MatcherFront) : SolanaM Unit := do
  let trailCnt := if f.n > 6 + f.k then f.n - (6 + f.k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 f.progId
  storeU64 freshCtx 8 f.mktArr
  storeU64 freshCtx 16 f.k
  storeU64 freshCtx 24 f.afterMkts
  storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 f.ctxBuf 0 f.ixPtr
  storeU64 f.ctxBuf 8 f.mktArr
  storeU64 f.ctxBuf 16 f.mcData
  storeU64 f.ctxBuf 24 f.k
  storeU64 f.ctxBuf 32 argsBuf
private theorem matcherBackSetup_exec {f : MatcherFront} {s t : SvmState} (room : StackRoom s 80)
    (above : s.stackSp.toNat ≤ f.ctxBuf.toNat) (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (run : matcherBackSetup f s = .ok () t) :
    t.stackSp.toNat ≤ (s.stackSp - 40).toNat ∧ t.readU64 ((s.stackSp - 40 - 40) + 32) = s.stackSp - 40 ∧
    (t.readU64 ((s.stackSp - 40) + 0) = f.progId ∧ t.readU64 ((s.stackSp - 40) + 8) = f.mktArr ∧
      t.readU64 ((s.stackSp - 40) + 16) = f.k ∧ t.readU64 ((s.stackSp - 40) + 24) = f.afterMkts ∧
      t.readU64 ((s.stackSp - 40) + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) ∧
    (s.stackSp.toNat ≤ f.mktArr.toNat → f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat →
      HandlerAuto.MemBelowBoundOr f.mktArr.toNat s t (fun _ => False)) := by
  have ⟨lo, hi⟩ := room
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have sub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by u64_arith
  have sub80 : (s.stackSp - 40 - 40).toNat = s.stackSp.toNat - 80 := by u64_arith
  have addArgs : ((s.stackSp - 40 - 40) + 32).toNat = s.stackSp.toNat - 80 + 32 :=
    (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + 32) sub80)
  have awayCtx (u : SvmState) (offW v a : Ptr) (hw : offW.toNat + 8 ≤ 40) (ha : a.toNat + 8 ≤ s.stackSp.toNat) :
      (u.writeU64 (f.ctxBuf + offW) v).readU64 a = u.readU64 a :=
    have hW := u64_add_toNat_noWrap (a := f.ctxBuf) (b := offW) (by omega)
    readU64_writeU64_disjoint_span u _ a v (by omega) (by omega) (Or.inr (by omega))
  have away5 (u : SvmState) (a : Ptr) (ha : a.toNat + 8 ≤ s.stackSp.toNat) :
      (((((u.writeU64 (f.ctxBuf + 0) f.ixPtr).writeU64 (f.ctxBuf + 8) f.mktArr).writeU64 (f.ctxBuf + 16)
        f.mcData).writeU64 (f.ctxBuf + 24) f.k).writeU64 (f.ctxBuf + 32) (s.stackSp - 40 - 40)).readU64 a =
        u.readU64 a := by rw [awayCtx _ 32 _ a (by decide) ha, awayCtx _ 24 _ a (by decide) ha,
    awayCtx _ 16 _ a (by decide) ha, awayCtx _ 8 _ a (by decide) ha, awayCtx _ 0 _ a (by decide) ha]
  unfold matcherBackSetup at run
  svm_symexec run
  subst_vars
  simp only [writeU64_stackSp, SymExec.withStackSp_stackSp] at hframe halloc_1 ⊢
  refine ⟨by omega, (away5 _ _ (by omega)).trans (SvmState.readU64_writeU64_same _ _ _), ?_, ?_⟩
  · have rdF (u : SvmState) (off : Ptr) (ho : off.toNat + 8 ≤ 40) :
        (((((((SymExec.withStackSp u (s.stackSp - 40 - 40)).writeU64 ((s.stackSp - 40 - 40) + 32)
          (s.stackSp - 40)).writeU64 (f.ctxBuf + 0) f.ixPtr).writeU64 (f.ctxBuf + 8) f.mktArr).writeU64
          (f.ctxBuf + 16) f.mcData).writeU64 (f.ctxBuf + 24) f.k).writeU64 (f.ctxBuf + 32)
            (s.stackSp - 40 - 40)).readU64 ((s.stackSp - 40) + off) = u.readU64 ((s.stackSp - 40) + off) :=
      have hR := u64_add_toNat_noWrap (a := s.stackSp - 40) (b := off) (by omega)
      (away5 _ _ (by omega)).trans (readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)))
    exact ⟨(rdF _ 0 (by decide)).trans (by svm_raw_read), (rdF _ 8 (by decide)).trans (by svm_raw_read),
      (rdF _ 16 (by decide)).trans (by svm_raw_read), (rdF _ 24 (by decide)).trans (by svm_raw_read),
      (rdF _ 32 (by decide)).trans (by svm_raw_read)⟩
  · intro arrayAbove arrayCtx x hx
    refine hframe.mem x fun h => h.elim (fun h => hx (Or.inl (Nat.lt_of_lt_of_le h arrayAbove))) fun h => ?_
    have hMktLt := f.mktArr.toNat_lt
    have hW {a off : Ptr} (ha : a.toNat + 40 ≤ f.mktArr.toNat) (ho : off.toNat + 8 ≤ 40)
        (hw : SymExec.WSpan (a + off) 8 x) : x.toNat < f.mktArr.toNat :=
      have hA := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
      Nat.lt_of_lt_of_le ((SymExec.WSpan.iff_inSpanNat (by omega)).mp hw).2 (by omega)
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals exact hx (Or.inl (hW (by omega) (by decide) h))
theorem matcherBackSetup_fresh {f : MatcherFront} {s t : SvmState} (room : StackRoom s 80)
    (above : s.stackSp.toNat ≤ f.ctxBuf.toNat) (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (run : matcherBackSetup f s = .ok () t) : t.readU64 ((s.stackSp - 40 - 40) + 32) = s.stackSp - 40 :=
  (matcherBackSetup_exec room above ctxHi run).2.1
theorem matcherBackSetup_initialized {f : MatcherFront} {s t : SvmState} (room : StackRoom s 80)
    (above : s.stackSp.toNat ≤ f.ctxBuf.toNat) (ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64)
    (arrayAbove : s.stackSp.toNat ≤ f.mktArr.toNat) (arrayCtx : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat)
    (run : matcherBackSetup f s = .ok () t) : t.stackSp.toNat ≤ (s.stackSp - 40).toNat ∧
      HandlerAuto.MemBelowBoundOr f.mktArr.toNat s t (fun _ => False) ∧ (t.readU64 ((s.stackSp - 40) + 0) = f.progId ∧
      t.readU64 ((s.stackSp - 40) + 8) = f.mktArr ∧ t.readU64 ((s.stackSp - 40) + 16) = f.k ∧
      t.readU64 ((s.stackSp - 40) + 24) = f.afterMkts ∧
      t.readU64 ((s.stackSp - 40) + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) :=
  ⟨(matcherBackSetup_exec room above ctxHi run).1, (matcherBackSetup_exec room above ctxHi run).2.2.2 arrayAbove
    arrayCtx, (matcherBackSetup_exec room above ctxHi run).2.2.1⟩
private theorem cpiCallMatcher_factor (program context extra lp req : Ptr) (packed : UInt64) :
    cpiCallMatcher program context extra lp req packed = (do
      let wire ← matcherCpiWire program context extra lp req packed
      let rc ← sysInvokeSignedC wire.1 wire.2.1 wire.2.2 0 0
      SolanaM.require (rc == 0) rc) := by
  simp only [cpiCallMatcher, matcherCpiWire, bind_assoc, TypedLiqPhases.ite_bind_solana, pure_bind]
theorem handleTradeWithMatcher_factor (input : Ptr) :
    handleTradeWithMatcher input = (do
      let f ← matcherFront input
      let rc ← sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      SolanaM.require (rc == 0) rc
      validateMatcherHeader f.mcData f.reqSeq
      matcherBackSetup f
      settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0) := by
  simp only [matcherFront, bind_assoc]
  unfold handleTradeWithMatcher
  simp only [cpiCallMatcher_factor, matcherBackSetup, bind_assoc, pure_bind, TypedLiqPhases.ite_bind_solana]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMatcherFront."

end Percolator.Verify.AbstractReduceOnlyMatcherFront
