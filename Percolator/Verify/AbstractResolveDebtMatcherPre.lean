import Percolator.Verify.AbstractResolveDebtMatcherLoop
import Percolator.Verify.AbstractExactCoreSpecMatcherHandler
import LeanSVM.Verify.Hygiene

/-!
# Op 23 (`tradeWithMatcher`): prefix facts for `DebtChainInv`, from the handler factorization (Issue #171)

`Op23DebtPre` is the record consumed by the Op 23 debt proof (same fields as in the former
`AbstractResolveDebtT4A`). `op23_debt_prefix` builds it by projection from the one-time factorization
`AbstractExactCoreSpecMatcherHandler.handleTradeWithMatcher_split`. The handler is not stepped here.
-/

namespace Percolator.Verify.AbstractResolveDebtMatcherPre

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame CpiInvokeAuto Classical
open AbstractResolveDebtBase AbstractExactCoreSpecMatcherHandler

/-- The prefix facts of a successful Op 23 run used by the debt proof: offer count, owned accounts,
    matcher-context facts, stack layout, settle-context contents and the settle-loop run. -/
structure Op23DebtPre {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (sPost : SvmState) where
  k8 : UInt8
  hk8 : k8.toUInt64.toNat ≤ 8
  hK8Ix : k8.toUInt64.toNat = min (if 2 ≤ ix.size then (byteArrayRead ix 1).toNat else 0) MAX_LEGS.toNat
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  mktArr : Ptr
  ctxBuf : Ptr
  argsBuf : Ptr
  afterCpi : SvmState
  settlePre : SvmState
  dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkts : ∀ j (hj : j < k8.toUInt64.toNat), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hNd5 : b.nonDup ⟨5, by omega⟩ = true
  hOwn5Ne : (b.acct ⟨5, by omega⟩).owner ≠ w.progId
  h5Ge : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat
  h5NW : (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size
  hWr5 : metaIsWritable metas (b.key ⟨5, by omega⟩) = true
  hMag : afterCpi.readU32 (b.dataPtr 5 + 0) = MAGIC_MRET
  hArgsCtx : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSettleSpLo : 8 * 3368 + 2300 ≤ settlePre.stackSp.toNat
  hSettleSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False)
  hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5])
  hSettleMktArr : ∀ j, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)
  hTail : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf 0 settlePre = .ok () sPost

/-- The Op 23 prefix record, by projection from the one-time handler factorization. -/
theorem op23_debt_prefix (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) : Nonempty (Op23DebtPre (w := w) (fullBundle hB w.progId) sPost) := by
  obtain ⟨p⟩ := handleTradeWithMatcher_split w hB hPol hRun
  exact ⟨⟨p.k8, p.hk8, p.hK8Ix, p.hMLen, p.mktArr, p.ctxBuf, p.argsBuf, p.afterCpi, p.settlePre, p.dex, p.taker,
    p.lp, p.mkts, p.hNd5, p.hOwn5Ne, p.h5Ge, p.h5NW, p.hMcSz, p.hWr5, p.hMag, p.hArgsCtx, p.hCtxMkt, p.hMktHi,
    p.hSettleSpLo, p.hSettleSpHi, p.hSettleC1, p.hSettleC3, p.hSettleC4, p.hSettleStack, p.hSettleMemPre,
    p.hSettleMktArr, p.hTail⟩⟩

end Percolator.Verify.AbstractResolveDebtMatcherPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherPre."
