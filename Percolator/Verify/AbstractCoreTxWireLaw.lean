import Percolator.Verify.AbstractCoreTxWireBase
import Percolator.Verify.TypedPoolBucketTransport
import Percolator.Verify.TypedPoolBucketTradeRules
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractExactCoreSpecLiqResolve
import LeanSVM.Verify.Hygiene

/-!
# `MktLaw P`: the kernel-level obligations of a per-market predicate

`MktLaw P` lists, in the exact shape each fact is consumed by the transaction wiring, every place
where a live Core op rewrites a market: one record-level law per lifecycle / vault update and one
run-level law per market-writing kernel. `AbstractCoreTxWire*` proves once that any `P` with a
`MktLaw` is preserved by all 21 live ops and along every vault-scoped Agave trace, so a downstream
tower supplies only these fields (pure record algebra plus the exact kernel specs).
-/

namespace Percolator.Verify.AbstractCoreTxWireLaw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TypedChainComposition TypedTradeWire1
open TypedTradeWire3 TypedLiqPhases AgaveAuto Percolator.TypedAccounts
open AbstractExactCoreSpecLiqResolve (claimTail)

/-- Everything the transaction wiring needs to know about a per-market predicate `P`. -/
structure MktLaw (P : Market → Prop) : Prop where
  /-- `createMarket` leaves the fresh market inside `P`. -/
  create : ∀ {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    {t : SvmState}, AgaveTxBounds c metas signers ix →
    Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t →
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, P (Market.read t b.mktData)
  /-- `updateOracle`: the exact oracle rules. -/
  oracle : ∀ {s : SvmState} {ix : LeanSVM.ByteSlice} {pre post : Market},
    TypedCoreExactRules.OracleRules s ix pre post → P pre → P post
  /-- `startWindDown`: the status flip. -/
  windDown : ∀ {M : Market}, P M → P { M with status := STATUS_WINDDOWN }
  /-- `resolveMarket`: the resolution record written before the dust sweep. -/
  resolve : ∀ {M : Market}, P M → P { M with
    status := STATUS_RESOLVED, insFronted := 0
    resolvedNum := min M.realizedPool M.totalPosPnl, resolvedDen := M.totalPosPnl }
  /-- `sweepResolvedDust`. -/
  sweep : ∀ {d m p : Ptr} {s t : SvmState}, PFrame d m p → sweepResolvedDust d m s = .ok () t →
    P (Market.read s m) → P (Market.read t m)
  /-- Insurance deposit. -/
  depIns : ∀ {M : Market} (a : UInt64), P M → P { M with insurance := M.insurance + a }
  /-- Insurance withdrawal. -/
  wdIns : ∀ {M : Market} (a : UInt64), P M → P { M with insurance := M.insurance - a }
  /-- Buffer deposit. -/
  depBuf : ∀ {M : Market} (a : UInt64), P M → P { M with buffer := M.buffer + a }
  /-- Buffer withdrawal. -/
  wdBuf : ∀ {M : Market} (a : UInt64), P M → P { M with buffer := M.buffer - a }
  /-- Reward claim. -/
  reward : ∀ {M : Market} (a : UInt64), P M → P { M with rewardAccrued := M.rewardAccrued - a }
  /-- `settleAndRefreshLeg`. -/
  settle : ∀ {d m p i cur rr : UInt64} {ab : Bool} {s t : SvmState}, PFrame d m p → i.toNat < 8 →
    StackRoom s 56 → settleAndRefreshLeg d m p i cur ab s = .ok rr t →
    P (Market.read s m) → P (Market.read t m)
  /-- `creditLegRaw`. -/
  credit : ∀ {d m p i raw cur : UInt64} {side : UInt8} {s t : SvmState}, PFrame d m p → i.toNat < 8 →
    StackRoom s 40 → creditLegRaw m p i side raw cur s = .ok () t →
    P (Market.read s m) → P (Market.read t m)
  /-- `debitLegRaw`. -/
  debit : ∀ {d m p i raw cur : UInt64} {s t : SvmState}, PFrame d m p → i.toNat < 8 →
    StackRoom s 40 → debitLegRaw m p i raw cur s = .ok () t →
    P (Market.read s m) → P (Market.read t m)
  /-- The `clearDeadLeg` tail (`o13Rest`, i.e. `clearTail`). -/
  clear : ∀ {d m p i slot raw : UInt64} {side : UInt8} {wd : Bool} {s t : SvmState}, PFrame d m p →
    i.toNat < 8 → StackRoom s 56 → o13Rest m p i slot raw side wd s = .ok () t →
    P (Market.read s m) → P (Market.read t m)
  /-- The `claimResolved` tail. -/
  claim : ∀ {d m p i : UInt64} {s t : SvmState}, PFrame d m p → i.toNat < 8 → StackRoom s 8 →
    claimTail d m p i s = .ok () t → P (Market.read s m) → P (Market.read t m)
  /-- Liquidation mode 0. -/
  mode0 : ∀ {d m p i raw cur : UInt64} {side : UInt8} {s t : SvmState}, PFrame d m p → i.toNat < 8 →
    StackRoom s 128 → mode0Phase m p i side raw cur s = .ok () t →
    P (Market.read s m) → P (Market.read t m)
  /-- `tradeCore` mode 0 (open). -/
  tradeOpen : ∀ {d m pL pS args : Ptr} {s s' : SvmState}, QuadFrame d m pL pS → StackRoom s 1056 →
    s.readU8 (args + TradeArgs.modeOff) = 0 → tradeCore d m pL pS args s = .ok () s' →
    P (Market.read s m) → P (Market.read s' m)
  /-- `tradeCore` mode 1 (bilateral close). -/
  tradeClose : ∀ {d m pL pS args : Ptr} {s s' : SvmState}, QuadFrame d m pL pS → StackRoom s 1056 →
    s.readU8 (args + TradeArgs.modeOff) = 1 → tradeCore d m pL pS args s = .ok () s' →
    P (Market.read s m) → P (Market.read s' m)
  /-- `tradeCore` modes 2 / 3 (hand-off). -/
  tradeHandoff : ∀ {d m pL pS args : Ptr} {s s' : SvmState}, QuadFrame d m pL pS → StackRoom s 1056 →
    s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3 →
    tradeCore d m pL pS args s = .ok () s' → P (Market.read s m) → P (Market.read s' m)

/-- All four `tradeCore` modes at once. -/
theorem MktLaw.tradeCore {P : Market → Prop} (law : MktLaw P) {d m pL pS args : Ptr} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 1056)
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0 ∨ s.readU8 (args + TradeArgs.modeOff) = 1 ∨
      s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m pL pS args s = .ok () s') (pre : P (Market.read s m)) : P (Market.read s' m) := by
  rcases mode with m0 | m1 | m23
  · exact law.tradeOpen qf room m0 h pre
  · exact law.tradeClose qf room m1 h pre
  · exact law.tradeHandoff qf room m23 h pre

end Percolator.Verify.AbstractCoreTxWireLaw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireLaw."
