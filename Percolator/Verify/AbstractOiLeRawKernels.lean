import Percolator.Verify.AbstractOiLeRawIdK
import Percolator.Verify.AbstractOiLeRawCreate
import Percolator.Verify.AbstractCoreTxWireTrace
import Percolator.Verify.AbstractExactCoreSpecLiqClose
import Percolator.Verify.AbstractExactCoreSpecLiqClear
import Percolator.Verify.AbstractExactCoreSpecLiqInv
import Percolator.Verify.AbstractPoolBucketTrace
import Percolator.Verify.AbstractOiLeRawIdK
import Percolator.Verify.AbstractResolveDebtBase
import LeanSVM.Verify.Hygiene

/-!
# `OiLeRawMkt` across the Core kernels: the `MktLaw` instance

`oiLaw : MktLaw OiLeRawMkt` discharges every obligation of the `AbstractCoreTxWire*` keystone from
the exact record-level specs (`AbstractExactCoreSpecLiq*`, `AbstractExactCoreSpecTrade*`), the
`QOiRaw` region frame, and `create_oi_zero`.
-/

namespace Percolator.Verify.AbstractOiLeRawKernels

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire1 AbstractTradeWire3 AbstractMarketSumsTransport
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawIdK AbstractExactCoreSpecTradeUse
open AbstractExactCoreSpecLiqClose AbstractExactCoreSpecLiqInv AbstractCoreTxWireBase AbstractCoreTxWireLaw
open AbstractExactCoreSpecLiqClear (clearTail_exact mode0Phase_exact)
open AbstractExactCoreSpecLiqResolve (claimTail_exact)

variable {d m p q : Ptr} {s s' t : SvmState} {Q : PBQuad} {b : Bool}

/-- Kernel preservation of `OiLeRawMkt` across `closeSingleLegSide` (both active and wind-down). -/
theorem closeSingleLegSide_preserves_oiLeRaw (pf : PFrame d m p) (long : Bool) (raw : UInt64) (wd : Bool)
    (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t)
    (pre : OiLeRawMkt (Market.read s m)) : OiLeRawMkt (Market.read t m) := by
  obtain ⟨c, hsub, hcap, hred, -⟩ :=
    closeSingleLegSide_exact (pf.leg (i := 0) (by decide)) long wd raw Ctx.init room h
  rw [c.rm]
  exact closeM_oiLeRawMkt long wd _ raw pre ⟨hsub, hcap, hred⟩

/-- `OiLeRawMkt` satisfies every obligation of the transaction-wiring keystone. -/
theorem oiLaw : MktLaw OiLeRawMkt where
  create := AbstractOiLeRawCreate.create_oi_zero
  oracle rules h := by
    have hF := congrArg (fun M : Market => (M.oiLong, M.oiShort, M.rawBasisLong, M.rawBasisShort))
      rules.2.2.2.2.2.2.2.2.2.2
    simp only [Prod.mk.injEq] at hF
    exact OiRawEq.toOiLeRaw hF h
  windDown h := h
  resolve h := h
  sweep pf run h := (sweep_oiRaw pf run).toOiLeRaw h
  depIns _ h := h
  wdIns _ h := h
  depBuf _ h := h
  wdBuf _ h := h
  reward _ h := h
  settle pf hi room run h := ((settle_oiRaw pf hi room run).toEq pf.vm).toOiLeRaw h
  credit pf hi room run h := (((credit_oiRaw_idk pf hi).run (fun _ => room) run).2.toEq pf.vm).toOiLeRaw h
  debit pf hi room run h := (((debit_oiRaw_idk pf hi).run (fun _ => room) run).2.toEq pf.vm).toOiLeRaw h
  clear pf hi room run pre := by
    obtain ⟨post, ok, -⟩ := clearTail_exact pf hi _ _ _ _ Ctx.init room run
    rw [post.rm]
    exact clearM_oiLeRawMkt _ _ _ _ pre ok
  claim pf hi room run pre := by
    obtain ⟨post, -⟩ := claimTail_exact pf hi Ctx.init room run
    exact (congrArg OiLeRawMkt post.rm).mpr (claim_oiLeRawMkt _ _ _ pre)
  mode0 pf hi room run pre := by
    obtain ⟨post, ok, -⟩ := mode0Phase_exact pf hi _ _ _ Ctx.init room run
    rw [post.rm]
    exact mode0_oiLeRawMkt _ _ _ _ pre ok
  tradeOpen qf room m0 h _ := tradeCore_open_oiLeRaw qf room m0 h
  tradeClose qf room m1 h _ := tradeCore_close_oiLeRaw qf room m1 h
  tradeHandoff qf room m23 h := tradeCore_handoff_oiLeRaw qf room m23 h

end Percolator.Verify.AbstractOiLeRawKernels

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOiLeRawKernels."
