import Percolator.Verify.AbstractReduceOnlyMatcherPre

/-! Op 23 post-CPI tail readiness (frames, fresh context, and array words). -/

namespace Percolator.Verify.AbstractReduceOnlyMatcherTail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm
open Percolator.Verify.AbstractReduceOnlyTradeBase AbstractReduceOnlyTradeGates AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlyOffMark AbstractReduceOnlyNettedPrims AbstractReduceOnlyNetted
open Percolator.Verify.AbstractReduceOnlyMatcherFront AbstractReduceOnlyMatcherCpi
open LeanSVM.CPI LeanSVM.Verify.StructFrameAuto
open Percolator.Verify.AbstractReduceOnlyMultiCore AbstractReduceOnlyMatcherPre

structure MatcherTailReady (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  mode : offer.mode = 4
  side : offer.takerIsLong = 1
  context : offer.mcData = f.mcData
  limit : offer.limitPrice = 0
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt) f.lpData f.takerData
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop 616
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64
  loopFrame : ∀ t, tradeNettedCore f.dData (AccountView.dataPtr offer.mkt)
    f.takerData f.lpData offer.argsBuf sCore = .ok () t → t.readU64 (f.ctxBuf + 24) = 1
theorem matcher_pf_preserve {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {slot : UInt64}
    (memD : ∀ x, inSpan d Dex.size x → t.mem x = s.mem x)
    (memM : ∀ x, inSpan m MktOff.size x → t.mem x = s.mem x)
    (memP : ∀ x, inSpan p PflOff.size x → t.mem x = s.mem x)
    (hi : slot.toNat < 8) (c : Ctx s s d m p (legPtrAt p slot) D M H L)
    (find : findLegLoop p M.marketId 0 s = .ok slot s) :
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    Ctx t t d m p (legPtrAt p slot) D M H L ∧
    findLegLoop p M.marketId 0 t = .ok slot t := by
  have legEq (j : UInt64) (hj : j.toNat < 8) :
      Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    Leg.read_eq_of_mem_agree (pf.leg hj).vl (fun x hx => (memP x (legPtrAt_inSpan_pfl pf hj hx)).symm)
  have rdD := Dex.read_eq_of_mem_agree pf.vd (fun x hx => (memD x hx).symm)
  have rdM := Market.read_eq_of_mem_agree pf.vm (fun x hx => (memM x hx).symm)
  have rdH := PortfolioHeader.read_eq_of_mem_agree
    (SpanValid.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat from by decide) pf.vp)
    (fun x hx => (memP x (hdr_pfl hx)).symm)
  exact ⟨legEq, ⟨rdD.trans c.rd, rdM.trans c.rm, rdH.trans c.rh, (legEq _ hi).trans c.rl,
    MemStackOr.refl _ _⟩, findLegLoop_of_mem_agree pf M.marketId 0 memP find⟩
theorem matcher_fresh_and_array_words {mCore freshCtx px fq : Ptr} {sM sC : SvmState}
    {f : MatcherFront} (pf : QuadFrame f.dData mCore f.lpData f.takerData)
    (cRoom : StackRoom sC 80) (spC : sC.stackSp = sM.stackSp) (freshPtr : freshCtx = sM.stackSp - 40)
    (arrayAbove : sM.stackSp.toNat ≤ f.mktArr.toNat) (arraySetupAbove : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat)
    (arrayHi : f.mktArr.toNat + f.k.toNat * 8 ≤ STACK_MEM_HI.toNat)
    (tail : MatcherTailReady f sC px fq)
    (spWrite : tail.sCore.stackSp = tail.sLoop.stackSp)
    (writeBelow : HandlerAuto.MemBelowBoundOr sC.stackSp.toNat tail.sLoop tail.sCore (fun _ => False))
    (cpiArray : ∀ x : Ptr, f.mktArr.toNat ≤ x.toNat → x.toNat < f.mktArr.toNat + f.k.toNat * 8 →
      sC.mem x = sM.mem x) :
    (∀ t, Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData) →
      t.readU64 (freshCtx + 0) = f.progId ∧ t.readU64 (freshCtx + 8) = f.mktArr ∧
      t.readU64 (freshCtx + 16) = f.k ∧ t.readU64 (freshCtx + 24) = f.afterMkts ∧
      t.readU64 (freshCtx + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) ∧
    (∀ t, Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData) →
      ∀ i : Nat, i < f.k.toNat →
        t.readU64 (f.mktArr + UInt64.ofNat (i * 8)) = sM.readU64 (f.mktArr + UInt64.ofNat (i * 8))) := by
  have hi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have r1 := cRoom.1
  have r2 := cRoom.2
  have spCNat : sC.stackSp.toNat = sM.stackSp.toNat := congrArg UInt64.toNat spC
  have sub40 : (sC.stackSp - 40).toNat = sC.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) r1)
  have freshNat : freshCtx.toNat = sC.stackSp.toNat - 40 := freshPtr ▸ spC ▸ sub40
  have leN : (40 : UInt64) ≤ sC.stackSp - 40 := UInt64.le_iff_toNat_le.mpr (by
    change 40 ≤ (sC.stackSp - 40).toNat
    rw [sub40]
    omega)
  have argsNat : tail.offer.argsBuf.toNat = sC.stackSp.toNat - 80 := by
    rw [tail.argsBase, UInt64.toNat_sub_of_le _ _ leN, sub40]
    change sC.stackSp.toNat - 40 - 40 = sC.stackSp.toNat - 80
    omega
  obtain ⟨loopFresh, arraySetup, initialized⟩ := matcherBackSetup_initialized cRoom
    tail.ctxAbove tail.ctxHi (spC ▸ arrayAbove) arraySetupAbove tail.setup
  have freshLe : tail.sCore.stackSp.toNat ≤ freshCtx.toNat := spWrite ▸ freshPtr ▸ spC ▸ loopFresh
  have tightWrite := (matcherOfferWrite_facts tail.limit tail.mode (bound := freshCtx.toNat)
    (by omega) (by omega) tail.write).1
  have cellEq (a : Ptr) (h1 : tail.sCore.stackSp.toNat ≤ a.toNat)
      (h2 : a.toNat + 8 ≤ STACK_MEM_HI.toNat) (t : SvmState)
      (ht : Below tail.sCore t (QuadWall f.dData mCore f.lpData f.takerData)) :
      t.readU64 a = tail.sCore.readU64 a :=
    AbstractLiqMode1ExistsB.cell_eq ht h1 h2 fun _ hx => AbstractLiqMode1ExistsB.stack_not_wall pf hx
  refine ⟨fun t ht => ?_, fun t ht i hi => ?_⟩
  · have eq (off : UInt64) (h : off.toNat + 8 ≤ 40) :
        t.readU64 (freshCtx + off) = tail.sLoop.readU64 (freshCtx + off) := by
      have addr : (freshCtx + off).toNat = freshCtx.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact (cellEq _ (by omega) (by omega) t ht).trans
        (tightWrite.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim)
    rw [eq 0 (by decide), eq 8 (by decide), eq 16 (by decide), eq 24 (by decide), eq 32 (by decide)]
    simpa only [freshPtr, ← spC] using initialized
  · have offNat : (UInt64.ofNat (i * 8)).toNat = i * 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have addr : (f.mktArr + UInt64.ofNat (i * 8)).toNat = f.mktArr.toNat + i * 8 := by
      rw [u64_add_toNat_noWrap (by omega), offNat]
    have spCoreLe : tail.sCore.stackSp.toNat ≤ sC.stackSp.toNat := spWrite ▸ tail.stackLe
    refine (cellEq _ (by omega) (by omega) t ht).trans
      ((writeBelow.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      ((arraySetup.readU64_eq_of_disj (by omega) (by omega) fun _ _ h => h.elim).trans
      (readU64_eq_of_memEqRange (by omega) fun x hx => ?_)))
    simp only [inSpan, UInt64.reduceToNat, addr] at hx
    exact cpiArray x (by omega) (by omega)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMatcherTail."

end Percolator.Verify.AbstractReduceOnlyMatcherTail
