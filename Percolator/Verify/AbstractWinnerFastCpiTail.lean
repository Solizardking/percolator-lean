import Percolator.Verify.AbstractWinnerFastCpi
import Percolator.Verify.AbstractOp23LpGrowMatcher
import LeanSVM.Verify.Hygiene

/-!
Symbolic post-CPI tail bridge (`fastPostCpi_tail`) lifting `fastFront_marshal_sysInvoke` and
5 `tAmm` `AmmOff` readbacks through `matcherBackSetup`, `matcherOfferRead`, and
`matcherOfferWrite` with zero kernel execution of `sC` (Issues #172 & #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFastCpiTail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractOp23SettledOracleAmmHyps Percolator.Verify.AbstractOp23LpGrowMatcher
open Percolator.Verify.AbstractWinnerFrontedHarness
open Percolator.Verify.AbstractWinnerFastCpiBase Percolator.Verify.AbstractWinnerFastCpi

theorem fastMcRead32 {sC tAmm : SvmState}
    (hCMc : ∀ k : Nat, k < 1856 →
      sC.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k) = tAmm.mem (ACC_MEM_LO + 96 + UInt64.ofNat k))
    (off : UInt64) (ho : off.toNat + 4 ≤ 1856) :
    sC.readU32 (ACC_MEM_LO + 53864 + off) = tAmm.readU32 (ACC_MEM_LO + 96 + off) := by
  have hB (j : Nat) (hj : j < 4) :
      sC.mem (ACC_MEM_LO + 53864 + off + UInt64.ofNat j) =
      tAmm.mem (ACC_MEM_LO + 96 + off + UInt64.ofNat j) := by
    have hA (base : Ptr) : base + off + UInt64.ofNat j = base + UInt64.ofNat (off.toNat + j) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [hA, hA]
    exact hCMc (off.toNat + j) (by omega)
  unfold SvmState.readU32
  have h0 := hB 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
  rw [h0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, hB 1 (by decide),
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, hB 2 (by decide),
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, hB 3 (by decide)]

theorem fastMcRead64 {sC tAmm : SvmState}
    (hCMc : ∀ k : Nat, k < 1856 →
      sC.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k) = tAmm.mem (ACC_MEM_LO + 96 + UInt64.ofNat k))
    (off : UInt64) (ho : off.toNat + 8 ≤ 1856) :
    sC.readU64 (ACC_MEM_LO + 53864 + off) = tAmm.readU64 (ACC_MEM_LO + 96 + off) := by
  unfold SvmState.readU64
  have h4n : (4 : UInt64).toNat = 4 := rfl
  have hNw1 : (ACC_MEM_LO + 53864).toNat + (off.toNat + 4) < 2 ^ 64 := by
    have : (ACC_MEM_LO + 53864).toNat + 1856 < 2 ^ 64 := by decide
    omega
  have hNw2 : (ACC_MEM_LO + 96).toNat + (off.toNat + 4) < 2 ^ 64 := by
    have : (ACC_MEM_LO + 96).toNat + 1856 < 2 ^ 64 := by decide
    omega
  have h4 : (off + 4).toNat + 4 ≤ 1856 := by
    rw [u64_add_toNat_noWrap (by omega), h4n]
    exact ho
  have r0 := fastMcRead32 hCMc off (by omega)
  have r4 := fastMcRead32 hCMc (off + 4) h4
  rw [← u64_add_assoc (ACC_MEM_LO + 53864) off 4, ← u64_add_assoc (ACC_MEM_LO + 96) off 4] at r4
  rw [r0, r4]

private theorem backSetup_spec (f : MatcherFront) (sC : SvmState)
    (hSp : sC.stackSp = 12884901056) (hSlot : sC.slot = 100) (hCtx : f.ctxBuf = 12884901312) :
    ∃ sL, matcherBackSetup f sC = .ok () sL ∧ sL.stackSp = 12884900976 ∧ sL.slot = 100 ∧
      sL.readU64 (f.ctxBuf + 0) = f.ixPtr ∧ sL.readU64 (f.ctxBuf + 8) = f.mktArr ∧
      sL.readU64 (f.ctxBuf + 16) = f.mcData ∧ sL.readU64 (f.ctxBuf + 24) = f.k ∧
      sL.readU64 (f.ctxBuf + 32) = 12884900976 := by
  unfold matcherBackSetup stackAlloc rawStackAlloc storeU64 rawStoreU64
  simp only [Bind.bind, SolanaM.bind, hSp, writeU64_stackSp, writeU64_slot, hSlot, hCtx,
    show (((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8) : UInt64) = 40 from rfl,
    show (12884901056 - 40 : UInt64) = 12884901016 from rfl,
    show (12884901016 - 40 : UInt64) = 12884900976 from rfl]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_raw_read

private theorem setup_mem_agree {s0 sM sC sL : SvmState} {f : MatcherFront}
    (hMemAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s0.mem x)
    (hSpC : sC.stackSp = 12884901056) (hCtx : f.ctxBuf = 12884901312)
    (hMktArr : f.mktArr = 12884901784)
    (hSetup : matcherBackSetup f sC = .ok () sL)
    (hCOut : ∀ x, ¬ inSpanNat (ACC_MEM_LO + 53864) 1856 x → sC.mem x = sM.mem x) :
    (∀ x, (ACC_MEM_LO + 55720).toNat ≤ x.toNat → sL.mem x = sM.mem x) ∧
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat (ACC_MEM_LO + 53864) 1856 x →
      sL.mem x = s0.mem x) ∧
    sL.readU64 f.mktArr = sM.readU64 f.mktArr ∧
    sL.readU64 (12884900976 + 32) = 12884901016 ∧
    (sL.readU64 (12884901016 + 0) = f.progId ∧ sL.readU64 (12884901016 + 8) = f.mktArr ∧
     sL.readU64 (12884901016 + 16) = f.k ∧ sL.readU64 (12884901016 + 24) = f.afterMkts ∧
     sL.readU64 (12884901016 + 32) = (if f.n > 6 + f.k then f.n - (6 + f.k) else 0)) := by
  have hRm1 : 80 ≤ sC.stackSp.toNat := by
    rw [hSpC]
    decide
  have hRm2 : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpC]
    decide
  have hAbv : sC.stackSp.toNat ≤ f.ctxBuf.toNat := by
    rw [hSpC, hCtx]
    decide
  have hCtxHi : f.ctxBuf.toNat + 40 ≤ 2 ^ 64 := by
    rw [hCtx]
    decide
  have hMA : sC.stackSp.toNat ≤ f.mktArr.toNat := by
    rw [hSpC, hMktArr]
    decide
  have hMC : f.ctxBuf.toNat + 40 ≤ f.mktArr.toNat := by
    rw [hCtx, hMktArr]
    decide
  have hInit := matcherBackSetup_initialized ⟨hRm1, hRm2⟩ hAbv hCtxHi hMA hMC hSetup
  have hFr := matcherBackSetup_fresh ⟨hRm1, hRm2⟩ hAbv (Nat.le_trans hCtxHi (by decide)) hSetup
  rw [hSpC, show (12884901056 - 40 : UInt64) = 12884901016 from rfl] at hFr hInit
  rw [show (12884901016 - 40 : UInt64) = 12884900976 from rfl] at hFr
  have hAboveMkt (x : Ptr) (hx : f.mktArr.toNat ≤ x.toNat) : sL.mem x = sC.mem x :=
    hInit.2.1 x fun h => h.elim (fun hlt => absurd hlt (Nat.not_lt_of_ge hx)) False.elim
  have hM55 : (12884901784 : Ptr).toNat ≤ (ACC_MEM_LO + 55720).toNat := by decide
  have hMHi : (12884901784 : Ptr).toNat ≤ STACK_MEM_HI.toNat := by decide
  have hEnd55 : (ACC_MEM_LO + 53864).toNat + 1856 = (ACC_MEM_LO + 55720).toNat := by decide
  have h55 (x : Ptr) (hx : (ACC_MEM_LO + 55720).toNat ≤ x.toNat) : sL.mem x = sM.mem x :=
    (hAboveMkt x (by
      rw [hMktArr]
      omega)).trans (hCOut x fun hIn => by
      unfold inSpanNat at hIn
      omega)
  have hMkt : sL.readU64 f.mktArr = sM.readU64 f.mktArr := by
    refine (@readU64_eq_of_mem_agree sL sC f.mktArr (by
      rw [hMktArr]
      decide) fun x hx => ?_).trans
      (@readU64_eq_of_mem_agree sC sM f.mktArr (by
        rw [hMktArr]
        decide) fun x hx => ?_)
    · unfold inSpanNat at hx
      exact hAboveMkt x hx.1
    · refine hCOut x fun hIn => ?_
      unfold inSpanNat at hx hIn
      have : (12884901784 : Ptr).toNat + 8 ≤ (ACC_MEM_LO + 53864).toNat := by decide
      rw [hMktArr] at hx
      omega
  refine ⟨h55, fun x hx hn => ?_, hMkt, hFr, hInit.2.2⟩
  exact (hAboveMkt x (by
    rw [hMktArr]
    omega)).trans ((hCOut x hn).trans (hMemAbv x hx))

private theorem offerWrite_spec (o : MatcherOffer) (px fq : UInt64) (sL : SvmState)
    (hLim : o.limitPrice = 0) (hArgs : o.argsBuf = 12884900976)
    (hSp : sL.stackSp = 12884900976) (hSlot : sL.slot = 100) :
    ∃ sK, matcherOfferWrite o px fq sL = .ok () sK ∧
      MemBelowBoundOr 12884901016 sL sK (fun _ => False) ∧
      MemBelowBoundOr STACK_MEM_HI.toNat sL sK (fun _ => False) ∧
      sK.slot = 100 ∧ sK.stackSp = 12884900976 ∧
      sK.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr o.mkt ∧
      sK.readU8 (o.argsBuf + TradeArgs.modeOff) = o.mode ∧
      sK.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = 0 ∧
      sK.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
      sK.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
      sK.readU64 (o.argsBuf + TradeArgs.freshCtxOff) = sL.readU64 (o.argsBuf + TradeArgs.freshCtxOff) := by
  let sK := ((((sL.writeU64 (o.argsBuf + 0) (AccountView.keyPtr o.mkt)).writeU64
    (o.argsBuf + 8) o.mode.toUInt64).writeU8 (o.argsBuf + 9) 0).writeU64
    (o.argsBuf + 16) fq).writeU64 (o.argsBuf + 24) px
  have hWr : matcherOfferWrite o px fq sL = .ok () sK := by
    unfold matcherOfferWrite storeU64 storeU8 rawStoreU64 rawStoreU8
    simp only [hLim, show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, SolanaM.bind]
    rfl
  have hWf := matcherOfferWrite_facts_general (bound := 12884901016)
    (by
      rw [hArgs]
      decide) (by decide) hWr
  have hWHi : MemBelowBoundOr STACK_MEM_HI.toNat sL sK (fun _ => False) := fun x hx =>
    hWf.1 x (fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt (by decide))) Or.inr))
  have hAw : (if o.limitPrice != 0 then (1 : UInt8) else 0) = 0 := by
    simp [hLim]
  exact ⟨sK, hWr, hWf.1, hWHi, hWf.2.2.1.trans hSlot, hWf.2.1.trans hSp,
    hWf.2.2.2.1, hWf.2.2.2.2.1, hWf.2.2.2.2.2.1.trans hAw,
    hWf.2.2.2.2.2.2.1, hWf.2.2.2.2.2.2.2.1, hWf.2.2.2.2.2.2.2.2⟩

theorem fastPostCpi_tail {f : MatcherFront} {s0 sM sC tAmm : SvmState} {mode side : UInt8} {px fq : UInt64}
    (hMemAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s0.mem x)
    (hSpC : sC.stackSp = 12884901056) (hSlotC : sC.slot = 100)
    (hCtx : f.ctxBuf = 12884901312) (hMc : f.mcData = ACC_MEM_LO + 53864) (hK : f.k = 1)
    (hMktArr : f.mktArr = 12884901784) (hMkt0 : sM.readU64 f.mktArr = ACC_MEM_LO + 65968)
    (hIxLo : (ACC_MEM_LO + 55720).toNat ≤ f.ixPtr.toNat) (hIxHi : f.ixPtr.toNat + 20 < 2 ^ 64)
    (hIxM : sM.readU8 (f.ixPtr + 2) = mode) (hIxS : sM.readU8 (f.ixPtr + 3) = side)
    (hIxQ : sM.readU64 (f.ixPtr + 4) = fq) (hIxLm : sM.readU64 (f.ixPtr + 12) = 0)
    (hCOut : ∀ x, ¬ inSpanNat (ACC_MEM_LO + 53864) 1856 x → sC.mem x = sM.mem x)
    (hCMc : ∀ k : Nat, k < 1856 →
      sC.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k) = tAmm.mem (ACC_MEM_LO + 96 + UInt64.ofNat k))
    (hAmmHdr : tAmm.readU32 (ACC_MEM_LO + 96 + AmmOff.magic) = MAGIC_MRET ∧
      tAmm.readU32 (ACC_MEM_LO + 96 + AmmOff.status) = 0 ∧
      tAmm.readU64 (ACC_MEM_LO + 96 + AmmOff.seq) = f.reqSeq ∧
      tAmm.readU64 (ACC_MEM_LO + 96 + AmmOff.quotesBase) = px ∧
      tAmm.readU64 (ACC_MEM_LO + 96 + (AmmOff.quotesBase + 8)) = fq) :
    ∃ sL o sK,
      (sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (ACC_MEM_LO + 96 + AmmOff.magic) ∧
       sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (ACC_MEM_LO + 96 + AmmOff.status) ∧
       sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (ACC_MEM_LO + 96 + AmmOff.seq) ∧
       sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
       sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq) ∧
      matcherBackSetup f sC = .ok () sL ∧
      MemStackOr sC sL (fun _ => False) ∧
      sL.stackSp = 12884900976 ∧ sL.slot = 100 ∧
      matcherOfferRead f.ctxBuf 0 sL = .ok o sL ∧
      o = ⟨1, f.ixPtr, f.mktArr, f.mcData, 12884900976, ACC_MEM_LO + 65968, mode, side, fq, 0⟩ ∧
      matcherOfferWrite o px fq sL = .ok () sK ∧
      MemBelowBoundOr STACK_MEM_HI.toNat sL sK (fun _ => False) ∧
      sK.slot = 100 ∧ sK.stackSp = 12884900976 ∧
      (sK.readU64 (o.argsBuf + TradeArgs.mktKeyOff) = ACC_MEM_LO + 65976 ∧
       sK.readU8 (o.argsBuf + TradeArgs.modeOff) = mode ∧
       sK.readU8 (o.argsBuf + TradeArgs.allowWideCloseOff) = 0 ∧
       sK.readU64 (o.argsBuf + TradeArgs.qtyOff) = fq ∧
       sK.readU64 (o.argsBuf + TradeArgs.execPriceOff) = px ∧
       sK.readU64 (o.argsBuf + TradeArgs.freshCtxOff) = 12884901016) ∧
      (sK.readU64 (12884901016 + 0) = f.progId ∧ sK.readU64 (12884901016 + 8) = f.mktArr ∧
       sK.readU64 (12884901016 + 16) = 1 ∧ sK.readU64 (12884901016 + 24) = f.afterMkts ∧
       sK.readU64 (12884901016 + 32) = (if f.n > 6 + 1 then f.n - (6 + 1) else 0) ∧
       sK.readU64 f.mktArr = ACC_MEM_LO + 65968) ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat (ACC_MEM_LO + 53864) 1856 x →
        sK.mem x = s0.mem x) := by
  have hRet0 := fastMcRead32 hCMc AmmOff.magic (by decide)
  have hRet1 := fastMcRead32 hCMc AmmOff.status (by decide)
  have hRet2 := fastMcRead64 hCMc AmmOff.seq (by decide)
  have hRet3 := fastMcRead64 hCMc AmmOff.quotesBase (by decide)
  have hRet4 := fastMcRead64 hCMc (AmmOff.quotesBase + 8) (by decide)
  rw [← hMc] at hRet0 hRet1 hRet2 hRet3 hRet4
  obtain ⟨sL, hSetup, hSpL, hSlotL, hRdIx, hRdMktArr, hRdMc, hRdK, hRdArgs⟩ :=
    backSetup_spec f sC hSpC hSlotC hCtx
  have hSetupFrame : MemStackOr sC sL (fun _ => False) :=
    frameSetup_aux_gen (by
      rw [hSpC]
      decide) (by
      rw [hSpC]
      decide) (by
      rw [hCtx]
      decide) hSetup
  obtain ⟨h55, hL0, hMktL, hLArgs32, hLF0, hLF8, hLF16, hLF24, hLF32⟩ :=
    setup_mem_agree hMemAbv hSpC hCtx hMktArr hSetup hCOut
  have h2n : (2 : UInt64).toNat = 2 := rfl
  have h3n : (3 : UInt64).toNat = 3 := rfl
  have h4n : (4 : UInt64).toNat = 4 := rfl
  have h12n : (12 : UInt64).toNat = 12 := rfl
  have hIx2 : (f.ixPtr + 2).toNat = f.ixPtr.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have hIx3 : (f.ixPtr + 3).toNat = f.ixPtr.toNat + 3 := u64_add_toNat_noWrap (by omega)
  have hIx4 : (f.ixPtr + 4).toNat = f.ixPtr.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hIx12 : (f.ixPtr + 12).toNat = f.ixPtr.toNat + 12 := u64_add_toNat_noWrap (by omega)
  have hRdIx2 : sL.readU8 (f.ixPtr + 2) = mode := (h55 _ (by omega)).trans hIxM
  have hRdIx3 : sL.readU8 (f.ixPtr + 3) = side := (h55 _ (by omega)).trans hIxS
  have hRdIx4 : sL.readU64 (f.ixPtr + 4) = fq :=
    (readU64_eq_of_mem_agree (by omega) fun x hx => h55 x (by
      unfold inSpanNat at hx
      omega)).trans hIxQ
  have hRdIx12 : sL.readU64 (f.ixPtr + 12) = 0 :=
    (readU64_eq_of_mem_agree (by omega) fun x hx => h55 x (by
      unfold inSpanNat at hx
      omega)).trans hIxLm
  let o : MatcherOffer :=
    ⟨1, f.ixPtr, f.mktArr, f.mcData, 12884900976, ACC_MEM_LO + 65968, mode, side, fq, 0⟩
  have hRead : matcherOfferRead f.ctxBuf 0 sL = .ok o sL := by
    unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      show (0 : UInt64) * 8 = 0 from rfl,
      show (2 : UInt64) + (0 : UInt64) * 18 = 2 from rfl,
      show (2 : UInt64) + 1 = 3 from rfl, show (2 : UInt64) + 2 = 4 from rfl,
      show (2 : UInt64) + 10 = 12 from rfl]
    rw [hRdK, hK, hRdIx, hRdMktArr, hRdMc, hRdArgs]
    simp only [u64_add_0, hMktL.trans hMkt0, hRdIx2, hRdIx3, hRdIx4, hRdIx12]
    rfl
  obtain ⟨sK, hWr, hWrBel, hWrFrame, hSlotK, hSpK, hAk, hAm, hAw, hAq, hAp, hAf⟩ :=
    offerWrite_spec o px fq sL rfl rfl hSpL hSlotL
  have kAbv64 (p : Ptr) (hp : 12884901016 ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64) :
      sK.readU64 p = sL.readU64 p :=
    readU64_eq_of_mem_agree (Nat.le_of_lt hp.2) fun x hx =>
      hWrBel x fun h => h.elim (fun hlt => absurd hlt (Nat.not_lt_of_ge (Nat.le_trans hp.1 hx.1))) False.elim
  refine ⟨sL, o, sK, ⟨hRet0, hRet1, hRet2, hRet3.trans hAmmHdr.2.2.2.1, hRet4.trans hAmmHdr.2.2.2.2⟩,
    hSetup, hSetupFrame, hSpL, hSlotL, hRead, rfl, hWr, hWrFrame, hSlotK, hSpK,
    ⟨hAk, hAm, hAw, hAq, hAp, hAf.trans hLArgs32⟩,
    ⟨(kAbv64 _ ⟨by decide, by decide⟩).trans hLF0, (kAbv64 _ ⟨by decide, by decide⟩).trans hLF8,
     (kAbv64 _ ⟨by decide, by decide⟩).trans (hLF16.trans hK),
     (kAbv64 _ ⟨by decide, by decide⟩).trans hLF24,
     (kAbv64 _ ⟨by decide, by decide⟩).trans (hK ▸ hLF32),
     (kAbv64 f.mktArr ⟨by
        rw [hMktArr]
        decide, by
        rw [hMktArr]
        decide⟩).trans (hMktL.trans hMkt0)⟩, ?_⟩
  intro x hx hn
  have hKeqL : sK.mem x = sL.mem x :=
    hWrFrame x fun h => h.elim (fun hlt => absurd hlt (Nat.not_lt_of_ge hx)) False.elim
  exact hKeqL.trans (hL0 x hx hn)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFastCpiTail."

end Percolator.Verify.AbstractWinnerFastCpiTail
