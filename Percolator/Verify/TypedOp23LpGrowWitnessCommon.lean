import Percolator.Verify.TypedOp23LpGrowWitnessFixture

/-!
Shared Solana ABI pointer constants, static-environment frame preservation (`gStaticEnv_pres`),
and single-offer `mode = 4` Op 23 finisher (`gFinishSingleMode4`) for the Issue #157 concrete
kernel-verified witnesses (Cases A, B, and C).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessCommon

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowWitnessFixture

def gPidV : Ptr := 17179967148
def gDDataV : Ptr := 17179869280
def gTakerDataV : Ptr := 17179879752
def gLpDataV : Ptr := 17179901400
def gMcDataV : Ptr := 17179923048
def gCtxBufV : Ptr := 12884901312
def gMktArrV : Ptr := 12884901784
def gIxPtrV : Ptr := 17179967128
def gArgsBufV : Ptr := 12884900976
def gFreshCtxV : Ptr := 12884901016
def gMkt1AccV : AccountView := 17179935152
def gMkt1DataV : Ptr := AccountView.dataPtr gMkt1AccV
def gMkt1KeyV : Ptr := AccountView.keyPtr gMkt1AccV
def gFeedAccV : AccountView := 17179945952
def gMkt2AccV : AccountView := 17179956320
def gMkt2DataV : Ptr := AccountView.dataPtr gMkt2AccV

def gD0Val : Dex :=
  ⟨MAGIC_DEX, 0, 0, 6, 0, gMintKey, gVaultKey, 2, 3, 20000000, 19000000, 0, 50000, 0, 0⟩

def gMkt2Val : Market :=
  ⟨MAGIC_MARKET, 0, 0, 2, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   100000, 100000, 100000, 100000, ADL_ONE, ADL_ONE, K_ZERO, K_ZERO, 0, 0, 2, 500,
   0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gSibVal : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 2, gMkt2Key, 100000, K_ZERO, 0, 5000, 10000, 100, 5000⟩

theorem sv_of_lt {p n : UInt64}
    (h : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n.toNat < 2 ^ 64) : SpanValid p n := h

theorem gQuadFrame_tkLp : QuadFrame gDDataV gMkt1DataV gTakerDataV gLpDataV :=
  ⟨⟨sv_of_lt (by decide), sv_of_lt (by decide), sv_of_lt (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   ⟨sv_of_lt (by decide), sv_of_lt (by decide), sv_of_lt (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   Or.inl (by decide)⟩

theorem gQuadFrame_lpTk : QuadFrame gDDataV gMkt1DataV gLpDataV gTakerDataV :=
  ⟨⟨sv_of_lt (by decide), sv_of_lt (by decide), sv_of_lt (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   ⟨sv_of_lt (by decide), sv_of_lt (by decide), sv_of_lt (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   Or.inr (by decide)⟩

/-- Static environment bytes outside `QuadWall` and above `gArgsBufV`, invariant across Core. -/
def gStaticEnv (s : SvmState) : Prop :=
  s.readU64 (gFreshCtxV + 0) = gPidV ∧
  s.readU64 (gFreshCtxV + 8) = gMktArrV ∧
  s.readU64 (gFreshCtxV + 16) = 1 ∧
  s.readU64 (gFreshCtxV + 24) = gFeedAccV ∧
  s.readU64 (gFreshCtxV + 32) = 2 ∧
  s.readU64 (gMktArrV + 0) = gMkt1AccV ∧
  readPubkey s gPidV = gProgId ∧
  readPubkey s gMkt1KeyV = gMktKey ∧
  readPubkey s (AccountView.ownerPtr gMkt1AccV) = gProgId ∧
  s.readU64 (gMkt1AccV + ABI.accDataLenOffset) = Market.size ∧
  s.readU8 gFeedAccV = ABI.nonDupMarker ∧
  readPubkey s (AccountView.keyPtr gFeedAccV) = gFeedKey ∧
  s.readU64 (gFeedAccV + ABI.accDataLenOffset) = 32 ∧
  s.readU8 gMkt2AccV = ABI.nonDupMarker ∧
  readPubkey s (AccountView.keyPtr gMkt2AccV) = gMkt2Key ∧
  readPubkey s (AccountView.ownerPtr gMkt2AccV) = gProgId ∧
  s.readU64 (gMkt2AccV + ABI.accDataLenOffset) = Market.size ∧
  Market.read s gMkt2DataV = gMkt2Val

instance (s : SvmState) : Decidable (gStaticEnv s) := by
  unfold gStaticEnv
  infer_instance

private theorem not_qw_of_bounds (p n : UInt64)
    (h1 : p.toNat + n.toNat ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + n.toNat ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + n.toNat ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + n.toNat ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    ∀ x, inSpan p n x → ¬ QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x := by
  intro x hx hqw
  have hlo := hx.1
  have hhi := hx.2
  rcases hqw with h | h | h | h
  · have := h.1
    have := h.2
    omega
  · have := h.1
    have := h.2
    omega
  · have := h.1
    have := h.2
    omega
  · have := h.1
    have := h.2
    omega

private theorem bel_rd8_out {s t : SvmState} (p : Ptr)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + 1 ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + 1 ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + 1 ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + 1 ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    t.readU8 p = s.readU8 p :=
  hB.1 p fun h => h.elim (Nat.not_lt.mpr (Nat.le_trans hSp hGe))
    (not_qw_of_bounds p 1 h1 h2 h3 h4 p ⟨Nat.le_refl _, by
      have h1n : (1 : UInt64).toNat = 1 := rfl
      omega⟩)

private theorem bel_rd64_out {s t : SvmState} (p : Ptr)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hV : p.toNat + 8 < 2 ^ 64)
    (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + 8 ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + 8 ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + 8 ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    t.readU64 p = s.readU64 p := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hb : ∀ k : UInt64, k.toNat < 8 → t.mem (p + k) = s.mem (p + k) := fun k hk => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    exact hB.1 (p + k) fun h => h.elim (fun hlt => by omega)
      (not_qw_of_bounds p 8 h1 h2 h3 h4 (p + k) ⟨by omega, by omega⟩)
  have h0 := hb 0 (by decide)
  rw [u64_add_0] at h0
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl]
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

private theorem bel_pub_out {s t : SvmState} (p : Ptr)
    (hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV))
    (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat) (hV : p.toNat + 32 < 2 ^ 64)
    (hGe : gArgsBufV.toNat ≤ p.toNat)
    (h1 : p.toNat + 32 ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat)
    (h2 : p.toNat + 32 ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat)
    (h3 : p.toNat + 32 ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat)
    (h4 : p.toNat + 32 ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat) :
    readPubkey t p = readPubkey s p := by
  have h : ∀ o : UInt64, o.toNat + 8 ≤ 32 → t.readU64 (p + o) = s.readU64 (p + o) := fun o ho => by
    have hAdd : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact bel_rd64_out (p + o) hB hSp (by omega) (by omega)
      (h1.imp (by omega) (by omega)) (h2.imp (by omega) (by omega))
      (h3.imp (by omega) (by omega)) (h4.imp (by omega) (by omega))
  have h0 := h 0 (by decide)
  rw [u64_add_0] at h0
  unfold readPubkey
  rw [h0, h 8 (by decide), h 16 (by decide), h 24 (by decide)]

theorem gStaticEnv_pres {s t : SvmState} {W : Ptr → Prop}
    (hE : gStaticEnv s) (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat)
    (hW : ∀ x, W x → QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x)
    (hBel : Below s t W) : gStaticEnv t := by
  have hB : Below s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV) :=
    Below.weaken hW hBel
  have hM2 : Market.read t gMkt2DataV = Market.read s gMkt2DataV := by
    have hMem : MemStackOr s t (QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV) :=
      fun x hx => hB.1 x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt
        (Nat.le_trans hSp (by decide)))) Or.inr)
    exact Market.read_eq_of_memStackOr
      (by
        unfold SpanValid
        decide) hMem
      (not_qw_of_bounds gMkt2DataV Market.size (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hM2.trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.1
  · exact (bel_rd8_out _ hB hSp (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_rd8_out _ hB hSp (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_pub_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (bel_rd64_out _ hB hSp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem gStaticEnv_pres_sw {s t : SvmState}
    (hE : gStaticEnv s) (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat)
    (hBel : Below s t (QuadWall gDDataV gMkt1DataV gLpDataV gTakerDataV)) : gStaticEnv t :=
  gStaticEnv_pres hE hSp (fun _ h => by
    rcases h with a | b | c | d
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inr c))
    · exact Or.inr (Or.inr (Or.inl d))) hBel

/-- General single-offer Op 23 `mode = 4` finisher (works for `needRoom = 1040` or `1760`). -/
theorem gFinishSingleMode4 {needRoom : Nat} {input : Ptr} {s sM sC t : SvmState} {f : MatcherFront}
    {px fq : UInt64} (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hdr : validateMatcherHeader f.mcData f.reqSeq sC = .ok () sC)
    (tail : LpGrowTailReady needRoom f sC px fq)
    (hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop)
    (hCore : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
      tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong tail.sCore = .ok () t)
    (hBel : Below tail.sCore t
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData))
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    handleTradeWithMatcher input s = .ok () t ∧
    Core.dispatch input s = .ok () t ∧
    Core.entrypoint input s = (0, t) := by
  have hKDone : t.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBel).trans
      ((matcherOfferRead_k tail.read).trans tail.count)
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop =
      .ok () t :=
    settleMatcherOffersLoop_step (i := 0)
      (by
        rw [tail.count]
        decide)
      (by
        rw [tail.count]
        decide)
      tail.read (Or.inr tail.modeEq) hLeg tail.write hCore (settleMatcherOffersLoop_done hKDone)
  have hHandler : handleTradeWithMatcher input s = .ok () t := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () t := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp⟩

theorem gRd64_of_mem_eq {s1 s2 : SvmState} (p : Ptr)
    (hm : ∀ k : UInt64, k.toNat < 8 → s1.mem (p + k) = s2.mem (p + k)) :
    s1.readU64 p = s2.readU64 p := by
  have h0 := hm 0 (by decide)
  rw [u64_add_0] at h0
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 from rfl, show (4 : UInt64) + 2 = 6 from rfl,
    show (4 : UInt64) + 3 = 7 from rfl, h0, hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
    hm 4 (by decide), hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)]

theorem gPub_of_rd64_eq {s1 s2 : SvmState} (p : Ptr)
    (hr : ∀ o : UInt64, o.toNat + 8 ≤ 32 → s1.readU64 (p + o) = s2.readU64 (p + o)) :
    readPubkey s1 p = readPubkey s2 p := by
  have h0 := hr 0 (by decide)
  rw [u64_add_0] at h0
  unfold readPubkey
  rw [h0, hr 8 (by decide), hr 16 (by decide), hr 24 (by decide)]

end Percolator.Verify.TypedOp23LpGrowWitnessCommon

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessCommon."
