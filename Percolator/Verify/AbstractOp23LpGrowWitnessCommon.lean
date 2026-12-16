import Percolator.Verify.AbstractOp23LpGrowWitnessFixture

/-!
Shared Solana ABI pointer constants, static-environment frame preservation (`gStaticEnv_pres`),
and single-offer `mode = 4` Op 23 finisher (`gFinishSingleMode4`) for the Issue #157 concrete
kernel-verified witnesses (Cases A, B, and C).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowWitnessCommon

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractEntrypointDispatch
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.AbstractOp23LpGrowMatcher Percolator.Verify.AbstractOp23LpGrowWitnessFixture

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
  gQuadFrame_tkLp.swap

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

/-- Decidable placement of `[p, p + n)`: above `gArgsBufV`, no wrap, clear of all four account spans. -/
private def Clear (p n : UInt64) : Prop :=
  gArgsBufV.toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ 2 ^ 64 ∧
  (p.toNat + n.toNat ≤ gDDataV.toNat ∨ gDDataV.toNat + Dex.size.toNat ≤ p.toNat) ∧
  (p.toNat + n.toNat ≤ gMkt1DataV.toNat ∨ gMkt1DataV.toNat + Market.size.toNat ≤ p.toNat) ∧
  (p.toNat + n.toNat ≤ gTakerDataV.toNat ∨ gTakerDataV.toNat + PflOff.size.toNat ≤ p.toNat) ∧
  (p.toNat + n.toNat ≤ gLpDataV.toNat ∨ gLpDataV.toNat + PflOff.size.toNat ≤ p.toNat)

private instance (p n : UInt64) : Decidable (Clear p n) := by
  unfold Clear
  infer_instance

private theorem Clear.out {p n : UInt64} (h : Clear p n) :
    ∀ x, inSpan p n x → ¬ QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x := by
  obtain ⟨_, _, h1, h2, h3, h4⟩ := h
  rintro x ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)
  all_goals omega

theorem gStaticEnv_pres {s t : SvmState} {W : Ptr → Prop}
    (hE : gStaticEnv s) (hSp : s.stackSp.toNat ≤ gArgsBufV.toNat)
    (hW : ∀ x, W x → QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x)
    (hBel : Below s t W) : gStaticEnv t := by
  have hB := (Below.weaken hW hBel).1
  have r8 {p : Ptr} (h : Clear p 1) : t.readU8 p = s.readU8 p :=
    hB.readU8_eq_of_disj (Nat.le_trans hSp h.1) h.out
  have r64 {p : Ptr} (h : Clear p 8) : t.readU64 p = s.readU64 p :=
    hB.readU64_eq_of_disj (Nat.le_trans hSp h.1) h.2.1 h.out
  have rPk {p : Ptr} (h : Clear p 32) : readPubkey t p = readPubkey s p :=
    hB.readPubkey_eq_of_disj (Nat.le_trans hSp h.1) h.2.1 h.out
  have hM2 : Market.read t gMkt2DataV = Market.read s gMkt2DataV :=
    Market.read_eq_of_memStackOr (sv_of_lt (by decide))
      (fun x hx => hB x fun h => hx (h.elim (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt
        (Nat.le_trans hSp (by decide)))) Or.inr))
      (Clear.out (p := gMkt2DataV) (n := Market.size) (by decide))
  unfold gStaticEnv
  rw [r64 (by decide), r64 (by decide), r64 (by decide), r64 (by decide), r64 (by decide),
    r64 (by decide), rPk (by decide), rPk (by decide), rPk (by decide), r64 (by decide),
    r8 (by decide), rPk (by decide), r64 (by decide), r8 (by decide), rPk (by decide),
    rPk (by decide), r64 (by decide), hM2]
  exact hE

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
    settleMatcherOffersLoop_step (i := 0) (tail.count ▸ by decide) (tail.count ▸ by decide)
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
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_mem_eq fun k hk => hm (UInt64.ofNat k) (by
    rw [UInt64.toNat_ofNat']
    omega)

theorem gPub_of_rd64_eq {s1 s2 : SvmState} (p : Ptr)
    (hr : ∀ o : UInt64, o.toNat + 8 ≤ 32 → s1.readU64 (p + o) = s2.readU64 (p + o)) :
    readPubkey s1 p = readPubkey s2 p := by
  have h0 := hr 0 (by decide)
  rw [u64_add_0] at h0
  unfold readPubkey
  rw [h0, hr 8 (by decide), hr 16 (by decide), hr 24 (by decide)]

end Percolator.Verify.AbstractOp23LpGrowWitnessCommon

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowWitnessCommon."
