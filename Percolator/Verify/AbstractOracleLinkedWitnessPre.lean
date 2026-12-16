import Percolator.Verify.AbstractOracleLinkedCut
import Percolator.Verify.AbstractLinkedCoreClock
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene

/-!
Oracle crank fixture and its caller prefix up to the Core CPI syscall (Issue #176).

A 312-byte custom-feed adapter, an empty active market whose oracle authority is the adapter PDA (bump 1),
a fresh custom feed at 1.000500, chain slot 100. `s0` is the piece-backed form of the linked transaction
under the clock-carrying handler. `sA` and `sPre` are the closed states after the crank prefix and after the
CPI staging, both obtained by kernel evaluation of `AbstractOracleLinkedCut.crankPre` and `invokeStage`.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractOracleLinkedWitnessPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.OracleAdapter
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractOracleLinkedCut Percolator.Verify.AbstractAuthenticCoreReplayPrims

def adpProg : Pubkey := ⟨210, 0, 0, 0⟩
def coreKey : Pubkey := ⟨201, 0, 0, 0⟩
def adpKey : Pubkey := ⟨1, 0, 0, 0⟩
def mktKey : Pubkey := ⟨2, 0, 0, 0⟩
def feedKey : Pubkey := ⟨3, 0, 0, 0⟩
def feedOwner : Pubkey := ⟨211, 0, 0, 0⟩
def dexKey : Pubkey := ⟨5, 0, 0, 0⟩
/-- The adapter authority PDA `["orac", adpKey, 1]` under `adpProg`. -/
def pdaKey : Pubkey := ⟨1733635417155219899, 13032575159713556240, 190926108946551685, 4786929820197193310⟩

def adpPieces : List BufPiece :=
  [.u32 MAGIC_ADAPTER, .u8 1, .u8 FEED_CUSTOM, .u8 0, .u8 0, .pub coreKey, .pub mktKey, .pub feedKey,
   .word 1000, .word 100, .word 0, .pub feedOwner, .zeros 32, .zeros 96, .word 0, .word 0, .word 0]
def mktPieces (mark slot kL kS prem : UInt64) : List BufPiece :=
  [.u32 MAGIC_MARKET, .zeros 4, .word 7, .pub dexKey, .pub pdaKey, .word mark, .word slot, .zeros 64,
   .word 100, .zeros 88, .word kL, .word kS, .zeros 80, .word prem, .zeros 104]
def mktPre : List BufPiece := mktPieces 1000000 50 Percolator.K_ZERO Percolator.K_ZERO 0
def feedPieces : List BufPiece := [.u32 MAGIC_FEED, .zeros 4, .word 1000500, .word 0, .word 100]

def chainOf (mP : List BufPiece) : Chain :=
  mkChain 100 [mkAcct adpKey adpProg 1 (baOfPieces adpPieces), mkAcct mktKey coreKey 1 (baOfPieces mP),
    mkAcct feedKey feedOwner 1 (baOfPieces feedPieces), mkAcct pdaKey systemProgId 1 ByteArray.empty,
    mkAcct coreKey systemProgId 1 ByteArray.empty]
def c0 : Chain := chainOf mktPre
def metas0 : List TxAccMeta :=
  [⟨adpKey, false⟩, ⟨mktKey, true⟩, ⟨feedKey, false⟩, ⟨pdaKey, false⟩, ⟨coreKey, false⟩]
def ix0 : ByteArray := ByteArray.mk #[1]

def mkS (key owner : Pubkey) (sig wr : Bool) (len : UInt64) : SerializedAccSpec :=
  { key := key, owner := owner, lamports := 1, dataLen := len,
    isSigner := if sig then 1 else 0, isWritable := if wr then 1 else 0 }
def specs : List SerializedAccSpec :=
  [mkS adpKey adpProg false false 312, mkS mktKey coreKey false true 464, mkS feedKey feedOwner false false 32,
   mkS pdaKey systemProgId false false 0, mkS coreKey systemProgId false false 0]
def dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(adpPieces, 312, specs[0]), (mktPre, 464, specs[1]), (feedPieces, 32, specs[2]), ([], 0, specs[3]),
   ([], 0, specs[4])]

def s0 : SvmState :=
  fastSerializeLinkedTx c0 specs dpairs 5 (totalAccsBytes specs) ix0 adpProg coreKey (coreDispatchClock c0)
    defaultCpiHandler
theorem s0_eq : serializeLinkedCoreTx coreKey c0 metas0 [] ix0 adpProg (linkedCoreClock coreKey c0) = s0 := by
  apply serializeLinkedTx_eq_fast c0 metas0 [] ix0 adpProg coreKey (coreDispatchClock c0) defaultCpiHandler
    specs dpairs 5 (totalAccsBytes specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, rfl, rfl⟩

/-- Componentwise Boolean equality of crank arguments. -/
def argsEqb (x r : CrankArgs) : Bool :=
  x.1 == r.1 && x.2.1 == r.2.1 && x.2.2.1 == r.2.2.1 && x.2.2.2.1 == r.2.2.2.1 && x.2.2.2.2.1 == r.2.2.2.2.1 &&
  x.2.2.2.2.2.1 == r.2.2.2.2.2.1 && x.2.2.2.2.2.2.1 == r.2.2.2.2.2.2.1 &&
  x.2.2.2.2.2.2.2.1 == r.2.2.2.2.2.2.2.1 && x.2.2.2.2.2.2.2.2 == r.2.2.2.2.2.2.2.2

theorem argsEqb_eq {x r : CrankArgs} (h : argsEqb x r = true) : x = r := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := x
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := r
  simp only [argsEqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Check that a step succeeded with a result equal to `r` under the Boolean equality `eqb`. -/
def stepOkBy {α : Type} (eqb : α → α → Bool) (step : SvmStep α) (r : α) : Bool :=
  match step with
  | .ok x _ => eqb x r
  | .err _ _ => false

theorem of_stepOkBy {α : Type} {eqb : α → α → Bool} (heq : ∀ {x r}, eqb x r = true → x = r)
    {step : SvmStep α} {r : α} (h : stepOkBy eqb step r = true) : step = .ok r (stepPost step) := by
  unfold stepOkBy at h
  cases step with
  | err _ _ => cases h
  | ok x s => exact heq h ▸ rfl

abbrev acc (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
def tArgs : CrankArgs := (acc 0, acc 1, acc 3, acc 4, 1000500, 0, 0, 0, 100)
/-- State after the crank prefix, as a closed term. -/
def sA : SvmState := stepPost (crankPre ACC_MEM_LO s0)
theorem pre_ok : crankPre ACC_MEM_LO s0 = .ok tArgs sA := of_stepOkBy argsEqb_eq (by decide +kernel)

/-- Componentwise Boolean equality of the staged pointers. -/
def ptrsEqb (x r : Ptr × Ptr × Ptr) : Bool := x.1 == r.1 && x.2.1 == r.2.1 && x.2.2 == r.2.2

theorem ptrsEqb_eq {x r : Ptr × Ptr × Ptr} (h : ptrsEqb x r = true) : x = r := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨r1, r2, r3⟩ := r
  simp only [ptrsEqb, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, h.2]

def buf : Ptr := STACK_MEM_HI - 320
def infos : Ptr := buf + 72
def seeds : Ptr := buf + 208 + 56
/-- Caller state at the linked `sysInvokeSignedC`, as a closed term. -/
def sPre : SvmState := stepPost (invokeStage (acc 0) (acc 1) (acc 3) (acc 4) 1000500 0 0 sA)
theorem stage_ok : invokeStage (acc 0) (acc 1) (acc 3) (acc 4) 1000500 0 0 sA = .ok (buf, infos, seeds) sPre :=
  of_stepOkBy ptrsEqb_eq (by decide +kernel)
theorem pre_alloc : sPre.txDataAllocated = 0 := by decide +kernel
theorem pre_handler :
    sPre.cpiHandler = calleeLinkedProgramCpiHandler coreKey (coreDispatchClock c0) defaultCpiHandler := by
  cpi_kernel_rfl
/-- Overlay of `sPre`: the 280-byte CPI scratch buffer as a snapshot, the five account slots from pieces. -/
def regions : List MemRegion := [snapRegion sPre.mem buf 280] ++ slotRegions specs dpairs
private theorem slot_regions : regionsOk sPre.mem (slotRegions specs dpairs) = true := by decide +kernel
theorem regions_ok : regionsOk sPre.mem regions = true :=
  regionsOk_append (regionsOk_snap sPre.mem buf 280) slot_regions

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedWitnessPre."
end Percolator.Verify.AbstractOracleLinkedWitnessPre
