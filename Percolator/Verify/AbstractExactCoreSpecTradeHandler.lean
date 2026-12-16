import Percolator.Verify.AbstractExactCoreSpecTradeHandlerArgs
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `handleTrade` (Op 11) (Issue #171, keystone)

`handleTrade_split` steps the compiled handler ONCE, for an arbitrary input pointer and state. It
returns the unpacked accounts, every guard of the prefix as a fact about the entry state, the decoded
instruction fields, the exact stack image `tradeArgsState` holding `mktArr`, the freshness context and
the `TradeArgs` struct, the read-back of every `TradeArgs` and freshness-context field at the hand-off
state, stack and memory frame facts, and the exact Core call (`tradeNettedCore` for mode 4, else
`tradeCore`). Invariant towers consume `TradeSplit` instead of re-running the handler byte by byte.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.SymExec Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractExactCoreSpecTradeHandlerArgs

/-- The account unpack of `handleTrade` is state-preserving: peel it off a bind. -/
theorem tradeUnpack_peel {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (TradePrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, TradePrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' := by
  refine SvmPeel.bind_pureM_ok (hm := ⟨?_⟩) h
  unfold TradePrefixAccs.unpack
  exact PureM.bind (PureM.parse6 input) fun ⟨_, _, _, _, _, _, _, _⟩ =>
    (SvmPeel.PureOp.instBind (m := requireNonDup _ _)).pureM

/-- The cursor after account `acc` in the serialized input, as computed by `AccountView.nextCursor`. -/
def nextAcc (s : SvmState) (acc : Ptr) : Ptr :=
  if s.readU8 acc == ABI.nonDupMarker then
    acc + ((s.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  else acc + 8

/-- The execution price decoded by `handleTrade`: `0` when the instruction is shorter than 18 bytes. -/
def tradePx (s : SvmState) (ix : LeanSVM.ByteSlice) : UInt64 := if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0

/-- The number of trailing (oracle) accounts after the six fixed slots. -/
def tradeTrailCnt (input : Ptr) (s : SvmState) : UInt64 := if s.readU64 input > 6 then s.readU64 input - 6 else 0

/-- The cursor of the first trailing account: two cursor steps past `pflS`, or `0` when there is none. -/
def tradeTrailStart (input : Ptr) (s : SvmState) (pflS : AccountView) : Ptr :=
  if tradeTrailCnt input s > 0 then nextAcc s (nextAcc s pflS) else 0

/-- Exact factorization of a successful `handleTrade` run from `s` to `sPost`: unpacked accounts, prefix
    guards at `s`, the hand-off state `sA` (an explicit function of `s`) with its `TradeArgs` and
    freshness-context contents read back, stack and memory frame facts, and the exact Core call. -/
structure TradeSplit (input : Ptr) (s sPost : SvmState) (dex mkt pflL ownerL pflS ownerS : AccountView)
    (ix : LeanSVM.ByteSlice) (pid args fc : Ptr) (sA : SvmState) : Prop where
  unpack : TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s
  lenGe : ix.len ≥ 10
  signerL : s.readU8 (ownerL + ABI.accIsSignerOffset) ≠ 0
  signerS : s.readU8 (ownerS + ABI.accIsSignerOffset) ≠ 0
  wrD : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0
  wrM : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0
  wrL : s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0
  wrS : s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0
  keyNe : readPubkey s (AccountView.keyPtr pflL) ≠ readPubkey s (AccountView.keyPtr pflS)
  ownD : accOwner s dex = readPubkey s pid
  lenD : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size
  magD : s.readU32 (dex + ABI.accDataOffset) = MAGIC_DEX
  ownM : accOwner s mkt = readPubkey s pid
  lenM : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size
  magM : s.readU32 (mkt + ABI.accDataOffset) = MAGIC_MARKET
  ownL : accOwner s pflL = readPubkey s pid
  lenL : s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size
  magL : s.readU32 (pflL + ABI.accDataOffset) = MAGIC_PORTFOLIO
  ownS : accOwner s pflS = readPubkey s pid
  lenS : s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size
  magS : s.readU32 (pflS + ABI.accDataOffset) = MAGIC_PORTFOLIO
  mktDex : readPubkey s (AccountView.dataPtr mkt + Market.dexOff) = readPubkey s (AccountView.keyPtr dex)
  pflLDex : readPubkey s (AccountView.dataPtr pflL + PortfolioHeader.dexOff) =
    readPubkey s (AccountView.keyPtr dex)
  pflSDex : readPubkey s (AccountView.dataPtr pflS + PortfolioHeader.dexOff) =
    readPubkey s (AccountView.keyPtr dex)
  pflLOwner : readPubkey s (AccountView.dataPtr pflL + PortfolioHeader.ownerOff) =
    readPubkey s (AccountView.keyPtr ownerL)
  pflSOwner : readPubkey s (AccountView.dataPtr pflS + PortfolioHeader.ownerOff) =
    readPubkey s (AccountView.keyPtr ownerS)
  pxLe : tradePx s ix ≤ MAX_PRICE
  body : TradeBody (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
    (AccountView.dataPtr pflS) mkt pid (AccountView.keyPtr mkt) (tradeTrailStart input s pflS)
    (tradeTrailCnt input s) (s.readU8 (ix.ptr + 1)) (s.readU64 (ix.ptr + 2)) (tradePx s ix) s sPost args fc sA

/-- Op 11 (`trade`), stepped once: every successful run factors as a `TradeSplit`. -/
theorem handleTrade_split {input : Ptr} {s sPost : SvmState} (hLo : 128 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleTrade input s = .ok () sPost) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args fc : Ptr)
      (sA : SvmState), TradeSplit input s sPost dex mkt pflL ownerL pflS ownerS ix pid args fc sA := by
  unfold handleTrade at h
  svm_symexec +split h 24 using [tradeUnpack_peel]
  all_goals
    first
      | have ePx : tradePx s ix = s.readU64 (ix.ptr + 10) := ite_eq_left hc
      | have ePx : tradePx s ix = 0 := ite_eq_right hc
    have hPx : tradePx s ix ≤ MAX_PRICE := by
      rw [ePx]
      exact hreq_1
    rw [show (if s.readU64 input > 6 then s.readU64 input - 6 else 0) = tradeTrailCnt input s from rfl] at h
    by_cases hT : tradeTrailCnt input s > 0
    · have eTs : tradeTrailStart input s pflS = nextAcc s (nextAcc s pflS) := ite_eq_left hT
      rw [ite_eq_left hT] at h
      obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := (nextCursor_ok_iff _ _ _ _).mp h1
      obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := (nextCursor_ok_iff _ _ _ _).mp h2
      obtain ⟨args, fc, sA, body⟩ := tradeBody_split hLo hHi h
      refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, progId, args, fc, sA, ⟨hunpack, hreq, hrequireSigner,
        hrequireSigner_1, hrequireWritable, hrequireWritable_1, hrequireWritable_2, hrequireWritable_3, hkeyNe,
        howned, howned_1, howned_2, howned_3, howned_1_1, howned_2_1, howned_4, howned_1_2, howned_2_2, howned_5,
        howned_1_3, howned_2_3, hkey, hkey_1, hkey_2, hkey_3, hkey_4, hPx, ?_⟩⟩
      rw [ePx, eTs]
      exact body
    · have eTs : tradeTrailStart input s pflS = 0 := ite_eq_right hT
      rw [ite_eq_right hT, pure_bind] at h
      obtain ⟨args, fc, sA, body⟩ := tradeBody_split hLo hHi h
      refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ix, progId, args, fc, sA, ⟨hunpack, hreq, hrequireSigner,
        hrequireSigner_1, hrequireWritable, hrequireWritable_1, hrequireWritable_2, hrequireWritable_3, hkeyNe,
        howned, howned_1, howned_2, howned_3, howned_1_1, howned_2_1, howned_4, howned_1_2, howned_2_2, howned_5,
        howned_1_3, howned_2_3, hkey, hkey_1, hkey_2, hkey_3, hkey_4, hPx, ?_⟩⟩
      rw [ePx, eTs]
      exact body

end Percolator.Verify.AbstractExactCoreSpecTradeHandler

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandler."
