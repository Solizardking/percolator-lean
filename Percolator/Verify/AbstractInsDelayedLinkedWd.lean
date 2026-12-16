import Percolator.Verify.AbstractCoreCpiBaseline
import LeanSVM.Verify.Hygiene
/-! # Insurance Op 2 (`Withdraw`) Linked-CPI Caller Side (`AbstractInsDelayedLinkedWd`, Issues #148, #171)

`DirectWdFlatHyps`: the flat initial-state hypotheses of a committed-mode Op 2 with a positive payout. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedLinkedWd
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractInsWithdrawPayment
open Percolator.Verify.AbstractCoreCpiDischarge
/-- Flat `.committed`-mode hypotheses for Insurance Op 2 (`Withdraw`) with positive `payout`. -/
structure DirectWdFlatHyps (s : SvmState) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (ins payout : UInt64) (fallback : VerifyCpiHandler) : Prop where
  parsed : Parsed10 s ACC_MEM_LO n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  ixOp : s.mem ix.ptr = 2
  kind0 : s.readU8 (AccountView.dataPtr pool + InsPoolOff.poolKind) = 0
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins
  payEq : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins = payout.toNat
  payPos : 0 < payout.toNat
  room : StackRoom s (96 + 56 + 736 + 1)
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolHdr : inAccMem pool 88
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  poolLen : s.readU64 (pool + ABI.accDataLenOffset) = 168
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  mktHdr : inAccMem mkt 88
  mktMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat
  mktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr
  mktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset)
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)
  mktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff 0) = ins
  percMem : inAccMem percProg 88
  handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback
  linked : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  wDex : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMkt : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDest : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVault : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  wCallerDex : SplTokenSpecs.accCallerWritable s dex = true
  wCallerMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wCallerDest : SplTokenSpecs.accCallerWritable s destTok = true
  wCallerVault : SplTokenSpecs.accCallerWritable s vault = true
  poolPda : pdaDerive (insSeedBytes (poolTag 0) (readPubkey s (AccountView.keyPtr mkt))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)))
    s.callerProgramId = pubkeyToBytes (accKey s pool)
  poolOffCurve : ConcreteIsOffCurvePda (accKey s pool)
  coreNeSpl : accKey s percProg ≠ splTokenProgId
  vaultDel0 : s.readU32 (AccountView.dataPtr vault + 72) = 0
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    (AccountView.dataPtr receipt).toNat + 136 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr receipt).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
    pool.toNat + 256 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ pool.toNat
  vaultOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, tokProg],
    vault.dataPtr.toNat + 165 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ vault.dataPtr.toNat
  percOut : ((AccountView.dataPtr receipt).toNat + 136 ≤ percProg.toNat ∨ percProg.toNat + 88 ≤
      (AccountView.dataPtr receipt).toNat) ∧
    ((AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ percProg.toNat ∨ percProg.toNat + 88 ≤
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
  coreCpi : CorePoolCpiPremises 0 s percProg dex mkt pool destTok mint vault tokProg payout
end Percolator.Verify.AbstractInsDelayedLinkedWd
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedLinkedWd."
