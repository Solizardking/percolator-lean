import Percolator.Verify.TypedVaultQueueLiveCfg
import Percolator.Verify.TypedVaultQueueNiDepCommit
import LeanSVM.Verify.Hygiene

/-!
Concrete fixture for the end-to-end compiled queued-withdrawal witness (Issue #152, P1 #1/#2):
- `wChain0`: live vault (`withdrawDelaySlots = 10 > 0`, `totalShares = 2002`, `slot = 10`,
  `pdaBump = 254`), LP A fresh receipt (`wLpARec`, `shares = 500`, `pending = 0`), blank trader
  portfolio (`wTrdPfl`, 976B) for real `.ok` `Core.dispatch` Op 5 (`InitPortfolio`), canonical
  `wVaultAuthPda` / `vPdaVault` PDAs, and LP A dest token.
- Proves `VaultShareLedgerInv` on `wChain0` (`2002 = 1 + 500 + 1 + 500 + 1000` dead shares),
  `AgaveTxBounds`, `VaultLiveBound`, `ProtectedVaultReceipt`, real `.ok` dispatch for Phase 1
  Op 5 (`RequestWithdrawVault`, `req = 500`, `exitCap = 249 > 0`) and Phase 2 `Core.dispatch`
  Op 5 (`InitPortfolio`), and proves Phase 3 Op 3 (`burn = 500`, `payout = 249 > 0`) CANNOT
  succeed under `rejectCpiHandler`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveWitnessFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueLiveCfg

def wLpARec : Pubkey := wKey 420
def wLpAOwn : Pubkey := wKey 421
def wTrdPfl : Pubkey := wKey 422
def wTrdOwn : Pubkey := wKey 423
def wLpATok : Pubkey := wKey 424

def wVaultData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((254 : UInt64) <<< 32)) ++ wPub vPercProg ++ wPub vDexKey ++
    wPub vPflKey ++ wZeros 48 ++ wWord 2002 ++ wZeros 104 ++ wWord 10 ++ wZeros 24 ++ wWord 502

def wPflData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wZeros 16 ++ wPub vDexKey ++ wPub wVaultAuthPda ++
    wWord 1000 ++ wZeros 880

def wDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((2 : UInt64) <<< 32) ||| ((255 : UInt64) <<< 40) |||
    ((6 : UInt64) <<< 48)) ++
    wPub vMintKey ++ wPub vPdaVault ++ wZeros 16 ++ wWord 1000 ++ wWord 1000 ++ wZeros 32

def wVaultAcct : ChainAcct := wAcct vVaultKey vVaultProg wVaultData
def wPflAcct : ChainAcct := wAcct vPflKey vPercProg wPflData
def wLpARecAcct : ChainAcct := wAcct wLpARec vVaultProg (vRecData wLpAOwn 500 0 0 0)

def wAccts : List ChainAcct :=
  [wVaultAcct, wAcct vCancelRec vVaultProg (vRecData vOtherOwn 1 1 10 1),
   wAcct vOtherOwn vVaultProg .empty, wPflAcct, vProtAcct,
   wAcct vWdRec vVaultProg (vRecData vWdOwn 1 1 10 1),
   wAcct vWdOwn vVaultProg .empty, wAcct vDexKey vPercProg wDexData,
   wAcct wVaultAuthPda vVaultProg .empty, wAcct vMintKey splTokenProgId vMintData,
   wAcct vPdaVault splTokenProgId (vTokData vPdaVault 1000),
   wAcct vDepTokKey splTokenProgId (vTokData vOtherOwn 5000),
   wAcct vDestTokKey splTokenProgId (vTokData vWdOwn 0),
   wAcct splTokenProgId vVaultProg .empty, wAcct vPercProg vVaultProg .empty,
   wLpARecAcct, wAcct wLpAOwn vVaultProg .empty,
   wAcct wTrdPfl vPercProg (wZeros PflOff.size.toNat),
   wAcct wTrdOwn vPercProg .empty, wAcct wLpATok splTokenProgId (vTokData wLpAOwn 0)]

def wChain0 : Chain where
  accts := fun k => wAccts.find? (fun a => a.key == k)
  slot := 10
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def wRecKeys : List Pubkey := [vCancelRec, vProtRec, vWdRec, wLpARec]

def wReqMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨wLpARec, true⟩, ⟨wLpAOwn, false⟩, ⟨vPflKey, false⟩, ⟨vPercProg, false⟩]
def wReqIx : ByteArray := ByteArray.mk #[5] ++ wWord 500
def wReqS0 : SvmState :=
  serializeTxWithCpi wChain0 wReqMetas [wLpAOwn] wReqIx vVaultProg defaultCpiHandler

def wCoreMetas : List TxAccMeta :=
  [⟨vDexKey, false⟩, ⟨wTrdPfl, true⟩, ⟨wTrdOwn, false⟩]
def wCoreIx : ByteArray := ByteArray.mk #[IxOp.initPortfolio]
def wCoreS0 : SvmState :=
  serializeTxWithCpi wChain0 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler

def wWdMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨wLpARec, true⟩, ⟨wLpAOwn, true⟩, ⟨wLpATok, true⟩,
   ⟨vDexKey, true⟩, ⟨vPflKey, true⟩, ⟨wVaultAuthPda, false⟩, ⟨vMintKey, false⟩,
   ⟨vPdaVault, true⟩, ⟨splTokenProgId, false⟩, ⟨vPercProg, false⟩]
def wWdIx : ByteArray := ByteArray.mk #[3] ++ wWord 500

def wVaultAfterReqData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((254 : UInt64) <<< 32)) ++ wPub vPercProg ++ wPub vDexKey ++
    wPub vPflKey ++ wZeros 48 ++ wWord 2002 ++ wZeros 104 ++ wWord 10 ++ wZeros 24 ++ wWord 1002

def wLpARecAfterReqData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub vVaultKey ++ wPub wLpAOwn ++
    wWord 500 ++ wWord 0 ++ wWord 500 ++ wWord 20 ++ wWord 0 ++ wWord 10 ++ wWord 249 ++
    wWord 0 ++ wWord 5000 ++ wWord 10

def wAcctsAfterReq : List ChainAcct :=
  [wAcct vVaultKey vVaultProg wVaultAfterReqData, wAcct wLpARec vVaultProg wLpARecAfterReqData] ++
    wAccts

def wChain2Flat : Chain where
  accts := fun k => wAcctsAfterReq.find? (fun a => a.key == k)
  slot := 20
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def wWdS0Flat : SvmState :=
  serializeTxWithLinkedCpi wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi
    [pubkeyToBytes vPercProg]

def wWdS0Rej : SvmState :=
  serializeTxWithCpi wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler

theorem wAccts_stride_all :
    wAccts.all (fun a => decide (a.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

theorem wChain0_stride (k : Pubkey) :
    (wChain0.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty wChain0
  dsimp only
  cases h : wAccts.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp wAccts_stride_all a (List.mem_of_find?_eq_some h))

theorem wLookupVault : wChain0.accts vVaultKey = some wVaultAcct := rfl
theorem wLookupPfl : wChain0.accts vPflKey = some wPflAcct := rfl
theorem wLookupLpA : wChain0.accts wLpARec = some wLpARecAcct := rfl

/-- `VaultShareLedgerInv` holds on `wChain0`: `totalShares = 2002 = (1 + 500 + 1 + 500) + 1000`
dead shares, `totalPendingShares = 502 = 1 + 500 + 1 + 0`, and `wRecKeys` is exact. -/
theorem wLedgerInv0 :
    VaultShareLedgerInv vVaultProg vVaultKey wRecKeys DEAD_PV_SHARES.toNat wChain0 := by
  have hComplete : wAccts.all (fun a =>
      !(a.owner == vVaultProg && a.data.size == vaultReceiptLayout.size &&
        byteArrayReadU32 a.data 0 == vaultReceiptLayout.magic &&
        byteArrayReadPubkey a.data vaultReceiptLayout.binding == vVaultKey) ||
      a.key ∈ wRecKeys) = true := by
    decide +kernel
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨wVaultAcct, wLookupVault⟩, by decide +kernel,
    ⟨wVaultAcct, wLookupVault, rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, Or.inr (by decide), by decide +kernel, ?_⟩
  · intro k hk
    simp only [wRecKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨wAcct vCancelRec vVaultProg (vRecData vOtherOwn 1 1 10 1), rfl, rfl,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨vProtAcct, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨wAcct vWdRec vVaultProg (vRecData vWdOwn 1 1 10 1), rfl, rfl,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨wLpARecAcct, wLookupLpA, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro k ⟨a, ha, hOwn, hSz, hMag, hVlt⟩
    have hMem := List.mem_of_find?_eq_some ha
    have hKey : a.key = k := wChain0.keysConsistent k a ha
    have hAll := List.all_eq_true.mp hComplete a hMem
    simp only [hOwn, hSz, hMag, hVlt, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_or, decide_eq_true_eq] at hAll
    exact hKey ▸ hAll
  · intro k hk
    simp only [wRecKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem wLiveBound0 : VaultLiveBound vVaultLpCfg wChain0 := by
  have hTot : vaultTotalShares wChain0 vVaultKey = 2002 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [wLookupVault]
    decide +kernel
  refine ⟨⟨⟨wVaultAcct, wLookupVault, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨wPflAcct, wLookupPfl, rfl, by decide +kernel, by decide +kernel⟩, hTot.symm ▸ by decide⟩,
    ⟨wPflAcct, wLookupPfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩,
    ⟨by change byteArrayReadPubkey (wChain0.acctOrEmpty vVaultKey).data PvOff.percProg.toNat = vPercProg
        unfold Chain.acctOrEmpty
        rw [wLookupVault]
        decide +kernel,
     by change byteArrayReadPubkey (wChain0.acctOrEmpty vVaultKey).data PvOff.vaultPortfolio.toNat = vPflKey
        unfold Chain.acctOrEmpty
        rw [wLookupVault]
        decide +kernel⟩⟩

theorem wProtRec0 : ProtectedVaultReceipt vVaultProg vVaultKey wLpARec wLpAOwn wChain0 :=
  ⟨⟨wLpARecAcct, wLookupLpA, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨wLpARecAcct, wLookupLpA, by decide +kernel, by decide +kernel⟩⟩

theorem wReqBounds : AgaveTxBounds wChain0 wReqMetas [wLpAOwn] wReqIx :=
  ⟨by decide, fun m _ => wChain0_stride m.key, by decide +kernel⟩

theorem wCoreBounds0 : AgaveTxBounds wChain0 wCoreMetas [wTrdOwn] wCoreIx :=
  ⟨by decide, fun m _ => wChain0_stride m.key, by decide +kernel⟩

theorem wWdBoundsFlat : AgaveTxBounds wChain2Flat wWdMetas [wLpAOwn] wWdIx := by
  have hAll : wAcctsAfterReq.all
      (fun a => decide (a.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
    decide +kernel
  refine ⟨by decide, fun m _ => ?_, by decide +kernel⟩
  unfold Chain.acctOrEmpty wChain2Flat
  dsimp only
  cases h : wAcctsAfterReq.find? (fun a => a.key == m.key) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h))

private theorem of_svm_ok {m : SvmStep Unit}
    (h : (match m with | .ok () _ => true | .err _ _ => false) = true) :
    ∃ t, m = .ok () t := by
  cases m with
  | err _ _ => cases h
  | ok u t =>
    cases u
    exact ⟨t, rfl⟩

theorem wReqDispatch_ok :
    ∃ postReq, PercolatorVault.dispatch ACC_MEM_LO wReqS0 = .ok () postReq ∧
      (commitTx wChain0 wReqMetas [wLpAOwn] postReq).accts vVaultKey =
        some (wAcct vVaultKey vVaultProg wVaultAfterReqData) ∧
      (commitTx wChain0 wReqMetas [wLpAOwn] postReq).accts wLpARec =
        some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := by
  have h : (match PercolatorVault.dispatch ACC_MEM_LO wReqS0 with
    | .ok () t =>
      let c1 := commitTx wChain0 wReqMetas [wLpAOwn] t
      let v1 := c1.acctOrEmpty vVaultKey
      let r1 := c1.acctOrEmpty wLpARec
      (c1.accts vVaultKey).isSome && (c1.accts wLpARec).isSome &&
        (v1.owner == vVaultProg) && (v1.lamports == 10000000) && (!v1.executable) &&
        (v1.data == wVaultAfterReqData) &&
        (r1.owner == vVaultProg) && (r1.lamports == 10000000) && (!r1.executable) &&
        (r1.data == wLpARecAfterReqData)
    | .err _ _ => false) = true := by
    decide +kernel
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO wReqS0 with
  | err _ _ =>
    rw [hRun] at h
    cases h
  | ok u postReq =>
    cases u
    rw [hRun] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hVS, hRS⟩, hvO⟩, hvL⟩, hvE⟩, hvD⟩, hrO⟩, hrL⟩, hrE⟩, hrD⟩ := h
    obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp hVS
    obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp hRS
    have hVk := (commitTx wChain0 wReqMetas [wLpAOwn] postReq).keysConsistent vVaultKey av hav
    have hRk := (commitTx wChain0 wReqMetas [wLpAOwn] postReq).keysConsistent wLpARec ar har
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hav] at hvO hvL hvE hvD
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup har] at hrO hrL hrE hrD
    refine ⟨postReq, rfl, ?_, ?_⟩
    · rw [hav]
      cases av
      simp only at hVk hvO hvL hvE hvD
      subst hVk hvO hvL hvE hvD
      rfl
    · rw [har]
      cases ar
      simp only at hRk hrO hrL hrE hrD
      subst hRk hrO hrL hrE hrD
      rfl

theorem wCoreDispatch_ok : ∃ postCore, Core.dispatch ACC_MEM_LO wCoreS0 = .ok () postCore :=
  of_svm_ok (by decide +kernel)

theorem wLiveBound2Flat : VaultLiveBound vVaultLpCfg wChain2Flat := by
  have hLookupV2 : wChain2Flat.accts vVaultKey = some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hLookupP2 : wChain2Flat.accts vPflKey = some wPflAcct := rfl
  refine ⟨⟨⟨wAcct vVaultKey vVaultProg wVaultAfterReqData, hLookupV2, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨wPflAcct, hLookupP2, rfl, by decide +kernel, by decide +kernel⟩,
    by change 0 < vaultTotalShares wChain2Flat vVaultKey
       unfold vaultTotalShares Chain.acctOrEmpty
       rw [hLookupV2]
       decide +kernel⟩,
    ⟨wPflAcct, hLookupP2, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    ⟨by change byteArrayReadPubkey (wChain2Flat.acctOrEmpty vVaultKey).data PvOff.percProg.toNat = vPercProg
        unfold Chain.acctOrEmpty
        rw [hLookupV2]
        decide +kernel,
     by change byteArrayReadPubkey (wChain2Flat.acctOrEmpty vVaultKey).data PvOff.vaultPortfolio.toNat = vPflKey
        unfold Chain.acctOrEmpty
        rw [hLookupV2]
        decide +kernel⟩⟩

end Percolator.Verify.TypedVaultQueueLiveWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveWitnessFixture."
