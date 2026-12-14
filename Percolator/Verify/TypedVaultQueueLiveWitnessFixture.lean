import Percolator.Verify.TypedVaultQueueLiveCfg
import Percolator.Verify.TypedVaultQueueNiDepCommit
import LeanSVM.Verify.Hygiene

/-!
Concrete fixture for the end-to-end compiled queued-withdrawal witness (Issue #152, P1 #2):
- `wChain0`: live vault (`withdrawDelaySlots = 10 > 0`, `totalShares = 1502`, `slot = 10`),
  LP A fresh receipt (`wLpARec`, `shares = 500`, `pending = 0`), blank trader portfolio
  (`wTrdPfl`, 976B) for real `.ok` `Core.dispatch` Op 4 (`InitPortfolio`), and LP A dest token.
- Proves `AgaveTxBounds`, `VaultLiveBound`, `ProtectedVaultReceipt`, and real `.ok` dispatch
  for Phase 1 Op 5 (`RequestWithdrawVault`, `delay = 10 > 0`), Phase 2 `Core.dispatch`
  (`InitPortfolio`), and Phase 3 Op 3 (`WithdrawVault`, `delay = 10 > 0`, `calleeLinkedProgramCpiHandler`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveWitnessFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueLiveCfg

def wLpARec : Pubkey := wKey 420
def wLpAOwn : Pubkey := wKey 421
def wTrdPfl : Pubkey := wKey 422
def wTrdOwn : Pubkey := wKey 423
def wLpATok : Pubkey := wKey 424

def wLpARecAcct : ChainAcct := wAcct wLpARec vVaultProg (vRecData wLpAOwn 500 0 0 0)

def wAccts : List ChainAcct :=
  vAccts ++ [
    wLpARecAcct,
    wAcct wLpAOwn vVaultProg .empty,
    wAcct wTrdPfl vPercProg (wZeros PflOff.size.toNat),
    wAcct wTrdOwn vPercProg .empty,
    wAcct wLpATok splTokenProgId (vTokData wLpAOwn 0)
  ]

def wChain0 : Chain where
  accts := fun k => wAccts.find? (fun a => a.key == k)
  slot := 10
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def wReqMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨wLpARec, true⟩, ⟨wLpAOwn, false⟩, ⟨vPflKey, false⟩, ⟨vPercProg, false⟩]
def wReqIx : ByteArray := ByteArray.mk #[5] ++ wWord 1
def wReqS0 : SvmState :=
  serializeTxWithCpi wChain0 wReqMetas [wLpAOwn] wReqIx vVaultProg defaultCpiHandler

def wCoreMetas : List TxAccMeta :=
  [⟨vDexKey, false⟩, ⟨wTrdPfl, true⟩, ⟨wTrdOwn, false⟩]
def wCoreIx : ByteArray := ByteArray.mk #[IxOp.initPortfolio]
def wCoreS0 : SvmState :=
  serializeTxWithCpi wChain0 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler

def wWdMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨wLpARec, true⟩, ⟨wLpAOwn, true⟩, ⟨wLpATok, true⟩,
   ⟨vDexKey, true⟩, ⟨vPflKey, true⟩, ⟨vVaultAuth, false⟩, ⟨vMintKey, false⟩,
   ⟨vDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨vPercProg, false⟩]
def wWdIx : ByteArray := ByteArray.mk #[3] ++ wWord 1

def wVaultAfterReqData : ByteArray :=
  wWord MAGIC_PVAULT.toUInt64 ++ wPub vPercProg ++ wPub vDexKey ++ wPub vPflKey ++
    wZeros 48 ++ wWord 1502 ++ wZeros 104 ++ wWord 10 ++ wZeros 24 ++ wWord 503

def wLpARecAfterReqData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub vVaultKey ++ wPub wLpAOwn ++
    wWord 500 ++ wWord 0 ++ wWord 1 ++ wWord 20 ++ wWord 0 ++ wWord 10 ++ wWord 0 ++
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

theorem wLookupVault : wChain0.accts vVaultKey = some vVaultAcct := rfl
theorem wLookupPfl : wChain0.accts vPflKey = some vPflAcct := rfl
theorem wLookupLpA : wChain0.accts wLpARec = some wLpARecAcct := rfl

theorem wLiveBound0 : VaultLiveBound vVaultLpCfg wChain0 := by
  have hTot : vaultTotalShares wChain0 vVaultKey = 1502 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [wLookupVault]
    decide +kernel
  refine ⟨⟨⟨vVaultAcct, wLookupVault, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨vPflAcct, wLookupPfl, rfl, by decide +kernel, by decide +kernel⟩, hTot.symm ▸ by decide⟩,
    ⟨vPflAcct, wLookupPfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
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

theorem wWdDispatch_flat_ok : ∃ postWd, PercolatorVault.dispatch ACC_MEM_LO wWdS0Flat = .ok () postWd :=
  of_svm_ok (by decide +kernel)

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {sg : List Pubkey} {sRev : List Pubkey} {ms : List TxAccMeta}
    (hEq : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allMetas sg sRev ms = txAccSpecsAux c2 allMetas sg sRev ms := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m (List.Mem.head _)]
    rw [hm, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} {rel : Nat}
    {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hEq : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) :
    readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p rest ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hEq p (List.Mem.head _)]
    rw [hp, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

theorem serializeTx_congr_eq {c1 c2 : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hSl : c1.slot = c2.slot) (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hRt : c1.rent = c2.rent)
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeTx c1 metas sg ix progId = serializeTx c2 metas sg ix progId ∧
    (AgaveTxBounds c1 metas sg ix → AgaveTxBounds c2 metas sg ix) := by
  have hSp : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg := txAccSpecsAux_congr hEq
  have hMem : serializeMem c1 metas sg ix progId = serializeMem c2 metas sg ix progId := by
    funext addr
    unfold serializeMem
    rw [hSp]
    split
    · rfl
    · dsimp only
      split
      · rfl
      · split
        · exact readAccsMem_congr (fun p hp => hEq p.1 (List.of_mem_zip hp).1)
        · rfl
  refine ⟨?_, fun hB => ⟨hB.1, fun m hm => ?_, hSp ▸ hB.2.2⟩⟩
  · unfold serializeTx
    rw [hMem, hSp, hSl, hTs, hEs, hEp, hLs, hRt]
  · have h1 := hB.2.1 m hm
    unfold Chain.acctOrEmpty at h1 ⊢
    rw [← hEq m hm]
    exact h1

end Percolator.Verify.TypedVaultQueueLiveWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveWitnessFixture."
