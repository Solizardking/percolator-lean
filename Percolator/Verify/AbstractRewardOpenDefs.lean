import Percolator.Core.Dispatch
import Percolator.Verify.AbstractRewardAccountComplete
import Percolator.Verify.AbstractRewardDbWorld

/-!
Linked-CPI `RewardModule` execution and open-world Agave foreign steps (Issue #151):
- `rewardLinkedCpi coreProgId`: `calleeLinkedProgramCpiHandler` routing Core CPIs to compiled
  `Percolator.Core.dispatch` (Op 21 `handleClaimReward`) and delegating SPL Token CPIs to
  `defaultCpiHandler`.
- `RewardDbForeignStep`: arbitrary foreign Agave steps limited ONLY by Solana account ownership
  (non-`L.progId` accounts mutate freely, fresh zero-initialized `L.progId` accounts may be
  assigned) and SPL PDA vault custody (quote/target vaults may be credited, never debited).
- `OpenRewardDbStep` / `OpenRewardDbTrace`: real-funding linked-CPI trace relation.
-/
namespace Percolator.Verify.AbstractRewardOpenDefs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld

/-- Linked CPI handler routing `coreProgId` invocations to compiled `Percolator.Core.dispatch`
and all other invocations (SPL Token / System) to `defaultCpiHandler`. -/
def rewardLinkedCpi (coreProgId : Pubkey) : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler coreProgId Percolator.Core.dispatch defaultCpiHandler

/-- Freshly serialized transaction state linked to `Percolator.Core.dispatch` at `coreProgId`,
with Agave `.committed` writeback enabled for `coreProgId`. -/
def serializeLinked (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c : AccountDb) : SvmState :=
  { serializeTxWithCpi c tx.metas tx.signers tx.ix L.progId (rewardLinkedCpi coreProgId) with
    linkedCalleeProgs := [pubkeyToBytes coreProgId] }

/-- Execute one freshly serialized compiled `RewardModule` transaction under `rewardLinkedCpi`. -/
def executeLinked (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c : AccountDb) : AccountDb :=
  match RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) with
  | .ok () post => commitTx c tx.metas tx.signers post
  | .err _ _ => c

/-- Successful compiled `RewardModule` execution under `rewardLinkedCpi`. -/
def SucceedsLinked (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c d : AccountDb) : Prop :=
  (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey ∧
  ∃ post, RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) = .ok () post ∧
    d = commitTx c tx.metas tx.signers post

/-- Distinct program identities separating RewardModule, Percolator Core, and SPL Token. -/
def CoreProgramIdsDistinct (L : RewardDbLayout) (coreProgId : Pubkey) : Prop :=
  coreProgId ≠ L.progId ∧ coreProgId ≠ splTokenProgId ∧ coreProgId ≠ splToken2022ProgId

/-- Failed linked dispatches roll back the persistent database identically. -/
theorem revertLinked {tx : RewardDbTxn} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {code : UInt64} {failed : SvmState}
    (run : RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) = .err code failed) :
    executeLinked tx L coreProgId c = c := by
  unfold executeLinked
  rw [run]

/-- Memory of `serializeLinked` is identical to `tx.serialize L c`. -/
theorem serializeLinked_mem (tx : RewardDbTxn) (L : RewardDbLayout) (coreProgId : Pubkey)
    (c : AccountDb) :
    (serializeLinked tx L coreProgId c).mem = (tx.serialize L c).mem := by
  simp [serializeLinked, RewardDbTxn.serialize, serializeTxWithCpi]

/-- Arbitrary foreign Agave step limited ONLY by Solana account ownership and SPL PDA custody.
Every non-`L.progId`, non-vault account (Core Dex/Market/Portfolio, Vault, Insurance, Matcher,
oracles, user wallets) may mutate arbitrarily. -/
structure RewardDbForeignStep (L : RewardDbLayout) (c d : AccountDb) : Prop where
  owned : ∀ k, dbOwner c k = L.progId → dbOwner d k = L.progId ∧ dbData d k = dbData c k
  freshOwned : ∀ k, dbOwner c k ≠ L.progId → dbOwner d k = L.progId →
    ∀ i, byteArrayRead (dbData d k) i = 0
  vaultOwner : ∀ k, (k = L.quoteVaultKey ∨ k = L.targetEscrowKey) → dbOwner d k = dbOwner c k
  vaultData : ∀ k, (k = L.quoteVaultKey ∨ k = L.targetEscrowKey) →
    ∀ i, (i < 64 ∨ 72 ≤ i) → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i
  quoteNonDec : bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey
  targetNonDec : bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey
  slotMono : c.slot ≤ d.slot

/-- Every legacy `RewardDbDonation` is a special case of `RewardDbForeignStep`. -/
theorem RewardDbDonation.toForeignStep {L : RewardDbLayout} {c d : AccountDb}
    (inv : RewardDbInv L c) (don : RewardDbDonation L c d) : RewardDbForeignStep L c d := by
  refine ⟨?_, ?_, ?_, don.vaultData, don.quote, don.target, don.slotMono⟩
  · intro k hOwn
    have hNe := inv.binding.not_vault hOwn
    exact ⟨(don.owners k).trans hOwn, don.other k hNe.1 hNe.2⟩
  · intro k hNe hOwn
    exact False.elim (hNe ((don.owners k).symm.trans hOwn))
  · intro k _
    exact don.owners k

/-- Open-world, real-funding database transition relation: every `RewardModule` transaction runs
under `rewardLinkedCpi coreProgId` (so `StartEpoch` supports both rollover-only starts and
`pulled > 0` claims via compiled `Core.dispatch` Op 21 `handleClaimReward`) and interleaves freely
with arbitrary `RewardDbForeignStep` transactions touching Core, Vault, Insurance, or oracles. -/
inductive OpenRewardDbStep (authPda coreProgId : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (unsigned : authPda ∉ tx.signers)
      (opcode : byteArrayRead tx.ix 0 = 0) (bound : tx.Bound L c)
      (run : SucceedsLinked tx L coreProgId c d) :
      OpenRewardDbStep authPda coreProgId L c L.init d
  | startEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey : Pubkey)
      (unsigned : authPda ∉ tx.signers)
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 1) (bound : tx.Bound L c)
      (run : SucceedsLinked tx L coreProgId c d) :
      OpenRewardDbStep authPda coreProgId L c (L.start epKey) d
  | submitBid {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey rcKey : Pubkey) (unsigned : authPda ∉ tx.signers)
      (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 2) (bound : tx.Bound L c)
      (run : SucceedsLinked tx L coreProgId c d) :
      OpenRewardDbStep authPda coreProgId L c (L.bid rcKey) d
  | settleEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey : Pubkey) (unsigned : authPda ∉ tx.signers)
      (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 3) (bound : tx.Bound L c)
      (run : SucceedsLinked tx L coreProgId c d) :
      OpenRewardDbStep authPda coreProgId L c (L.settle epKey) d
  | claimQuote {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey rcKey : Pubkey)
      (before after : List (Pubkey × List Pubkey)) (pre rest : List Pubkey)
      (unsigned : authPda ∉ tx.signers)
      (split : L.settledEpochs = before ++ (epKey, pre ++ rcKey :: rest) :: after)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 4) (bound : tx.Bound L c)
      (run : SucceedsLinked tx L coreProgId c d) :
      OpenRewardDbStep authPda coreProgId L c
        { L with settledEpochs := before ++ (epKey, pre ++ rest) :: after } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn}
      (code : UInt64) (failed : SvmState)
      (unsigned : authPda ∉ tx.signers) (bound : tx.Bound L c)
      (run : RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) = .err code failed) :
      OpenRewardDbStep authPda coreProgId L c L c
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      OpenRewardDbStep authPda coreProgId L c L { c with slot := next }
  | foreign {L : RewardDbLayout} {c d : AccountDb} (step : RewardDbForeignStep L c d) :
      OpenRewardDbStep authPda coreProgId L c L d

/-- Reflexive-transitive closure of open-world, real-funding database executions. -/
inductive OpenRewardDbTrace (authPda coreProgId : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : OpenRewardDbTrace authPda coreProgId L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb} :
      OpenRewardDbTrace authPda coreProgId L₀ c L₁ d →
      OpenRewardDbStep authPda coreProgId L₁ d L₂ e →
      OpenRewardDbTrace authPda coreProgId L₀ c L₂ e

theorem OpenRewardDbTrace.append {authPda coreProgId : Pubkey} {L₀ L₁ L₂ : RewardDbLayout}
    {c d e : AccountDb} (first : OpenRewardDbTrace authPda coreProgId L₀ c L₁ d)
    (second : OpenRewardDbTrace authPda coreProgId L₁ d L₂ e) :
    OpenRewardDbTrace authPda coreProgId L₀ c L₂ e := by
  induction second with
  | refl => exact first
  | step _ next ih => exact .step (ih first) next

end Percolator.Verify.AbstractRewardOpenDefs

#print axioms Percolator.Verify.AbstractRewardOpenDefs.revertLinked
#print axioms Percolator.Verify.AbstractRewardOpenDefs.RewardDbDonation.toForeignStep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenDefs."
