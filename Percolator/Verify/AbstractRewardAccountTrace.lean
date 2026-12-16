import Percolator.Verify.AbstractRewardAccountReadback

/-!
Persistent reward database transition relation (`RewardDbStep` / `RewardDbTrace`),
unsolicited donations, claim liveness, and native limitation of `SinkIn`.
-/
namespace Percolator.Verify.AbstractRewardAccountTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback

/-- Claim liveness uses the current database invariant, without a trace back to initialization. -/
theorem rewardDbTrace_claimQuote_liveness {L : RewardDbLayout} {cN : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (inv : RewardDbInv L cN) (reads : RewardDbReadback L cN view (tx.serialize L cN))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L cN) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L cN) = .ok () post ∧
      tx.Succeeds L cN (commitTx cN tx.metas tx.signers post) ∧
      tx.execute L cN = commitTx cN tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L cN) post := by
  have h := inv.atViews reads
  have epoch : (ep, pre ++ rc :: rest) ∈ (L.atViews view).settledEpochs :=
    inputs.accounts.split ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨post, handler, effect⟩ := handleClaimQuote_exists_from_inv h epoch
    (List.mem_append_right _ List.mem_cons_self)
    inputs.valid inputs.len inputs.h0 inputs.h1 inputs.h2 inputs.h3 inputs.h4 inputs.h5 inputs.h6
    inputs.h7 inputs.h8 inputs.G inputs.room inputs.lam inputs.denomFit inputs.credit inputs.spl0
    inputs.base inputs.linked inputs.callerLen inputs.pda inputs.off
  have run := (compiled_claim_iff inputs.entry).mpr handler
  have succeeds : tx.Succeeds L cN (commitTx cN tx.metas tx.signers post) := ⟨cfgMeta, post, run, rfl⟩
  exact ⟨post, run, succeeds, succeeds.execute, effect⟩

/-- External donations increase vault balances while preserving all other persistent data reads. -/
structure RewardDbDonation (L : RewardDbLayout) (c d : AccountDb) : Prop where
  vaultData : ∀ key, (key = L.quoteVaultKey ∨ key = L.targetEscrowKey) →
    ∀ i, (i < 64 ∨ 72 ≤ i) → byteArrayRead (dbData d key) i = byteArrayRead (dbData c key) i
  other : ∀ key, key ≠ L.quoteVaultKey → key ≠ L.targetEscrowKey → dbData d key = dbData c key
  quote : (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat ≤
    (dbWord d L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
  target : (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat ≤
    (dbWord d L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat
  accounting : ∀ key, key = L.cfgKey ∨ key ∈ L.activeEpoch?.toList ∨
    key ∈ L.settledEpochs.map Prod.fst ∨ key ∈ L.receipts → dbData d key = dbData c key
  slotMono : c.slot ≤ d.slot
  owners : ∀ key, dbOwner d key = dbOwner c key

/-- Unsolicited vault deposits preserve reward solvency and every tracked receipt obligation. -/
theorem RewardDbDonation.preserves_inv {L : RewardDbLayout} {c d : AccountDb}
    (increase : RewardDbDonation L c d) (h : RewardDbInv L c) : RewardDbInv L d := by
  have cfgData := increase.accounting L.cfgKey (Or.inl rfl)
  have cfg (off : UInt64) : dbWord d L.cfgKey off = dbWord c L.cfgKey off := by
    simp only [dbWord, cfgData]
  have activeData (ep : Pubkey) (active : L.activeEpoch? = some ep) : dbData d ep = dbData c ep :=
    increase.accounting ep (Or.inr (Or.inl (by simp only [active, Option.toList_some, List.mem_singleton])))
  have settledData (p : Pubkey × List Pubkey) (hp : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    increase.accounting p.1 (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hp))))
  have activeEq {ep : Pubkey} (active : L.activeEpoch? = some ep) :
      dbEpoch d ep L.activeReceipts = dbEpoch c ep L.activeReceipts :=
    dbEpoch_congr (activeData ep active) fun rc hr =>
      increase.accounting rc (Or.inr (Or.inr (Or.inr (List.mem_append_left _ hr))))
  have settledEq {p : Pubkey × List Pubkey} (hp : p ∈ L.settledEpochs) :
      dbEpoch d p.1 p.2 = dbEpoch c p.1 p.2 :=
    dbEpoch_congr (settledData p hp) fun rc hr =>
      increase.accounting rc (Or.inr (Or.inr (Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hr⟩)))))
  have liability : L.liability d = L.liability c := by
    unfold RewardDbLayout.liability RewardDbLayout.epochs
    congr 2
    exact List.map_congr_left fun p hp => settledEq hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.epochDistinct, h.receiptDistinct, h.inactiveReceipts, ?_⟩
  · rw [cfg, cfg, cfg]
    exact Nat.le_trans h.quoteBacking increase.quote
  · intro ep active
    have eqData : dbWord d ep EpochOff.totalBids = dbWord c ep EpochOff.totalBids := by
      simp only [dbWord, activeData ep active]
    rw [eqData]
    exact Nat.le_trans (h.targetBacking ep active) increase.target
  · intro ep active
    simpa only [dbByte, activeData ep active] using h.activeOpen ep active
  · intro ep active
    rw [activeEq active, cfg]
    exact h.activeAccounting ep active
  · intro inactive
    rw [cfg]
    exact h.inactive inactive
  · intro p hp
    simpa only [settledEq hp, dbByte, settledData p hp] using h.epochs p hp
  · rw [liability, cfg]
    exact h.pendingBacking
  · refine ⟨h.binding.notToken, h.binding.notToken2022, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (increase.owners _).trans h.binding.cfgOwner
    · exact (increase.owners _).trans h.binding.quoteOwner
    · simpa only [increase.owners] using h.binding.targetOwner
    · exact fun ep active => (increase.owners _).trans (h.binding.activeOwner ep active)
    · exact fun p hp => (increase.owners _).trans (h.binding.settledOwner p hp)
    · exact fun rc hr => (increase.owners _).trans (h.binding.receiptOwner rc hr)
    · simpa only [dbPubkey, cfg] using h.binding.quoteKey
    · simpa only [dbPubkey, cfg] using h.binding.targetKey

/-- The dependency names its strict Agave contract `CpiPolicyAgaveStrict`. -/
abbrev CpiAgaveStrict := CpiPolicyAgaveStrict

/-- Bind the accounting slots to persistent identities before running a compiled opcode. -/
structure _root_.Percolator.Verify.AbstractRewardAccountReadback.RewardDbTxn.Bound
    (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) : Prop where
  bounds : AgaveTxBounds c tx.metas tx.signers tx.ix
  cfg : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey
  initQuote : byteArrayRead tx.ix 0 = 0 → (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey
  initTarget : byteArrayRead tx.ix 0 = 0 → (tx.metas[10]?).map TxAccMeta.key = some L.targetEscrowKey
  startQuote : byteArrayRead tx.ix 0 = 1 → (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey
  bidTarget : byteArrayRead tx.ix 0 = 2 → (tx.metas[5]?).map TxAccMeta.key = some L.targetEscrowKey
  settleTarget : byteArrayRead tx.ix 0 = 3 → (tx.metas[3]?).map TxAccMeta.key = some L.targetEscrowKey
  claimQuote : byteArrayRead tx.ix 0 = 4 → (tx.metas[5]?).map TxAccMeta.key = some L.quoteVaultKey
  cpi : CpiAgaveStrict L.progId defaultCpiHandler

/-- Successful opcodes use freshly serialized transactions. Receipt-list completeness is not assumed. -/
inductive RewardDbStep : RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (opcode : byteArrayRead tx.ix 0 = 0) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c L.init d
  | startEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey : Pubkey)
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 1) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.start epKey) d
  | submitBid {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey rcKey : Pubkey) (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 2) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.bid rcKey) d
  | settleEpoch {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn}
      (epKey : Pubkey) (active : L.activeEpoch? = some epKey)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (opcode : byteArrayRead tx.ix 0 = 3) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c (L.settle epKey) d
  | claimQuote {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} (epKey rcKey : Pubkey)
      (before after : List (Pubkey × List Pubkey)) (pre rest : List Pubkey)
      (split : L.settledEpochs = before ++ (epKey, pre ++ rcKey :: rest) :: after)
      (epochMeta : (tx.metas[1]?).map TxAccMeta.key = some epKey)
      (receiptMeta : (tx.metas[2]?).map TxAccMeta.key = some rcKey)
      (opcode : byteArrayRead tx.ix 0 = 4) (bound : tx.Bound L c) (run : tx.Succeeds L c d) :
      RewardDbStep L c { L with settledEpochs := before ++ (epKey, pre ++ rest) :: after } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} (code : UInt64) (failed : SvmState)
      (bound : tx.Bound L c)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      RewardDbStep L c L c
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      RewardDbStep L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) : RewardDbStep L c L d

inductive RewardDbTrace : RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : RewardDbTrace L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb} :
      RewardDbTrace L₀ c L₁ d → RewardDbStep L₁ d L₂ e → RewardDbTrace L₀ c L₂ e

theorem RewardDbTrace.append {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
    (first : RewardDbTrace L₀ c L₁ d) (second : RewardDbTrace L₁ d L₂ e) :
    RewardDbTrace L₀ c L₂ e := by
  induction second with
  | refl => exact first
  | step _ step ih => exact (ih first).step step

/-- The current sink certificate is inconsistent with a native SPL source account. -/
theorem sinkIn_excludes_native {s : SvmState} {cfg esc tm tp au sink : AccountView} {tot : UInt64}
    (input : Percolator.Verify.AbstractRewardSettleAndTrace.SinkIn s cfg esc tm tp au sink tot)
    (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False :=
  native input.spl.sourceNonNative

end Percolator.Verify.AbstractRewardAccountTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountTrace."
