import Percolator.Verify.TypedGovDispatchStep
import Percolator.Verify.TypedGovVaultStepB3

/-!
# Reachable `escrow.unlockSlot` Upper-Bound Invariant Over Compiled History

Defines a compiled multi-step governance escrow history trace (`GovEscrowStep` / `GovEscrowTrace`)
whose transitions are:
- `govDispatchFreshLock`: real compiled `GovernanceModule.dispatch` op 1 (`LockVoteCoins`)
  initializing a fresh escrow (`magic = 0 → GOV_ESCROW_MAGIC`, `unlockSlot = 0`),
- `govDispatch`: real compiled `GovernanceModule.dispatch` (all 11 opcodes) on a live escrow,
- `slotTick`: monotonic advancement of the Agave slot clock, and
- `externalNonGovTx`: real `executeChainTxnWithCpi` execution of a non-governance program
  (`progId ≠ cfg.govProg`) obeying Agave owner isolation (deriving escrow-byte preservation).

Proves from genesis (`escrowUnlockSlot c0 = 0`) that:
1. `escrow.unlockSlot ≤ listMaxNat votedEnds` over proposals where `ownerKey` actually signed
   `CastVote` for `escrowKey` (`gov_escrow_trace_unlockSlot_le_max_voted`),
2. traces with no owner-signed `CastVote` (`votedEnds = []`) never raise `escrow.unlockSlot`
   (`gov_escrow_trace_non_owner_cannot_raise_unlockSlot`), and
3. the Agave slot clock is monotonic across the entire trace (`gov_escrow_trace_slot_mono`).
-/

namespace Percolator.Verify.TypedGovUnlockSlotTrace

open LeanSVM LeanSVM.Verify
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovDispatchStep
open Percolator.Verify.TypedGovVaultStepB3

/-- Maximum of a list of natural numbers (`0` for the empty list). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem listMaxNat_le_of_forall {xs : List Nat} {m : Nat} (h : ∀ x ∈ xs, x ≤ m) :
    listMaxNat xs ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le m
  | cons x tl ih =>
    unfold listMaxNat
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem le_listMaxNat_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ listMaxNat xs := by
  induction xs with
  | nil => cases h
  | cons y tl ih =>
    unfold listMaxNat
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hMem => exact Nat.le_trans (ih hMem) (Nat.le_max_right _ _)

/-- Deterministic `votingEndSlot` recorded by a transaction: `some prop.votingEndSlot` iff
    `ownerKey` signed a `CastVote` (`op = 4`) targeting `(escrowKey, ownerKey)` at slots `(1, 3)`
    with a slot-0 proposal account, otherwise `none`. -/
def castVoteEnd? (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (escrowKey ownerKey : Pubkey) (ix : ByteArray) : Option Nat :=
  if ownerKey ∈ sg ∧ 1 ≤ ix.size ∧ byteArrayRead ix 0 = 4 ∧
      metas[1]?.map TxAccMeta.key = some escrowKey ∧
      metas[3]?.map TxAccMeta.key = some ownerKey then
    match metas[0]?.map TxAccMeta.key with
    | some propKey => some (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat
    | none => none
  else none

/-- Agave post-instruction owner-isolation property for an arbitrary program `progId`:
    whenever `entry` succeeds under `hCpi`, every account not owned by `progId` preserves its
    `owner` and `data` bytes across `commitTx`. -/
def AgaveOwnerIsolated (progId : Pubkey) (entry : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (sPost : SvmState),
    entry ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) = .ok () sPost →
    ∀ k, (c.acctOrEmpty k).owner ≠ progId →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data

theorem executeChainTxnWithCpi_preserves_non_owner_data {progId : Pubkey}
    {entry : Ptr → SolanaM Unit} {hCpi : VerifyCpiHandler}
    (hIso : AgaveOwnerIsolated progId entry hCpi)
    (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    {k : Pubkey} (hNe : (c.acctOrEmpty k).owner ≠ progId) :
    ((executeChainTxnWithCpi c progId entry metas sg ix hCpi).acctOrEmpty k).data =
      (c.acctOrEmpty k).data := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases h : entry ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) with
  | err _ _ => rfl
  | ok u sPost =>
    cases u
    exact (hIso c metas sg ix sPost h k hNe).2

theorem executeChainTxnWithCpi_slot_eq (c : Chain) (progId : Pubkey)
    (entry : Ptr → SolanaM Unit) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId entry metas sg ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases entry ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

/-- One step of a compiled governance escrow history:
    - `govDispatchFreshLock`: fresh `LockVoteCoins` (`magic = 0 → GOV_ESCROW_MAGIC`, `unlockSlot = 0`),
    - `govDispatch`: any of all 11 compiled `GovernanceModule.dispatch` opcodes on a live escrow,
    - `slotTick`: monotonic advancement of the Agave slot clock,
    - `externalNonGovTx`: real `executeChainTxnWithCpi` execution of a non-governance program
      (`progId ≠ cfg.govProg`) obeying `AgaveOwnerIsolated` on a `govProg`-owned escrow. -/
inductive GovEscrowStep (cfg : GovRealmCfg) (escrowKey ownerKey : Pubkey) :
    Chain → Chain → Option Nat → Prop where
  | govDispatchFreshLock (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hR : GovRealmLive cfg c)
      (hB : AgaveTxBounds c metas sg ix)
      (hM0 : metas[0]?.map TxAccMeta.key = some cfg.realmKey)
      (hM1 : metas[1]?.map TxAccMeta.key = some escrowKey)
      (hM2 : metas[2]?.map TxAccMeta.key = some ownerKey)
      (hFresh : (escrowRecord c escrowKey).magic = 0)
      (hOp1 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = 1)
      (hDisp : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
      GovEscrowStep cfg escrowKey ownerKey c (commitTx c metas sg sPost) none
  | govDispatch (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hE : GovEscrowLive cfg escrowKey ownerKey c)
      (hB : AgaveTxBounds c metas sg ix)
      (hDisp : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
      GovEscrowStep cfg escrowKey ownerKey c (commitTx c metas sg sPost)
        (castVoteEnd? c metas sg escrowKey ownerKey ix)
  | slotTick (c : Chain) (newSlot : UInt64) (hMono : c.slot.toNat ≤ newSlot.toNat) :
      GovEscrowStep cfg escrowKey ownerKey c { c with slot := newSlot } none
  | externalNonGovTx (c : Chain) (progId : Pubkey) (entry : Ptr → SolanaM Unit)
      (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (hNonGov : progId ≠ cfg.govProg)
      (hEscOwn : (c.acctOrEmpty escrowKey).owner = cfg.govProg)
      (hIso : AgaveOwnerIsolated progId entry hCpi) :
      GovEscrowStep cfg escrowKey ownerKey c
        (executeChainTxnWithCpi c progId entry metas sg ix hCpi) none

/-- Multi-step compiled governance escrow trace collecting `votingEndSlot` of every proposal
    for which `ownerKey` signed a `CastVote` (`op = 4`) on `escrowKey`. -/
inductive GovEscrowTrace (cfg : GovRealmCfg) (escrowKey ownerKey : Pubkey) :
    Chain → Chain → List Nat → Prop where
  | nil (c : Chain) : GovEscrowTrace cfg escrowKey ownerKey c c []
  | step {c0 c1 c2 : Chain} {vs : List Nat} {v? : Option Nat}
      (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c1 vs)
      (hStep : GovEscrowStep cfg escrowKey ownerKey c1 c2 v?) :
      GovEscrowTrace cfg escrowKey ownerKey c0 c2
        (match v? with | none => vs | some v => v :: vs)

/-- Fresh `LockVoteCoins` (`magic = 0`) initializes `GovEscrowLive cfg escrowKey ownerKey` with
    `unlockSlot = 0` and positive locked amount backed by a real SPL transfer into the vault. -/
theorem gov_fresh_lock_initializes_live {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hM0 : metas[0]?.map TxAccMeta.key = some cfg.realmKey)
    (hM1 : metas[1]?.map TxAccMeta.key = some escrowKey)
    (hM2 : metas[2]?.map TxAccMeta.key = some ownerKey)
    (hFresh : (escrowRecord c escrowKey).magic = 0)
    (hOp1 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = 1)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovEscrowLive cfg escrowKey ownerKey c' ∧
    escrowUnlockSlot c' escrowKey = 0 ∧
    0 < (escrowRecord c' escrowKey).amount.toNat ∧
    (splTokenAmount c' cfg.vaultKey).toNat =
      (splTokenAmount c cfg.vaultKey).toNat + (escrowRecord c' escrowKey).amount.toNat := by
  obtain ⟨_, hRoute⟩ := govOpPrefix_serializeTx hB hDisp
  rcases route_cases hRoute with
    ⟨h0, _⟩ | ⟨_, hOp⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ |
    ⟨h6, _⟩ | ⟨h7, _⟩ | ⟨h8, _⟩ | ⟨h9, _⟩ | ⟨h10, _⟩
  · exact absurd (hOp1.2.symm.trans h0) (by decide)
  · exact op1_fresh_lock_init_live hR hB hM0 hM1 hM2 hFresh hOp
  · exact absurd (hOp1.2.symm.trans h2) (by decide)
  · exact absurd (hOp1.2.symm.trans h3) (by decide)
  · exact absurd (hOp1.2.symm.trans h4) (by decide)
  · exact absurd (hOp1.2.symm.trans h5) (by decide)
  · exact absurd (hOp1.2.symm.trans h6) (by decide)
  · exact absurd (hOp1.2.symm.trans h7) (by decide)
  · exact absurd (hOp1.2.symm.trans h8) (by decide)
  · exact absurd (hOp1.2.symm.trans h9) (by decide)
  · exact absurd (hOp1.2.symm.trans h10) (by decide)

private theorem step_unlockSlot_bound {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c1 c2 : Chain} {v? : Option Nat} (hWf : cfg.WellFormed)
    (hStep : GovEscrowStep cfg escrowKey ownerKey c1 c2 v?) :
    (escrowUnlockSlot c2 escrowKey).toNat ≤
      max (escrowUnlockSlot c1 escrowKey).toNat (v?.getD 0) := by
  cases hStep with
  | govDispatchFreshLock metas sg ix sPost hR hB hM0 hM1 hM2 hFresh hOp1 hDisp =>
    have hInit := gov_fresh_lock_initializes_live hR hB hM0 hM1 hM2 hFresh hOp1 hDisp
    rw [hInit.2.1]
    exact Nat.zero_le _
  | govDispatch metas sg ix sPost hE hB hDisp =>
    rcases gov_dispatch_escrow_step_pres hWf hE hB hDisp with
      hData | ⟨-, hEq⟩ | ⟨hSig, hIx1, hOp4, hM1, hM3, propKey, hM0, -, hMax⟩ | ⟨-, -, -, hZero⟩
    · simp only [escrowUnlockSlot, escrowRecord, hData]
      exact Nat.le_max_left _ _
    · rw [hEq]
      exact Nat.le_max_left _ _
    · have hEnd : castVoteEnd? c1 metas sg escrowKey ownerKey ix =
          some (GovProposal.readBytes (c1.acctOrEmpty propKey).data).votingEndSlot.toNat := by
        unfold castVoteEnd?
        simp only [hSig, hIx1, hOp4, hM1, hM3, and_self, ↓reduceIte, hM0]
      rw [hEnd, hMax]
      exact Nat.le_refl _
    · rw [hZero]
      exact Nat.zero_le _
  | slotTick _ _ =>
    exact Nat.le_max_left _ _
  | externalNonGovTx progId entry metas sg ix hCpi hNonGov hEscOwn hIso =>
    have hNe : (c1.acctOrEmpty escrowKey).owner ≠ progId := hEscOwn ▸ hNonGov.symm
    have hOwnerPres := executeChainTxnWithCpi_preserves_non_owner_data hIso c1 metas sg ix hNe
    simp only [escrowUnlockSlot, escrowRecord, hOwnerPres]
    exact Nat.le_max_left _ _

/-- **General Reachable `unlockSlot` Bound**: Over any compiled `GovEscrowTrace` from `c0` to `c`
    (including fresh-lock initialization from `magic = 0`),
    `escrow.unlockSlot ≤ max (escrowUnlockSlot c0 escrowKey) (listMaxNat votedEnds)`. -/
theorem gov_escrow_trace_unlockSlot_le_max {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c0 c : Chain} {votedEnds : List Nat} (hWf : cfg.WellFormed)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds) :
    (escrowUnlockSlot c escrowKey).toNat ≤
      max (escrowUnlockSlot c0 escrowKey).toNat (listMaxNat votedEnds) := by
  induction hTr with
  | nil => exact Nat.le_max_left _ _
  | @step c1 c2 vs v? _ hStep ih =>
    have hS := step_unlockSlot_bound hWf hStep
    cases v? with
    | none =>
      simp only [Option.getD_none] at hS
      dsimp only
      omega
    | some v =>
      simp only [Option.getD_some, listMaxNat] at hS ⊢
      omega

/-- **Reachable Genesis `unlockSlot` Invariant**: From genesis (`escrowUnlockSlot c0 = 0`), after
    any sequence of fresh-lock init, compiled `GovernanceModule.dispatch` txs, slot ticks, and
    non-governance txs, `escrow.unlockSlot ≤ listMaxNat votedEnds`. -/
theorem gov_escrow_trace_unlockSlot_le_max_voted {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c0 c : Chain} {votedEnds : List Nat} (hWf : cfg.WellFormed)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds)
    (hInit : escrowUnlockSlot c0 escrowKey = 0) :
    (escrowUnlockSlot c escrowKey).toNat ≤ listMaxNat votedEnds := by
  have h := gov_escrow_trace_unlockSlot_le_max hWf hTr
  rw [hInit] at h
  simpa using h

/-- **No-Owner-Vote Non-Interference Over Traces**: If no owner-signed `CastVote` on `escrowKey`
    occurred along a compiled `GovEscrowTrace` (`votedEnds = []`), `escrow.unlockSlot` never rose. -/
theorem gov_escrow_trace_non_owner_cannot_raise_unlockSlot {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c0 c : Chain} (hWf : cfg.WellFormed)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c []) :
    (escrowUnlockSlot c escrowKey).toNat ≤ (escrowUnlockSlot c0 escrowKey).toNat := by
  have h := gov_escrow_trace_unlockSlot_le_max hWf hTr
  simpa [listMaxNat] using h

/-- **Slot Monotonicity Over Traces**: Every step of `GovEscrowTrace` preserves monotonic slot order. -/
theorem gov_escrow_trace_slot_mono {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c0 c : Chain} {votedEnds : List Nat}
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds) :
    c0.slot.toNat ≤ c.slot.toNat := by
  induction hTr with
  | nil => exact Nat.le_refl _
  | @step c1 c2 _ _ _ hStep ih =>
    cases hStep with
    | govDispatchFreshLock _ _ _ _ _ _ _ _ _ _ _ _ => exact ih
    | govDispatch _ _ _ _ _ _ _ => exact ih
    | slotTick _ hMono => exact Nat.le_trans ih hMono
    | externalNonGovTx progId entry metas sg ix hCpi _ _ _ =>
      rw [executeChainTxnWithCpi_slot_eq c1 progId entry metas sg ix hCpi]
      exact ih

end Percolator.Verify.TypedGovUnlockSlotTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockSlotTrace."
