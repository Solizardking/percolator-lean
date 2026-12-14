import Percolator.Verify.TypedGovDispatchStep

/-!
# Reachable `escrow.unlockSlot` Upper-Bound Invariant Over Compiled History

Defines a compiled multi-step governance escrow history trace (`GovEscrowStep` / `GovEscrowTrace`)
whose transitions are:
- real compiled `GovernanceModule.dispatch` executions committed via `commitTx`,
- monotonic slot clock advances (`slotTick`), and
- non-`govProg` external transactions (`externalTx`, preserving `govProg`-owned escrow bytes).

Proves from genesis (`escrowUnlockSlot c0 = 0`) that:
1. `escrow.unlockSlot ≤ listMaxNat votedEnds` over the proposals on which `ownerKey` actually
   signed `CastVote` (`gov_escrow_trace_unlockSlot_le_max_voted`), and
2. traces with no owner-signed `CastVote` (`votedEnds = []`) never raise `escrow.unlockSlot`
   (`gov_escrow_trace_non_owner_cannot_raise_unlockSlot`).
-/

namespace Percolator.Verify.TypedGovUnlockSlotTrace

open LeanSVM LeanSVM.Verify
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovDispatchStep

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
    `ownerKey` signed a `CastVote` (`op = 4`) whose slot-0 account exists, otherwise `none`. -/
def castVoteEnd? (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ownerKey : Pubkey)
    (ix : ByteArray) : Option Nat :=
  if ownerKey ∈ sg ∧ 1 ≤ ix.size ∧ byteArrayRead ix 0 = 4 then
    match metas[0]?.map TxAccMeta.key with
    | some propKey => some (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat
    | none => none
  else none

/-- One step of a compiled governance escrow history:
    - `govDispatch`: real compiled `GovernanceModule.dispatch` + `commitTx` on any bounded tx,
    - `slotTick`: monotonic advancement of the chain slot clock,
    - `externalTx`: any non-`govProg` transaction (cannot mutate `govProg`-owned escrow data). -/
inductive GovEscrowStep (cfg : GovRealmCfg) (escrowKey ownerKey : Pubkey) :
    Chain → Chain → Option Nat → Prop where
  | govDispatch (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hE : GovEscrowLive cfg escrowKey ownerKey c)
      (hB : AgaveTxBounds c metas sg ix)
      (hDisp : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
      GovEscrowStep cfg escrowKey ownerKey c (commitTx c metas sg sPost)
        (castVoteEnd? c metas sg ownerKey ix)
  | slotTick (c : Chain) (newSlot : UInt64) (hMono : c.slot.toNat ≤ newSlot.toNat) :
      GovEscrowStep cfg escrowKey ownerKey c { c with slot := newSlot } none
  | externalTx (c c' : Chain)
      (hOwnerPres : (c'.acctOrEmpty escrowKey).data = (c.acctOrEmpty escrowKey).data) :
      GovEscrowStep cfg escrowKey ownerKey c c' none

/-- Multi-step compiled governance escrow trace collecting `votingEndSlot` of every proposal
    for which `ownerKey` signed a `CastVote` (`op = 4`). -/
inductive GovEscrowTrace (cfg : GovRealmCfg) (escrowKey ownerKey : Pubkey) :
    Chain → Chain → List Nat → Prop where
  | nil (c : Chain) : GovEscrowTrace cfg escrowKey ownerKey c c []
  | step {c0 c1 c2 : Chain} {vs : List Nat} {v? : Option Nat}
      (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c1 vs)
      (hStep : GovEscrowStep cfg escrowKey ownerKey c1 c2 v?) :
      GovEscrowTrace cfg escrowKey ownerKey c0 c2
        (match v? with | none => vs | some v => v :: vs)

private theorem step_unlockSlot_bound {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c1 c2 : Chain} {v? : Option Nat} (hWf : cfg.WellFormed)
    (hStep : GovEscrowStep cfg escrowKey ownerKey c1 c2 v?) :
    (escrowUnlockSlot c2 escrowKey).toNat ≤
      max (escrowUnlockSlot c1 escrowKey).toNat (v?.getD 0) := by
  cases hStep with
  | govDispatch metas sg ix sPost hE hB hDisp =>
    rcases gov_dispatch_escrow_step_pres hWf hE hB hDisp with
      hData | ⟨-, hEq⟩ | ⟨hSig, hIx1, hOp4, propKey, hM0, -, hMax⟩ | ⟨-, -, -, hZero⟩
    · simp only [escrowUnlockSlot, escrowRecord, hData]
      exact Nat.le_max_left _ _
    · rw [hEq]
      exact Nat.le_max_left _ _
    · have hEnd : castVoteEnd? c1 metas sg ownerKey ix =
          some (GovProposal.readBytes (c1.acctOrEmpty propKey).data).votingEndSlot.toNat := by
        unfold castVoteEnd?
        simp only [hSig, hIx1, hOp4, and_self, ↓reduceIte, hM0]
      rw [hEnd, hMax]
      exact Nat.le_refl _
    · rw [hZero]
      exact Nat.zero_le _
  | slotTick _ _ =>
    exact Nat.le_max_left _ _
  | @externalTx _ hOwnerPres =>
    simp only [escrowUnlockSlot, escrowRecord, hOwnerPres]
    exact Nat.le_max_left _ _

/-- **General Reachable `unlockSlot` Bound**: Over any compiled `GovEscrowTrace` from `c0` to `c`,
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
    any sequence of compiled `GovernanceModule.dispatch` transactions, slot ticks, and external
    transactions, `escrow.unlockSlot ≤ listMaxNat votedEnds` over the proposals on which `ownerKey`
    actually signed `CastVote`. -/
theorem gov_escrow_trace_unlockSlot_le_max_voted {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c0 c : Chain} {votedEnds : List Nat} (hWf : cfg.WellFormed)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c votedEnds)
    (hInit : escrowUnlockSlot c0 escrowKey = 0) :
    (escrowUnlockSlot c escrowKey).toNat ≤ listMaxNat votedEnds := by
  have h := gov_escrow_trace_unlockSlot_le_max hWf hTr
  rw [hInit] at h
  simpa using h

/-- **No-Owner-Vote Non-Interference Over Traces**: If no owner-signed `CastVote` occurred along
    a compiled `GovEscrowTrace` (`votedEnds = []`), then `escrow.unlockSlot` never increased. -/
theorem gov_escrow_trace_non_owner_cannot_raise_unlockSlot {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c0 c : Chain} (hWf : cfg.WellFormed)
    (hTr : GovEscrowTrace cfg escrowKey ownerKey c0 c []) :
    (escrowUnlockSlot c escrowKey).toNat ≤ (escrowUnlockSlot c0 escrowKey).toNat := by
  have h := gov_escrow_trace_unlockSlot_le_max hWf hTr
  simpa [listMaxNat] using h

end Percolator.Verify.TypedGovUnlockSlotTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockSlotTrace."
