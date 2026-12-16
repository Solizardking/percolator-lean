import Percolator.Verify.AbstractInsuranceSpecs
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene
/-!
# Share-ledger accounting over compiled chain transactions
The compiled step relations below contain executions and Agave external steps only.
They contain no share equations, receipt enumeration certificates, or invariant
preservation hypotheses. Receipt enumeration includes every program-owned receipt
with the correct size, magic, and pool binding. The dead-share slack is an explicit
parameter. It is zero before bootstrap. The first deposit sets it to pre-deposit
NAV + DEAD_INS_SHARES (exactly 1000 at zero NAV), and every later transaction
keeps it immutable. DeadPhase records admissibility, not the bootstrap history.
The accounting and enumeration lemmas are separate from the compiled step relation.
This module proves complete receipt enumeration across arbitrary compiled traces,
and full ledger preservation for external/frame and reverted transactions. Successful
handler-to-ledger refinement is still required before claiming trace preservation
for arbitrary successful dispatches or closing issue #112.
Both invariants require a live serialized pool or vault, in addition to complete
receipt enumeration. In particular, an uninitialized receipt buffer cannot serve
as the tracked pool. CPI policy alone still leaves self-invocation unconstrained,
so successful handler refinement also needs to establish that CPI targets are
external, or use a policy that constrains self-invocation.
-/
namespace Percolator.Verify.AbstractShareLedgerTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
theorem sumMap_congr {keys : List Pubkey} {f g : Pubkey → Nat}
    (h : ∀ x ∈ keys, g x = f x) : (keys.map g).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    have ha : g a = f a := h a (List.mem_cons_self)
    have hs : (keys.map g).sum = (keys.map f).sum := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    rw [ha, hs]
theorem sumMap_replace {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    (hnd : keys.Nodup) (hk : k ∈ keys) (h : ∀ x ∈ keys, x ≠ k → g x = f x) :
    (keys.map g).sum + f k = (keys.map f).sum + g k := by
  induction keys with
  | nil => cases hk
  | cons a keys ih =>
    by_cases hak : a = k
    · subst hak
      have hnd' : keys.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ keys := (List.nodup_cons.mp hnd).1
      have hs : (keys.map g).sum = (keys.map f).sum :=
        sumMap_congr (fun x hx => h x (List.mem_cons_of_mem a hx) (fun hxka => hna (hxka ▸ hx)))
      simp only [List.map_cons, List.sum_cons]
      rw [hs]
      omega
    · have hnd' : keys.Nodup := (List.nodup_cons.mp hnd).2
      have hmem : k ∈ keys := by
        cases List.mem_cons.mp hk with
        | inl hhead => exact absurd hhead (fun hkk => hak hkk.symm)
        | inr htail => exact htail
      have hih := ih hnd' hmem (fun x hx hxk => h x (List.mem_cons_of_mem a hx) hxk)
      have ha : g a = f a := h a (List.mem_cons_self) hak
      simp only [List.map_cons, List.sum_cons]
      omega
theorem le_sumMap_of_mem {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (hk : k ∈ keys) : f k ≤ (keys.map f).sum := by
  revert hk
  induction keys with
  | nil =>
    intro hk
    cases hk
  | cons a keys ih =>
    intro hk
    cases List.mem_cons.mp hk with
    | inl hhead =>
      subst hhead
      simp only [List.map_cons, List.sum_cons]
      omega
    | inr htail =>
      have hle := ih htail
      simp only [List.map_cons, List.sum_cons]
      omega
/-- Insurance pool `totalShares` word read from its serialized account. -/
def insTotalShares (c : Chain) (pool : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.totalShares.toNat).toNat
/-- Insurance pool `withdrawDelaySlots` word read from its serialized account. -/
def insDelayOf (c : Chain) (pool : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.withdrawDelaySlots.toNat).toNat
/-- Insurance receipt `shares` word read from its serialized account. -/
def insSharesOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data InsRecOff.shares.toNat).toNat
/-- Insurance receipt `pendingWithdrawShares` word from its serialized account. -/
def insPendingOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data InsRecOff.pendingWithdrawShares.toNat).toNat
/-- Sum of `shares` over the live receipt keys of one insurance pool. -/
def insSharesSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (insSharesOf c)).sum
/-- Sum of `pendingWithdrawShares` over the live receipt keys of one pool. -/
def insPendingSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (insPendingOf c)).sum
/-- Vault `totalShares` word read from its serialized account. -/
def vaultTotalShares (c : Chain) (vault : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalShares.toNat).toNat
/-- Vault `totalPendingShares` word read from its serialized account. -/
def vaultTotalPendingShares (c : Chain) (vault : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat).toNat
/-- Vault receipt `shares` word read from its serialized account. -/
def vaultSharesOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data PvRecOff.shares.toNat).toNat
/-- Vault receipt `pendingWithdrawShares` word from its serialized account. -/
def vaultPendingOf (c : Chain) (k : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty k).data PvRecOff.pendingWithdrawShares.toNat).toNat
/-- Sum of `shares` over the live receipt keys of one vault. -/
def vaultSharesSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (vaultSharesOf c)).sum
/-- Sum of `pendingWithdrawShares` over the live receipt keys of one vault. -/
def vaultPendingSum (c : Chain) (keys : List Pubkey) : Nat :=
  (keys.map (vaultPendingOf c)).sum
/-- Serialized receipt identity. Lamports do not determine whether a receipt is live. -/
structure ReceiptLayout where
  size : Nat
  magic : UInt32
  binding : Nat
  magic_ne_zero : magic ≠ 0
/-- All receipt accounts counted by the ledger, including receipts absent from transaction metas. -/
def isLiveReceiptFor (layout : ReceiptLayout) (progId pool : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = layout.size ∧
    byteArrayReadU32 a.data 0 = layout.magic ∧ byteArrayReadPubkey a.data layout.binding = pool
def insReceiptLayout : ReceiptLayout :=
  ⟨InsRecOff.size.toNat, MAGIC_INS_RECPT, InsRecOff.pool.toNat, by decide⟩
def vaultReceiptLayout : ReceiptLayout :=
  ⟨PvRecOff.size.toNat, MAGIC_PVREC, PvRecOff.vault.toNat, by decide⟩
abbrev InsRecBound := isLiveReceiptFor insReceiptLayout
abbrev VaultRecBound := isLiveReceiptFor vaultReceiptLayout
/-- Sound and complete finite enumeration of live receipts. -/
structure ReceiptEnumeration (layout : ReceiptLayout) (progId pool : Pubkey)
    (keys : List Pubkey) (c : Chain) : Prop where
  nodup : keys.Nodup
  sound : ∀ k ∈ keys, isLiveReceiptFor layout progId pool c k
  complete : ∀ k, isLiveReceiptFor layout progId pool c k → k ∈ keys
/-- Structural identity of the tracked insurance pool. -/
def isLiveInsPool (progId : Pubkey) (c : Chain) (pool : Pubkey) : Prop :=
  ∃ a, c.accts pool = some a ∧ a.owner = progId ∧ a.data.size = InsPoolOff.size.toNat ∧
    byteArrayReadU32 a.data 0 = MAGIC_INS_POOL
/-- Structural identity of the tracked vault. -/
def isLiveVault (progId : Pubkey) (c : Chain) (vault : Pubkey) : Prop :=
  ∃ a, c.accts vault = some a ∧ a.owner = progId ∧ a.data.size = PvOff.size.toNat ∧
    byteArrayReadU32 a.data 0 = MAGIC_PVAULT
/-- A live pool and a live receipt occupy distinct accounts by their serialized sizes. -/
theorem isLiveInsPool.ne_receipt {progId pool rec bound : Pubkey} {c : Chain}
    (hp : isLiveInsPool progId c pool) (hr : InsRecBound progId bound c rec) : pool ≠ rec := by
  intro eq
  subst rec
  obtain ⟨a, ha, _, hs, _⟩ := hp
  obtain ⟨b, hb, _, ht, _, _⟩ := hr
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  change a.data.size = 168 at hs
  change a.data.size = 136 at ht
  omega
/-- A live vault cannot be mistaken for any live vault receipt. -/
theorem isLiveVault.ne_receipt {progId vault rec bound : Pubkey} {c : Chain}
    (hp : isLiveVault progId c vault) (hr : VaultRecBound progId bound c rec) : vault ≠ rec := by
  intro eq
  subst rec
  obtain ⟨a, ha, _, hs, _⟩ := hp
  obtain ⟨b, hb, _, ht, _, _⟩ := hr
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  have hsize : PvOff.size.toNat ≠ PvRecOff.size.toNat := by decide
  exact hsize (hs.symm.trans ht)
/-- Exact slack: virgin zero supply, or the fixed slack chosen by the first deposit. -/
def DeadPhase (minimum total dead : Nat) : Prop :=
  (dead = 0 ∧ total = 0) ∨ minimum ≤ dead
structure InsShareLedgerInv (progId pool : Pubkey) (keys : List Pubkey)
    (dead : Nat) (c : Chain) : Prop where
  receipts : ReceiptEnumeration insReceiptLayout progId pool keys c
  poolPresent : ∃ a, c.accts pool = some a
  poolOwned : (c.acctOrEmpty pool).owner = progId
  poolLive : isLiveInsPool progId c pool
  totalShares_eq : insTotalShares c pool = insSharesSum c keys + dead
  phase : DeadPhase DEAD_INS_SHARES.toNat (insTotalShares c pool) dead
  pending_le : ∀ k ∈ keys, insPendingOf c k ≤ insSharesOf c k
  pending_delay : ∀ k ∈ keys, insPendingOf c k ≠ 0 → insDelayOf c pool ≠ 0
/-- Queue coverage is an aggregate inequality over the complete receipt enumeration. -/
theorem InsShareLedgerInv.pendingSum_le_sharesSum {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum c keys ≤ insSharesSum c keys := by
  have bound := inv.pending_le
  clear inv
  unfold insPendingSum insSharesSum
  induction keys with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.le_refl]
  | cons k ks ih =>
    have head := bound k List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem k hx))
    simp only [List.map_cons, List.sum_cons]
    omega
/-- Queued shares plus reserved dead shares are covered by serialized pool supply. -/
theorem InsShareLedgerInv.pendingSum_add_dead_le_total {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum c keys + dead ≤ insTotalShares c pool := by
  have bound := inv.pendingSum_le_sharesSum
  have total := inv.totalShares_eq
  omega
/-- Disabled withdrawal delays imply an empty aggregate queue. -/
theorem InsShareLedgerInv.pendingSum_eq_zero_of_no_delay {progId pool : Pubkey} {keys : List Pubkey}
    {dead : Nat} {c : Chain} (inv : InsShareLedgerInv progId pool keys dead c)
    (disabled : insDelayOf c pool = 0) : insPendingSum c keys = 0 := by
  have zero : ∀ k ∈ keys, insPendingOf c k = 0 := by
    intro k hk
    by_cases zero : insPendingOf c k = 0
    · exact zero
    · exact False.elim (inv.pending_delay k hk zero disabled)
  unfold insPendingSum
  rw [sumMap_congr (f := fun _ => 0) zero]
  clear inv zero
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.zero_add]
    exact ih
/-- A single receipt update changes the aggregate by exactly that receipt's delta.
The additive form avoids truncated natural subtraction and also covers another pool's receipt. -/
theorem insPendingSum_delta {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} (nodup : keys.Nodup)
    (frame : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k) :
    insPendingSum c' keys + (if rec ∈ keys then insPendingOf c rec else 0) =
      insPendingSum c keys + (if rec ∈ keys then insPendingOf c' rec else 0) := by
  by_cases member : rec ∈ keys
  · simp only [ite_eq_left member]
    exact sumMap_replace nodup member frame
  · simp only [ite_eq_right member, Nat.add_zero]
    exact sumMap_congr (fun k hk => frame k hk (fun eq => member (eq ▸ hk)))
structure VaultShareLedgerInv (progId vault : Pubkey) (keys : List Pubkey)
    (dead : Nat) (c : Chain) : Prop where
  receipts : ReceiptEnumeration vaultReceiptLayout progId vault keys c
  vaultPresent : ∃ a, c.accts vault = some a
  vaultOwned : (c.acctOrEmpty vault).owner = progId
  vaultLive : isLiveVault progId c vault
  totalShares_eq : vaultTotalShares c vault = vaultSharesSum c keys + dead
  phase : DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares c vault) dead
  totalPendingShares_eq : vaultTotalPendingShares c vault = vaultPendingSum c keys
  pending_le : ∀ k ∈ keys, vaultPendingOf c k ≤ vaultSharesOf c k
/-- The first deposit fixes the slack from the pre-deposit NAV. -/
def deadAfterDeposit (minimum total nav dead : Nat) : Nat :=
  if total = 0 then nav + minimum else dead
theorem deadAfterDeposit_later {minimum total nav dead : Nat} (h : total ≠ 0) :
    deadAfterDeposit minimum total nav dead = dead := by
  simp only [deadAfterDeposit, h, ite_false]
/-- The imported policy constrains canonical calls and non-self external calls only.
    Agreement on those calls suffices, regardless of behavior on other self calls.
    Successful dispatch refinement must discharge the non-self premise before using
    the policy's owner-write frame rule. -/
theorem cpiPolicyAgave_of_external_agreement {progId : Pubkey} {h g : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h) (canonical : ∀ mem inv, (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) →
      g mem inv = h mem inv) (external : ∀ mem inv, ¬ isProgInv progId mem inv → g mem inv = h mem inv) :
    CpiPolicyAgave progId g := by
  constructor
  · intro mem inv hc
    rw [canonical mem inv hc]
    exact policy.1 mem inv hc
  · intro mem mem' inv hns hny hnp run
    have hr : h mem inv = (0, mem') := (external mem inv hnp).symm.trans run
    exact policy.2 mem mem' inv hns hny hnp hr
/-- Actual compiled transactions, including any opcode and atomic rollback.
    Bounds and the Agave CPI policy constrain the execution environment, not its outcome. -/
inductive InsCompiledStep (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi) :
      InsCompiledStep progId c (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      InsCompiledStep progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : InsCompiledStep progId c c'
inductive VaultCompiledStep (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi) :
      VaultCompiledStep progId c (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStep progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStep progId c c'
end Percolator.Verify.AbstractShareLedgerTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerTrace."
