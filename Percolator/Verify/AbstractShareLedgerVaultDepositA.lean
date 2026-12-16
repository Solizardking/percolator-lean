import Percolator.Verify.AbstractShareLedgerVaultOpsD
/-!
Deposit accounting and execution building blocks for the compiled vault handler, opcode 2.
The compiled handler-to-commit bridge preserves receipt enumeration, exact share accounting,
and aggregate pending shares under the strict Agave CPI environment. Bootstrap reserves the
actual pre-deposit NAV plus DEAD_PV_SHARES, and every failed handler rolls back atomically.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
def depositKeys (rec : Pubkey) (keys : List Pubkey) : List Pubkey :=
  if rec ∈ keys then keys else rec :: keys
/-- Creating or topping up one receipt has the same enumeration update. -/
theorem deposit_receipts {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (receipts : ReceiptEnumeration vaultReceiptLayout progId pool keys c) (created : VaultRecBound progId pool c' rec)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k)) :
    ReceiptEnumeration vaultReceiptLayout progId pool (depositKeys rec keys) c' := by
  unfold depositKeys
  split
  · rename_i member
    apply receipts.topup
    intro k
    by_cases eq : k = rec
    · subst k
      exact iff_of_true created (receipts.sound rec member)
    · exact others k eq
  · rename_i fresh
    exact receipts.fresh fresh created others
private theorem deposit_sum_eq (f : Chain → Pubkey → Nat) {c c' : Chain} {keys : List Pubkey}
    {rec : Pubkey} {delta : Nat} (nodup : keys.Nodup)
    (changed : f c' rec = (if rec ∈ keys then f c rec else 0) + delta)
    (others : ∀ k ∈ keys, k ≠ rec → f c' k = f c k) :
    ((depositKeys rec keys).map (f c')).sum = (keys.map (f c)).sum + delta := by
  unfold depositKeys
  split
  · rename_i member
    have replace := sumMap_replace nodup member others
    rw [ite_eq_left member] at changed
    omega
  · rename_i fresh
    rw [ite_eq_right fresh, Nat.zero_add] at changed
    have same := sumMap_congr (fun k member => others k member (fun eq => fresh (eq ▸ member)))
    change f c' rec + (keys.map (f c')).sum = (keys.map (f c)).sum + delta
    omega
/-- The sum update uses one key list for fresh receipts, top-ups, and virgin deposits. -/
theorem deposit_share_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} {minted : Nat} (nodup : keys.Nodup)
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (others : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k) :
    vaultSharesSum c' (depositKeys rec keys) = vaultSharesSum c keys + minted :=
  deposit_sum_eq vaultSharesOf nodup changed others
/-- Pending requests survive top-ups and contribute zero on a newly initialized receipt. -/
theorem deposit_pending_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} (nodup : keys.Nodup)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (others : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k) :
    vaultPendingSum c' (depositKeys rec keys) = vaultPendingSum c keys := by
  have eq := deposit_sum_eq vaultPendingOf (delta := 0) nodup (by simpa only [Nat.add_zero] using pending) others
  change (List.map (vaultPendingOf c') (depositKeys rec keys)).sum = (List.map (vaultPendingOf c) keys).sum
  omega
/-- Deposit readbacks preserve the ledger, including pre-existing zero-share receipts at zero supply. -/
theorem vault_deposit_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead minted nav amount : Nat} (inv : VaultShareLedgerInv progId pool keys dead c)
    (live : isLiveVault progId c' pool) (created : VaultRecBound progId pool c' rec)
    (identity : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (shares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (pendingTotal : vaultTotalPendingShares c' pool = vaultTotalPendingShares c pool)
    (pricing : (vaultTotalShares c pool = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' pool = nav + amount) ∨
      (0 < vaultTotalShares c pool ∧ vaultTotalShares c' pool = vaultTotalShares c pool + minted)) :
    ∃ dead', VaultShareLedgerInv progId pool (depositKeys rec keys) dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
  have pendingSum := deposit_pending_sum inv.receipts.nodup pending pendingOthers
  have oldSum := inv.totalShares_eq
  have enumeration := deposit_receipts inv.receipts created identity
  have sum := deposit_share_sum inv.receipts.nodup changed shares
  obtain ⟨dead', total, phase, fixed, exactDead⟩ : ∃ dead',
      vaultTotalShares c' pool = vaultSharesSum c' (depositKeys rec keys) + dead' ∧
      DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares c' pool) dead' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
    rcases pricing with virgin | later
    · exact ⟨nav + DEAD_PV_SHARES.toNat, by omega, Or.inr (by omega), Or.inl (by omega),
        by simp only [deadAfterDeposit, virgin.1, ite_true]⟩
    · exact ⟨dead, by omega, Or.inr (deadPhase_supply_positive inv.phase later.1), Or.inr rfl,
        (deadAfterDeposit_later (by omega)).symm⟩
  have ⟨a, post, owner, _⟩ := live
  refine ⟨dead', ⟨enumeration, ⟨a, post⟩, by rwa [AgaveAuto.acctOrEmpty_eq_of_lookup post], live, total, phase,
    by rw [pendingTotal, inv.totalPendingShares_eq, pendingSum], fun k member => ?_⟩, fixed, exactDead⟩
  by_cases eq : k = rec
  · subst k
    rw [changed, pending]
    split
    · exact Nat.le_trans (inv.pending_le rec ‹_›) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · have old : k ∈ keys := by
      unfold depositKeys at member
      split at member
      · exact member
      · exact (List.mem_cons.mp member).resolve_left eq
    rw [shares k old eq, pendingOthers k old eq]
    exact inv.pending_le k old
/-- Bootstrap reserves the pre-existing NAV as well as the permanent minimum shares. -/
theorem vault_deposit_first_exact_dead {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' nav amount minted : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (first : vaultTotalShares c vault = 0)
    (amount_gt : DEAD_PV_SHARES.toNat < amount) (mint : minted = amount - DEAD_PV_SHARES.toNat)
    (receiptSum : vaultSharesSum post keys' = vaultSharesSum c keys + minted)
    (price : vaultTotalShares post vault = nav + amount) :
    dead = 0 ∧ dead' = nav + DEAD_PV_SHARES.toNat := by
  have beforeTotal := inv.totalShares_eq
  have afterTotal := after.totalShares_eq
  omega
/-- A clean bootstrap has exactly 1000 permanently unowned shares. -/
theorem vault_deposit_zero_nav_exact_dead {dead' nav : Nat}
    (exactDead : dead' = nav + DEAD_PV_SHARES.toNat) (zeroNav : nav = 0) :
    dead' = DEAD_PV_SHARES.toNat ∧ dead' = 1000 := by
  have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
  omega
theorem deposit_apply_all {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    (MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      (t.readU64 (rData + PvRecOff.shares)).toNat = (s.readU64 (rData + PvRecOff.shares)).toNat + minted.toNat ∧
      t.readU64 (vData + PvOff.totalShares) = total ∧ t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (vData + PvOff.totalPendingShares) = s.readU64 (vData + PvOff.totalPendingShares) ∧
      t.readU32 (rData + PvRecOff.magic) = s.readU32 (rData + PvRecOff.magic) ∧
      readPubkey t (rData + PvRecOff.vault) = readPubkey s (rData + PvRecOff.vault)) ∧
      t.readU32 (vData + PvOff.magic) = s.readU32 (vData + PvOff.magic) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have effects := Percolator.Verify.AbstractVaultAmmRewards.compiled_pv_applyDeposit_effects
    receiptSpan vaultSpan separate run
  have lw64 (w : SvmState) (p v : Ptr) : (w.writeU64 p v).linkedCalleeProgs = w.linkedCalleeProgs := rfl
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    refine ⟨⟨by svm_pres_close, effects.1, effects.2.2.2.1, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals first | svm_pres_close | simp only [writeU64_stackSp, writeU64_cpiHandler, lw64]
/-- The compiled receipt update leaves both queue words exact, including the aggregate word. -/
theorem deposit_apply_fields {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      (t.readU64 (rData + PvRecOff.shares)).toNat = (s.readU64 (rData + PvRecOff.shares)).toNat + minted.toNat ∧
      t.readU64 (vData + PvOff.totalShares) = total ∧ t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (vData + PvOff.totalPendingShares) = s.readU64 (vData + PvOff.totalPendingShares) ∧
      t.readU32 (rData + PvRecOff.magic) = s.readU32 (rData + PvRecOff.magic) ∧
      readPubkey t (rData + PvRecOff.vault) = readPubkey s (rData + PvRecOff.vault) :=
  (deposit_apply_all receiptSpan vaultSpan separate run).1
/-- The pricing program is the two-arm expression in `handleDepositVault`. -/
def depositPricing (vData : Ptr) (amount total nav : UInt64) : SolanaM (UInt64 × UInt64) :=
  if total == 0 then do
    let minDep ← loadU64 vData PvOff.minDeposit
    SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
    let next ← checkedAdd64 nav amount
    pure (amount - DEAD_PV_SHARES, next)
  else do
    SolanaM.require (nav > 0) PErr.nonzeroState
    let minted ← Math.mulDiv64 amount total nav
    SolanaM.require (minted > 0) PErr.invalidParams
    let next ← checkedAdd64 total minted
    pure (minted, next)
/-- Successful pricing exposes exact natural-number equations without wraparound. -/
theorem deposit_pricing_spec {vData : Ptr} {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 8) (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) :
    MathSpecs.StackStep s t 8 ∧ SymExec.SymFrame (fun _ => False) s t ∧
      t.cpiHandler = s.cpiHandler ∧ ((total.toNat = 0 ∧ DEAD_PV_SHARES.toNat < amount.toNat ∧
          minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧ newTotal.toNat = nav.toNat + amount.toNat) ∨
        (0 < total.toNat ∧ 0 < nav.toNat ∧ minted.toNat = amount.toNat * total.toNat / nav.toNat ∧
          newTotal.toNat = total.toNat + minted.toNat)) := by
  unfold depositPricing at run
  svm_symexec +split run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    subst t
    have positive := UInt64.lt_iff_toNat_lt.mp hreq.2
    exact ⟨.refl _ _, .refl _ _, rfl, Or.inl ⟨congrArg UInt64.toNat hc, positive,
      u64_sub_toNat_noWrap (Nat.le_of_lt positive), u64_add_toNat_noWrap hadd⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    have spec := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
      Or.inr ⟨Nat.pos_of_ne_zero (fun zero => hc (UInt64.toNat_inj.mp zero)),
        UInt64.lt_iff_toNat_lt.mp hreq, spec.2.1, u64_add_toNat_noWrap hadd⟩⟩
/-- Successful opcode 2 dispatch reaches the deposit handler with the same entry state. -/
theorem vault_dispatch_deposit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 2) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleDepositVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail
/-- All failed opcode 2 handlers roll back every account, including receipt initialization and CPI. -/
theorem vault_compiled_deposit_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2) (handler : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err code state => rfl
  | ok result state =>
    cases result
    have selected := vault_dispatch_deposit_run parsed read dispatched
    rw [handler] at selected
    cases selected
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
