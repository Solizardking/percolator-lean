import Percolator.Verify.AbstractVaultLinkedDepositStage
import Percolator.Verify.AbstractSameSlotPoolVaultDepHelper
import LeanSVM.Verify.Hygiene

/-!
`PercolatorVault` Op 2 up to its Core CPI: frame, configuration and table (Issue #176).

`deposit_body_to_cpi` runs the five pre-CPI stages of the compiled deposit body (receipt initialization,
pricing prefix, share pricing, receipt and vault update, seven-account table) and exports what the linked Core
replay consumes at the state `staged` right before `cpiVaultTransfer7`: memory above the stack changed only
inside the vault and receipt data, the CPI handler, caller privileges, linked callees and the transaction
allocation counter are those of the entry state, the stack still has room for the 1208-byte CPI buffer, and
the table holds the seven forwarded account views.
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractSameSlotPoolVaultDepCfg
open Percolator.Verify.AbstractSameSlotPoolVaultDepHelper Percolator.Verify.AbstractVaultQueueCpiPriv
open Percolator.Verify.AbstractVaultQueueLiveStagePriv Percolator.Verify.AbstractVaultLinkedDepositTx
open Percolator.Verify.AbstractVaultLinkedDepositStage

private theorem stack_of_sym {s t : SvmState} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fr : SymFrame (fun _ => False) s t) : MemStackOr s t (fun _ => False) := fun x hx =>
  fr.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hi) id)

private theorem keep_word {s t : SvmState} (fr : MemStackOr s t (fun _ => False)) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNW fun y hy =>
    fr y fun hOr => hOr.elim (fun hLt => Nat.not_lt_of_le (Nat.le_trans hp hy.1) hLt) id

/-- **Deposit body up to the CPI, with the receipt queue and share words.** At `staged` the receipt's queued
    shares are `0` for a fresh receipt and the entry value otherwise, and an existing receipt carries the
    receipt magic and at least its entry shares. -/
theorem deposit_body_to_cpi_words {a : DepositAccounts} {amount : UInt64} {s t : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size) (recSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (separate' : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.dataPtr PvOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32) (ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (room : MathSpecs.StackRoom s 4000) (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (run : depositBody a amount (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    ∃ staged accs,
      MemStackOr s staged (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
        inSpan a.receipt.dataPtr PvRecOff.size x) ∧
      PrivCfg s staged ∧ TxKeep s staged ∧ MathSpecs.StackRoom staged 1300 ∧
      (staged.readU64 (accs + 0) = a.dex ∧ staged.readU64 (accs + 8) = a.vaultPfl ∧
        staged.readU64 (accs + 16) = a.depositor ∧ staged.readU64 (accs + 24) = a.depositorTok ∧
        staged.readU64 (accs + 32) = a.mint ∧ staged.readU64 (accs + 40) = a.dexVault ∧
        staged.readU64 (accs + 48) = a.tokProg) ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t ∧
      staged.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ≠ 0 →
        s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat ≤
          (staged.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat) := by
  obtain ⟨ini, pre, priced, written, staged, minOut, slot, nav, minted, total, accs, hInit, hPre, hPrice,
    hApply, hTable, hCpi⟩ := dep_body_split run
  obtain ⟨lo, hi⟩ := room
  obtain ⟨frI, spI, -, -, pendI, -, sameI⟩ :=
    dep_init_extra poolSpan recSpan separate poolKey ownerKey poolKeySep ownerKeySep hInit
  have eI : ini.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat spI
  have hiI : ini.stackSp.toNat ≤ STACK_MEM_HI.toNat := eI ▸ hi
  obtain ⟨-, frP, stP, -⟩ := dep_prefix_spec (s := ini) ⟨by omega, hiI⟩ bound enough hPre
  have hiP : pre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stP.2 hiI
  have loP : 1600 ≤ pre.stackSp.toNat := by
    have := stP.1
    omega
  obtain ⟨stR, frR, -⟩ := deposit_pricing_spec (s := pre) ⟨by omega, hiP⟩ hPrice
  have hiR : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stR.2 hiP
  have loR : 1592 ≤ priced.stackSp.toNat := by
    have := stR.1
    omega
  obtain ⟨frA, spA, -, -, -, pendA, -⟩ := dep_apply_extra recSpan poolSpan separate' hApply
  have eA : written.stackSp.toNat = priced.stackSp.toNat := congrArg UInt64.toNat spA
  have hiA : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := eA ▸ hiR
  obtain ⟨frT, stT, -, tbl⟩ := dep_table_spec (s := written) ⟨by omega, hiA⟩ hTable
  have loT : 1300 ≤ staged.stackSp.toNat := by
    have := stT.1
    omega
  have wP := recSpan.field_noWrap (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)
  have wS := recSpan.field_noWrap (off := PvRecOff.shares) (w := 8) (by decide)
  have fP := stack_of_sym hiI frP
  have fR := stack_of_sym hiP frR
  have fT := stack_of_sym hiA frT
  refine ⟨staged, accs, ?_, ?_, ?_, ⟨loT, Nat.le_trans stT.2 hiA⟩, tbl, hCpi, ?_, fun hm => ⟨?_, ?_⟩⟩
  rotate_left 3
  · rw [keep_word fT wP.2.2 wP.2.1, pendA, keep_word fR wP.2.2 wP.2.1, keep_word fP wP.2.2 wP.2.1, pendI]
  · unfold depositInit at hInit
    simp only [show (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0) = false from beq_false_of_ne hm,
      Bool.false_eq_true, ↓reduceIte] at hInit
    exact eq_of_beq (SvmPeel.bind_require_ok hInit).1
  · have eff := (Percolator.Verify.AbstractVaultAmmRewards.compiled_pv_applyDeposit_effects recSpan poolSpan
      separate' hApply).1
    rw [keep_word fT wS.2.2 wS.2.1, eff, keep_word fR wS.2.2 wS.2.1, keep_word fP wS.2.2 wS.2.1, sameI hm]
    exact Nat.le_add_right _ _
  · exact ((((frI.weaken fun _ h => Or.inr h).trans_same
      ((stack_of_sym hiI frP).weaken fun _ h => h.elim)).trans_same
      ((stack_of_sym hiP frR).weaken fun _ h => h.elim)).trans_same
      (frA.weaken fun _ h => h.symm)).trans_same ((stack_of_sym hiA frT).weaken fun _ h => h.elim)
  · exact ((((depInit_priv hInit).trans (depPrefix_priv (by omega) hiI hPre)).trans
      (depPricing_priv hPrice)).trans (depApply_priv hApply)).trans (depTable_priv (by omega) hTable)
  · exact ((((depInit_tx hInit).trans (depPrefix_tx (by omega) hiI hPre)).trans
      (depPricing_tx hPrice)).trans (depApply_tx hApply)).trans (depTable_tx (by omega) hTable)

/-- **Deposit body up to the CPI.** -/
theorem deposit_body_to_cpi {a : DepositAccounts} {amount : UInt64} {s t : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size) (recSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (separate' : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.dataPtr PvOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32) (ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (room : MathSpecs.StackRoom s 4000) (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (run : depositBody a amount (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    ∃ staged accs,
      MemStackOr s staged (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
        inSpan a.receipt.dataPtr PvRecOff.size x) ∧
      PrivCfg s staged ∧ TxKeep s staged ∧ MathSpecs.StackRoom staged 1300 ∧
      (staged.readU64 (accs + 0) = a.dex ∧ staged.readU64 (accs + 8) = a.vaultPfl ∧
        staged.readU64 (accs + 16) = a.depositor ∧ staged.readU64 (accs + 24) = a.depositorTok ∧
        staged.readU64 (accs + 32) = a.mint ∧ staged.readU64 (accs + 40) = a.dexVault ∧
        staged.readU64 (accs + 48) = a.tokProg) ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t := by
  obtain ⟨staged, accs, h1, h2, h3, h4, h5, h6, -⟩ := deposit_body_to_cpi_words poolSpan recSpan separate
    separate' poolKey ownerKey poolKeySep ownerKeySep room bound enough run
  exact ⟨staged, accs, h1, h2, h3, h4, h5, h6⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositPre."
end Percolator.Verify.AbstractVaultLinkedDepositPre
