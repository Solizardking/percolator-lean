import Percolator.Verify.AbstractExactVaultSpecWithdrawCommit
import Percolator.Verify.AbstractExactVaultSpecCpiWithdraw

/-! # Exact Vault Spec: Record Lemmas Around The Burn Stage Of Op 3 And Op 9 (Issue #171)

* `pend_vault`, `pend_receipt`: the head of both handlers (clock, queue decrement, NAV, spot check) dirties one
  vault word, `totalPendingShares`, and no receipt byte.
* `vault_two_words`: the exact vault record after a step dirtying only `totalShares` and `totalPendingShares`.
* `burn_records`: the burn stage after a stack-only payout step, in record form.
* `paid_records`: from the pre-CPI state to the final state both records are unchanged under `PaidFrame`:
  the payout is `0`, or the address geometry `PayGeom` of the payout CPI holds (DERIVED frame, kit theorem
  `settle_paid_records`), or the older byte-frame premise `CoreCpiKeeps` is assumed. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecWithdrawTail
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractExactVaultSpecAlgebra (inDirty_cons inDirty_nil)
open Percolator.Verify.AbstractVaultDustSettleGeom
open Percolator.Verify.AbstractExactVaultSpecWithdrawCommit

theorem pend_vault {a : SettleAccs} (G : SettleGeom a) {s t : SvmState} (F : MemStackOr s t (PendFoot a)) :
    Kept s t (dataPtr a.vault) PvOff.size [(296, 8)] := kept_of_stackOr F G.vspan fun x _ w => by
  have nat := (G.vspan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).1
  refine (inDirty_cons _ _ _ _).mpr (Or.inl ?_)
  unfold PendFoot inSpan at w
  rw [nat] at w
  exact w

theorem pend_receipt {a : SettleAccs} (G : SettleGeom a) {s t : SvmState} (F : MemStackOr s t (PendFoot a)) :
    Kept s t (dataPtr a.receipt) PvRecOff.size [] := kept_of_stackOr F G.rdata fun x hx w => by
  have nat := (G.vspan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).1
  have vr := G.vrData
  unfold PendFoot inSpan at w
  unfold inSpan at hx
  unfold spansDisjoint at vr
  rw [nat] at w
  change _ + 304 ≤ _ ∨ _ + 152 ≤ _ at vr
  change _ ∧ _ < _ + 152 at hx
  change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at w
  omega

/-- Exact vault record after a step that dirties only `totalPendingShares` and `totalShares`. -/
theorem vault_two_words {s t : SvmState} {v : Ptr} (K : Kept s t v PvOff.size [(296, 8), (152, 8)]) :
    VaultRec.read t v = { VaultRec.read s v with
      totalShares := t.readU64 (v + PvOff.totalShares)
      totalPendingShares := t.readU64 (v + PvOff.totalPendingShares) } := by
  rw [VaultRec.read_ledger (K.mono (by decide)), K.readU64 (off := PvOff.totalDeposited) (by decide) (by decide),
    K.readU64 (off := PvOff.totalTakeoverFees) (by decide) (by decide),
    K.readU64 (off := PvOff.totalTakeoverCount) (by decide) (by decide)]
  rfl

/-- **Burn stage after a stack-only payout step**: `sB` differs from `s0` on stack memory only, and
    `burnStage` runs from `sB` to the pre-CPI state `sPost`. -/
theorem burn_records {a : SettleAccs} {slot burn curSh totSh : UInt64} {s0 sB sPost : SvmState} (G : SettleGeom a)
    (fr : MemStackOr s0 sB (fun _ => False)) (st : MathSpecs.StackStep s0 sB 16)
    (room : 24 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : burnStage a slot burn curSh totSh sB = .ok () sPost) :
    ReceiptRec.read sPost (dataPtr a.receipt) =
      applyRec (accrueRec (ReceiptRec.read s0 (dataPtr a.receipt)) slot) (curSh - burn) burn ∧
    Kept s0 sPost (dataPtr a.vault) PvOff.size [(152, 8)] ∧
    sPost.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - burn ∧
    MemStackOr s0 sPost (SettleFoot a) ∧ MathSpecs.StackStep s0 sPost 24 := by
  have s1 := st.1
  have s2 := st.2
  obtain ⟨rec, _, tot, foot, stB⟩ := burnStage_exact G (by omega) (by omega) h
  have b1 := stB.1
  have b2 := stB.2
  have foot0 := (fr.weaken (w2 := SettleFoot a) fun _ f => f.elim).trans_same foot
  refine ⟨?_, foot_vault G foot0, tot, foot0, ⟨by omega, by omega⟩⟩
  rw [rec, ReceiptRec.read_same (kept_of_stackOr fr G.rdata fun _ _ f => f.elim)]

/-- Non-stack footprint of Op 3 and Op 9 from entry to the pre-CPI state: the vault `totalPendingShares` and
    `totalShares` words, the receipt account and the `owner` header. -/
def WdFoot (a : SettleAccs) (x : Ptr) : Prop := PendFoot a x ∨ SettleFoot a x

/-- `sPost` is reached from the entry state `s` by writes inside the stack and `WdFoot` only, using at most
    2360 bytes of stack. Entry-state geometry transports to `sPost` along this. -/
def Reached (a : SettleAccs) (s sPost : SvmState) : Prop :=
  MemStackOr s sPost (WdFoot a) ∧ s.stackSp.toNat ≤ sPost.stackSp.toNat + 2360 ∧
    sPost.stackSp.toNat ≤ s.stackSp.toNat

theorem Reached.of_head {a : SettleAccs} {s aligned sPost : SvmState} (head : MemStackOr s aligned (PendFoot a))
    (lo : s.stackSp.toNat ≤ aligned.stackSp.toNat + 2336) (up : aligned.stackSp.toNat ≤ s.stackSp.toNat)
    (foot : MemStackOr aligned sPost (SettleFoot a)) (st : MathSpecs.StackStep aligned sPost 24) :
    Reached a s sPost := by
  have s1 := st.1
  have s2 := st.2
  exact ⟨(head.weaken fun _ => Or.inl).trans_same (foot.weaken fun _ => Or.inr), by omega, by omega⟩

/-- Address geometry of the payout CPI of a run ending in `t` (pure geometry at the pre-CPI state `sPost`,
    see `SettleCpiGeom`), for whatever table pointer, market cursor and count the CPI is entered with. -/
def PayGeom (a : SettleAccs) (payout : UInt64) (sPost t : SvmState) : Prop :=
  ∀ (accs mk nm : UInt64) (bump : UInt8) (u : SvmState),
    cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mk nm u = .ok () t →
    ∃ trails, AbstractExactVaultSpecCpiWithdraw.SettleCpiGeom a sPost mk nm trails

/-- What carries the records from `sPost` to `t`: no payout, the CPI geometry, or the assumed byte frame. -/
def PaidFrame (a : SettleAccs) (payout : UInt64) (sPost t : SvmState) : Prop :=
  payout = 0 ∨ PayGeom a payout sPost t ∨ CoreCpiKeeps a sPost t

/-- **Records across the payment run**: the vault and receipt records of the final state `t` are those of
    the pre-CPI state `sPost` under `PaidFrame`. -/
theorem paid_records {a : SettleAccs} {payout : UInt64} {sPost t : SvmState} (paid : SettlePaid a payout sPost t)
    (G : SettleGeom a) (frame : PaidFrame a payout sPost t) :
    VaultRec.read t (dataPtr a.vault) = VaultRec.read sPost (dataPtr a.vault) ∧
    ReceiptRec.read t (dataPtr a.receipt) = ReceiptRec.read sPost (dataPtr a.receipt) := by
  have viaKeeps (keeps : payout = 0 ∨ CoreCpiKeeps a sPost t) :
      VaultRec.read t (dataPtr a.vault) = VaultRec.read sPost (dataPtr a.vault) ∧
      ReceiptRec.read t (dataPtr a.receipt) = ReceiptRec.read sPost (dataPtr a.receipt) := by
    have eq := paid.keeps G keeps
    exact ⟨VaultRec.read_same (Kept.of_region ⟨G.vspan, fun x hx => eq x (Or.inl hx)⟩),
      ReceiptRec.read_same (Kept.of_region ⟨G.rdata, fun x hx => eq x (Or.inr hx)⟩)⟩
  rcases frame with zero | geo | keeps
  · exact viaKeeps (Or.inl zero)
  · exact AbstractExactVaultSpecCpiWithdraw.settle_paid_records paid G geo
  · exact viaKeeps (Or.inr keeps)

end Percolator.Verify.AbstractExactVaultSpecWithdrawTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecWithdrawTail."
