import Percolator.Verify.AbstractVaultQueueCpiPriv
import LeanSVM.Verify.Hygiene

/-!
`txDataAllocated` preservation across the pre-CPI kernels of `PercolatorVault` Op 2 (Issue #176).

`AbstractVaultQueueCpiPriv.PrivCfg` covers the CPI handler, the caller privileges and the linked callees. The
linked Core replay also needs the transaction allocation counter at the syscall, which `PrivCfg` does not
carry. `TxKeep s t` is that one field, for the clock, the fresh NAV scan, the spot check and `zeroWords`:
projections of the shared `AbstractSameSlotPoolVaultDepCfg.CfgKeep` kit.
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositTx

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault OracleAdapter
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

/-- The transaction allocation counter is unchanged. -/
def TxKeep (s t : SvmState) : Prop := t.txDataAllocated = s.txDataAllocated

theorem TxKeep.rfl {s : SvmState} : TxKeep s s := Eq.refl _

theorem TxKeep.trans {s u t : SvmState} (h1 : TxKeep s u) (h2 : TxKeep u t) : TxKeep s t :=
  Eq.trans h2 h1

private theorem ofKeep {s t : SvmState} (h : CfgKeep s t) : TxKeep s t := h.2.2.2

theorem getClockSlot_tx {slot : UInt64} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : TxKeep s t := ofKeep (getClockSlot_keep room run)

theorem mul_tx_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ TxKeep s u ∧ f q u = .ok r t :=
  let ⟨q, u, head, keep, tail⟩ := keep_mul_step run
  ⟨q, u, head, ofKeep keep, tail⟩

theorem loadFreshPvNav_tx {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : TxKeep s t := ofKeep (nav_keep run)

theorem spotAligned_tx {vData ctx : Ptr} {isW : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () t) : TxKeep s t :=
  ofKeep (spot_keep room run)

theorem zeroWords_tx (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : TxKeep s t := ofKeep (zeroWords_keep base off count run)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositTx."
end Percolator.Verify.AbstractVaultLinkedDepositTx
