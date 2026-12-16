import Percolator.Verify.AbstractSameSlotPoolVaultDepBook
import Percolator.Verify.AbstractVaultWithdrawExistsC
import LeanSVM.Verify.Hygiene

/-!
Preservation of `cpiHandler`, `callerSlotPrivileges`, and `linkedCalleeProgs` (`PrivCfg`)
across all pre-CPI stages of `PercolatorVault` Op 2 (`DepositVault`) and Op 3 (`WithdrawVault`).
-/

namespace Percolator.Verify.AbstractVaultQueueCpiPriv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault OracleAdapter
open Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

/-- Preservation of all three CPI-configuration fields across non-CPI execution. -/
def PrivCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧
  t.callerSlotPrivileges = s.callerSlotPrivileges ∧
  t.linkedCalleeProgs = s.linkedCalleeProgs

theorem PrivCfg.rfl {s : SvmState} : PrivCfg s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩

theorem PrivCfg.trans {s u t : SvmState} (h1 : PrivCfg s u) (h2 : PrivCfg u t) : PrivCfg s t :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem writeU64_priv (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl

theorem writeU32_priv (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl

theorem writeU32_linked (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

private theorem ofKeep {s t : SvmState} (h : CfgKeep s t) : PrivCfg s t := ⟨h.1, h.2.1, h.2.2.1⟩

theorem getClockSlot_priv {slot : UInt64} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : PrivCfg s t := ofKeep (getClockSlot_keep room run)

theorem mul_priv_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ PrivCfg s u ∧ f q u = .ok r t :=
  let ⟨q, u, head, keep, tail⟩ := keep_mul_step run
  ⟨q, u, head, ofKeep keep, tail⟩

theorem loadFreshPvNav_priv {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : PrivCfg s t := ofKeep (nav_keep run)

theorem spotAligned_priv {vData ctx : Ptr} {isW : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () t) : PrivCfg s t :=
  ofKeep (spot_keep room run)

theorem zeroWords_priv (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : PrivCfg s t := ofKeep (zeroWords_keep base off count run)

end Percolator.Verify.AbstractVaultQueueCpiPriv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiPriv."
