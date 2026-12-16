import Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi
import Percolator.Verify.AbstractVaultWithdrawCpi
import LeanSVM.Verify.Hygiene

/-!
Shape of the compiled `PercolatorVault` Op 3 run on the witness fixture (Issue #176).

`handle_eq_sys`: on the fixture entry state `sw` the compiled `handleWithdrawVault` is the linked syscall from
the closed state `sPreW`, followed by the return-code check and the exit gate. Each prefix stage is a
kernel-checked run of `AbstractVaultLinkedWithdrawFixture`, and the stages are glued by program equalities
(`navA_shape`, `navB_shape`, `stage_shape`) obtained by unfolding the handler.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawWitShape

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultLinkedWithdrawFixture Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi

private instance : DecidableEq LeanSVM.ByteSlice := fun a b =>
  if h : a.ptr = b.ptr ∧ a.len = b.len then
    isTrue (by
      cases a
      cases b
      cases h.1
      cases h.2
      rfl)
  else
    isFalse fun heq => h (by
      subst heq
      exact ⟨rfl, rfl⟩)

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem bind_congr_at {α β : Type} {m m' : SolanaM α} {f : α → SolanaM β} {s s' : SvmState}
    (h : m s = m' s') : (m >>= f) s = (m' >>= f) s' := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem req_at (c : Bool) (e : UInt64) (s : SvmState) (h : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, h, ↓reduceIte]
  rfl

private theorem nc_ok {a b : AccountView} {s : SvmState} (h : stepOkVal (AccountView.nextCursor a s) b = true) :
    AccountView.nextCursor a s = .ok b s := by
  have hp : PureM (AccountView.nextCursor a) := fun st r st' hr => by
    unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hr
    simp only [Bind.bind, SolanaM.bind, Pure.pure] at hr
    split at hr
    all_goals cases hr
    all_goals rfl
  have h1 := of_stepOkVal h
  rwa [hp.eq_state h1] at h1

private theorem parse_sw :
    Input.parseIxOnly ACC_MEM_LO sw = .ok (11, vaultW, ⟨17179984888, 9⟩, 17179984897) sw := by
  have h1 := of_stepOkVal (step := Input.parseIxOnly ACC_MEM_LO sw)
    (r := (11, vaultW, ⟨17179984888, 9⟩, 17179984897)) (by decide +kernel)
  rwa [(PureM.parseIxOnly ACC_MEM_LO).eq_state h1] at h1

/-- The account, vault and receipt checks of the handler between the cursor walk and the clock. -/
def preHdrW : SolanaM Unit := do
  PercolatorVault.requireNonDup vaultW
  PercolatorVault.requireNonDup receiptW
  PercolatorVault.requireNonDup ownerW
  PercolatorVault.requireNonDup destW
  PercolatorVault.requireNonDup dexW
  PercolatorVault.requireNonDup pflW
  PercolatorVault.requireNonDup authW
  PercolatorVault.requireNonDup mintW
  PercolatorVault.requireNonDup dvW
  PercolatorVault.requireNonDup tokProgW
  PercolatorVault.requireNonDup percW
  SolanaM.require (← AccountView.isSigner ownerW) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vaultW) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receiptW) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ownerW) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receiptW) (AccountView.keyPtr ownerW))) PErr.aliasedAccounts
  checkPvVault vaultW 17179984897
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percW) (AccountView.dataPtr vaultW + PvOff.percProg))
    VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dexW) (AccountView.dataPtr vaultW + PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg tokProgW
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receiptW) 17179984897) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receiptW) == PvRecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr receiptW) PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.dataPtr receiptW + PvRecOff.vault) (AccountView.keyPtr vaultW))
    VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr receiptW + PvRecOff.owner) (AccountView.keyPtr ownerW))
    PErr.ownerMismatch

theorem preHdrW_ok : preHdrW sw = .ok () sw := by
  have hPure : PureM preHdrW := by
    unfold preHdrW PercolatorVault.requireNonDup checkPvVault checkSplTokenProg
    repeat first | exact SvmPeel.PureOp.pureM | apply PureM.bind | intro
  have h := of_stepOkVal (step := preHdrW sw) (r := ()) (by decide +kernel)
  rwa [hPure.eq_state h] at h

theorem navA_shape (a : Accs) (ix : LeanSVM.ByteSlice) (slot : UInt64) :
    hwNav a 11 ix slot = navA a ix slot >>= fun r => hwB1 a ix slot r.1 0 r.2 := by
  unfold hwNav hwN2 navA
  simp only [bind_assoc, pure_bind, show ¬ ((11 : UInt64) > 11) from by decide, ↓reduceIte]

theorem navB_shape (a : Accs) (ix : LeanSVM.ByteSlice) (slot mk nm : UInt64) :
    hwB1 a ix slot 2000 mk nm = navB a ix slot 2000 >>= fun p => hwCpi a p mk nm := by
  unfold hwB1 hwB1b hwB2 navB
  simp only [bind_assoc, pure_bind, show ((2000 : UInt64) == 0) = false from by decide, Bool.false_eq_true,
    ↓reduceIte]

theorem stage_shape (pp dex pfl pda tok mint dv tp : AccountView) (op : UInt8) (amount : UInt64) (vk : Ptr)
    (bump : UInt8) :
    vtTail pp dex pfl pda tok mint dv tp op amount vk bump =
      stageW pp dex pfl pda tok mint dv tp op amount vk bump >>= fun r =>
        sysInvokeSignedC r.1 r.2.1 7 r.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc := by
  unfold vtTail stageW
  simp only [bind_assoc, pure_bind]

private theorem sB_room : MathSpecs.StackRoom sB 56 := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

private theorem sT_bump : sT.readU8 (AccountView.dataPtr accsW.vault + PvOff.pdaBump) = 0 := by decide +kernel

/-- **Run shape on the fixture**: the handler is the linked syscall from `sPreW`, the return-code check and
    the exit gate. -/
theorem handle_eq_sys :
    handleWithdrawVault ACC_MEM_LO sw =
      (sysInvokeSignedC wBuf wInfos 7 wSeeds 1 >>= fun rc =>
        SolanaM.require (rc == 0) rc >>= fun _ => hwGate accsW 500) sPreW := by
  have hShape : handleWithdrawVault ACC_MEM_LO sw =
      (preHdrW >>= fun _ => PercolatorVault.getClockSlot >>= fun slot => hwNav accsW 11 ixS slot) sw := by
    rw [handle_split]
    unfold hwPre
    rw [bind_at parse_sw]
    dsimp only
    rw [bind_at (req_at _ _ sw (by decide)),
      bind_at (nc_ok (a := vaultW) (b := receiptW) (by decide +kernel)),
      bind_at (nc_ok (a := receiptW) (b := ownerW) (by decide +kernel)),
      bind_at (nc_ok (a := ownerW) (b := destW) (by decide +kernel)),
      bind_at (nc_ok (a := destW) (b := dexW) (by decide +kernel)),
      bind_at (nc_ok (a := dexW) (b := pflW) (by decide +kernel)),
      bind_at (nc_ok (a := pflW) (b := authW) (by decide +kernel)),
      bind_at (nc_ok (a := authW) (b := mintW) (by decide +kernel)),
      bind_at (nc_ok (a := mintW) (b := dvW) (by decide +kernel)),
      bind_at (nc_ok (a := dvW) (b := tokProgW) (by decide +kernel)),
      bind_at (nc_ok (a := tokProgW) (b := percW) (by decide +kernel))]
    simp only [preHdrW, accsW, ixS, bind_assoc]
  have hTab := stk7_table accsW sB sB_room
  have hCpi : cpiVaultTransfer7 accsW.percProg (sB.stackSp - 56) IxOp.withdrawCollateral 500
      (AccountView.keyPtr accsW.vault) ((stk7 accsW sB).readU8 (AccountView.dataPtr accsW.vault + PvOff.pdaBump))
      1 0 0 (stk7 accsW sB) =
      (stageW percW dexW pflW authW destW mintW dvW tokProgW IxOp.withdrawCollateral 500 vaultW.keyPtr 0 >>=
        fun r => sysInvokeSignedC r.1 r.2.1 7 r.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc) sT := by
    rw [body_shape, hTab.1, hTab.2.1, hTab.2.2.1, hTab.2.2.2.1, hTab.2.2.2.2.1, hTab.2.2.2.2.2.1,
      hTab.2.2.2.2.2.2, show (stk7 accsW sB).readU8 (AccountView.dataPtr accsW.vault + PvOff.pdaBump) = 0 from
        sT_bump, stage_shape]
    rfl
  rw [hShape, bind_at preHdrW_ok, bind_at sClk_ok, navA_shape, bind_at sA_ok]
  dsimp only
  rw [navB_shape, bind_at sB_ok, hwCpi_eq accsW 500 0 0 sB (by decide), bind_congr_at hCpi]
  simp only [bind_assoc]
  rw [bind_at sPreW_ok]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawWitShape."
end Percolator.Verify.AbstractVaultLinkedWithdrawWitShape
