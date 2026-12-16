import Percolator.Verify.AbstractVaultDustSettleAccounting
import Percolator.Verify.AbstractExactVaultSpecWithdrawTail

/-! # Exact Vault Spec: Op 9 Head Frame (Issue #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecSettleHead
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractVaultDustSettleGeom Percolator.Verify.AbstractVaultDustSettleGuard
open Percolator.Verify.AbstractVaultDustSettleAccounting

/-- The NAV context of Op 9 (`settleCtx`) is the post-clock state plus the `totalPendingShares` write and a
    24-byte stack allocation whose last word is the market count. -/
theorem ctx_frame {a : SettleAccs} {sC : SvmState} {mk nm : UInt64} (room : 24 ≤ sC.stackSp.toNat)
    (hi : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr sC (settleCtx a sC mk nm) (PendFoot a) ∧
    (settleCtx a sC mk nm).stackSp.toNat = sC.stackSp.toNat - 24 ∧
    ((settleQueued a sC).stackSp - 24 + 16).toNat = sC.stackSp.toNat - 8 ∧
    (settleCtx a sC mk nm).readU64 ((settleQueued a sC).stackSp - 24 + 16) = nm := by
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = settleQueued a sC := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = s1.stackSp - 24 := ⟨_, rfl⟩
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = withStackSp s1 m := ⟨_, rfl⟩
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = s2.writeU64 (m + 0) mk := ⟨_, rfl⟩
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = s3.writeU64 (m + 8) (keyPtr a.percProg) := ⟨_, rfl⟩
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = s4.writeU64 (m + 16) nm := ⟨_, rfl⟩
  have e : settleCtx a sC mk nm = s5 := by
    subst h5 h4 h3 h2 hm h1
    rfl
  have spE : s1.stackSp = sC.stackSp := by
    subst h1
    rfl
  have mN : m.toNat = sC.stackSp.toNat - 24 := by
    rw [hm, spE]
    exact u64_sub_toNat_noWrap room
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have m16 : (m + 16).toNat = sC.stackSp.toNat - 8 := by
    rw [u64_add_toNat_noWrap (by
      change m.toNat + 16 < 2 ^ 64
      omega)]
    change m.toNat + 16 = _
    omega
  have sp5 : s5.stackSp = m := by
    subst h5 h4 h3 h2
    rfl
  rw [e, ← h1, ← hm]
  unfold settleQueued at h1
  refine ⟨?_, by rw [sp5, mN], m16, by svm_pres_close⟩
  unfold PendFoot
  svm_frame_close

/-- **Op 9 head frame**: from the entry state `s` to the spot-aligned state `aligned` (clock, queue
    decrement, NAV context, fresh NAV, spot check) only stack memory and the vault `totalPendingShares` word
    are written. Stated on the run equations exported by `SettleRun`. -/
theorem settle_head {a : SettleAccs} {n mk nm cap nav : UInt64} {s sC navOut aligned : SvmState}
    (P : SettlePre a n s) (n11 : 11 ≤ n.toNat) (hClk : PercolatorVault.getClockSlot s = .ok s.slot sC)
    (hCnt : pvDepositMktCount (dataPtr a.vault) a.vaultPfl (n - 1) (settleQueued a sC) =
      .ok nm (settleQueued a sC))
    (hNav : loadFreshPvNav (dataPtr a.vault) a.vaultPfl a.percProg ((settleQueued a sC).stackSp - 24) s.slot 0
      (settleCtx a sC mk nm) = .ok (cap, nav) navOut)
    (hSpot : pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg ((settleQueued a sC).stackSp - 24)
      true navOut = .ok () aligned) :
    MemStackOr s aligned (PendFoot a) ∧ s.stackSp.toNat ≤ aligned.stackSp.toNat + 2336 ∧
      aligned.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨G, count, room, hi⟩ := P
  obtain ⟨_, clkF, clkS, _⟩ := AbstractSameSlotPoolVaultWdHelper.wd_clock_extra (by omega) hi hClk
  have c1 := clkS.1
  have c2 := clkS.2
  obtain ⟨ctxF, ctxSp, ctxN, ctxR⟩ := ctx_frame (a := a) (mk := mk) (nm := nm) (sC := sC) (by omega) (by omega)
  have navEff := AbstractShareLedgerVault.vault_nav_stack (by omega) (by omega) hNav
  have n1 := navEff.2.1
  have n2 := navEff.2.2
  have sub : (n - 1).toNat = n.toNat - 1 := u64_sub_toNat_noWrap (a := n) (b := 1) (by
    change 1 ≤ n.toNat
    omega)
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have cnt : (navOut.readU64 ((settleQueued a sC).stackSp - 24 + 16)).toNat ≤ 255 := by
    rw [navEff.1.readU64_preserved (by omega) (by omega) (fun _ _ f => f.elim), ctxR]
    refine AbstractShareLedgerVaultDeposit.deposit_count_bound ?_ ?_ hCnt
    · omega
    · omega
  have spotEff := AbstractShareLedgerVaultDeposit.deposit_spot_stack (by omega) (by omega) cnt hSpot
  have p1 := spotEff.2.1
  have p2 := spotEff.2.2
  have hiN : (settleCtx a sC mk nm).stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hiP : navOut.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have navF := navEff.1.to_memStackOr hiN
  have spotF := spotEff.1.to_memStackOr hiP
  exact ⟨((clkF.weaken (fun _ f => f.elim)).trans_same ctxF).trans_same
    ((navF.trans_same spotF).weaken (fun _ f => f.elim)), by omega, by omega⟩

end Percolator.Verify.AbstractExactVaultSpecSettleHead

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecSettleHead."
