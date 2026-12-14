import Percolator.Verify.TypedVaultLpOpenWdBridge
import Percolator.Verify.TypedVaultLpWithdrawPreAux
import LeanSVM.Verify.Hygiene
/-!
Symbolic pre-CPI extraction for 14-account nonzero-IM immediate withdrawals under `pvWithdrawPreCpi`
(Issue #150), avoiding kernel reduction of `pvWithdrawPreCpi`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpOpenWdPre
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawPreAux
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultQueueNiSteps

/-- Symbolic extraction of `(a, payout, mk, nm, uB2.stackSp)` from `pvWithdrawPreCpi` on a
14-account nonzero-IM immediate-withdrawal state (avoids kernel reduction of `pvWithdrawPreCpi`). -/
theorem open_wd_pre_cpi_symbolic {s0 uB2 : SvmState} {a0 a : Accs} {ix : LeanSVM.ByteSlice}
    {pid mkt0 : Ptr} {p mk nm : UInt64}
    (hdr : HdrN 14 ACC_MEM_LO a0 ix pid s0) (hSp : s0.stackSp = STACK_MEM_HI)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a, p, mk, nm) uB2)
    (hPflSpan : SpanValid a0.vaultPfl.dataPtr PflOff.size)
    (hIm : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      u.readU64 (a0.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0)
    (hNav : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      vaultNavNat u a0.vaultPfl = 1000000)
    (hMkt : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      AccountView.nextCursor a0.percProg u = .ok mkt0 u)
    (hB1Reads : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      u.readU64 (ix.ptr + 1) = 200000 ∧ u.readU64 (a0.vault.dataPtr + PvOff.totalShares) = 1000000 ∧
      u.readU64 (a0.vault.dataPtr + PvOff.withdrawDelaySlots) = 0) :
    a = a0 ∧ p = 200000 ∧ mk = mkt0 ∧ nm = 1 ∧ 1265 ≤ uB2.stackSp.toNat := by
  obtain ⟨a1, entry, slot, uClk, hClk, hNavRun⟩ := pvWithdrawPreCpi_entry hPre
  have hP := (SvmStep.ok.inj (hdr.hp.symm.trans entry.parsed)).1
  have hN : entry.count = 14 := (congrArg Prod.fst hP).symm
  have hV : a1.vault = a0.vault := (congrArg (fun r => r.2.1) hP).symm
  have hIx : entry.slice = ix := (congrArg (fun r => r.2.2.1) hP).symm
  have hC1 : a1.receipt = a0.receipt := (SvmStep.ok.inj ((hV ▸ entry.cursor0).symm.trans hdr.c1)).1
  have hC2 : a1.owner = a0.owner := (SvmStep.ok.inj ((hC1 ▸ entry.cursor1).symm.trans hdr.c2)).1
  have hC3 : a1.destTok = a0.destTok := (SvmStep.ok.inj ((hC2 ▸ entry.cursor2).symm.trans hdr.c3)).1
  have hC4 : a1.dex = a0.dex := (SvmStep.ok.inj ((hC3 ▸ entry.cursor3).symm.trans hdr.c4)).1
  have hC5 : a1.vaultPfl = a0.vaultPfl := (SvmStep.ok.inj ((hC4 ▸ entry.cursor4).symm.trans hdr.c5)).1
  have hC6 : a1.vaultAuthPda = a0.vaultAuthPda := (SvmStep.ok.inj ((hC5 ▸ entry.cursor5).symm.trans hdr.c6)).1
  have hC7 : a1.mint = a0.mint := (SvmStep.ok.inj ((hC6 ▸ entry.cursor6).symm.trans hdr.c7)).1
  have hC8 : a1.dexVault = a0.dexVault := (SvmStep.ok.inj ((hC7 ▸ entry.cursor7).symm.trans hdr.c8)).1
  have hC9 : a1.tokProg = a0.tokProg := (SvmStep.ok.inj ((hC8 ▸ entry.cursor8).symm.trans hdr.c9)).1
  have hC10 : a1.percProg = a0.percProg := (SvmStep.ok.inj ((hC9 ▸ entry.cursor9).symm.trans hdr.c10)).1
  have hA1 : a1 = a0 := by
    rcases a0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rcases a1 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    simp only at hV hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10
    subst hV hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10
    rfl
  rcases hA1 with rfl
  rw [hN, hIx] at hNavRun
  obtain ⟨hClkSp, hClkHi, hClkFr⟩ := withdraw_clk_frame hSp hClk
  have hS0Hi : 3640 ≤ STACK_MEM_HI.toNat := by decide
  unfold pvWNavPre at hNavRun
  svm_symexec +split hNavRun
  have hPreFr : MemStackOr s0 uClk₁ (inSpan (a1.vault.dataPtr + PvOff.totalPendingShares) 8) :=
    (hClkFr.trans_union (by svm_frame_close)).weaken (fun _ h => h.elim False.elim id)
  have hImNe : uClk.readU64 (a1.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 :=
    hIm uClk (hClkFr.weaken (fun _ h => h.elim))
  have hImNe2 := hIm uClk₁ hPreFr
  unfold pvDepositMktCount at hpvDepositMktCount
  svm_symexec +split hpvDepositMktCount
  obtain ⟨⟨cap, nav⟩, vNav, navRun, tail⟩ := (bind_ok_iff ..).mp hNavRun
  obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
  have hMktEq : mktStart = mkt0 := (SvmStep.ok.inj (hcursor.symm.trans (hMkt uClk₁ hPreFr))).1
  have hNmEq : nMkts = 1 := hret.trans (by decide)
  have hLoaded : uClk₅.readU64 (mCtx + 16) = 1 := by
    have h1 : uClk₅.readU64 (mCtx + 16) = nMkts := by svm_pres_close
    exact h1.trans hNmEq
  have hNavFr : MemStackOr s0 uClk₅ (inSpan (a1.vault.dataPtr + PvOff.totalPendingShares) 8) :=
    (hClkFr.trans_union (by svm_frame_close)).weaken (fun _ h => h.elim False.elim id)
  have hLo5 := hstack.1
  have hHi5 := hstack.2
  have hNavEff := Percolator.Verify.TypedShareLedgerVault.vault_nav_stack (by omega) (by omega) navRun
  have navFrame := hNavEff.1
  have hSpotEff := Percolator.Verify.TypedShareLedgerVaultDeposit.deposit_spot_stack
    (by have := hNavEff.2.1
        omega)
    (by have := hNavEff.2.2
        omega)
    (by rw [show vNav.readU64 (mCtx + 16) = nMkts from by svm_pres_close, hNmEq]
        decide) spotRun
  have hCapEq : cap = 1000000 := UInt64.toNat_inj.mp
    ((loadFreshPvNav_totCap (by omega) (by omega) hPflSpan navRun).trans (hNav uClk₅ hNavFr))
  have hAlFr : MemStackOr s0 aligned (inSpan (a1.vault.dataPtr + PvOff.totalPendingShares) 8) :=
    (hNavFr.trans_union ((hNavEff.1.trans hSpotEff.1).to_memStackOr (by omega))).weaken
      (fun _ h => h.elim id (fun h => h.elim False.elim False.elim))
  obtain ⟨hBurn, hTot, hDel⟩ := hB1Reads aligned hAlFr
  rw [hMktEq, hLoaded, hCapEq, ite_eq_right (fun h => absurd (beq_iff_eq.mp h) hImNe)] at tail
  unfold pvWB1Pre pvQueuedPayout accruePvReceipt at tail
  svm_symexec +split tail
  · have hAl1Fr : MemStackOr s0 aligned₁ (inSpan (a1.vault.dataPtr + PvOff.totalPendingShares) 8) :=
      (hAlFr.trans_union (hF₁.to_memStackOr (by have := hNavEff.2.2
                                                have := hSpotEff.2.2
                                                omega))).weaken
        (fun _ h => h.elim id False.elim)
    rw [(hB1Reads aligned₁ hAl1Fr).2.2] at hc
    exact absurd hc (by decide)
  · rw [hBurn, hTot] at hmulDiv_2
    obtain ⟨⟨⟩, uApp, hApp, hPure⟩ := (bind_ok_iff ..).mp tail
    obtain ⟨hRes, rfl⟩ := SvmStep.ok.inj hPure
    have hSp1 := hNavEff.2.1
    have hSp2 := hSpotEff.2.1
    have hSp3 := hstack.1
    have hSpHi1 := hNavEff.2.2
    have hSpHi2 := hSpotEff.2.2
    have hSpHi3 := hstack.2
    have hAppSt := applyWithdraw_stackStep (by omega) (by omega) hApp
    have hSp4 := hAppSt.1
    have hPayEq : livePayout = 200000 := UInt64.toNat_inj.mp (hmulDiv_2.trans (by decide))
    rcases Prod.mk.inj hRes with ⟨rfl, hP2⟩
    rcases Prod.mk.inj hP2 with ⟨rfl, hP3⟩
    rcases Prod.mk.inj hP3 with ⟨rfl, rfl⟩
    exact ⟨rfl, hPayEq, rfl, rfl, by omega⟩

/-- Split `PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () tPv` (for Op 3) symbolically into
`(pvWithdrawPreCpi, hwCpi)` on any 14-account nonzero-IM immediate-withdrawal state `s0`. -/
theorem open_wd_dispatch_to_pre_cpi {s0 tPv : SvmState} {a0 : Accs} {ix : LeanSVM.ByteSlice}
    {pid mkt0 : Ptr}
    (hDisp : PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () tPv)
    (hdr : HdrN 14 ACC_MEM_LO a0 ix pid s0)
    (hIx1 : ix.len ≥ 1) (hOp0 : s0.readU8 (ix.ptr + 0) = 3)
    (hSp : s0.stackSp = STACK_MEM_HI)
    (hPflSpan : SpanValid a0.vaultPfl.dataPtr PflOff.size)
    (hIm : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      u.readU64 (a0.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0)
    (hNav : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      vaultNavNat u a0.vaultPfl = 1000000)
    (hMkt : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      AccountView.nextCursor a0.percProg u = .ok mkt0 u)
    (hB1Reads : ∀ u, MemStackOr s0 u (inSpan (a0.vault.dataPtr + PvOff.totalPendingShares) 8) →
      u.readU64 (ix.ptr + 1) = 200000 ∧ u.readU64 (a0.vault.dataPtr + PvOff.totalShares) = 1000000 ∧
      u.readU64 (a0.vault.dataPtr + PvOff.withdrawDelaySlots) = 0) :
    ∃ uB2,
      pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a0, (200000 : UInt64), mkt0, (1 : UInt64)) uB2 ∧
      1265 ≤ uB2.stackSp.toNat ∧
      hwCpi a0 200000 mkt0 1 uB2 = .ok () tPv := by
  have hOp3 : PercolatorVault.dispatch ACC_MEM_LO s0 = handleWithdrawVault ACC_MEM_LO s0 := by
    unfold PercolatorVault.dispatch
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure, hdr.hp, SolanaM.require,
      loadU8, rawLoadU8, hIx1, hOp0, decide_true, ↓reduceIte, beq_iff_eq,
      show (3 : UInt8) ≠ 0 from by decide, show (3 : UInt8) ≠ 1 from by decide,
      show (3 : UInt8) ≠ 2 from by decide]
  rw [hOp3, handleWithdrawVault_eq_preCpi_bind_hwCpi] at hDisp
  simp only [Bind.bind, SolanaM.bind] at hDisp
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hPre] at hDisp
    cases hDisp
  | ok r uB2 =>
    rcases r with ⟨a, p, mk, nm⟩
    rw [hPre] at hDisp
    obtain ⟨rfl, rfl, rfl, rfl, hSp2⟩ :=
      open_wd_pre_cpi_symbolic hdr hSp hPre hPflSpan hIm hNav hMkt hB1Reads
    exact ⟨uB2, rfl, hSp2, hDisp⟩

#print axioms open_wd_pre_cpi_symbolic
#print axioms open_wd_dispatch_to_pre_cpi
end Percolator.Verify.TypedVaultLpOpenWdPre
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOpenWdPre."
