import Percolator.Verify.TypedVaultLpWdNonZeroImGen
import Percolator.Verify.TypedVaultLpOpenWdPre
import LeanSVM.Verify.Hygiene
/-!
Atomic linked-CPI open-withdraw bridge for nonzero-IM (`totalIm = 100000 > 0`) at positive
caller slot (`slot = 10`, `lastDepositSlot = 0 < 10`) under real `vaultLinkedPre` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpWdNonZeroImPre
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultSpotAlignedSufficiency Percolator.Verify.TypedVaultOpenDelayedWitness
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpFlatWdBridge Percolator.Verify.TypedVaultLpOpenWdBridge
open Percolator.Verify.TypedVaultLpOpenWdPre Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpWdNonZeroImFixture Percolator.Verify.TypedVaultLpWdNonZeroImGen

private abbrev PendW : Ptr → Prop :=
  fun x => inSpan (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 x

private theorem pr8 {w : SvmState} (h : MemStackOr wdrImS0 w PendW) (p : Ptr)
    (m : inAccMem p 1 := by decide)
    (d : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 p 1 :=
      by decide) : w.readU8 p = wdrImS0.readU8 p :=
  readU8_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw

private theorem pr32 {w : SvmState} (h : MemStackOr wdrImS0 w PendW) (p : Ptr)
    (m : inAccMem p 4 := by decide)
    (d : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 p 4 :=
      by decide) : w.readU32 p = wdrImS0.readU32 p :=
  readU32_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw

private theorem pr64 {w : SvmState} (h : MemStackOr wdrImS0 w PendW) (p : Ptr)
    (m : inAccMem p 8 := by decide)
    (d : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 p 8 :=
      by decide) : w.readU64 p = wdrImS0.readU64 p :=
  readU64_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw

private theorem prKey {w : SvmState} (h : MemStackOr wdrImS0 w PendW) (p : Ptr)
    (m : inAccMem p 32 := by decide)
    (d : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 p 32 :=
      by decide) : readPubkey w p = readPubkey wdrImS0 p :=
  readPubkey_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw

private theorem wdrIm_next {w : SvmState} (h : MemStackOr wdrImS0 w PendW) (v nxt sz : UInt64)
    (nd : wdrImS0.readU8 v = ABI.nonDupMarker := by decide +kernel)
    (len : wdrImS0.readU64 (v + ABI.accDataLenOffset) = sz := by decide +kernel)
    (eqN : v + ((sz + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = nxt := by decide)
    (m8 : inAccMem v 1 := by decide)
    (d8 : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8 v 1 :=
      by decide)
    (m64 : inAccMem (v + ABI.accDataLenOffset) 8 := by decide)
    (d64 : spansDisjoint (AccountView.dataPtr sampleWdrAccs.vault + PvOff.totalPendingShares) 8
      (v + ABI.accDataLenOffset) 8 := by decide) :
    AccountView.nextCursor v w = .ok nxt w := by
  have n := (pr8 h v m8 d8).trans nd
  have l := (pr64 h (v + ABI.accDataLenOffset) m64 d64).trans len
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
    n, l, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, eqN]

private theorem wdrIm_spot_hdr {w : SvmState} (h : MemStackOr wdrImS0 w PendW) :
    OpenHeader (AccountView.dataPtr sampleWdrAccs.vault) sampleWdrAccs.vaultPfl sampleOpenAmm w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pr64 h _ (by decide) (by decide)]
    decide +kernel
  · rw [pr8 h _ (by decide) (by decide)]
    decide +kernel
  · rw [prKey h _ (by decide) (by decide), prKey h _ (by decide) (by decide)]
    decide +kernel
  · rw [prKey h _ (by decide) (by decide), prKey h _ (by decide) (by decide)]
    decide +kernel
  · rw [pr64 h _ (by decide) (by decide)]
    decide +kernel
  · rw [pr32 h _ (by decide) (by decide)]
    decide +kernel

private theorem wdrIm_spot_term {t : SvmState} (fr : MemStackOr wdrImS0 t PendW) :
    Terminal (AccountView.dataPtr sampleWdrAccs.vault) sampleWdrAccs.percProg sampleOpenMkt t := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Or.inl ?_⟩
  · rw [pr8 fr _ (by decide) (by decide)]
    decide +kernel
  · rw [prKey fr _ (by decide) (by decide), prKey fr _ (by decide) (by decide)]
    decide +kernel
  · rw [pr64 fr _ (by decide) (by decide)]
    decide +kernel
  · rw [pr32 fr _ (by decide) (by decide)]
    decide +kernel
  · rw [prKey fr _ (by decide) (by decide), prKey fr _ (by decide) (by decide)]
    decide +kernel
  · rw [pr8 fr _ (by decide) (by decide)]
    decide +kernel

private theorem wdrIm_spot :
    SpotAlignedReads sampleWdrAccs [sampleOpenMkt] [sampleOpenFeed] 14
      sampleOpenAmm sampleOpenFeed wdrImS0 := by
  refine ⟨by decide, by decide, rfl, by decide, fun _ h => wdrIm_spot_hdr h,
    fun _ h => by
      rw [prKey h _ (by decide) (by decide), prKey h _ (by decide) (by decide)]
      decide +kernel,
    fun _ h => by
      rw [pr64 h _ (by decide) (by decide)]
      decide +kernel,
    fun _ h => ⟨rfl, by decide, sampleOpenAmm, wdrIm_next h sampleOpenMkt sampleOpenAmm 464, rfl⟩,
    fun _ h => wdrIm_next h sampleOpenAmm sampleOpenFeed OracleAmmMatcher.AmmOff.size,
    fun _ h => ⟨rfl, by decide, sampleOpenFeed + ((64 + ABI.accStrideRoundAdd) &&& ABI.align8Mask),
      wdrIm_next h sampleOpenFeed _ 64, trivial⟩, ?_⟩
  intro _ h _ _ _ loc
  exact ⟨Or.inr ⟨rfl, wdrIm_spot_term (h.trans_same (loc.frame.weaken (fun _ bad => bad.elim)))⟩, trivial⟩

private theorem wdrIm_fh :
    FreshHypN sampleWdrAccs.vault sampleWdrAccs.vaultPfl sampleWdrAccs.percProg
      sampleWdrAccs.percProg [sampleOpenMkt] wdrImS0.slot 0 wdrImS0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    ⟨wdrIm_next0 sampleWdrAccs.percProg sampleOpenMkt, rfl⟩,
    by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
       decide +kernel,
    fun j hj hAct => absurd (by
      have hAll : ∀ k : Fin 8,
          wdrImS0.readU8 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.headerSize +
            UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
      simpa only [UInt64.ofNat_toNat] using hAll ⟨j.toNat, hj⟩) hAct,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wdrIm_nh_b1_q :
    NavHyp sampleWdrAccs sampleOpenIxS wdrImS0.slot wdrImS0 ∧
    B1HypFull sampleWdrAccs sampleOpenIxS wdrImS0 ∧
    QueueHyp sampleWdrAccs sampleOpenIxS wdrImS0.slot wdrImS0 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩,
   ⟨fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel),
     fun h => absurd h (by decide +kernel)⟩⟩

private theorem wdrIm_b1_reads :
    accKey wdrImS0 sampleWdrAccs.percProg = sampleVaultLpConfig.w.progId ∧
    payoutOfFull sampleWdrAccs sampleOpenIxS wdrImS0 = 200000 ∧
    wdrImS0.readU8 sampleOpenIxS.ptr = 3 ∧
    wdrImS0.readU8 (sampleOpenIxS.ptr + 0) = 3 ∧
    wdrImS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 ∧
    (wdrImS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital)).toNat +
      (wdrImS0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat = 1000000 ∧
    wdrImS0.readU64 (sampleOpenIxS.ptr + 1) = 200000 ∧
    wdrImS0.readU64 (sampleWdrAccs.vault.dataPtr + PvOff.totalShares) = 1000000 ∧
    wdrImS0.readU64 (sampleWdrAccs.vault.dataPtr + PvOff.withdrawDelaySlots) = 0 ∧
    sampleOpenMkt = accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 11 := by
  decide +kernel

private theorem wdrIm_dispatch_ok :
    ∃ tPv, PercolatorVault.dispatch ACC_MEM_LO wdrImS0 = .ok () tPv := by
  obtain ⟨hk, hp, hOp, _, _, _, _, _, _, _⟩ := wdrIm_b1_reads
  have hHdl : wdrImS0.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey wdrImS0 sampleWdrAccs.percProg) Core.dispatch defaultCpiHandler := by
    rw [hk]
    rfl
  obtain ⟨hNh, hB1, hQ⟩ := wdrIm_nh_b1_q
  obtain ⟨tPv, hDisp, _, _⟩ := vault_withdraw_open_lp_dispatch_core0 ACC_MEM_LO sampleWdrAccs
    [sampleOpenMkt] sampleOpenIxS sampleOpenPid wdrImS0 ⟨by decide, by decide⟩
    wdrIm_spot.withdrawSafety wdrIm_hdr ⟨by decide, by decide⟩ (by decide) sampleOpen_lay
    hNh wdrIm_fh hB1 hQ sampleWdr_bal (fun _ => wdrIm_pay) defaultCpiHandler
    (fun _ => by
      rw [hp]
      exact wdrIm_general)
    hHdl (by decide : (0 : UInt64) ≤ MAX_TX_DATA_ALLOC) hOp
  exact ⟨tPv, hDisp⟩

theorem wdrIm_run_ok :
    ∃ a mk uB2 tPv,
      pvWithdrawPreCpi ACC_MEM_LO wdrImS0 = .ok (a, (200000 : UInt64), mk, (1 : UInt64)) uB2 ∧
      mk = accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 11 ∧
      1265 ≤ uB2.stackSp.toNat ∧
      hwCpi a 200000 mk 1 uB2 = .ok () tPv := by
  obtain ⟨tPv, hDisp⟩ := wdrIm_dispatch_ok
  obtain ⟨_, _, _, hOp0, hIm0, hNav0, hBurn0, hTot0, hDel0, hMk11⟩ := wdrIm_b1_reads
  obtain ⟨uB2, hPre, hSp, hCpi⟩ := open_wd_dispatch_to_pre_cpi hDisp wdrIm_hdr
    (by decide) hOp0 rfl ⟨by decide, by decide⟩
    (fun _ h => by
      rw [pr64 h _]
      exact hIm0)
    (fun _ h => by
      unfold Percolator.Verify.TypedVaultDepositNoDilution.vaultNavNat
      rw [pr64 h _, pr64 h _]
      exact hNav0)
    (fun _ h => wdrIm_next h sampleWdrAccs.percProg sampleOpenMkt 0)
    (fun _ h => ⟨(pr64 h _).trans hBurn0, (pr64 h _).trans hTot0, (pr64 h _).trans hDel0⟩)
  exact ⟨sampleWdrAccs, sampleOpenMkt, uB2, tPv, hPre, hMk11, hSp, hCpi⟩

#print axioms wdrIm_run_ok
end Percolator.Verify.TypedVaultLpWdNonZeroImPre
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdNonZeroImPre."
