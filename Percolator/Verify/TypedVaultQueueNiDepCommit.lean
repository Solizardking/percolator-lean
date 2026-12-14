import Percolator.Verify.TypedVaultQueueNiDepSpec
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) Post-Commit State-Change Facts -/

namespace Percolator.Verify.TypedVaultQueueNiDepCommit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiDeposit
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiDepositCommit
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply
open Percolator.Verify.TypedVaultQueueNiDepTail
open Percolator.Verify.TypedVaultQueueNiDepTab
open Percolator.Verify.TypedVaultQueueNiDepExec
open Percolator.Verify.TypedVaultQueueNiDepSpec

private def depB : TxSlotBundle vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg 10 where
  hB := vBoundsDep
  hLen := by decide
  hNonDup := fun i _ => by
    have hAll : (txAccSpecs vChain0 vDepMetas [vOtherOwn]).all (fun s => !s.isDup) = true := by
      decide +kernel
    have hi : i.val < (txAccSpecs vChain0 vDepMetas [vOtherOwn]).length := by
      rw [txAccSpecs_length]
      exact i.isLt
    have hM := List.all_eq_true.mp hAll _ (List.getElem_mem hi)
    simpa only [Bool.not_eq_true'] using hM

private theorem dep_not_cpiFoot_of_lt {sPost : SvmState}
    {x : Ptr} (hx : x.toNat < (depPtr 2).toNat) :
    ¬ CpiCommitted.CpiFoot sPost depViews x := by
  rintro ⟨a, ha, hLo, _⟩
  simp only [depViews, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd (Nat.le_trans (by decide +kernel : (depPtr 2).toNat ≤ _) hLo) (by omega)

private theorem execLinked_ok {c : Chain} {pid : Pubkey} {ep : Ptr → SolanaM Unit}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hc : VerifyCpiHandler}
    {lk : List (List UInt8)} {s0 post : SvmState}
    (hS0 : serializeTxWithLinkedCpi c ms sg ix pid hc lk = s0)
    (hRun : ep ACC_MEM_LO s0 = .ok () post) :
    executeChainTxnWithLinkedCpi c pid ep ms sg ix hc lk = commitTx c ms sg post := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  rw [hS0, hRun]

private theorem vDepS0_eq :
    serializeTxWithLinkedCpi vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg vDepCpi
      [pubkeyToBytes vPercProg] = vDepS0 := rfl

private theorem vChainDep_eq :
    executeChainTxnWithLinkedCpi vChain0 vVaultProg PercolatorVault.dispatch vDepMetas [vOtherOwn]
      vDepIx vDepCpi [pubkeyToBytes vPercProg] = vChainDep := rfl

private theorem vDep_pres :
    VaultLive vVaultProg vPercProg vVaultKey vPflKey vChainDep ∧
      vaultCapNav vChain0 vPflKey * vaultTotalShares vChainDep vVaultKey ≤
        vaultCapNav vChainDep vPflKey * vaultTotalShares vChain0 vVaultKey := by
  have h := vault_deposit_commit_preserves vLive0 (fun post hRun =>
    vDepSpec post ((congrArg (PercolatorVault.dispatch ACC_MEM_LO) vDepS0_eq).symm.trans hRun))
  dsimp only at h
  rwa [vChainDep_eq] at h

/-- Concrete post-commit proof that Op 2 (`vChain0 → vChainDep`) commits a real state change
(`totalShares: 1502 → 3004`, `vaultCapNav ≥ 2000`, `vChainDep ≠ vChain0`). -/
theorem vChainDep_facts :
    vaultTotalShares vChainDep vVaultKey = 3004 ∧
      2000 ≤ vaultCapNav vChainDep vPflKey ∧ vChainDep ≠ vChain0 := by
  obtain ⟨postDep, hRun, _⟩ := vDepDispatch_ok
  obtain ⟨sPost, hDisp, hFrPost, _, hRm1480, hNz1480, hTot3004⟩ := depPrefix_to_tail
  have hTailOk : depositTransferTail (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
      (depPtr 6) (depPtr 7) (depPtr 8) 1000 sPost = .ok () postDep := hDisp.symm.trans hRun
  have hRm1264 : StackRoom sPost 1264 := ⟨by have := hRm1480.1
                                             omega, hRm1480.2⟩
  have hNz1264 : (1264 : UInt64) < sPost.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have h := UInt64.lt_iff_toNat_lt.mp hNz1480
    change 1480 < sPost.stackSp.toNat at h
    change 1264 < sPost.stackSp.toNat
    omega)
  have hSup : DepositSupplyLayout sPost (AccountView.dataPtr (depPtr 0)) depViews :=
    ⟨hRm1264, hNz1264, depMems, ⟨by decide +kernel, by decide +kernel⟩,
     fun a ha => (depLens hFrPost a ha).1,
     fun x hx => dep_not_cpiFoot_of_lt (by
       unfold inSpan at hx
       have hLt : ((AccountView.dataPtr (depPtr 0) + PvOff.totalShares).toNat + (8 : UInt64).toNat) ≤
           (depPtr 2).toNat := by decide +kernel
       omega)⟩
  have hPostTot : (postDep.readU64 (depB.dataPtr (0 : Fin 10).val + PvOff.totalShares)).toNat = 3004 := by
    rw [show depB.dataPtr (0 : Fin 10).val = AccountView.dataPtr (depPtr 0) from rfl,
        deposit_tail_supply hSup hTailOk, hTot3004]
    rfl
  have hMemEq : vDepS0.mem = depB.sPre.mem := rfl
  have hHdr0 : AccMemUnchanged depB.sPre postDep (depB.slotPtr 0) 88 := fun x hx => by
    rw [show depB.slotPtr 0 = depPtr 0 from rfl] at hx
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide +kernel) hx.1
    have hBound2 : (depPtr 0).toNat + 88 ≤ (depPtr 2).toNat := by decide +kernel
    have hLt2 : x.toNat < (depPtr 2).toNat := by omega
    have hOut : postDep.mem x = sPost.mem x :=
      deposit_tail_byte_outside hSup hGe (dep_not_cpiFoot_of_lt hLt2) hTailOk
    have hPre : sPost.mem x = vDepS0.mem x := hFrPost x fun h => h.elim
      (fun hStk => by omega)
      (fun hF => by
        unfold depFoot at hF
        rcases hF with hR | hV
        · unfold inSpan at hR
          have : (depPtr 0).toNat + 88 ≤ (AccountView.dataPtr (depPtr 1)).toNat := by decide +kernel
          omega
        · unfold inSpan at hV
          have : (depPtr 0).toNat + 88 ≤ (AccountView.dataPtr (depPtr 0)).toNat := by decide +kernel
          omega)
    rw [hMemEq] at hPre
    exact (hOut.trans hPre).symm
  have hChainEq : vChainDep = commitTx vChain0 vDepMetas [vOtherOwn] postDep :=
    execLinked_ok vDepS0_eq hRun
  have hTotEq : vaultTotalShares vChainDep vVaultKey = 3004 := by
    rw [hChainEq]
    have hRb0 : SlotReadback depB postDep 0 :=
      (readback_of_header (⟨by decide +kernel, by decide +kernel⟩ : WritableSlot depB 0) hHdr0).1
    have hFit : PvOff.totalShares.toNat + 8 ≤ (depB.acct 0).data.size := by decide +kernel
    have hNoW : (depB.dataPtr (0 : Fin 10).val).toNat + PvOff.totalShares.toNat + 8 ≤ 2 ^ 64 := by
      have := hRb0.span_valid.2
      omega
    unfold vaultTotalShares
    rw [show vVaultKey = depB.key 0 from by decide +kernel, hRb0.data_eq,
        byteArrayReadU64_readByteArray postDep (depB.dataPtr (0 : Fin 10).val) (depB.acct 0).data.size
          PvOff.totalShares.toNat hFit hNoW,
        UInt64.ofNat_toNat]
    exact hPostTot
  have hRatio := vDep_pres.2
  rw [show vaultCapNav vChain0 vPflKey = 1000 from by decide +kernel,
      show vaultTotalShares vChain0 vVaultKey = 1502 from by decide +kernel, hTotEq] at hRatio
  refine ⟨hTotEq, by omega, fun hEq => ?_⟩
  have h1502 : vaultTotalShares vChain0 vVaultKey = 1502 := by decide +kernel
  rw [hEq, h1502] at hTotEq
  exact absurd hTotEq (by decide)

end Percolator.Verify.TypedVaultQueueNiDepCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCommit."
