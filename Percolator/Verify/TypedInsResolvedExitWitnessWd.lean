import Percolator.Verify.TypedInsResolvedExitWitnessWdPre
import Percolator.Verify.TypedInsResolvedExitCommitReadback
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 5b: Resolved-Market LP A `Withdraw(1000)` via `ins_withdraw_dispatch_end_to_end`

Constructs `CorePoolCpiPremises 0` and `EndToEndPoolHyps 0` on `s7Fast` (`STATUS_RESOLVED`,
`ins = 3949`, `totSh = 4000`, `burn = 1000`, `payout = 987`) and proves `stage5_resolved_withdraw`
executing real compiled `InsuranceModule.dispatch` Op 2 (`Withdraw`) -> `Core.dispatch` Op 9
(`WithdrawInsurance`) -> SPL `TransferChecked(987)` on the `STATUS_RESOLVED` market.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessWd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitCommonBytes
open Percolator.Verify.TypedInsResolvedExitBridge
open Percolator.Verify.TypedInsResolvedExitCommitReadback
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessWdPre

private theorem s7_core_fields_a :
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].map (accKey s7Fast)).Nodup ∧
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8]).Pairwise (fun a b =>
      a.toNat + 88 + (s7Fast.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s7Fast.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) ∧
    accOwner s7Fast (v7 3) = accKey s7Fast (v7 9) ∧
    s7Fast.readU64 (v7 3 + ABI.accDataLenOffset) = DexOff.size ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 3) + DexOff.magic) = MAGIC_DEX ∧
    accKey s7Fast (v7 6) = readPubkey s7Fast (AccountView.dataPtr (v7 3) + DexOff.quoteMint) ∧
    accKey s7Fast (v7 7) = readPubkey s7Fast (AccountView.dataPtr (v7 3) + DexOff.vaultPda) ∧
    accOwner s7Fast (v7 4) = accKey s7Fast (v7 9) ∧
    s7Fast.readU64 (v7 4 + ABI.accDataLenOffset) = MktOff.size ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 4) + MktOff.magic) = MAGIC_MARKET ∧
    accKey s7Fast (v7 3) = readPubkey s7Fast (AccountView.dataPtr (v7 4) + MktOff.dex) ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 4) + poolAuthOff 0) ≠ Pubkey.zero ∧
    accKey s7Fast (v7 0) = readPubkey s7Fast (AccountView.dataPtr (v7 4) + poolAuthOff 0) ∧
    (987 : UInt64).toNat ≤ (s7Fast.readU64 (AccountView.dataPtr (v7 4) + poolCashOff 0)).toNat ∧
    (987 : UInt64).toNat ≤ (s7Fast.readU64 (AccountView.dataPtr (v7 3) + DexOff.totalInsurance)).toNat ∧
    (987 : UInt64).toNat ≤ (s7Fast.readU64 (AccountView.dataPtr (v7 3) + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem s7_core_fields_b :
    accKey s7Fast (v7 8) = splTokenProgId ∧
    s7Fast.readU64 (v7 7 + ABI.accDataLenOffset) = 165 ∧
    s7Fast.readU64 (v7 6 + ABI.accDataLenOffset) = 82 ∧
    s7Fast.readU64 (v7 5 + ABI.accDataLenOffset) = 165 ∧
    accOwner s7Fast (v7 7) = splTokenProgId ∧
    accOwner s7Fast (v7 6) = splTokenProgId ∧
    accOwner s7Fast (v7 5) = splTokenProgId ∧
    s7Fast.mem (AccountView.dataPtr (v7 6) + 45) = 1 ∧
    s7Fast.mem (AccountView.dataPtr (v7 6) + 44) = s7Fast.mem (AccountView.dataPtr (v7 3) + DexOff.decimals) ∧
    s7Fast.mem (AccountView.dataPtr (v7 7) + 108) = 1 ∧
    s7Fast.mem (AccountView.dataPtr (v7 5) + 108) = 1 ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 7)) = accKey s7Fast (v7 6) ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 5)) = accKey s7Fast (v7 6) ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 7) + 109) = 0 ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 5) + 109) = 0 ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 7) + 32) = accKey s7Fast (v7 7) ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 7) + 72) ≠ 1 ∧
    (987 : UInt64).toNat ≤ (splBalance s7Fast (v7 7)).toNat ∧
    (splBalance s7Fast (v7 5)).toNat + (987 : UInt64).toNat < 2 ^ 64 ∧
    accKey s7Fast (v7 3) = fDexKey ∧
    s7Fast.mem (AccountView.dataPtr (v7 3) + DexOff.vaultBump) = 255 ∧
    accKey s7Fast (v7 9) = fCoreProg ∧
    accKey s7Fast (v7 7) = fVaultKey := by
  decide +kernel

private theorem s7_coreCpi (payout : UInt64) (hPay : payout = 987) :
    CorePoolCpiPremises 0 s7Fast (v7 9) (v7 3) (v7 4) (v7 0) (v7 5) (v7 6) (v7 7) (v7 8) payout := by
  subst hPay
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := s7_core_fields_a
  obtain ⟨h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34,
    h35, hK3, hB3, hK9, hK7⟩ := s7_core_fields_b
  refine ⟨by decide, fun a ha => ?_, h1, fun a ha => ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, by decide, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, Or.inl h33, h34, h35, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold inAccMem
      decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [hK3, hB3, hK9, hK7]
    exact TypedChainComposition.concreteTypedWorld.hVaultDerived
  · rw [hK7]
    exact TypedChainComposition.concreteTypedWorld.hVaultOff

private theorem s7_e2e_fields :
    ¬ (s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.cooldownSlots) > 0) ∧
    0 < s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.pendingWithdrawShares) ∧
    s7Fast.readU64 (ix7.ptr + 1) ≤
      s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.pendingWithdrawShares) ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.withdrawUnlockSlot) ≤ s7Fast.slot ∧
    readPubkey s7Fast (AccountView.ownerPtr (v7 4)) = readPubkey s7Fast (v7 9).keyPtr ∧
    MktOff.size ≤ s7Fast.readU64 (v7 4 + ABI.accDataLenOffset) ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 4) + MktOff.magic) = MAGIC_MARKET ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 4) + MktOff.marketId) =
      s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.marketId) ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 4) + poolCashOff 0) = 3949 ∧
    (s7Fast.readU8 (v7 3 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 4 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 5 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 7 + ABI.accIsWritableOffset) != 0) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 3) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 4) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 5) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 7) = true ∧
    readPubkey s7Fast (AccountView.keyPtr (v7 4)) = fMktKey ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.cooldownSlots) = 0 ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
    s7Fast.readU8 (AccountView.dataPtr (v7 0) + InsPoolOff.bump) = 1 ∧
    accKey s7Fast (v7 0) = fInsPool ∧
    accKey s7Fast (v7 9) = fCoreProg ∧
    s7Fast.readU8 (AccountView.dataPtr (v7 0) + InsPoolOff.poolKind) = 0 ∧
    s7Fast.readU8 (ix7.ptr + 0) = 2 := by
  decide +kernel

private theorem s7_endToEndHyps :
    EndToEndPoolHyps 0 s7Fast ACC_MEM_LO 10 (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6)
      (v7 7) (v7 8) (v7 9) pid7 ix7 3949 := by
  obtain ⟨hCd, hP1, hP2, hP3, hMO, hML, hMM, hMId, hMC, hW3, hW4, hW5, hW7, hCW3, hCW4, hCW5,
    hCW7, hKM, hC0, hD0, hB0, hKP, hK9, _, _⟩ := s7_e2e_fields
  refine ⟨s7_parsed, s7_guards, by rw [s7_pay987]
                                   decide,
    ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide,
    fun h => absurd h hCd, fun _ => ⟨hP1, hP2, hP3⟩, by decide, by decide, by decide,
    hMO, hML, hMM, hMId, hMC, by decide,
    ⟨defaultCpiHandler, by rw [hK9]
                           rfl⟩,
    by rw [hK9]
       decide +kernel,
    by decide, rfl, fun a ha => ?_, hW3, hW4, hW5, hW7, hCW3, hCW4, hCW5, hCW7,
    by rw [hKM, hC0, hD0, hB0, hKP]
       exact fInsPool_pda,
    by rw [hKP]
       exact fInsPool_offCurve,
    fun a ha => ?_, fun a ha => ?_, ⟨by decide, by decide⟩,
    fun payout hPay _ =>
      s7_coreCpi payout (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPay.trans s7_pay987)))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

/-- Stage 5b: Real compiled `InsuranceModule.dispatch` Op 2 (`Withdraw(1000)`) on the
    `STATUS_RESOLVED` market `rChain7` with linked `Core.dispatch` Op 9 -> SPL `TransferChecked(987)`
    and post-`commitTx` persistent destination (`1087`) & vault (`4533`) SPL balance readbacks. -/
theorem stage5_resolved_withdraw :
    let sW := serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    let vW := accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd)
    ∃ s7,
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () s7 ∧
      splBalance sW (vW 5) = 100 ∧
      splBalance s7 (vW 5) = 1087 ∧
      splBalance sW (vW 7) = 5520 ∧
      splBalance s7 (vW 7) = 4533 ∧
      s7.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) = 2962 ∧
      s7.readU64 (AccountView.dataPtr (vW 0) + InsPoolOff.totalShares) = 3000 ∧
      s7.readU64 (AccountView.dataPtr (vW 1) + InsRecOff.shares) = 0 ∧
      (∃ destAcct,
        (commitTx rChain7 rMetasWd rSgWd s7).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 1087)) ∧
      (∃ vaultAcct,
        (commitTx rChain7 rMetasWd rSgWd s7).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 4533)) := by
  have hKinds := s7_e2e_fields
  obtain ⟨s7, hDisp, _, hTot, hSh, hPay⟩ :=
    ins_withdraw_dispatch_end_to_end s7_endToEndHyps hKinds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hKinds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨payout, hPOutNat, hDest, hVlt, hMkt⟩ := hPay (s7_pay987.symm ▸ by decide)
  have hP987 : payout = 987 :=
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOutNat.trans s7_pay987))
  subst hP987
  have hPre :
      splBalance s7Fast (v7 5) = 100 ∧
      splBalance s7Fast (v7 7) = 5520 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 4) + MktOff.insurance) = 3949 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.totalShares) = 4000 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.shares) = 1000 ∧
      s7Fast.readU64 (ix7.ptr + 1) = 1000 := by
    decide +kernel
  rw [hPre.1] at hDest
  rw [hPre.2.1] at hVlt
  change s7.readU64 (AccountView.dataPtr (v7 4) + MktOff.insurance) =
    s7Fast.readU64 (AccountView.dataPtr (v7 4) + MktOff.insurance) - 987 at hMkt
  rw [hPre.2.2.1] at hMkt
  rw [hPre.2.2.2.1, hPre.2.2.2.2.2] at hTot
  rw [hPre.2.2.2.2.1, hPre.2.2.2.2.2] at hSh
  intro sW vW
  have hSW : sW = s7Fast := s7_fast_eq
  have hVW : vW = v7 := by
    funext k
    change accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd) k = accPtr ACC_MEM_LO s7Specs k
    rw [s7_specs_eq]
  have hNd5 : ((txAccSpecs rChain7 rMetasWd rSgWd)[5]'(txAccSpecs_length rChain7 rMetasWd rSgWd ▸
      (by decide : 5 < rMetasWd.length))).isDup = false := by
    simp only [s7_specs_eq]
    decide
  have hNd7 : ((txAccSpecs rChain7 rMetasWd rSgWd)[7]'(txAccSpecs_length rChain7 rMetasWd rSgWd ▸
      (by decide : 7 < rMetasWd.length))).isDup = false := by
    simp only [s7_specs_eq]
    decide
  have hNW5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd) 5)).toNat +
      64 + 8 ≤ 2 ^ 64 := by
    rw [s7_specs_eq]
    decide
  have hNW7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd) 7)).toNat +
      64 + 8 ≤ 2 ^ 64 := by
    rw [s7_specs_eq]
    decide
  have hGet5 := commitTx_writable_at_slot rChain7 rMetasWd rSgWd s7 (k := fDestA)
    (by decide) (by decide) rfl hNd5
  have hGet7 := commitTx_writable_at_slot rChain7 rMetasWd rSgWd s7 (k := fVaultKey)
    (by decide) (by decide) rfl hNd7
  have hCmtDest : ∃ destAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fDestA = some destAcct ∧
      (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 1087) :=
    ⟨_, hGet5, fun hSz => commitTx_withdraw_spl_dest_credit (preBal := 100) (payout := 987)
      (by decide) rfl hNd5 (by decide) hGet5 hSz hNW5 (by
        change splBalance s7 (vW 5) = 100 + 987
        rw [hVW]
        exact hDest)⟩
  have hCmtVlt : ∃ vaultAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fVaultKey = some vaultAcct ∧
      (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 4533) :=
    ⟨_, hGet7, fun hSz => commitTx_withdraw_spl_vault_debit (preBal := 5520) (payout := 987)
      (by decide) rfl hNd7 (by decide) hGet7 hSz hNW7 (by
        change splBalance s7 (vW 7) = 5520 - 987
        rw [hVW]
        exact hVlt)⟩
  rw [hSW, hVW]
  exact ⟨s7, hDisp, hPre.1, hDest, hPre.2.1, hVlt, hMkt, hTot, hSh, hCmtDest, hCmtVlt⟩

#print axioms stage5_resolved_withdraw

end Percolator.Verify.TypedInsResolvedExitWitnessWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessWd."
