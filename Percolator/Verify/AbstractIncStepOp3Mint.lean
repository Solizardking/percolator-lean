import Percolator.Verify.AbstractIncStepOp3Post

/-! # Post-Commit SPL `Mint` Readback Lemma for `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.AbstractIncStepOp3Mint

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.AbstractIncMintCpiH
open Percolator.Verify.AbstractIncStepBase Percolator.Verify.AbstractIncStepOp3Pre
open Percolator.Verify.AbstractIncStepOp3Post

theorem mint4_post_claim {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid sPost : SvmState} {payout : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (hLen8 : 8 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ (by omega))).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 104)
    (hSz2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = 160)
    (hSz4 : (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 82)
    (hW4 : metaIsWritable metas (metas[4]'(by omega)).key = true)
    (hLenMP : sPost.readU64 (slotOf c metas sg 4 + ABI.accDataLenOffset) = 82)
    (hOwnMP : accOwner sPost (slotOf c metas sg 4) = splTokenProgId)
    (hNoOv4 : (splMintSupply c (metas[4]'(by omega)).key).toNat + payout.toNat < 2 ^ 64)
    (hSup4 : sPost.readU64 (AccountView.dataPtr (slotOf c metas sg 4) + 36) =
      splMintSupply c (metas[4]'(by omega)).key + payout)
    (hFrMid : SymExec.SymFrame (fun x =>
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 1) + EpochPool.totalMintedOff) 8 x)
      (serializeTx c metas sg ix cfg.incProg) mid)
    (hFrCpi : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x → sPost.mem x = mid.mem x) :
    let c' := commitTx c metas sg sPost
    let mKey := (metas[4]'(by omega)).key
    (c'.acctOrEmpty mKey).owner = splTokenProgId ∧ (c'.acctOrEmpty mKey).data.size = 82 ∧
    (splMintSupply c' mKey).toNat = (splMintSupply c mKey).toNat + payout.toNat ∧
    byteArrayRead (c'.acctOrEmpty mKey).data 45 = byteArrayRead (c.acctOrEmpty mKey).data 45 ∧
    byteArrayReadU32 (c'.acctOrEmpty mKey).data 0 = byteArrayReadU32 (c.acctOrEmpty mKey).data 0 ∧
    byteArrayReadPubkey (c'.acctOrEmpty mKey).data 4 = byteArrayReadPubkey (c.acctOrEmpty mKey).data 4 := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.incProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.incProg hB h5lt hnd5
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo4 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 4).toNat := hInfo4.1
  have hHi4 : (slotOf c metas sg 4).toNat + 88 + 82 + 10240 < 2 ^ 64 := hSz4 ▸ hInfo4.2.1
  have hPD4 := dataPtr_toNat_of_lt (a := slotOf c metas sg 4) (by omega)
  have hSlot := commitTx_writable_at_slot c metas sg sPost hW4 h4lt rfl hnd4
  have hBytes : ∀ i, i < 82 → (i < 36 ∨ 44 ≤ i) →
      byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[4]'h4lt).key).data i =
        byteArrayRead (c.acctOrEmpty (metas[4]'h4lt).key).data i := fun i hi hOut => by
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_byte sPost (metas[4]'h4lt).key (slotOf c metas sg 4) _ i (hLenMP ▸ hi)]
    have hI : (UInt64.ofNat i).toNat = i := (UInt64.toNat_ofNat' (n := i)).trans (Nat.mod_eq_of_lt (by omega))
    have hP : (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i).toNat =
        (slotOf c metas sg 4).toNat + 88 + i := by rw [u64_add_toNat_noWrap (by omega), hPD4, hI]
    have hCpiEq : sPost.mem (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) =
        mid.mem (AccountView.dataPtr (slotOf c metas sg 4) + UInt64.ofNat i) := by
      refine hFrCpi _ (by omega) fun hF => ?_
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hF with hM | hD
      · unfold inSpan at hM
        have h36 : (36 : UInt64).toNat = 36 := rfl
        rw [u64_add_toNat_noWrap (by omega), hPD4, h36, h8, hP] at hM
        omega
      · have hHi5 := hInfo5.2.1
        have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
        have h64 : (64 : UInt64).toNat = 64 := rfl
        unfold inSpan slotOf at hD hP
        rw [u64_add_toNat_noWrap (by omega), hPD5, h64, h8] at hD
        exact inSlotFull_disjoint_of_ne c metas sg ix cfg.incProg hB h4lt h5lt (by decide) hnd4 hnd5
          (x := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + UInt64.ofNat i)
          ⟨by omega, by omega⟩ ⟨by omega, hSz4.symm ▸ by omega⟩
    rw [hCpiEq, claim_mid_mem_eq hB hnd1 hnd2 hSz1 hSz2 hFrMid h4lt hnd4 (by decide) (hSz4.symm ▸ hi)
      (fun e => absurd e (by decide))]
    exact hInfo4.2.2.2.2.2.2.2.2.2 i (by omega)
  have hNS := mint_nonSupply_eq_of_bytes hBytes
  have hSupPost : (splMintSupply (commitTx c metas sg sPost) (metas[4]'h4lt).key).toNat =
      (splMintSupply c (metas[4]'h4lt).key).toNat + payout.toNat := by
    unfold splMintSupply Chain.acctOrEmpty
    rw [hSlot, mint_supply_read_from_slot (pid := cfg.incProg) hB h4lt hnd4 _ hLenMP, hSup4]
    exact MathAuto.toNat_add_eq hNoOv4
  exact ⟨by
      unfold Chain.acctOrEmpty
      rw [hSlot]
      exact (readChainAcctFromSlot_owner ..).trans hOwnMP,
    by
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hLenMP]
      rfl,
    hSupPost, hNS.1, hNS.2.1, hNS.2.2⟩

end Percolator.Verify.AbstractIncStepOp3Mint

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp3Mint."
