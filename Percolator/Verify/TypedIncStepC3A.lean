import Percolator.Verify.TypedIncMintCpi
import Percolator.Verify.TypedIncStepC2

/-! # Byte & Footprint Disjointness Helpers for `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.TypedIncStepC3A

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame Percolator.Verify.TypedIncStepC1H
open Percolator.Verify.TypedIncMintCpiH

theorem pool_nonMinted_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 104 → (i < 64 ∨ 72 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    (EpochPool.readBytes a).magic = (EpochPool.readBytes b).magic ∧
    (EpochPool.readBytes a).cfg = (EpochPool.readBytes b).cfg ∧
    (EpochPool.readBytes a).epoch = (EpochPool.readBytes b).epoch ∧
    (EpochPool.readBytes a).epochMintCap = (EpochPool.readBytes b).epochMintCap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rdU32_eq_of_bytes (off := 0) fun i hi => by
      simpa only [Nat.zero_add] using h i (by omega) (Or.inl (by omega))
  · exact rdPk_eq_of_bytes (off := 8) fun i hi => h (8 + i) (by omega) (Or.inl (by omega))
  · exact rdU64_eq_of_bytes (off := 40) fun i hi => h (40 + i) (by omega) (Or.inl (by omega))
  · exact rdU64_eq_of_bytes (off := 48) fun i hi => h (48 + i) (by omega) (Or.inl (by omega))

theorem mint_nonSupply_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 82 → (i < 36 ∨ 44 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    byteArrayRead a 45 = byteArrayRead b 45 ∧
    byteArrayReadU32 a 0 = byteArrayReadU32 b 0 ∧
    byteArrayReadPubkey a 4 = byteArrayReadPubkey b 4 := by
  refine ⟨h 45 (by decide) (Or.inr (by decide)), ?_, ?_⟩
  · exact rdU32_eq_of_bytes (off := 0) fun i hi => by
      simpa only [Nat.zero_add] using h i (by omega) (Or.inl (by omega))
  · exact rdPk_eq_of_bytes (off := 4) fun i hi => h (4 + i) (by omega) (Or.inl (by omega))

theorem slot45_disj_170_253 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h4lt : 4 < metas.length} {h5lt : 5 < metas.length}
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false) :
    spansDisjoint (slotOf c metas sg 4) 170 (slotOf c metas sg 5) 253 := by
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  unfold spansDisjoint slotOf
  by_cases hle : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5).toNat
  · left
    exact Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h4lt h5lt (by decide) hnd4 hnd5
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩
  · right
    exact Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h4lt h5lt (by decide) hnd4 hnd5
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩

theorem splMintToFootprint_disj_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h4lt : 4 < metas.length} {h5lt : 5 < metas.length} {j : Nat} (hj : j < metas.length)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ h4lt)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ h5lt)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (h4j : 4 ≠ j) (h5j : 5 ≠ j)
    {x : Ptr} (hx : inSlotFull (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ SplMintToFootprint (slotOf c metas sg 4) (slotOf c metas sg 5) x := by
  intro hF
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rcases hF with hM | hD
  · have hHi4 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 88 +
        (c.acctOrEmpty (metas[4]'h4lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
    have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (by omega)
    unfold inSpan slotOf at hM
    rw [u64_add_toNat_noWrap (by omega), hPD4, h36, h8] at hM
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h4lt hj h4j hnd4 hndj hx
      ⟨by omega, by omega⟩
  · have hHi5 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5).toNat + 88 +
        (c.acctOrEmpty (metas[5]'h5lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
    have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
    unfold inSpan slotOf at hD
    rw [u64_add_toNat_noWrap (by omega), hPD5, h64, h8] at hD
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h5lt hj h5j hnd5 hndj hx
      ⟨by omega, by omega⟩

theorem mint_supply_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 82) :
    byteArrayReadU64 (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data 36 =
      sPost.readU64 (AccountView.dataPtr (slotOf c metas sg j) + 36) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hBByte : ∀ t, t < 8 →
      byteArrayRead (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data (36 + t) =
        sPost.mem (AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat t) := fun t ht => by
    rw [readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec (36 + t) (by
      rw [hLen]
      have : (82 : UInt64).toNat = 82 := rfl
      omega)]
    have hP : AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat (36 + t) =
        AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat t := by
      apply UInt64.toNat_inj.mp
      have h36 : (36 : UInt64).toNat = 36 := rfl
      have hT : (UInt64.ofNat t).toNat = t := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h36T : (UInt64.ofNat (36 + t)).toNat = 36 + t := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hPD, h36T,
        u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), hPD, h36]
          omega),
        u64_add_toNat_noWrap (by omega), hPD, h36, hT]
      omega
    rw [hP]
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h0 : byteArrayRead (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data 36 =
      sPost.mem (AccountView.dataPtr (slotOf c metas sg j) + 36) := by
    have := hBByte 0 (by decide)
    change _ = sPost.mem (_ + 0) at this
    rw [UInt64.add_zero] at this
    exact this
  have h1 := hBByte 1 (by decide)
  have h2 := hBByte 2 (by decide)
  have h3 := hBByte 3 (by decide)
  have h4 := hBByte 4 (by decide)
  have h5 := hBByte 5 (by decide)
  have h6 := hBByte 6 (by decide)
  have h7 := hBByte 7 (by decide)
  have hA1 : AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + 1 =
      AccountView.dataPtr (slotOf c metas sg j) + 36 + 5 := UInt64.add_assoc _ 4 1
  have hA2 : AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + 2 =
      AccountView.dataPtr (slotOf c metas sg j) + 36 + 6 := UInt64.add_assoc _ 4 2
  have hA3 : AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + 3 =
      AccountView.dataPtr (slotOf c metas sg j) + 36 + 7 := UInt64.add_assoc _ 4 3
  dsimp only
  rw [h0, h1, h2, h3, h4, hA1, hA2, hA3, h5, h6, h7]
  rfl

theorem slot12_data_disj {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {h1lt : 1 < metas.length} {h2lt : 2 < metas.length}
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 104)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 160) :
    SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) EpochPool.size ∧
    SpanValid (AccountView.dataPtr (slotOf c metas sg 2)) ReceiptCheckpoint.size ∧
    spansDisjoint (AccountView.dataPtr (slotOf c metas sg 2)) ReceiptCheckpoint.size
      (AccountView.dataPtr (slotOf c metas sg 1)) EpochPool.size := by
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hS1 : EpochPool.size.toNat = 104 := rfl
  have hS2 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have hLo1 := hInfo1.1
  have hLo2 := hInfo2.1
  have hHi1 := hInfo1.2.1
  have hHi2 := hInfo2.2.1
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) (by omega)
  unfold spansDisjoint slotOf at *
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  by_cases hle : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat
  · left
    exact Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
  · right
    exact Nat.le_of_not_lt fun hgt =>
      inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
        (x := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩

end Percolator.Verify.TypedIncStepC3A

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC3A."
