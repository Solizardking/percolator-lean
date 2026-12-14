import Percolator.Verify.TypedGovVaultStepA1
import Percolator.Verify.TypedIncDrainFrame

/-! # Byte-Level Pool Preservation & Slot Pubkey Read Helpers for Op `2` (`SubmitReceipt`) -/

namespace Percolator.Verify.TypedIncStepC1H

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDrainFrame

theorem rdU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 4 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  have h0 : byteArrayRead a off = byteArrayRead b off := by simpa only [Nat.add_zero] using h 0 (by decide)
  unfold byteArrayReadU32
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem rdU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 8 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have h1 := rdU32_eq_of_bytes (a := a) (b := b) (off := off) (fun i hi => h i (by omega))
  have h2 := rdU32_eq_of_bytes (a := a) (b := b) (off := off + 4) (fun i hi => by
    have := h (4 + i) (by omega)
    simpa only [Nat.add_assoc] using this)
  rw [h1, h2]

theorem rdPk_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 32 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have h1 := rdU64_eq_of_bytes (a := a) (b := b) (off := off) (fun i hi => h i (by omega))
  have h2 := rdU64_eq_of_bytes (a := a) (b := b) (off := off + 8) (fun i hi => by
    have := h (8 + i) (by omega)
    simpa only [Nat.add_assoc] using this)
  have h3 := rdU64_eq_of_bytes (a := a) (b := b) (off := off + 16) (fun i hi => by
    have := h (16 + i) (by omega)
    simpa only [Nat.add_assoc] using this)
  have h4 := rdU64_eq_of_bytes (a := a) (b := b) (off := off + 24) (fun i hi => by
    have := h (24 + i) (by omega)
    simpa only [Nat.add_assoc] using this)
  rw [h1, h2, h3, h4]

theorem pool_nonScore_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 104 → (i < 56 ∨ 64 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    (EpochPool.readBytes a).magic = (EpochPool.readBytes b).magic ∧
    (EpochPool.readBytes a).cfg = (EpochPool.readBytes b).cfg ∧
    (EpochPool.readBytes a).epoch = (EpochPool.readBytes b).epoch ∧
    (EpochPool.readBytes a).epochMintCap = (EpochPool.readBytes b).epochMintCap ∧
    (EpochPool.readBytes a).totalMinted = (EpochPool.readBytes b).totalMinted := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rdU32_eq_of_bytes (off := 0) fun i hi => by
      simpa only [Nat.zero_add] using h i (by omega) (Or.inl (by omega))
  · exact rdPk_eq_of_bytes (off := 8) fun i hi => h (8 + i) (by omega) (Or.inl (by omega))
  · exact rdU64_eq_of_bytes (off := 40) fun i hi => h (40 + i) (by omega) (Or.inl (by omega))
  · exact rdU64_eq_of_bytes (off := 48) fun i hi => h (48 + i) (by omega) (Or.inl (by omega))
  · exact rdU64_eq_of_bytes (off := 64) fun i hi => h (64 + i) (by omega) (Or.inr (by omega))

theorem readPk_slotData_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {off : Nat} (hEnd : off + 32 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    readPubkey (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hOffN : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hBase : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off).toNat =
      (slotOf c metas sg j).toNat + 88 + off := by
    rw [u64_add_toNat_noWrap (by omega), hPD, hOffN]
  have hBByte : ∀ k, k < 32 →
      (serializeTx c metas sg ix pid).mem
        (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat k) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + k) := fun k hk => by
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hEqP : AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat k =
        AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      have hOK : (UInt64.ofNat (off + k)).toNat = off + k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hBase, hK,
        u64_add_toNat_noWrap (by omega), hPD, hOK]
      omega
    rw [hEqP]
    exact hInfo.2.2.2.2.2.2.2.2.2 (off + k) (by omega)
  have hRdW : ∀ w, w + 8 ≤ 32 →
      (serializeTx c metas sg ix pid).readU64
        (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + w) := fun w hw => by
    unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
    have hSub : ∀ t, t < 8 →
        (serializeTx c metas sg ix pid).mem
          (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w + UInt64.ofNat t) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + t) := fun t ht => by
      have hP : AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w + UInt64.ofNat t =
          AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat (w + t) := by
        apply UInt64.toNat_inj.mp
        have hW : (UInt64.ofNat w).toNat = w := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hT : (UInt64.ofNat t).toNat = t := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hWT : (UInt64.ofNat (w + t)).toNat = w + t := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have h1 : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w +
            UInt64.ofNat t).toNat = (slotOf c metas sg j).toNat + 88 + off + w + t := by
          rw [u64_add_toNat_noWrap (by
              rw [u64_add_toNat_noWrap (by omega), hBase, hW]
              omega),
            u64_add_toNat_noWrap (by omega), hBase, hW, hT]
        have h2 : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off +
            UInt64.ofNat (w + t)).toNat = (slotOf c metas sg j).toNat + 88 + off + (w + t) := by
          rw [u64_add_toNat_noWrap (by omega), hBase, hWT]
        omega
      rw [hP, hBByte (w + t) (by omega), Nat.add_assoc]
    let p : Ptr := AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w
    have h0 : (serializeTx c metas sg ix pid).mem p =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w) := by
      have := hSub 0 (by decide)
      change (serializeTx c metas sg ix pid).mem (p + 0) = _ at this
      rw [UInt64.add_zero, Nat.add_zero] at this
      exact this
    have h1 : (serializeTx c metas sg ix pid).mem (p + 1) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 1) := hSub 1 (by decide)
    have h2 : (serializeTx c metas sg ix pid).mem (p + 2) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 2) := hSub 2 (by decide)
    have h3 : (serializeTx c metas sg ix pid).mem (p + 3) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 3) := hSub 3 (by decide)
    have h4 : (serializeTx c metas sg ix pid).mem (p + 4) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 4) := hSub 4 (by decide)
    have h5 : (serializeTx c metas sg ix pid).mem (p + 4 + 1) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 4 + 1) := by
      rw [UInt64.add_assoc p 4 1, Nat.add_assoc (off + w) 4 1]
      exact hSub 5 (by decide)
    have h6 : (serializeTx c metas sg ix pid).mem (p + 4 + 2) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 4 + 2) := by
      rw [UInt64.add_assoc p 4 2, Nat.add_assoc (off + w) 4 2]
      exact hSub 6 (by decide)
    have h7 : (serializeTx c metas sg ix pid).mem (p + 4 + 3) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + 4 + 3) := by
      rw [UInt64.add_assoc p 4 3, Nat.add_assoc (off + w) 4 3]
      exact hSub 7 (by decide)
    dsimp only
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold readPubkey byteArrayReadPubkey
  have h0 : (serializeTx c metas sg ix pid).readU64
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data off := by
    have := hRdW 0 (by decide)
    change (serializeTx c metas sg ix pid).readU64 (_ + 0) = _ at this
    rw [UInt64.add_zero, Nat.add_zero] at this
    exact this
  have h8 : (serializeTx c metas sg ix pid).readU64
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + 8) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + 8) := hRdW 8 (by decide)
  have h16 : (serializeTx c metas sg ix pid).readU64
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + 16) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + 16) := hRdW 16 (by decide)
  have h24 : (serializeTx c metas sg ix pid).readU64
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + 24) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + 24) := hRdW 24 (by decide)
  rw [h0, h8, h16, h24]

end Percolator.Verify.TypedIncStepC1H

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepC1H."
