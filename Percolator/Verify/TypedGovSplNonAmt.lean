import Percolator.Verify.TypedGovSplVaultHelp

/-! # Non-Amount Byte Disjointness Outside SPL Token Transfer Footprints -/

namespace Percolator.Verify.TypedGovSplNonAmt

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSafetyDefs

theorem nonAmt_outside_spl {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {s d : Nat} (hs : s < metas.length) (hd : d < metas.length) (hsd : s ≠ d)
    (hnds : ((txAccSpecs c metas sg)[s]'((txAccSpecs_length c metas sg).symm ▸ hs)).isDup = false)
    (hndd : ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false)
    (hSzS : (c.acctOrEmpty (metas[s]'hs).key).data.size = 165)
    (hSzD : (c.acctOrEmpty (metas[d]'hd).key).data.size = 165)
    {i : Nat} (hi : i < 165) (hNot : ¬ (64 ≤ i ∧ i < 72)) :
    (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i).toNat ∧
      inSlotFull (slotOf c metas sg s) (c.acctOrEmpty (metas[s]'hs).key).data.size
        (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i) ∧
      ¬ SplTransferFootprintTight (slotOf c metas sg s) (slotOf c metas sg d)
        (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i)) ∧
    (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i).toNat ∧
      inSlotFull (slotOf c metas sg d) (c.acctOrEmpty (metas[d]'hd).key).data.size
        (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i) ∧
      ¬ SplTransferFootprintGen (slotOf c metas sg s) (slotOf c metas sg d)
        (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i)) := by
  have hInfoS := serializeTx_slot_info c metas sg ix pid hB hs hnds
  have hInfoD := serializeTx_slot_info c metas sg ix pid hB hd hndd
  have hLoS : ACC_MEM_LO.toNat ≤ (slotOf c metas sg s).toNat := hInfoS.1
  have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := hInfoD.1
  have hHiS : (slotOf c metas sg s).toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzS ▸ hInfoS.2.1
  have hHiD : (slotOf c metas sg d).toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzD ▸ hInfoD.2.1
  have hPDs := dataPtr_toNat_of_lt (a := slotOf c metas sg s) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := slotOf c metas sg d) (by omega)
  have hI : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hXs : (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i).toNat =
      (slotOf c metas sg s).toNat + 88 + i := by
    rw [u64_add_toNat_noWrap (by omega), hPDs, hI]
  have hXd : (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i).toNat =
      (slotOf c metas sg d).toNat + 88 + i := by
    rw [u64_add_toNat_noWrap (by omega), hPDd, hI]
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hInS : inSlotFull (slotOf c metas sg s) (c.acctOrEmpty (metas[s]'hs).key).data.size
      (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i) := by
    unfold inSlotFull inSpanNat
    rw [hSzS]
    exact ⟨by omega, by omega⟩
  have hInD : inSlotFull (slotOf c metas sg d) (c.acctOrEmpty (metas[d]'hd).key).data.size
      (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i) := by
    unfold inSlotFull inSpanNat
    rw [hSzD]
    exact ⟨by omega, by omega⟩
  refine ⟨⟨by omega, hInS, fun hF => ?_⟩, ⟨by omega, hInD, fun hF => ?_⟩⟩
  · rcases hF with h1 | h2 | h3 | h4
    · unfold inSpan at h1
      rw [u64_add_toNat_noWrap (by omega), hPDs, h64, h8] at h1
      omega
    · unfold inSpan at h2
      rw [u64_add_toNat_noWrap (by omega), hPDd, h64, h8] at h2
      have hInD' : inSlotFull (slotOf c metas sg d) (c.acctOrEmpty (metas[d]'hd).key).data.size
          (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i) := by
        unfold inSlotFull inSpanNat
        rw [hSzD]
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hd hs hsd.symm hndd hnds hInS hInD'
    · unfold inSpan at h3
      rw [u64_add_toNat_noWrap (by omega), h72, h8] at h3
      omega
    · unfold inSpan at h4
      rw [u64_add_toNat_noWrap (by omega), h72, h8] at h4
      have hInD' : inSlotFull (slotOf c metas sg d) (c.acctOrEmpty (metas[d]'hd).key).data.size
          (AccountView.dataPtr (slotOf c metas sg s) + UInt64.ofNat i) := by
        unfold inSlotFull inSpanNat
        rw [hSzD]
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hd hs hsd.symm hndd hnds hInS hInD'
  · rcases hF with h1 | h2 | h3 | h4
    · unfold inSpan at h1
      rw [u64_add_toNat_noWrap (by omega), hPDs, h64, h65] at h1
      have hInS' : inSlotFull (slotOf c metas sg s) (c.acctOrEmpty (metas[s]'hs).key).data.size
          (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i) := by
        unfold inSlotFull inSpanNat
        rw [hSzS]
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hs hd hsd hnds hndd hInD hInS'
    · unfold inSpan at h2
      rw [u64_add_toNat_noWrap (by omega), hPDd, h64, h8] at h2
      omega
    · unfold inSpan at h3
      rw [u64_add_toNat_noWrap (by omega), h72, h8] at h3
      have hInS' : inSlotFull (slotOf c metas sg s) (c.acctOrEmpty (metas[s]'hs).key).data.size
          (AccountView.dataPtr (slotOf c metas sg d) + UInt64.ofNat i) := by
        unfold inSlotFull inSpanNat
        rw [hSzS]
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hs hd hsd hnds hndd hInD hInS'
    · unfold inSpan at h4
      rw [u64_add_toNat_noWrap (by omega), h72, h8] at h4
      omega

theorem callerWritable_of_priv_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hPriv : mid.callerSlotPrivileges = (serializeTx c metas sg ix pid).callerSlotPrivileges)
    (hMem : mid.mem (slotOf c metas sg k + ABI.accIsWritableOffset) =
      (serializeTx c metas sg ix pid).mem (slotOf c metas sg k + ABI.accIsWritableOffset))
    (hWm : accCallerWritable mid (slotOf c metas sg k) = true) :
    metaIsWritable metas (metas[k]'hk).key = true := by
  have hEq : accCallerWritable mid (slotOf c metas sg k) =
      accCallerWritable (serializeTx c metas sg ix pid) (slotOf c metas sg k) := by
    unfold accCallerWritable
    rw [hPriv, hMem]
  exact (accCallerWritable_iff_metaIsWritable c metas sg ix pid hB rfl hk hndk).mp (hEq.symm.trans hWm)

theorem callerNotSigner_of_priv_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hPriv : mid.callerSlotPrivileges = (serializeTx c metas sg ix pid).callerSlotPrivileges)
    (hMem : mid.mem (slotOf c metas sg k + ABI.accIsSignerOffset) =
      (serializeTx c metas sg ix pid).mem (slotOf c metas sg k + ABI.accIsSignerOffset))
    (hNotSg : (metas[k]'hk).key ∉ sg) :
    accCallerSigner mid (slotOf c metas sg k) = false := by
  have hEq : accCallerSigner mid (slotOf c metas sg k) =
      accCallerSigner (serializeTx c metas sg ix pid) (slotOf c metas sg k) := by
    unfold accCallerSigner
    rw [hPriv, hMem]
  rw [hEq]
  cases hS : accCallerSigner (serializeTx c metas sg ix pid) (slotOf c metas sg k)
  · rfl
  · exact False.elim (hNotSg ((accCallerSigner_iff_mem_signers c metas sg ix pid hB rfl hk hndk).mp hS))

end Percolator.Verify.TypedGovSplNonAmt

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSplNonAmt."
