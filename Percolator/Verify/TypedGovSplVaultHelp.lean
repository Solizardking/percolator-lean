import Percolator.Verify.AbstractGovVaultStepA1

/-! # Shared SPL Token Transfer Helpers for Governance Lock/Unlock Vault Steps -/

namespace Percolator.Verify.TypedGovSplVaultHelp

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1

private theorem ptr_add_nat_add (base : Ptr) (a b : Nat) (h : base.toNat + a + b < 2 ^ 64) :
    base + UInt64.ofNat a + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  have ha : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hb : (UInt64.ofNat b).toNat = b := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hab : (UInt64.ofNat (a + b)).toNat = a + b := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply UInt64.toNat_inj.mp
  have h1 : (base + UInt64.ofNat a).toNat = base.toNat + a := by
    rw [u64_add_toNat_noWrap (by omega), ha]
  rw [u64_add_toNat_noWrap (by omega), h1, hb, u64_add_toNat_noWrap (by omega), hab]
  omega

private theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, off ≤ i → i < off + 4 → byteArrayRead a i = byteArrayRead b i) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  rw [h off (by omega) (by omega), h (off + 1) (by omega) (by omega),
    h (off + 2) (by omega) (by omega), h (off + 3) (by omega) (by omega)]

private theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, off ≤ i → i < off + 8 → byteArrayRead a i = byteArrayRead b i) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  rw [byteArrayReadU32_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega)),
    byteArrayReadU32_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega))]

private theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, off ≤ i → i < off + 32 → byteArrayRead a i = byteArrayRead b i) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  rw [byteArrayReadU64_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun i h1 h2 => h i (by omega) (by omega))]

theorem readU32_eq_byteArrayReadU32 {s : SvmState} {ba : ByteArray} {base : Ptr} {off : Nat}
    (hNW : base.toNat + off + 4 < 2 ^ 64)
    (hB : ∀ b, b < 4 → s.mem (base + UInt64.ofNat (off + b)) = byteArrayRead ba (off + b)) :
    s.readU32 (base + UInt64.ofNat off) = byteArrayReadU32 ba off := by
  have h1 : base + UInt64.ofNat off + 1 = base + UInt64.ofNat (off + 1) := ptr_add_nat_add base off 1 (by omega)
  have h2 : base + UInt64.ofNat off + 2 = base + UInt64.ofNat (off + 2) := ptr_add_nat_add base off 2 (by omega)
  have h3 : base + UInt64.ofNat off + 3 = base + UInt64.ofNat (off + 3) := ptr_add_nat_add base off 3 (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  rw [h1, h2, h3, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
  simpa [Nat.add_zero] using congrArg (fun x => x.toUInt32 |||
    (byteArrayRead ba (off + 1)).toUInt32 <<< 8 |||
    (byteArrayRead ba (off + 2)).toUInt32 <<< 16 |||
    (byteArrayRead ba (off + 3)).toUInt32 <<< 24) (hB 0 (by decide))

theorem readU64_eq_byteArrayReadU64 {s : SvmState} {ba : ByteArray} {base : Ptr} {off : Nat}
    (hNW : base.toNat + off + 8 < 2 ^ 64)
    (hB : ∀ b, b < 8 → s.mem (base + UInt64.ofNat (off + b)) = byteArrayRead ba (off + b)) :
    s.readU64 (base + UInt64.ofNat off) = byteArrayReadU64 ba off := by
  have hLo : s.readU32 (base + UInt64.ofNat off) = byteArrayReadU32 ba off :=
    readU32_eq_byteArrayReadU32 (by omega) fun b hb => hB b (by omega)
  have hHi : s.readU32 (base + UInt64.ofNat off + 4) = byteArrayReadU32 ba (off + 4) := by
    have h4 : base + UInt64.ofNat off + 4 = base + UInt64.ofNat (off + 4) :=
      ptr_add_nat_add base off 4 (by omega)
    rw [h4]
    exact readU32_eq_byteArrayReadU32 (by omega) fun b hb => by
      simpa [Nat.add_assoc] using hB (4 + b) (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  rw [hLo, hHi]

theorem vaultLive_of_amount_only_update {cfg : GovRealmCfg} {c c' : Chain}
    (hR : GovRealmLive cfg c)
    (hREx : (c'.accts cfg.realmKey).isSome = true)
    (hROwn : (c'.acctOrEmpty cfg.realmKey).owner = (c.acctOrEmpty cfg.realmKey).owner)
    (hRData : (c'.acctOrEmpty cfg.realmKey).data = (c.acctOrEmpty cfg.realmKey).data)
    (hMEx : (c'.accts cfg.mintKey).isSome = true)
    (hMOwn : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMData : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data)
    (hVEx : (c'.accts cfg.vaultKey).isSome = true)
    (hVOwn : (c'.acctOrEmpty cfg.vaultKey).owner = splTokenProgId)
    (hVSz : (c'.acctOrEmpty cfg.vaultKey).data.size = 165)
    (hVBytes : ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
      byteArrayRead (c'.acctOrEmpty cfg.vaultKey).data i =
      byteArrayRead (c.acctOrEmpty cfg.vaultKey).data i) :
    GovRealmLive cfg c' :=
  { realmExists := hREx
    realmOwner := hROwn.trans hR.realmOwner
    realmSize := (congrArg ByteArray.size hRData).trans hR.realmSize
    realmMagic := hRData ▸ hR.realmMagic
    realmMint := hRData ▸ hR.realmMint
    realmVault := hRData ▸ hR.realmVault
    realmBump := hRData ▸ hR.realmBump
    realmPeriodPos := hRData ▸ hR.realmPeriodPos
    mintExists := hMEx
    mintOwner := hMOwn.trans hR.mintOwner
    mintSize := (congrArg ByteArray.size hMData).trans hR.mintSize
    mintInit := hMData ▸ hR.mintInit
    mintDecimals := hMData ▸ hR.mintDecimals
    mintNoFreeze := hMData ▸ hR.mintNoFreeze
    vaultExists := hVEx
    vaultOwner := hVOwn
    vaultSize := hVSz
    vaultInit := (hVBytes 108 (by decide) (by omega)).trans hR.vaultInit
    vaultMint := (byteArrayReadPubkey_eq_of_bytes fun i h1 h2 =>
      hVBytes i (by omega) (by omega)).trans hR.vaultMint
    vaultAuth := (byteArrayReadPubkey_eq_of_bytes fun i h1 h2 =>
      hVBytes i (by omega) (by omega)).trans hR.vaultAuth
    vaultNoDelegate := (byteArrayReadU32_eq_of_bytes fun i h1 h2 =>
      hVBytes i (by omega) (by omega)).trans hR.vaultNoDelegate
    vaultNonNative := (byteArrayReadU32_eq_of_bytes fun i h1 h2 =>
      hVBytes i (by omega) (by omega)).trans hR.vaultNonNative
    vaultNoClose := (byteArrayReadU32_eq_of_bytes fun i h1 h2 =>
      hVBytes i (by omega) (by omega)).trans hR.vaultNoClose }

theorem spl_footprint_disj_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {s d j : Nat} (hs : s < metas.length) (hd : d < metas.length) (hj : j < metas.length)
    (hsj : s ≠ j) (hdj : d ≠ j)
    (hnds : ((txAccSpecs c metas sg)[s]'((txAccSpecs_length c metas sg).symm ▸ hs)).isDup = false)
    (hndd : ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzS : (c.acctOrEmpty (metas[s]'hs).key).data.size = 165)
    (hSzD : (c.acctOrEmpty (metas[d]'hd).key).data.size = 165)
    {x : Ptr} (hx : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ SplTransferFootprintGen (slotOf c metas sg s) (slotOf c metas sg d) x := by
  have hInfoS := serializeTx_slot_info c metas sg ix pid hB hs hnds
  have hInfoD := serializeTx_slot_info c metas sg ix pid hB hd hndd
  have hHiS : (slotOf c metas sg s).toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSzS ▸ hInfoS.2.1
  have hHiD : (slotOf c metas sg d).toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSzD ▸ hInfoD.2.1
  have hPDs := dataPtr_toNat_of_lt (a := slotOf c metas sg s) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := slotOf c metas sg d) (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAs : (AccountView.dataPtr (slotOf c metas sg s) + 64).toNat = (slotOf c metas sg s).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hPDs, h64]
  have hAd : (AccountView.dataPtr (slotOf c metas sg d) + 64).toNat = (slotOf c metas sg d).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hPDd, h64]
  intro hF
  rcases hF with h1 | h2 | h3 | h4
  · unfold inSpan at h1
    rw [hAs, h65] at h1
    have hInS : inSlotFull (slotOf c metas sg s) (c.acctOrEmpty (metas[s]'hs).key).data.size x := by
      unfold inSlotFull inSpanNat slotOf
      rw [hSzS]
      unfold slotOf at h1
      omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hs hj hsj hnds hndj (slotBody_sub_inSlotFull hx) hInS
  · unfold inSpan at h2
    rw [hAd, h8] at h2
    have hInD : inSlotFull (slotOf c metas sg d) (c.acctOrEmpty (metas[d]'hd).key).data.size x := by
      unfold inSlotFull inSpanNat slotOf
      rw [hSzD]
      unfold slotOf at h2
      omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hd hj hdj hndd hndj (slotBody_sub_inSlotFull hx) hInD
  · exact lamports_disj_slotBody (pid := pid) hB hs hj hnds hndj hx h3
  · exact lamports_disj_slotBody (pid := pid) hB hd hj hndd hndj hx h4

theorem spl_slot_amount_from_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hw : metaIsWritable metas (metas[k]'hk).key = true)
    (hLen : sPost.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) = 165)
    (hBal : splBalance sPost (slotOf c metas sg k) = v) :
    splTokenAmount (commitTx c metas sg sPost) (metas[k]'hk).key = v := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHi : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSlot := commitTx_writable_at_slot c metas sg sPost hw hk rfl hndk
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hEq := readU64_eq_byteArrayReadU64 (s := sPost)
    (ba := ((commitTx c metas sg sPost).acctOrEmpty (metas[k]'hk).key).data)
    (base := AccountView.dataPtr (slotOf c metas sg k)) (off := 64) (by omega) fun b hb => by
      unfold Chain.acctOrEmpty
      rw [hSlot]
      exact (readChainAcctFromSlot_byte sPost (metas[k]'hk).key (slotOf c metas sg k)
        (c.acctOrEmpty (metas[k]'hk).key).executable (64 + b) (by
          rw [hLen, h165]
          omega)).symm
  exact hEq.symm.trans (by simpa [splBalance, SPL_TOKEN_AMOUNT_OFF] using hBal)

theorem spl_slot_nonAmt_bytes_of_mem_agree {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hw : metaIsWritable metas (metas[k]'hk).key = true)
    (hSzK : (c.acctOrEmpty (metas[k]'hk).key).data.size = 165)
    (hLen : sPost.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) = 165)
    (hAg : ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
      sPost.mem (AccountView.dataPtr (slotOf c metas sg k) + UInt64.ofNat i) =
      (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg k) + UInt64.ofNat i)) :
    ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) →
      byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[k]'hk).key).data i =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data i := fun i hi hNot => by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hSlot := commitTx_writable_at_slot c metas sg sPost hw hk rfl hndk
  unfold Chain.acctOrEmpty
  rw [hSlot]
  have hRd := readChainAcctFromSlot_byte sPost (metas[k]'hk).key (slotOf c metas sg k)
    (c.acctOrEmpty (metas[k]'hk).key).executable i
    (by
      rw [hLen]
      have : (165 : UInt64).toNat = 165 := rfl
      omega)
  rw [hRd, hAg i hi hNot]
  exact hInfo.2.2.2.2.2.2.2.2.2 i (by omega)

theorem spl_slot_read_bytes_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[k]'hk).key).data.size = 165)
    (hMid : ∀ x, inSlotFull (slotOf c metas sg k) 165 x → mid.mem x = (serializeTx c metas sg ix pid).mem x) :
    splBalance mid (slotOf c metas sg k) = splTokenAmount c (metas[k]'hk).key ∧
    splOwner mid (slotOf c metas sg k) = byteArrayReadPubkey (c.acctOrEmpty (metas[k]'hk).key).data 32 ∧
    mid.readU32 (AccountView.dataPtr (slotOf c metas sg k) + 72) =
      byteArrayReadU32 (c.acctOrEmpty (metas[k]'hk).key).data 72 := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHi : (slotOf c metas sg k).toNat + 88 + 165 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  have hByte : ∀ i, i < 165 → mid.mem (AccountView.dataPtr (slotOf c metas sg k) + UInt64.ofNat i) =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data i := fun i hi => by
    have hI : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hN : (AccountView.dataPtr (slotOf c metas sg k) + UInt64.ofNat i).toNat =
        (slotOf c metas sg k).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hPD, hI]
    exact (hMid _ ⟨by omega, by omega⟩).trans (hInfo.2.2.2.2.2.2.2.2.2 i (by omega))
  have hU64 : ∀ off, off + 8 ≤ 165 →
      mid.readU64 (AccountView.dataPtr (slotOf c metas sg k) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[k]'hk).key).data off := fun off ho =>
    readU64_eq_byteArrayReadU64 (by omega) fun b hb => hByte (off + b) (by omega)
  refine ⟨by simpa [splBalance, SPL_TOKEN_AMOUNT_OFF, splTokenAmount] using hU64 64 (by decide), ?_, ?_⟩
  · unfold splOwner SPL_TOKEN_OWNER_OFF readPubkey byteArrayReadPubkey
    have h1 := ptr_add_nat_add (AccountView.dataPtr (slotOf c metas sg k)) 32 8 (by omega)
    have h2 := ptr_add_nat_add (AccountView.dataPtr (slotOf c metas sg k)) 32 16 (by omega)
    have h3 := ptr_add_nat_add (AccountView.dataPtr (slotOf c metas sg k)) 32 24 (by omega)
    have hw0 := hU64 32 (by decide)
    have hw1 := (congrArg mid.readU64 h1).trans (hU64 40 (by decide))
    have hw2 := (congrArg mid.readU64 h2).trans (hU64 48 (by decide))
    have hw3 := (congrArg mid.readU64 h3).trans (hU64 56 (by decide))
    change Pubkey.mk _ _ _ _ = Pubkey.mk _ _ _ _
    congr 1
  · exact readU32_eq_byteArrayReadU32 (off := 72) (by omega) fun b hb => hByte (72 + b) (by omega)

theorem slot_outside_data1 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length) (h1lt : 1 < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false)
    (hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 88)
    (hNe : 1 ≠ k) {x : Ptr}
    (hInK : inSlotFull (slotOf c metas sg k) (c.acctOrEmpty (metas[k]'hk).key).data.size x) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpan (AccountView.dataPtr (slotOf c metas sg 1)) VoteEscrow.size x := by
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hLoK : ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat := hInfoK.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + 88 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz1 ▸ hInfo1.2.1
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have h88 : VoteEscrow.size.toNat = 88 := rfl
  refine ⟨by
    unfold inSlotFull inSpanNat at hInK
    omega, fun hIn => ?_⟩
  unfold inSpan at hIn
  rw [hPD1, h88] at hIn
  have hIn1 : inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x := by
    unfold inSlotFull inSpanNat
    rw [hSz1]
    omega
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt hk hNe hnd1 hndk hInK hIn1

end Percolator.Verify.TypedGovSplVaultHelp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSplVaultHelp."
