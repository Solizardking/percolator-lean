import Percolator.Verify.AbstractRewardOpenWitnessStartTx

/-!
Instantiates `ClaimCallerPre` for the concrete real-funding `StartEpoch` witness transaction
`wStartTx` on `wDb1` (`pulled = 500 > 0`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartClaim

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessStartTx

theorem baOfFn_readPk (n : Nat) (f : Nat → UInt8) (off : Nat) (h : off + 31 < n) :
    byteArrayReadPubkey (baOfFn n f) off =
      ⟨fnU64 f off, fnU64 f (off + 8), fnU64 f (off + 16), fnU64 f (off + 24)⟩ := by
  unfold byteArrayReadPubkey
  rw [baOfFn_readU64 n f off (by omega), baOfFn_readU64 n f (off + 8) (by omega),
    baOfFn_readU64 n f (off + 16) (by omega), baOfFn_readU64 n f (off + 24) (by omega)]

theorem wSlot_fU64 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 8 ≤ n) (v : UInt64) (hv : fnU64 f off.toNat = v) :
    wS0.readU64 ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := hD ▸ baOfFn_size n f
  rw [wSlot_u64 hj off (by omega)]
  unfold dbWord dbData
  rw [hD, baOfFn_readU64 n f off.toNat (by omega)]
  exact hv

theorem wSlot_fU32 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 4 ≤ n) (v : UInt32) (hv : fnU32 f off.toNat = v) :
    wS0.readU32 ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := hD ▸ baOfFn_size n f
  rw [wSlot_u32 hj off (by omega)]
  unfold dbData
  rw [hD, baOfFn_readU32 n f off.toNat (by omega)]
  exact hv

theorem wSlot_fU8 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat < n) (v : UInt8) (hv : f off.toNat = v) :
    wS0.mem ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := hD ▸ baOfFn_size n f
  rw [wSlot_u8 hj off (by omega)]
  unfold dbByte dbData
  rw [hD, baOfFn_read n f off.toNat hfit]
  exact hv

theorem wSlot_fPk {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 32 ≤ n) (pk : Pubkey)
    (hv : (⟨fnU64 f off.toNat, fnU64 f (off.toNat + 8), fnU64 f (off.toNat + 16),
      fnU64 f (off.toNat + 24)⟩ : Pubkey) = pk) :
    readPubkey wS0 ((wSlot j).dataPtr + off) = pk := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := hD ▸ baOfFn_size n f
  rw [wSlot_pk hj off (by omega)]
  unfold dbData
  rw [hD, baOfFn_readPk n f off.toNat (by omega)]
  exact hv

theorem wStart_claimPre :
    ClaimCallerPre wS0 (wSlot 9) (wSlot 2) (wSlot 3) (wSlot 4)
      (wSlot 5) (wSlot 6) (wSlot 7) (wSlot 8) 500 := by
  obtain ⟨d', hd', od', sd', rD', -⟩ := wDb1_dex_ex
  obtain ⟨m', hm', om', sm', rM'⟩ := wDb1_mkt_ex
  have hA2 : wDb1.acctOrEmpty (wStartTx.metas[2]'(by decide)).key = d' := by
    change wDb1.acctOrEmpty wDexKey = d'
    unfold Chain.acctOrEmpty
    rw [hd']
  have hA3 : wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key = m' := by
    change wDb1.acctOrEmpty wMktKey = m'
    unfold Chain.acctOrEmpty
    rw [hm']
  have hK2 : accKey wS0 (wSlot 2) = wDexKey := wSlot_key (j := 2) (by decide)
  have hK3 : accKey wS0 (wSlot 3) = wMktKey := wSlot_key (j := 3) (by decide)
  have hK4 : accKey wS0 (wSlot 4) = wRewAuth := wSlot_key (j := 4) (by decide)
  have hK5 : accKey wS0 (wSlot 5) = wQuoteMint := wSlot_key (j := 5) (by decide)
  have hK6 : accKey wS0 (wSlot 6) = wDexVault := wSlot_key (j := 6) (by decide)
  have hK7 : accKey wS0 (wSlot 7) = wQuoteVault := wSlot_key (j := 7) (by decide)
  have hK8 : accKey wS0 (wSlot 8) = splTokenProgId := wSlot_key (j := 8) (by decide)
  have hK9 : accKey wS0 (wSlot 9) = wCoreProg := wSlot_key (j := 9) (by decide)
  have hD5 : (wDb1.acctOrEmpty (wStartTx.metas[5]'(by decide)).key).data = wQuoteMintData := by
    change (wDb1.acctOrEmpty wQuoteMint).data = _
    rw [wDb1_mint]
    rfl
  have hD6 : (wDb1.acctOrEmpty (wStartTx.metas[6]'(by decide)).key).data =
      wSplAcctData wQuoteMint wDexVault 1000 := by
    change (wDb1.acctOrEmpty wDexVault).data = _
    rw [wDb1_dv]
    rfl
  have hD7 : (wDb1.acctOrEmpty (wStartTx.metas[7]'(by decide)).key).data =
      wSplAcctData wQuoteMint wRewAuth 10 := by
    change (wDb1.acctOrEmpty wQuoteVault).data = _
    rw [wDb1_qv]
    rfl
  have hLen (j : Nat) (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
      (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f) :
      wS0.readU64 (wSlot j + ABI.accDataLenOffset) = UInt64.ofNat n := by
    rw [wSlot_len hj, hD, baOfFn_size]
  have hOwn (j : Nat) (hj : j < wStartTx.metas.length) {k o : Pubkey} {d : ByteArray}
      (hk : (wStartTx.metas[j]'hj).key = k) (hA : wDb1.acctOrEmpty k = mkAcct k o d) :
      accOwner wS0 (wSlot j) = o := by
    rw [wSlot_own hj, hk, hA]
    rfl
  have hDisj : ([wSlot 2, wSlot 3, wSlot 4, wSlot 5, wSlot 6, wSlot 7, wSlot 8]).Pairwise
      (fun a b => a.toNat + 88 + (wS0.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
        b.toNat + 88 + (wS0.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) := by
    have hP : ([2, 3, 4, 5, 6, 7, 8] : List Nat).Pairwise
        (fun i j => i < wStartTx.metas.length ∧ j < wStartTx.metas.length ∧ i ≠ j) := by decide
    change ([2, 3, 4, 5, 6, 7, 8].map wSlot).Pairwise _
    exact List.pairwise_map.mpr (hP.imp fun h => wSlot_disj h.1 h.2.1 h.2.2)
  have hMems : ∀ a ∈ [wSlot 2, wSlot 3, wSlot 4, wSlot 5, wSlot 6, wSlot 7, wSlot 8], inAccMem a 88 := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
    exact wSlot_inAccMem ((by decide : ∀ x ∈ ([2, 3, 4, 5, 6, 7, 8] : List Nat), x < wStartTx.metas.length) i hi)
  have hLens : ∀ a ∈ [wSlot 2, wSlot 3, wSlot 4, wSlot 5, wSlot 6, wSlot 7, wSlot 8],
      a.dataPtr.toNat + (wS0.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      wS0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
    exact wSlot_lenBound ((by decide : ∀ x ∈ ([2, 3, 4, 5, 6, 7, 8] : List Nat), x < wStartTx.metas.length) i hi)
  have hS2 : (wDb1.acctOrEmpty (wStartTx.metas[2]'(by decide)).key).data.size = 136 := hA2 ▸ sd'
  have hS3 : (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size = 464 := hA3 ▸ sm'
  have hD2U32 (off : UInt64) (hf : off.toNat + 4 ≤ 136) := by
    simpa only [dbData, hA2] using wSlot_u32 (j := 2) (by decide) off (hS2.symm ▸ hf)
  have hD2U8 (off : UInt64) (hf : off.toNat < 136) := by
    simpa only [dbByte, dbData, hA2] using wSlot_u8 (j := 2) (by decide) off (hS2.symm ▸ hf)
  have hD2U64 (off : UInt64) (hf : off.toNat + 8 ≤ 136) := by
    simpa only [dbWord, dbData, hA2] using wSlot_u64 (j := 2) (by decide) off (hS2.symm ▸ hf)
  have hD2Pk (off : UInt64) (hf : off.toNat + 32 ≤ 136) := by
    simpa only [dbData, hA2] using wSlot_pk (j := 2) (by decide) off (hS2.symm ▸ hf)
  have hD3U32 (off : UInt64) (hf : off.toNat + 4 ≤ 464) := by
    simpa only [dbData, hA3] using wSlot_u32 (j := 3) (by decide) off (hS3.symm ▸ hf)
  have hD3U64 (off : UInt64) (hf : off.toNat + 8 ≤ 464) := by
    simpa only [dbWord, dbData, hA3] using wSlot_u64 (j := 3) (by decide) off (hS3.symm ▸ hf)
  have hD3Pk (off : UInt64) (hf : off.toNat + 32 ≤ 464) := by
    simpa only [dbData, hA3] using wSlot_pk (j := 3) (by decide) off (hS3.symm ▸ hf)
  have hDexDec : byteArrayRead d'.data DexOff.decimals.toNat = 6 := congrArg Dex.decimals rD'
  have hDexBump : byteArrayRead d'.data DexOff.vaultBump.toNat = 2 := congrArg Dex.vaultBump rD'
  have hDexVBal : byteArrayReadU64 d'.data DexOff.vaultBalance.toNat = 1000 :=
    congrArg Dex.vaultBalance rD'
  have hDexTRew : byteArrayReadU64 d'.data DexOff.totalRewards.toNat = 500 :=
    congrArg Dex.totalRewards rD'
  have hMktRew : byteArrayReadU64 m'.data MktOff.rewardAccrued.toNat = 500 :=
    congrArg Market.rewardAccrued rM'
  exact
    { txAlloc := by
        change (0 : UInt64) ≤ MAX_TX_DATA_ALLOC
        decide
      mems := hMems
      nodup := by
        simp only [List.map_cons, List.map_nil, hK2, hK3, hK4, hK5, hK6, hK7, hK8]
        decide
      lens := hLens
      slotsDisj := hDisj
      dexOwn := by rw [wSlot_own (j := 2) (by decide), hA2, od', hK9]
      dexLen := by
        rw [wSlot_len (j := 2) (by decide), hA2, sd']
        rfl
      dexMagic := (hD2U32 DexOff.magic (by decide)).trans (congrArg Dex.magic rD')
      mktOwn := by rw [wSlot_own (j := 3) (by decide), hA3, om', hK9]
      mktLen := by
        rw [wSlot_len (j := 3) (by decide), hA3, sm']
        rfl
      mktMagic := (hD3U32 MktOff.magic (by decide)).trans (congrArg Market.magic rM')
      mktDex := hK2.trans ((hD3Pk MktOff.dex (by decide)).trans (congrArg Market.dex rM')).symm
      authNZ := by
        rw [hD3Pk MktOff.rewardRecipient (by decide)]
        exact fun h => absurd ((congrArg Market.rewardRecipient rM').symm.trans h) (by decide)
      authEq := hK4.trans
        ((hD3Pk MktOff.rewardRecipient (by decide)).trans (congrArg Market.rewardRecipient rM')).symm
      tokKey := hK8
      dexMint := hK5.trans ((hD2Pk DexOff.quoteMint (by decide)).trans (congrArg Dex.quoteMint rD')).symm
      dexVault := hK6.trans ((hD2Pk DexOff.vaultPda (by decide)).trans (congrArg Dex.vaultPda rD')).symm
      mintOwn := hOwn 5 (by decide) rfl wDb1_mint
      vaultOwn := hOwn 6 (by decide) rfl wDb1_dv
      destOwn := hOwn 7 (by decide) rfl wDb1_qv
      mintSz := hLen 5 (by decide) hD5
      vaultSz := hLen 6 (by decide) hD6
      destSz := hLen 7 (by decide) hD7
      mintInit := wSlot_fU8 (j := 5) (by decide) hD5 45 (by decide) 1 (by decide)
      mintDec := (wSlot_fU8 (j := 5) (by decide) hD5 44 (by decide) 6 (by decide)).trans
        ((hD2U8 DexOff.decimals (by decide)).trans hDexDec).symm
      vaultInit := wSlot_fU8 (j := 6) (by decide) hD6 108 (by decide) 1 (by decide)
      destInit := wSlot_fU8 (j := 7) (by decide) hD7 108 (by decide) 1 (by decide)
      vaultMint := (by
        have h := wSlot_fPk (j := 6) (by decide) hD6 0 (by decide) wQuoteMint (by decide)
        rw [u64_add_0] at h
        exact h.trans hK5.symm)
      destMint := (by
        have h := wSlot_fPk (j := 7) (by decide) hD7 0 (by decide) wQuoteMint (by decide)
        rw [u64_add_0] at h
        exact h.trans hK5.symm)
      vaultNN := wSlot_fU32 (j := 6) (by decide) hD6 109 (by decide) 0 (by decide)
      destNN := wSlot_fU32 (j := 7) (by decide) hD7 109 (by decide) 0 (by decide)
      vaultAuth := (wSlot_fPk (j := 6) (by decide) hD6 32 (by decide) wDexVault (by decide)).trans hK6.symm
      noDel := Or.inl (by
        rw [wSlot_fU32 (j := 6) (by decide) hD6 72 (by decide) 0 (by decide)]
        decide)
      amtPos := by decide
      rewGe := by
        rw [hD3U64 MktOff.rewardAccrued (by decide), hMktRew]
        decide
      totGe := by
        rw [hD2U64 DexOff.totalRewards (by decide), hDexTRew]
        decide
      vBalGe := by
        rw [hD2U64 DexOff.vaultBalance (by decide), hDexVBal]
        decide
      debit := by
        unfold splBalance
        rw [wSlot_fU64 (j := 6) (by decide) hD6 64 (by decide) 1000 (by decide)]
        decide
      credit := by
        unfold splBalance
        rw [wSlot_fU64 (j := 7) (by decide) hD7 64 (by decide) 10 (by decide)]
        decide
      dexVaultPda := by
        rw [hK2, hD2U8 DexOff.vaultBump (by decide), hDexBump, hK9, hK6]
        exact wDexVaultPda
      dexVaultOffCurve := hK6.symm ▸ wDexVaultOffCurve }

theorem wSlot_data_in {i : Nat} (hi : i < 10) {n : UInt64}
    (hL : wS0.readU64 (wSlot i + ABI.accDataLenOffset) = n) :
    ∀ x, inSpan (wSlot i).dataPtr n x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have h2 := (wSlot_info hi).2.1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [hL]
  unfold inSpan at hx
  omega

theorem wSlot_hdr_in {i : Nat} (hi : i < 10) :
    ∀ x, inSpan (wSlot i + ABI.accDataLenOffset) 8 x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have h2 := (wSlot_info hi).2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hH : (wSlot i + ABI.accDataLenOffset).toNat = (wSlot i).toNat + 80 := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem wSlot_field_in {i : Nat} (hi : i < 10) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat) :
    ∀ x, inSpan ((wSlot i).dataPtr + off) 8 x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have h2 := (wSlot_info hi).2.1
  have hLb := (wSlot_lenBound hi).1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hF : ((wSlot i).dataPtr + off).toNat = (wSlot i).dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem wSlot_spanValid {i : Nat} (hi : i < 10) {n : UInt64}
    (hL : wS0.readU64 (wSlot i + ABI.accDataLenOffset) = n) : SpanValid (wSlot i).dataPtr n := by
  have h1 : ACC_MEM_LO.toNat ≤ (wSlot i).toNat := (wSlot_info hi).1
  have h2 := (wSlot_info hi).2.1
  have hLb := (wSlot_lenBound hi).1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [hL] at hLb
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem wSlot_hdr_not_own_data {i : Nat} (hi : i < 10) {n : UInt64} {x : Ptr}
    (hx : inSpan (wSlot i + ABI.accDataLenOffset) 8 x) (hD : inSpan (wSlot i).dataPtr n x) : False := by
  have h2 := (wSlot_info hi).2.1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hH : (wSlot i + ABI.accDataLenOffset).toNat = (wSlot i).toNat + 80 := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx hD
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

end Percolator.Verify.AbstractRewardOpenWitnessStartClaim

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartClaim.wStart_claimPre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartClaim."
