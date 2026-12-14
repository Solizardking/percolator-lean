import Percolator.Verify.TypedRewardOpenWitnessClaim

/-!
Instantiates `ClaimCallerPre` for the concrete real-funding `StartEpoch` witness transaction
`wStartTx` on `wDb1` (`pulled = 500 > 0`), with reusable O(1) slot-field readback lemmas.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessInst

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessTrade
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitnessMarshal
open Percolator.Verify.TypedRewardOpenWitnessClaim

theorem baOfFn_readPk (n : Nat) (f : Nat → UInt8) (off : Nat) (h : off + 31 < n) :
    byteArrayReadPubkey (baOfFn n f) off =
      ⟨fnU64 f off, fnU64 f (off + 8), fnU64 f (off + 16), fnU64 f (off + 24)⟩ := by
  unfold byteArrayReadPubkey
  rw [baOfFn_readU64 n f off (by omega), baOfFn_readU64 n f (off + 8) (by omega),
    baOfFn_readU64 n f (off + 16) (by omega), baOfFn_readU64 n f (off + 24) (by omega)]

theorem wSlot_key {j : Nat} (hj : j < wStartTx.metas.length) :
    accKey wS0 (wSlot j) = (wStartTx.metas[j]'hj).key := by
  unfold accKey
  rw [wS0_readPk]
  exact (wSlot_info hj).2.2.2.1

theorem wSlot_own {j : Nat} (hj : j < wStartTx.metas.length) :
    accOwner wS0 (wSlot j) = (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).owner := by
  unfold accOwner
  rw [wS0_readPk]
  exact (wSlot_info hj).2.2.2.2.1

theorem wSlot_len {j : Nat} (hj : j < wStartTx.metas.length) :
    wS0.readU64 (wSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size := by
  rw [wS0_readU64]
  exact (wSlot_info hj).2.2.2.2.2.2.1

theorem wSlot_fU64 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 8 ≤ n) (v : UInt64) (hv : fnU64 f off.toNat = v) :
    wS0.readU64 ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := by
    rw [hD, baOfFn_size]
  have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  rw [← hEq, wSlot_u64 hj off.toNat (by omega), hD, baOfFn_readU64 n f off.toNat (by omega)]
  exact hv

theorem wSlot_fU32 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 4 ≤ n) (v : UInt32) (hv : fnU32 f off.toNat = v) :
    wS0.readU32 ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := by
    rw [hD, baOfFn_size]
  have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  rw [← hEq, wSlot_u32 hj off.toNat (by omega), hD, baOfFn_readU32 n f off.toNat (by omega)]
  exact hv

theorem wSlot_fU8 {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat < n) (v : UInt8) (hv : f off.toNat = v) :
    wS0.mem ((wSlot j).dataPtr + off) = v := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := by
    rw [hD, baOfFn_size]
  have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  rw [← hEq, wSlot_u8 hj off.toNat (by omega), hD, baOfFn_read n f off.toNat (by omega)]
  exact hv

theorem wSlot_fPk {j : Nat} (hj : j < wStartTx.metas.length) {n : Nat} {f : Nat → UInt8}
    (hD : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data = baOfFn n f)
    (off : UInt64) (hfit : off.toNat + 32 ≤ n) (pk : Pubkey)
    (hv : (⟨fnU64 f off.toNat, fnU64 f (off.toNat + 8), fnU64 f (off.toNat + 16),
      fnU64 f (off.toNat + 24)⟩ : Pubkey) = pk) :
    readPubkey wS0 ((wSlot j).dataPtr + off) = pk := by
  have hS : (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size = n := by
    rw [hD, baOfFn_size]
  have hEq : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  rw [← hEq, wSlot_pk hj off.toNat (by omega), hD, baOfFn_readPk n f off.toNat (by omega)]
  exact hv

theorem wDb1_cfg : wDb1.acctOrEmpty wCfgKey = mkAcct wCfgKey wProgId wCfgData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_cfg
theorem wDb1_ep : wDb1.acctOrEmpty wEpKey = mkAcct wEpKey wProgId wEpData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_ep
theorem wDb1_mint : wDb1.acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wQuoteMintData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_qMint
theorem wDb1_dv : wDb1.acctOrEmpty wDexVault =
    mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000) :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_dv
theorem wDb1_qv : wDb1.acctOrEmpty wQuoteVault =
    mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10) :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_qv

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
  have hMems : ∀ a ∈ [wSlot 2, wSlot 3, wSlot 4, wSlot 5, wSlot 6, wSlot 7, wSlot 8],
      inAccMem a 88 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
    have hLt : ∀ x ∈ ([2, 3, 4, 5, 6, 7, 8] : List Nat), x < wStartTx.metas.length := by decide
    exact wSlot_inAccMem (hLt i hi)
  have hLens : ∀ a ∈ [wSlot 2, wSlot 3, wSlot 4, wSlot 5, wSlot 6, wSlot 7, wSlot 8],
      a.dataPtr.toNat + (wS0.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      wS0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
    have hLt : ∀ x ∈ ([2, 3, 4, 5, 6, 7, 8] : List Nat), x < wStartTx.metas.length := by decide
    exact wSlot_lenBound (hLt i hi)
  have hS2 : (wDb1.acctOrEmpty (wStartTx.metas[2]'(by decide)).key).data.size = 136 := by
    rw [hA2]
    exact sd'
  have hS3 : (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size = 464 := by
    rw [hA3]
    exact sm'
  have hD2U32 (off : UInt64) (hf : off.toNat + 4 ≤ 136) :=
    UInt64.ofNat_toNat (x := off) ▸ hA2 ▸ wSlot_u32 (j := 2) (by decide) off.toNat (hS2.symm ▸ hf)
  have hD2U8 (off : UInt64) (hf : off.toNat < 136) :=
    UInt64.ofNat_toNat (x := off) ▸ hA2 ▸ wSlot_u8 (j := 2) (by decide) off.toNat (hS2.symm ▸ hf)
  have hD2U64 (off : UInt64) (hf : off.toNat + 8 ≤ 136) :=
    UInt64.ofNat_toNat (x := off) ▸ hA2 ▸ wSlot_u64 (j := 2) (by decide) off.toNat (hS2.symm ▸ hf)
  have hD2Pk (off : UInt64) (hf : off.toNat + 32 ≤ 136) :=
    UInt64.ofNat_toNat (x := off) ▸ hA2 ▸ wSlot_pk (j := 2) (by decide) off.toNat (hS2.symm ▸ hf)
  have hD3U32 (off : UInt64) (hf : off.toNat + 4 ≤ 464) :=
    UInt64.ofNat_toNat (x := off) ▸ hA3 ▸ wSlot_u32 (j := 3) (by decide) off.toNat (hS3.symm ▸ hf)
  have hD3U64 (off : UInt64) (hf : off.toNat + 8 ≤ 464) :=
    UInt64.ofNat_toNat (x := off) ▸ hA3 ▸ wSlot_u64 (j := 3) (by decide) off.toNat (hS3.symm ▸ hf)
  have hD3Pk (off : UInt64) (hf : off.toNat + 32 ≤ 464) :=
    UInt64.ofNat_toNat (x := off) ▸ hA3 ▸ wSlot_pk (j := 3) (by decide) off.toNat (hS3.symm ▸ hf)
  have hDexMag : byteArrayReadU32 d'.data DexOff.magic.toNat = MAGIC_DEX := congrArg Dex.magic rD'
  have hDexDec : byteArrayRead d'.data DexOff.decimals.toNat = 6 := congrArg Dex.decimals rD'
  have hDexBump : byteArrayRead d'.data DexOff.vaultBump.toNat = 2 := congrArg Dex.vaultBump rD'
  have hDexMint : byteArrayReadPubkey d'.data DexOff.quoteMint.toNat = wQuoteMint :=
    congrArg Dex.quoteMint rD'
  have hDexVault : byteArrayReadPubkey d'.data DexOff.vaultPda.toNat = wDexVault :=
    congrArg Dex.vaultPda rD'
  have hDexVBal : byteArrayReadU64 d'.data DexOff.vaultBalance.toNat = 1000 :=
    congrArg Dex.vaultBalance rD'
  have hDexTRew : byteArrayReadU64 d'.data DexOff.totalRewards.toNat = 500 :=
    congrArg Dex.totalRewards rD'
  have hMktMag : byteArrayReadU32 m'.data MktOff.magic.toNat = MAGIC_MARKET :=
    congrArg Market.magic rM'
  have hMktDex : byteArrayReadPubkey m'.data MktOff.dex.toNat = wDexKey := congrArg Market.dex rM'
  have hMktRecip : byteArrayReadPubkey m'.data MktOff.rewardRecipient.toNat = wRewAuth :=
    congrArg Market.rewardRecipient rM'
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
      dexOwn := by
        rw [wSlot_own (j := 2) (by decide), hA2, od', hK9]
      dexLen := by
        rw [wSlot_len (j := 2) (by decide), hA2, sd']
        rfl
      dexMagic := (hD2U32 DexOff.magic (by decide)).trans hDexMag
      mktOwn := by
        rw [wSlot_own (j := 3) (by decide), hA3, om', hK9]
      mktLen := by
        rw [wSlot_len (j := 3) (by decide), hA3, sm']
        rfl
      mktMagic := (hD3U32 MktOff.magic (by decide)).trans hMktMag
      mktDex := hK2.trans ((hD3Pk MktOff.dex (by decide)).trans hMktDex).symm
      authNZ := by
        rw [hD3Pk MktOff.rewardRecipient (by decide), hMktRecip]
        decide
      authEq := hK4.trans ((hD3Pk MktOff.rewardRecipient (by decide)).trans hMktRecip).symm
      tokKey := hK8
      dexMint := hK5.trans ((hD2Pk DexOff.quoteMint (by decide)).trans hDexMint).symm
      dexVault := hK6.trans ((hD2Pk DexOff.vaultPda (by decide)).trans hDexVault).symm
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
      vaultMint := by
        have h := wSlot_fPk (j := 6) (by decide) hD6 0 (by decide) wQuoteMint (by decide)
        rw [u64_add_0] at h
        exact h.trans hK5.symm
      destMint := by
        have h := wSlot_fPk (j := 7) (by decide) hD7 0 (by decide) wQuoteMint (by decide)
        rw [u64_add_0] at h
        exact h.trans hK5.symm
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
      dexVaultOffCurve := by
        rw [hK6]
        exact wDexVaultOffCurve }

end Percolator.Verify.TypedRewardOpenWitnessInst

#print axioms Percolator.Verify.TypedRewardOpenWitnessInst.wStart_claimPre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessInst."
