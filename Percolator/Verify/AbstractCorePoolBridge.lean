/-
  Percolator.Verify.AbstractCorePoolBridge
  Shared `AbsRel` update bridges and unified commit-level readback for market
  vault operations (Op 8, Op 9, Op 24, Op 25) and single-market updates (Op 14).
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractVaultSpecsCollateral

namespace Percolator.Verify.AbstractCorePoolBridge

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.VaultOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers

private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7

/-! ## 1. `AbsRel` Update Bridges for Market Vault & Single-Market Steps -/

/-- `AbsRel` update bridge for market vault ops (Op 8, 9, 24, 25): updates `Dex`,
    `Market`, and two SPL Token v1 accounts `(kSrc, kDst)`. -/
theorem absRel_mktVault_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kMkt kSrc kDst : Pubkey} {aD aM aS aT aD' aM' aS' aT' : ChainAcct}
    {d' : Dex} {m' : Market} {srcBal' dstBal' : Nat}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hS : c.accts kSrc = some aS) (hSSz : aS.data.size = 165)
    (hT : c.accts kDst = some aT) (hTSz : aT.data.size = 165)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hS' : c'.accts kSrc = some aS') (hIsS' : aS'.isInitSplTokenV1) (hAmtS' : aS'.splAmount.toNat = srcBal')
    (hT' : c'.accts kDst = some aT') (hIsT' : aT'.isInitSplTokenV1) (hAmtT' : aT'.splAmount.toNat = dstBal')
    (hOth : ∀ k, k ≠ kDex → k ≠ kMkt → k ≠ kSrc → k ≠ kDst → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d', markets := mapUpdate w.markets kMkt m'
      splBalances := mapUpdate (mapUpdate w.splBalances kSrc srcBal') kDst dstBal' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  have szS : AcctHasSize c c' kSrc 165 := ⟨aS, aS', hS, hS', hSSz, hIsS'.2.1⟩
  have szT : AcctHasSize c c' kDst 165 := ⟨aT, aT', hT, hT', hTSz, hIsT'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · dsimp only
    by_cases h0 : k = kDex
    · subst h0
      rw [mapUpdate_self]
      exact acct_updated_at hD' hIsD' hRdD' d
    · rw [mapUpdate_ne _ _ h0]
      refine dex_rel_of_other hR ?_ d
      by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)
  · dsimp only
    by_cases h1 : k = kMkt
    · subst h1
      rw [mapUpdate_self]
      exact acct_updated_at hM' hIsM' hRdM' m
    · rw [mapUpdate_ne _ _ h1]
      refine mkt_rel_of_other hR ?_ m
      by_cases h0 : k = kDex
      · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)
  · refine pfl_rel_of_other hR ?_ p
    by_cases h0 : k = kDex
    · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
    · by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)
  · dsimp only
    by_cases h3 : k = kDst
    · subst h3
      rw [mapUpdate_self]
      exact acct_updated_at (P := ChainAcct.isInitSplTokenV1) (rd := fun a => a.splAmount.toNat) hT' hIsT' hAmtT' bal
    · rw [mapUpdate_ne _ _ h3]
      by_cases h2 : k = kSrc
      · subst h2
        rw [mapUpdate_self]
        exact acct_updated_at (P := ChainAcct.isInitSplTokenV1) (rd := fun a => a.splAmount.toNat) hS' hIsS' hAmtS' bal
      · rw [mapUpdate_ne _ _ h2]
        refine spl_rel_of_other hR ?_ bal
        by_cases h0 : k = kDex
        · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
        · by_cases h1 : k = kMkt
          · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)

/-- `AbsRel` update bridge for single-market ops (Op 14 `StartWindDown`). -/
theorem absRel_mkt_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kMkt : Pubkey} {aM aM' : ChainAcct} {m' : Market}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hOth : ∀ k, k ≠ kMkt → AcctUntouched c c' k) :
    AbsRel progId c' { w with markets := mapUpdate w.markets kMkt m' } := by
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · refine dex_rel_of_other hR ?_ d
    by_cases h1 : k = kMkt
    · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
    · exact Or.inl (hOth k h1)
  · dsimp only
    by_cases h1 : k = kMkt
    · subst h1
      rw [mapUpdate_self]
      exact acct_updated_at hM' hIsM' hRdM' m
    · rw [mapUpdate_ne _ _ h1]
      exact mkt_rel_of_other hR (Or.inl (hOth k h1)) m
  · refine pfl_rel_of_other hR ?_ p
    by_cases h1 : k = kMkt
    · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
    · exact Or.inl (hOth k h1)
  · refine spl_rel_of_other hR ?_ bal
    by_cases h1 : k = kMkt
    · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
    · exact Or.inl (hOth k h1)

/-! ## 2. Unified Commit-Level Bridges for Market Deposit & Withdraw Ops -/

private theorem tokProg_spl_of_mktVault {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hR : AbsRel progId c w) (b : Slots c metas signers ix progId)
    (hPre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (hAuth : Authorization b vaultSlots)
    (hVaultSpl : ∀ d, w.dex (b.key 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    b.key 6 = splTokenProgId ∧
      ∃ vBal, w.splBalances (b.key 5) = some vBal ∧ (b.acct 5).splAmount.toNat = vBal := by
  have hDexW : w.dex (b.key 0) = some (dexOf (b.acct 0)) :=
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩
  obtain ⟨vBal, hvBal⟩ := hVaultSpl _ hDexW
  have hvKey : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    hAuth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)
  rw [← hvKey] at hvBal
  obtain ⟨vA, hvLk, hvSpl, hvAmt⟩ := (hR.splRel _ _).mp hvBal
  have hEqV : b.acct 5 = vA := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hvLk]
  exact ⟨hAuth.vaultOwner.symm.trans (hEqV ▸ hvSpl.1), vBal, hvBal, hEqV ▸ hvAmt⟩

/-- Unified commit-level bridge for market deposit ops (Op 8 `DepositInsurance`,
    Op 24 `DepositBuffer`). -/
theorem market_deposit_commit {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} {amt : UInt64}
    {dNew : Dex → Dex} {mNew : Market → Market}
    (hR : AbsRel progId c w) (b : Slots c metas signers ix progId)
    (hVaultSpl : ∀ d, w.dex (b.key 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hAuth : Authorization b vaultSlots)
    (hPre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (hPost : PostGen (svm_codec Market) b 3 5 4 amt dNew mNew hCpi post)
    (hMagD : (dNew (dexOf (b.acct 0))).magic = (dexOf (b.acct 0)).magic)
    (hMagM : (mNew (mktOf (b.acct 1))).magic = (mktOf (b.acct 1)).magic) :
    let d := dexOf (b.acct 0)
    let m := mktOf (b.acct 1)
    ∃ vBal sBal',
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex (b.key 0) (dNew d)
        markets := mapUpdate w.markets (b.key 1) (mNew m)
        splBalances := mapUpdate (mapUpdate w.splBalances (b.key 3) sBal') (b.key 5)
          (vBal + amt.toNat) } ∧
      w.dex (b.key 0) = some d ∧ w.markets (b.key 1) = some m ∧
      w.splBalances (b.key 5) = some vBal ∧ d.vaultPda = b.key 5 ∧
      b.key 3 ≠ b.key 5 ∧ vBal + amt.toNat < 2 ^ 64 ∧
      (∀ sBal, w.splBalances (b.key 3) = some sBal →
        amt.toNat ≤ sBal ∧ sBal' = sBal - amt.toNat) ∧
      (DexBucketsConserved d → DexBucketsConserved (dNew d)) := by
  obtain ⟨hTok, vBal, hvBal, hvAmt⟩ := tokProg_spl_of_mktVault hR b hPre hAuth hVaultSpl
  have hSpl := hPost.spl hTok
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, hD'Rd⟩ := hPost.dexCommit
  obtain ⟨aM', hM'Lk, hM'Own, hM'Sz, hM'Rd⟩ := hPost.stateCommit
  obtain ⟨aS', hS'Lk, hS'Own, hS'Sz, _, _, hS'St, _, hS'Le, hS'Amt, _⟩ := hSpl.srcCommit
  obtain ⟨aT', hT'Lk, hT'Own, hT'Sz, _, _, hT'St, _, hT'NW, hT'Amt, _⟩ := hSpl.dstCommit
  have hSPre : c.accts (b.key 3) = some (b.acct 3) :=
    present_of_data_size_pos (hSpl.srcSize.symm ▸ by decide)
  have hTPre : c.accts (b.key 5) = some (b.acct 5) :=
    present_of_data_size_pos (hSpl.dstSize.symm ▸ by decide)
  have hVaultAmt' : aT'.splAmount.toNat = vBal + amt.toNat := by
    rw [hT'Amt, UInt64.toNat_add, Nat.mod_eq_of_lt hT'NW, hvAmt]
  have hIsD' : IsDexAcct progId aD' :=
    ⟨hD'Own.trans hPre.dexOwner, hD'Sz.trans hPre.dexSize, by
      have hD'Rd' : dexOf aD' = dNew (dexOf (b.acct 0)) := hD'Rd
      rw [hD'Rd', hMagD]
      exact hPre.dexMagic⟩
  have hIsM' : IsMktAcct progId aM' :=
    ⟨hM'Own.trans hPre.stOwner, hM'Sz.trans hPre.stSize, by
      have hM'Rd' : mktOf aM' = mNew (mktOf (b.acct 1)) := hM'Rd
      rw [hM'Rd', hMagM]
      exact hPre.stMagic⟩
  have hR' := absRel_mktVault_step (c' := commitTx c metas signers post) hR rfl
    hPre.dexPresent (dex_size_val ▸ hPre.dexSize) hPre.stPresent (mkt_size_val ▸ hPre.stSize)
    hSPre hSpl.srcSize hTPre hSpl.dstSize
    hD'Lk hIsD' hD'Rd hM'Lk hIsM' hM'Rd
    hS'Lk ⟨hS'Own.trans hSpl.srcOwner, hS'Sz, hS'St⟩ rfl
    hT'Lk ⟨hT'Own.trans hSpl.dstOwner, hT'Sz, hT'St⟩ hVaultAmt'
    (fun k h0 h1 h2 h3 => ⟨fun a ha => hPost.others k a h0 h1 h2 h3 ha,
      fun hN a' ha' => (hPost.othersNone k h0 h1 h2 h3 hN a' ha').2⟩)
  refine ⟨vBal, aS'.splAmount.toNat, hR',
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩,
    (hR.mktRel _ _).mpr ⟨b.acct 1, hPre.stPresent, ⟨hPre.stOwner, hPre.stSize, hPre.stMagic⟩, rfl⟩,
    hvBal, (congrArg Dex.vaultPda hPre.dexRead).trans hAuth.vault.symm,
    hAuth.distinctTokenAccounts, hvAmt ▸ hT'NW, fun sBal hsBal => ?_, fun hC => by
      obtain ⟨aC, hCLk, _, _, hCon⟩ := hPost.conservationCommit hC
      have hEqC := Option.some.inj (hCLk.symm.trans hD'Lk)
      subst hEqC
      rwa [hD'Rd] at hCon⟩
  obtain ⟨aS, hSLk, _, hSAmt⟩ := (hR.splRel _ _).mp hsBal
  have hEqS : b.acct 3 = aS := Option.some.inj (hSPre.symm.trans hSLk)
  rw [← hEqS] at hSAmt
  refine ⟨hSAmt ▸ hS'Le, ?_⟩
  rw [hS'Amt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hS'Le), hSAmt]

/-- Unified commit-level bridge for market withdrawal ops (Op 9 `WithdrawInsurance`,
    Op 25 `WithdrawBuffer`). -/
theorem market_withdraw_commit {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} {amt : UInt64}
    {dNew : Dex → Dex} {mNew : Market → Market}
    (hR : AbsRel progId c w) (b : Slots c metas signers ix progId)
    (hVaultSpl : ∀ d, w.dex (b.key 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hAuth : Authorization b vaultSlots)
    (hPre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (hPost : PostGen (svm_codec Market) b 5 3 4 amt dNew mNew hCpi post)
    (hMagD : (dNew (dexOf (b.acct 0))).magic = (dexOf (b.acct 0)).magic)
    (hMagM : (mNew (mktOf (b.acct 1))).magic = (mktOf (b.acct 1)).magic) :
    let d := dexOf (b.acct 0)
    let m := mktOf (b.acct 1)
    ∃ vBal dBal',
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex (b.key 0) (dNew d)
        markets := mapUpdate w.markets (b.key 1) (mNew m)
        splBalances := mapUpdate (mapUpdate w.splBalances (b.key 5) (vBal - amt.toNat))
          (b.key 3) dBal' } ∧
      w.dex (b.key 0) = some d ∧ w.markets (b.key 1) = some m ∧
      w.splBalances (b.key 5) = some vBal ∧ d.vaultPda = b.key 5 ∧
      b.key 3 ≠ b.key 5 ∧ amt.toNat ≤ vBal ∧
      (∀ dBal, w.splBalances (b.key 3) = some dBal →
        dBal + amt.toNat < 2 ^ 64 ∧ dBal' = dBal + amt.toNat) ∧
      (DexBucketsConserved d → DexBucketsConserved (dNew d)) := by
  obtain ⟨hTok, vBal, hvBal, hvAmt⟩ := tokProg_spl_of_mktVault hR b hPre hAuth hVaultSpl
  have hSpl := hPost.spl hTok
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, hD'Rd⟩ := hPost.dexCommit
  obtain ⟨aM', hM'Lk, hM'Own, hM'Sz, hM'Rd⟩ := hPost.stateCommit
  obtain ⟨aS', hS'Lk, hS'Own, hS'Sz, _, _, hS'St, _, hS'Le, hS'Amt, _⟩ := hSpl.srcCommit
  obtain ⟨aT', hT'Lk, hT'Own, hT'Sz, _, _, hT'St, _, hT'NW, hT'Amt, _⟩ := hSpl.dstCommit
  have hSPre : c.accts (b.key 5) = some (b.acct 5) :=
    present_of_data_size_pos (hSpl.srcSize.symm ▸ by decide)
  have hTPre : c.accts (b.key 3) = some (b.acct 3) :=
    present_of_data_size_pos (hSpl.dstSize.symm ▸ by decide)
  have hVaultAmt' : aS'.splAmount.toNat = vBal - amt.toNat := by
    rw [hS'Amt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hS'Le), hvAmt]
  have hIsD' : IsDexAcct progId aD' :=
    ⟨hD'Own.trans hPre.dexOwner, hD'Sz.trans hPre.dexSize, by
      have hD'Rd' : dexOf aD' = dNew (dexOf (b.acct 0)) := hD'Rd
      rw [hD'Rd', hMagD]
      exact hPre.dexMagic⟩
  have hIsM' : IsMktAcct progId aM' :=
    ⟨hM'Own.trans hPre.stOwner, hM'Sz.trans hPre.stSize, by
      have hM'Rd' : mktOf aM' = mNew (mktOf (b.acct 1)) := hM'Rd
      rw [hM'Rd', hMagM]
      exact hPre.stMagic⟩
  have hR' := absRel_mktVault_step (c' := commitTx c metas signers post) hR rfl
    hPre.dexPresent (dex_size_val ▸ hPre.dexSize) hPre.stPresent (mkt_size_val ▸ hPre.stSize)
    hSPre hSpl.srcSize hTPre hSpl.dstSize
    hD'Lk hIsD' hD'Rd hM'Lk hIsM' hM'Rd
    hS'Lk ⟨hS'Own.trans hSpl.srcOwner, hS'Sz, hS'St⟩ hVaultAmt'
    hT'Lk ⟨hT'Own.trans hSpl.dstOwner, hT'Sz, hT'St⟩ rfl
    (fun k h0 h1 h2 h3 => ⟨fun a ha => hPost.others k a h0 h1 h2 h3 ha,
      fun hN a' ha' => (hPost.othersNone k h0 h1 h2 h3 hN a' ha').2⟩)
  refine ⟨vBal, aT'.splAmount.toNat, hR',
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩,
    (hR.mktRel _ _).mpr ⟨b.acct 1, hPre.stPresent, ⟨hPre.stOwner, hPre.stSize, hPre.stMagic⟩, rfl⟩,
    hvBal, (congrArg Dex.vaultPda hPre.dexRead).trans hAuth.vault.symm,
    hAuth.distinctTokenAccounts, hvAmt ▸ hS'Le, fun dBal hdBal => ?_, fun hC => by
      obtain ⟨aC, hCLk, _, _, hCon⟩ := hPost.conservationCommit hC
      have hEqC := Option.some.inj (hCLk.symm.trans hD'Lk)
      subst hEqC
      rwa [hD'Rd] at hCon⟩
  obtain ⟨aT, hTLk, _, hTAmt⟩ := (hR.splRel _ _).mp hdBal
  have hEqT : b.acct 3 = aT := Option.some.inj (hTPre.symm.trans hTLk)
  rw [← hEqT] at hTAmt
  refine ⟨hTAmt ▸ hT'NW, ?_⟩
  rw [hT'Amt, UInt64.toNat_add, Nat.mod_eq_of_lt hT'NW, hTAmt]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolBridge."

end Percolator.Verify.AbstractCorePoolBridge
