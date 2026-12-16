/-
  Percolator.Verify.AbstractCoreVaultBridge
  Commit-level readback for compiled `handleDepositCollateral` (Op 6) and
  `handleWithdrawCollateral` (Op 7), connecting `AbstractVaultSpecs` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreVaultBridge

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.VaultOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers

private theorem tokProg_spl_of_vault {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hR : AbsRel progId c w) (b : Slots c metas signers ix progId)
    (hPre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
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

/-- Commit-level effect of `handleDepositCollateral` (Op 6). -/
theorem deposit_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey pflKey srcKey vaultKey : Pubkey) (amount : UInt64)
      (d : Dex) (p : PortfolioState) (vaultBal srcBal : Nat),
      let d' : Dex := { d with
        vaultBalance := d.vaultBalance + amount
        totalCapital := d.totalCapital + amount }
      let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital + amount } }
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d'
        portfolios := mapUpdate w.portfolios pflKey p'
        splBalances := mapUpdate (mapUpdate w.splBalances srcKey (srcBal - amount.toNat)) vaultKey
          (vaultBal + amount.toNat) } ∧
      w.dex dexKey = some d ∧ w.portfolios pflKey = some p ∧
      w.splBalances vaultKey = some vaultBal ∧
      (∀ s, w.splBalances srcKey = some s → s = srcBal) ∧
      p.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧ srcKey ≠ vaultKey ∧
      0 < amount.toNat ∧ amount.toNat ≤ srcBal ∧ p.hdr.capital.toNat + amount.toNat < 2 ^ 64 ∧
      vaultBal + amount.toNat < 2 ^ 64 ∧
      (DexBucketsConserved d → DexBucketsConserved d') := by
  obtain ⟨b, auth, hPos, hLink, _, hPre, ⟨hPost, _⟩, ⟨aP', hP'Lk, hLegsEq⟩, hCapNW⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 hRun
  obtain ⟨hTok, vBal, hvBal, hvAmt⟩ :=
    tokProg_spl_of_vault hR b hPre auth (metaKeyOrZero_eq_bundle_key b 0 ▸ hVaultSpl)
  have hSpl := hPost.spl hTok
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, hD'Rd⟩ := hPost.dexCommit
  obtain ⟨aP2, hP2Lk, hP'Own, hP'Sz, hP'Rd⟩ := hPost.stateCommit
  have hEqP : aP2 = aP' := Option.some.inj (hP2Lk.symm.trans hP'Lk)
  subst hEqP
  obtain ⟨aS', hS'Lk, hS'Own, hS'Sz, _, _, hS'St, _, hS'Le, hS'Amt, _⟩ := hSpl.srcCommit
  obtain ⟨aT', hT'Lk, hT'Own, hT'Sz, _, _, hT'St, _, hT'NW, hT'Amt, _⟩ := hSpl.dstCommit
  let amt := byteArrayReadU64 ix 1
  let d := dexOf (b.acct 0)
  let p : PortfolioState := ⟨pflOf (b.acct 1), fun j => legOf (b.acct 1) j.val⟩
  let d' : Dex := { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt }
  let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital + amt } }
  have hSPre : c.accts (b.key 3) = some (b.acct 3) :=
    present_of_data_size_pos (hSpl.srcSize.symm ▸ by decide)
  have hTPre : c.accts (b.key 5) = some (b.acct 5) :=
    present_of_data_size_pos (hSpl.dstSize.symm ▸ by decide)
  have hSrcAmt' : aS'.splAmount.toNat = (b.acct 3).splAmount.toNat - amt.toNat := by
    rw [hS'Amt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hS'Le)]
  have hVaultAmt' : aT'.splAmount.toNat = vBal + amt.toNat := by
    rw [hT'Amt, UInt64.toNat_add, Nat.mod_eq_of_lt hT'NW, hvAmt]
  have hIsD' : IsDexAcct progId aD' :=
    ⟨hD'Own.trans hPre.dexOwner, hD'Sz.trans hPre.dexSize, by
      unfold dexOf
      rw [hD'Rd]
      exact hPre.dexMagic⟩
  have hP'Rd' : pflOf aP2 = p'.hdr := hP'Rd
  have hIsP' : IsPflAcct progId aP2 :=
    ⟨hP'Own.trans hPre.stOwner, hP'Sz.trans hPre.stSize, by
      rw [hP'Rd']
      exact hPre.stMagic⟩
  have hR' := absRel_vault_step (c' := commitTx c metas signers post) (p' := p') hR rfl
    hPre.dexPresent (dex_size_val ▸ hPre.dexSize) hPre.stPresent (pfl_size_val ▸ hPre.stSize)
    hSPre hSpl.srcSize hTPre hSpl.dstSize
    hD'Lk hIsD' hD'Rd hP'Lk hIsP' hP'Rd' (fun j => hLegsEq j.val j.isLt)
    hS'Lk ⟨hS'Own.trans hSpl.srcOwner, hS'Sz, hS'St⟩ hSrcAmt'
    hT'Lk ⟨hT'Own.trans hSpl.dstOwner, hT'Sz, hT'St⟩ hVaultAmt'
    (fun k h0 h1 h2 h3 => ⟨fun a ha => hPost.others k a h0 h1 h2 h3 ha,
      fun hN a' ha' => (hPost.othersNone k h0 h1 h2 h3 hN a' ha').2⟩)
  refine ⟨b.key 0, b.key 1, b.key 3, b.key 5, amt, d, p, vBal, (b.acct 3).splAmount.toNat, hR',
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨b.acct 1, hPre.stPresent, ⟨hPre.stOwner, hPre.stSize, hPre.stMagic⟩, rfl, fun _ => rfl⟩,
    hvBal,
    (fun s hs => by
      obtain ⟨a, ha, -, hAmt⟩ := (hR.splRel _ _).mp hs
      exact (Option.some.inj (ha.symm.trans hSPre)) ▸ hAmt.symm),
    (congrArg PortfolioHeader.dex hPre.stRead).trans hLink,
    (congrArg Dex.vaultPda hPre.dexRead).trans auth.vault.symm, auth.distinctTokenAccounts,
    UInt64.lt_iff_toNat_lt.mp hPos, hS'Le, hCapNW, hvAmt ▸ hT'NW, fun hC => by
      obtain ⟨aC, hCLk, _, _, hCon⟩ := hPost.conservationCommit hC
      have hEqC := Option.some.inj (hCLk.symm.trans hD'Lk)
      subst hEqC
      rwa [hD'Rd] at hCon⟩

/-- Commit-level effect of `handleWithdrawCollateral` (Op 7). -/
theorem withdraw_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey pflKey destKey vaultKey : Pubkey) (amount : UInt64)
      (d : Dex) (p : PortfolioState) (vaultBal destBal : Nat),
      let d' : Dex := { d with
        vaultBalance := d.vaultBalance - amount
        totalCapital := d.totalCapital - amount }
      let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital - amount } }
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d'
        portfolios := mapUpdate w.portfolios pflKey p'
        splBalances := mapUpdate (mapUpdate w.splBalances vaultKey (vaultBal - amount.toNat))
          destKey (destBal + amount.toNat) } ∧
      w.dex dexKey = some d ∧ w.portfolios pflKey = some p ∧
      w.splBalances vaultKey = some vaultBal ∧
      (∀ s, w.splBalances destKey = some s → s = destBal) ∧
      p.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧ destKey ≠ vaultKey ∧
      0 < amount.toNat ∧ amount.toNat ≤ p.hdr.capital.toNat ∧
      amount.toNat ≤ d.vaultBalance.toNat ∧ amount.toNat ≤ vaultBal ∧
      destBal + amount.toNat < 2 ^ 64 ∧
      (DexBucketsConserved d → DexBucketsConserved d') := by
  obtain ⟨b, auth, hPos, hCapLe, _, hVLe, hPre, ⟨hPost, _⟩, ⟨aP', hP'Lk, hLegsEq⟩, hLink, _, _, _⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 hRun
  obtain ⟨hTok, vBal, hvBal, hvAmt⟩ :=
    tokProg_spl_of_vault hR b hPre auth (metaKeyOrZero_eq_bundle_key b 0 ▸ hVaultSpl)
  have hSpl := hPost.spl hTok
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, hD'Rd⟩ := hPost.dexCommit
  obtain ⟨aP2, hP2Lk, hP'Own, hP'Sz, hP'Rd⟩ := hPost.stateCommit
  have hEqP : aP2 = aP' := Option.some.inj (hP2Lk.symm.trans hP'Lk)
  subst hEqP
  obtain ⟨aS', hS'Lk, hS'Own, hS'Sz, _, _, hS'St, _, hS'Le, hS'Amt, _⟩ := hSpl.srcCommit
  obtain ⟨aT', hT'Lk, hT'Own, hT'Sz, _, _, hT'St, _, hT'NW, hT'Amt, _⟩ := hSpl.dstCommit
  let amt := byteArrayReadU64 ix 1
  let d := dexOf (b.acct 0)
  let p : PortfolioState := ⟨pflOf (b.acct 1), fun j => legOf (b.acct 1) j.val⟩
  let d' : Dex := { d with vaultBalance := d.vaultBalance - amt, totalCapital := d.totalCapital - amt }
  let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital - amt } }
  have hSPre : c.accts (b.key 5) = some (b.acct 5) :=
    present_of_data_size_pos (hSpl.srcSize.symm ▸ by decide)
  have hTPre : c.accts (b.key 3) = some (b.acct 3) :=
    present_of_data_size_pos (hSpl.dstSize.symm ▸ by decide)
  have hVaultAmt' : aS'.splAmount.toNat = vBal - amt.toNat := by
    rw [hS'Amt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hS'Le), hvAmt]
  have hDestAmt' : aT'.splAmount.toNat = (b.acct 3).splAmount.toNat + amt.toNat := by
    rw [hT'Amt, UInt64.toNat_add, Nat.mod_eq_of_lt hT'NW]
  have hIsD' : IsDexAcct progId aD' :=
    ⟨hD'Own.trans hPre.dexOwner, hD'Sz.trans hPre.dexSize, by
      unfold dexOf
      rw [hD'Rd]
      exact hPre.dexMagic⟩
  have hP'Rd' : pflOf aP2 = p'.hdr := hP'Rd
  have hIsP' : IsPflAcct progId aP2 :=
    ⟨hP'Own.trans hPre.stOwner, hP'Sz.trans hPre.stSize, by
      rw [hP'Rd']
      exact hPre.stMagic⟩
  have hR' := absRel_vault_step (c' := commitTx c metas signers post) (p' := p') hR rfl
    hPre.dexPresent (dex_size_val ▸ hPre.dexSize) hPre.stPresent (pfl_size_val ▸ hPre.stSize)
    hSPre hSpl.srcSize hTPre hSpl.dstSize
    hD'Lk hIsD' hD'Rd hP'Lk hIsP' hP'Rd' (fun j => hLegsEq j.val j.isLt)
    hS'Lk ⟨hS'Own.trans hSpl.srcOwner, hS'Sz, hS'St⟩ hVaultAmt'
    hT'Lk ⟨hT'Own.trans hSpl.dstOwner, hT'Sz, hT'St⟩ hDestAmt'
    (fun k h0 h1 h2 h3 => ⟨fun a ha => hPost.others k a h0 h1 h2 h3 ha,
      fun hN a' ha' => (hPost.othersNone k h0 h1 h2 h3 hN a' ha').2⟩)
  refine ⟨b.key 0, b.key 1, b.key 3, b.key 5, amt, d, p, vBal, (b.acct 3).splAmount.toNat, hR',
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨b.acct 1, hPre.stPresent, ⟨hPre.stOwner, hPre.stSize, hPre.stMagic⟩, rfl, fun _ => rfl⟩,
    hvBal,
    (fun s hs => by
      obtain ⟨a, ha, -, hAmt⟩ := (hR.splRel _ _).mp hs
      exact (Option.some.inj (ha.symm.trans hTPre)) ▸ hAmt.symm),
    (congrArg PortfolioHeader.dex hPre.stRead).trans hLink,
    (congrArg Dex.vaultPda hPre.dexRead).trans auth.vault.symm, auth.distinctTokenAccounts,
    UInt64.lt_iff_toNat_lt.mp hPos,
    UInt64.le_iff_toNat_le.mp (by
      have hPeq : p.hdr = PortfolioHeader.read b.sPre (b.dataPtr 1) := hPre.stRead
      rw [hPeq]
      exact hCapLe), hVLe, hvAmt ▸ hS'Le, hT'NW, fun hC => by
      obtain ⟨aC, hCLk, _, _, hCon⟩ := hPost.conservationCommit hC
      have hEqC := Option.some.inj (hCLk.symm.trans hD'Lk)
      subst hEqC
      rwa [hD'Rd] at hCon⟩

end Percolator.Verify.AbstractCoreVaultBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreVaultBridge."
