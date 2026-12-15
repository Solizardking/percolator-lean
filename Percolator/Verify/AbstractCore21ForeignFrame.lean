/-
  Percolator.Verify.AbstractCore21ForeignFrame
  Discharges `ConcreteForeignVaultFrame` for ALL 8 compiled SPL Core14 & Trade ops
  (`Op 6/7/8/9/12/21/24/25`) from `ForeignVaultDistinct` (`kD ≠ dexKey`, foreign vault PDA
  distinct from `dexKey`'s vault PDA, and counterparty token account distinct), and re-exports
  `AbstractCore21ForeignNonSpl` for the 10 non-SPL ops.
-/
import Percolator.Verify.AbstractCore21ForeignNonSpl
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21ForeignFrame

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedToken2022Vault Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreLiqBridge
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCore21ForeignNonSpl

/-- Distinct foreign-DEX vault isolation premise for compiled SPL ops on DEX `kD` with
    counterparty SPL token account `kTok`. -/
def ForeignVaultDistinct (progId dexKey : Pubkey) (c : AccountDb) (kD kTok : Pubkey) : Prop :=
  kD ≠ dexKey ∧
  ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    (∀ dF, c.accts kD = some dF → IsDexAcct progId dF → (dexOf dF).vaultPda ≠ (dexOf dA).vaultPda) ∧
    kTok ≠ (dexOf dA).vaultPda

private theorem postGen_foreignVaultFrame {α : Type} {codec : TypedStructCodec α}
    {progId dexKey : Pubkey} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} {src dst mint vSlot tokSlot : Fin 7}
    {amt : UInt64} {du : Dex → Dex} {su : α → α} {stSz : UInt64} {stMag : UInt32}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (b : Slots c metas signers ix progId)
    (hPre : PreGen codec b stSz stMag) (hStNe : stSz.toNat ≠ 165)
    (hPost : PostGen codec b src dst mint amt du su hCpi post)
    (hVSlot : b.key vSlot = (dexOf (b.acct 0)).vaultPda)
    (hSlots : (vSlot = src ∧ tokSlot = dst) ∨ (vSlot = dst ∧ tokSlot = src))
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (b.key tokSlot)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  refine concreteForeignVaultFrame_of_distinct_vaults
    (dirty := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (splKeys := [b.key vSlot, b.key tokSlot]) hVSpl
    (fun k hk => ⟨fun a ha => hPost.others k a (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
        (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) ha,
      fun hN a' ha' => (hPost.othersNone k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
        (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) hN a' ha').2⟩)
    (fun k hk => by
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inr (noSpl_of_acct hPre.dexPresent (hPre.dexSize.symm ▸ by decide))
      · exact Or.inr (noSpl_of_acct hPre.stPresent (hPre.stSize.symm ▸ hStNe))
      · rcases hSlots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rcases hSlots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact Or.inl (List.mem_cons_self ..))
    (fun dA hCA hIsA _ k hk => by
      have hD := hDisj.2 dA hCA hIsA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [hVSlot]
        exact hD.1 (b.acct 0) ((metaKeyOrZero_eq_bundle_key b 0).symm ▸ hPre.dexPresent)
          ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩
      · exact hD.2)

theorem depositCollateral_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, hPre, ⟨hPost, _⟩, _⟩ := handleDepositCollateral_complete hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inr ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem withdrawCollateral_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, hPre, ⟨hPost, _⟩, _⟩ := handleWithdrawCollateral_complete hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inl ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem depositInsurance_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, hPre, hPost, _⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inr ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem withdrawInsurance_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost⟩ := handleWithdrawInsurance_gen hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inl ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem depositBuffer_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, hPre, hPost⟩ := handleDepositBuffer_gen hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inr ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem withdrawBuffer_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost⟩ := handleWithdrawBuffer_gen hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 5) (tokSlot := 3) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inl ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 3 ▸ hDisj)

theorem claimReward_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 5)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost, _⟩ := handleClaimReward_complete hB hPol hNe22 hRun
  exact postGen_foreignVaultFrame (vSlot := 4) (tokSlot := 5) hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) (Or.inl ⟨rfl, rfl⟩)
    (metaKeyOrZero_eq_bundle_key b 5 ▸ hDisj)

theorem liquidate_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hV0 : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0) (metaKeyOrZero metas 3)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, _, _, vaultKey, _, d, _, _, _, _, _, _, _, _, hD, _, _, _, _, hDV, _, _, _, _, _, _, _, _,
    rfl, hSplClean⟩ := liq_commit_effect hR (lift_single_vault_spl hR hV0) hB hPol hRun
  intro dA hCA hIsA _
  obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
  have hDF := hDisj.2 dA hCA hIsA
  obtain ⟨aD, haD, hIsD, rfl⟩ := (hR.dexRel (metaKeyOrZero metas 0) d).mp hD
  exact hSplClean (dexOf dA).vaultPda vA hvLk hvSpl (Ne.symm (hDV ▸ hDF.1 aD haD hIsD))
    fun _ => hDF.2.symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21ForeignFrame."

end Percolator.Verify.AbstractCore21ForeignFrame
