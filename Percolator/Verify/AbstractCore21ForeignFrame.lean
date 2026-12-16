/-
  Percolator.Verify.AbstractCore21ForeignFrame
  Discharges `ConcreteForeignVaultFrame` for ALL 8 compiled SPL Core14 & Trade ops
  (`Op 6/7/8/9/12/21/24/25`) from `ForeignVaultDistinct` (distinct DEX keys and distinct vault
  PDAs ONLY, with NO `kTok ≠ (dexOf dA).vaultPda` premise!), and re-exports
  `AbstractCore21ForeignNonSpl` for the 10 non-SPL ops.
-/
import Percolator.Verify.AbstractCore21ForeignNonSpl
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21ForeignFrame

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreLiqBridge
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCore21ForeignNonSpl

/-- Protocol-enforced multi-DEX distinctness premise for compiled SPL ops on foreign DEX `kD`:
    the two DEX keys and their derived vault PDAs are distinct (no premise on counterparty `kTok`). -/
def ForeignVaultDistinct (progId dexKey : Pubkey) (c : AccountDb) (kD : Pubkey) : Prop :=
  kD ≠ dexKey ∧
  ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    kD ≠ (dexOf dA).vaultPda ∧
    ∀ dF, c.accts kD = some dF → IsDexAcct progId dF →
      (dexOf dF).vaultPda ≠ dexKey ∧ (dexOf dF).vaultPda ≠ (dexOf dA).vaultPda

/-- Off-curve vault PDA cannot appear in a transaction signer list containing only on-curve keys. -/
theorem vaultNotSigner_of_offCurve {progId dexKey : Pubkey} {c : AccountDb} {signers : List Pubkey}
    (hOn : ∀ s ∈ signers, ¬ ConcreteIsOffCurvePda s)
    (hOff : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      ConcreteIsOffCurvePda (dexOf dA).vaultPda) :
    ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers :=
  fun dA hCA hIsA hMem => hOn _ hMem (hOff dA hCA hIsA)

private theorem postGen_others_untouched {α : Type} {codec : TypedStructCodec α}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c metas signers ix pid} {src dst mint : Fin 7} {amt : UInt64}
    {du : Dex → Dex} {su : α → α} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hPost : PostGen codec b src dst mint amt du su hCpi post)
    {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hS : k ≠ b.key src) (hD : k ≠ b.key dst) :
    AcctUntouched c (commitTx c metas signers post) k :=
  ⟨fun a ha => hPost.others k a h0 h1 hS hD ha, fun hN a' ha' => (hPost.othersNone k h0 h1 hS hD hN a' ha').2⟩

private theorem tok22_untouched_at {α : Type} {codec : TypedStructCodec α}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c metas signers ix pid} {src dst mint i : Fin 7} {amt : UInt64}
    {du : Dex → Dex} {su : α → α} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hPost : PostGen codec b src dst mint amt du su hCpi post)
    (hTok22 : b.key 6 = splToken2022ProgId) (hMem : i = src ∨ i = dst)
    {vA : ChainAcct} (hvLk : c.accts (b.key i) = some vA) (hvSpl : vA.isInitSplTokenV1) :
    AcctUntouched c (commitTx c metas signers post) (b.key i) := by
  have hNe22 : (b.acct i).owner ≠ splToken2022ProgId := by
    have hEq : b.acct i = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hvLk
    rw [hEq, hvSpl.1]
    decide
  exact ⟨fun a ha => (hPost.tok22Keep hTok22 i hMem hNe22).1 a ha,
    fun hN _ _ => absurd hvLk (by simp [hN])⟩

private theorem va_ne_01v {α : Type} {codec : TypedStructCodec α}
    {progId dexKey : Pubkey} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {vSlot : Fin 7} {stSz : UInt64} {stMag : UInt32}
    (b : Slots c metas signers ix progId) (hPre : PreGen codec b stSz stMag) (hStNe : stSz.toNat ≠ 165)
    (hVSlot : b.key vSlot = (dexOf (b.acct 0)).vaultPda)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0))
    {dA vA : ChainAcct} (hCA : c.accts dexKey = some dA) (hIsA : IsDexAcct progId dA)
    (hvLk : c.accts (dexOf dA).vaultPda = some vA) (hvSpl : vA.isInitSplTokenV1) :
    (dexOf dA).vaultPda ≠ b.key 0 ∧ (dexOf dA).vaultPda ≠ b.key 1 ∧ (dexOf dA).vaultPda ≠ b.key vSlot := by
  refine ⟨fun h => noSpl_of_acct hPre.dexPresent (hPre.dexSize ▸ by decide) vA (h ▸ hvLk) hvSpl,
    fun h => noSpl_of_acct hPre.stPresent (hPre.stSize ▸ hStNe) vA (h ▸ hvLk) hvSpl, fun h => ?_⟩
  rw [hVSlot] at h
  exact ((hDisj.2 dA hCA hIsA).2 (b.acct 0) ((metaKeyOrZero_eq_bundle_key b 0).symm ▸ hPre.dexPresent)
    ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩).2 h.symm

private theorem outbound_postGen_foreignVaultFrame {α : Type} {codec : TypedStructCodec α}
    {progId dexKey : Pubkey} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} {src dst mint : Fin 7}
    {amt : UInt64} {du : Dex → Dex} {su : α → α} {stSz : UInt64} {stMag : UInt32}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (b : Slots c metas signers ix progId)
    (hPre : PreGen codec b stSz stMag) (hStNe : stSz.toNat ≠ 165)
    (hPost : PostGen codec b src dst mint amt du su hCpi post)
    (hVSlot : b.key src = (dexOf (b.acct 0)).vaultPda)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  intro dA hCA hIsA _
  obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
  obtain ⟨hNe0, hNe1, hNeSrc⟩ := va_ne_01v b hPre hStNe hVSlot hDisj hCA hIsA hvLk hvSpl
  by_cases hDst : (dexOf dA).vaultPda = b.key dst
  · rcases hPost.tokProg with hTok | hTok22
    · refine Or.inr fun v hLk hSpl => ?_
      have hvEqB : b.acct dst = v := AgaveAuto.acctOrEmpty_eq_of_lookup (hDst ▸ hLk)
      obtain ⟨_, _, _, _, _, _, hMintPre, _, a', hLk', hOwn', hSz', hMint', hOwner', hSt', hDel', hNoOv, hAmt',
        _⟩ := hPost.spl hTok
      refine ⟨a', hDst ▸ hLk', ⟨hOwn'.trans (hvEqB.symm ▸ hSpl.1), hSz', hSt'⟩,
        hMint'.trans (hMintPre.symm.trans (hvEqB ▸ rfl)), hOwner'.trans (hvEqB ▸ rfl),
        hDel'.trans (hvEqB ▸ rfl), ?_⟩
      rw [hAmt', MathAuto.toNat_add_eq hNoOv, hvEqB]
      exact Nat.le_add_right _ _
    · exact Or.inl (hDst ▸ tok22_untouched_at hPost hTok22 (Or.inr rfl) (hDst ▸ hvLk) hvSpl)
  · exact Or.inl (postGen_others_untouched hPost hNe0 hNe1 hNeSrc hDst)

private theorem inbound_postGen_foreignVaultFrame {α : Type} {codec : TypedStructCodec α}
    {progId dexKey : Pubkey} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    {amt : UInt64} {du : Dex → Dex} {su : α → α} {stSz : UInt64} {stMag : UInt32}
    (hOwnA : DexVaultPdaOwned progId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers)
    (b : Slots c metas signers ix progId) (hAuthSig : b.key 2 ∈ signers)
    (hSrcAuth : b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
    (hPre : PreGen codec b stSz stMag) (hStNe : stSz.toNat ≠ 165)
    (hPost : PostGen codec b 3 5 4 amt du su hCpi post)
    (hVSlot : b.key 5 = (dexOf (b.acct 0)).vaultPda)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  intro dA hCA hIsA _
  obtain ⟨vA, hvLk, hvSpl, hvOwn, hvDel⟩ := hOwnA dA hCA hIsA
  obtain ⟨hNe0, hNe1, hNeDst⟩ := va_ne_01v b hPre hStNe hVSlot hDisj hCA hIsA hvLk hvSpl
  rcases hPost.tokProg with hTok | hTok22
  · have hNeSrc : (dexOf dA).vaultPda ≠ b.key 3 := fun hEq => by
      have hvEqB : b.acct 3 = vA := AgaveAuto.acctOrEmpty_eq_of_lookup (hEq ▸ hvLk)
      rcases hSrcAuth hTok with hWO | hDel
      · exact hNoSig dA hCA hIsA ((hvOwn.symm.trans (hvEqB ▸ hWO)) ▸ hAuthSig)
      · exact absurd (hvDel.symm.trans (hvEqB ▸ hDel)) (by decide)
    exact Or.inl (postGen_others_untouched hPost hNe0 hNe1 hNeSrc hNeDst)
  · by_cases hSrc : (dexOf dA).vaultPda = b.key 3
    · exact Or.inl (hSrc ▸ tok22_untouched_at hPost hTok22 (Or.inl rfl) (hSrc ▸ hvLk) hvSpl)
    · exact Or.inl (postGen_others_untouched hPost hNe0 hNe1 hSrc hNeDst)

theorem depositCollateral_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hOwnA : DexVaultPdaOwned progId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, hSrcAuth, hPre, ⟨hPost, _⟩, _⟩ := handleDepositCollateral_complete hB hPol hNe22 hRun
  exact inbound_postGen_foreignVaultFrame hOwnA hNoSig b auth.signer hSrcAuth hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem withdrawCollateral_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, hPre, ⟨hPost, _⟩, _⟩ := handleWithdrawCollateral_complete hB hPol hNe22 hRun
  exact outbound_postGen_foreignVaultFrame hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem depositInsurance_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hOwnA : DexVaultPdaOwned progId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, hSrcAuth, hPre, hPost, _⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
  exact inbound_postGen_foreignVaultFrame hOwnA hNoSig b auth.signer hSrcAuth hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem withdrawInsurance_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost⟩ := handleWithdrawInsurance_gen hB hPol hNe22 hRun
  exact outbound_postGen_foreignVaultFrame hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem depositBuffer_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hOwnA : DexVaultPdaOwned progId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA → (dexOf dA).vaultPda ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, hSrcAuth, hPre, hPost⟩ := handleDepositBuffer_gen hB hPol hNe22 hRun
  exact inbound_postGen_foreignVaultFrame hOwnA hNoSig b auth.signer hSrcAuth hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem withdrawBuffer_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost⟩ := handleWithdrawBuffer_gen hB hPol hNe22 hRun
  exact outbound_postGen_foreignVaultFrame hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem claimReward_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, auth, _, _, _, _, _, _, _, hPre, hPost, _⟩ := handleClaimReward_complete hB hPol hNe22 hRun
  exact outbound_postGen_foreignVaultFrame hVSpl b hPre (by decide) hPost
    (auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)) hDisj

theorem liquidate_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hV0 : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post)
    (hDisj : ForeignVaultDistinct progId dexKey c (metaKeyOrZero metas 0)) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, _, _, vaultKey, _, d, _, _, _, _, _, _, _, _, hD, _, _, _, _, hDV, _, _, _, _, _, _, _, _,
    rfl, hSplClean, _⟩ := liq_commit_effect hR (lift_single_vault_spl hR hV0) hB hPol hRun
  intro dA hCA hIsA _
  obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
  have hDF := hDisj.2 dA hCA hIsA
  obtain ⟨aD, haD, hIsD, rfl⟩ := (hR.dexRel (metaKeyOrZero metas 0) d).mp hD
  rcases hSplClean (dexOf dA).vaultPda vA hvLk hvSpl (Ne.symm (hDV ▸ (hDF.2 aD haD hIsD).2)) with hUnt | hCred
  · exact Or.inl hUnt
  · exact Or.inr fun v hLk _ => Option.some.inj (hLk.symm.trans hvLk) ▸ hCred

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21ForeignFrame."

end Percolator.Verify.AbstractCore21ForeignFrame
