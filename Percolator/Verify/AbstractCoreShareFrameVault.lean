/-
  Percolator.Verify.AbstractCoreShareFrameVault
  Derived companion share frame for the 7 SPL-moving Core opcodes (Issue #176).

  Ops 6 / 7 (collateral), 8 / 9 (insurance), 24 / 25 (buffer) and 21 (reward) write the DEX record, one
  Core state record and two classic SPL token accounts. `PreGen` / `PostGen` pin the owner of each of those
  four accounts before and after the commit and frame every other account, so `sharesOf` is unchanged
  whenever Core and the token programs are untracked. No per-step share-frame premise is used.
-/
import Percolator.Verify.AbstractCoreShareFrame
import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrameVault

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The token program of a transfer through a classic-SPL DEX vault is SPL Token v1. -/
theorem tok_of_auth {α : Type} {codec : TypedStructCodec α} {w : AbstractWorld}
    {b : Slots c metas signers ix pid} {sz : UInt64} {mag : UInt32} {sl : TransferSlots}
    (hR : AbsRel pid c w) (pre : PreGen codec b sz mag) (hAuth : Authorization b sl)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    b.key 6 = splTokenProgId := by
  have hDexW : w.dex (b.key 0) = some (dexOf (b.acct 0)) :=
    (hR.dexRel _ _).mpr ⟨b.acct 0, pre.dexPresent, ⟨pre.dexOwner, pre.dexSize, pre.dexMagic⟩, rfl⟩
  obtain ⟨vBal, hvBal⟩ := hVaultSpl _ ((metaKeyOrZero_eq_bundle_key b 0).symm ▸ hDexW)
  have hvKey : b.key sl.vault = (dexOf (b.acct 0)).vaultPda :=
    hAuth.vault.trans (congrArg Dex.vaultPda pre.dexRead.symm)
  rw [← hvKey] at hvBal
  obtain ⟨vA, hvLk, hvSpl, _⟩ := (hR.splRel _ _).mp hvBal
  have hEqV : b.acct sl.vault = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hvLk
  exact hAuth.vaultOwner.symm.trans (hEqV ▸ hvSpl.1)

/-- **Share frame of a `PostGen` commit**: the four dirty accounts are Core-owned or SPL-owned before and
    after, and every other account is untouched. -/
theorem postGen_sharesFrame {α : Type} {codec : TypedStructCodec α} {track : List Pubkey}
    {b : Slots c metas signers ix pid} {sz : UInt64} {mag : UInt32} {src dst mint : Fin 7} {amt : UInt64}
    {du : Dex → Dex} {su : α → α} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hSep : CoreSep pid track) (pre : PreGen codec b sz mag)
    (pg : PostGen codec b src dst mint amt du su hCpi post) (hTok : b.key 6 = splTokenProgId) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  have hSpl := pg.spl hTok
  have own (i : Fin 7) (a : ChainAcct) (ha : c.accts (b.key i) = some a) : a = b.acct i :=
    (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  refine sharesOf_eq_of_dirty (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (fun k hk => ⟨fun a ha => pg.others k a (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
        (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) ha,
      fun hN a' ha' => (pg.othersNone k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
        (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h)))) hN a' ha').2⟩)
    (fun k hk => sharesOf_none_of_owner fun a ha => ?_) (fun k hk => sharesOf_none_of_owner fun a ha => ?_)
  · rcases hk with rfl | rfl | rfl | rfl
    · rw [own 0 a ha, pre.dexOwner]
      exact hSep.1
    · rw [own 1 a ha, pre.stOwner]
      exact hSep.1
    · rw [own src a ha, hSpl.srcOwner]
      exact hSep.2.1
    · rw [own dst a ha, hSpl.dstOwner]
      exact hSep.2.1
  · rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨a0, h0, hO, _⟩ := pg.dexCommit
      obtain rfl := Option.some.inj (ha.symm.trans h0)
      rw [hO, pre.dexOwner]
      exact hSep.1
    · obtain ⟨a0, h0, hO, _⟩ := pg.stateCommit
      obtain rfl := Option.some.inj (ha.symm.trans h0)
      rw [hO, pre.stOwner]
      exact hSep.1
    · obtain ⟨a0, h0, hO, _⟩ := hSpl.srcCommit
      obtain rfl := Option.some.inj (ha.symm.trans h0)
      rw [hO, hSpl.srcOwner]
      exact hSep.2.1
    · obtain ⟨a0, h0, hO, _⟩ := hSpl.dstCommit
      obtain rfl := Option.some.inj (ha.symm.trans h0)
      rw [hO, hSpl.dstOwner]
      exact hSep.2.1

/-- **Derived share frame for the 7 SPL-moving Core opcodes** (Ops 6, 7, 8, 9, 21, 24, 25). -/
theorem vaultOps_sharesFrame {track : List Pubkey} {w : AbstractWorld} {hCpi : VerifyCpiHandler}
    {post : SvmState} (op : LiveOp)
    (hScope : op ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance,
      .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hSep : CoreSep pid track) (hR : AbsRel pid c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, hA, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleDepositCollateral_complete hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, -, -, -, pre, ⟨pg, -⟩⟩ := handleClaimReward_complete hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, pre, pg, -⟩ := handleDepositBuffer_gen_noWrap hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)
  · obtain ⟨b, hA, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 hRun
    exact postGen_sharesFrame hSep pre pg (tok_of_auth hR pre hA hVaultSpl)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrameVault."
end Percolator.Verify.AbstractCoreShareFrameVault
