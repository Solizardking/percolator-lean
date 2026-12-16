import Percolator.Verify.AbstractVaultLinkedTakeoverFinishRel
import LeanSVM.Verify.Hygiene

/-!
`PercolatorVault` Op 4 (`VaultTakeoverLiquidate`) under the clock-carrying linked Core handler refines one or
two exact steps of the 21-op Core relation (Issue #176).

`vault_takeover_linked_core_refines`: a successful compiled `handleVaultTakeoverLiquidate` run on
`serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)`, with any number of trailing
market accounts, commits to a chain related to a world `w'` such that `w` steps to `wMid` by one 21-op Core
step (the Core `Liquidate` CPI) and `w'` is `wMid` (no fee sweep) or one more 21-op Core step from it (the
Core `DepositCollateral` sweep CPI). The share projection of the committed chain is that of `c`. Every CPI
wire fact is derived from the handler run, and there is no premise about an intermediate chain or world.

Premises. Besides `AbsRel`, `AgaveTxBounds` and static key inequalities, all premises are about the
pre-state `c`: writable keys are present accounts (`WritablePresent`), no account exceeds the runtime's
maximal data length (`SizesOk`), the Core program key is at account 11, the liquidated DEX at account 2 and
the protected DEX `dexKey` have initialized SPL vaults, the protected DEX is distinct from the liquidated one
with separated vaults (`ForeignVaultDistinct`), it owns its vault token account (`DexVaultPdaOwned`), its
vault PDA is not the vault authority at account 10, the liquidated DEX's vault PDA is account 7, and the
account at slot 0 is a `PercolatorVault` record owned by the vault program.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeover

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedCpiListSkel
open Percolator.Verify.AbstractLinkedCpiListSkelCpi Percolator.Verify.AbstractLinkedCpiListSlotAccs
open Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverWire Percolator.Verify.AbstractVaultLinkedTakeoverMid
open Percolator.Verify.AbstractVaultLinkedTakeoverLiq Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep
open Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire Percolator.Verify.AbstractVaultLinkedTakeoverSweepStep
open Percolator.Verify.AbstractVaultLinkedTakeoverMidFacts Percolator.Verify.AbstractVaultLinkedTakeoverFinishRel

private theorem slot_key_ne0 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false) {idx : List (Nat × Bool × Bool)} (hG : GoodIdx c metas sg idx) (h0 : 0 < metas.length)
    (hne : ∀ e ∈ idx, e.1 ≠ 0) : ∀ a ∈ slotAccs c metas sg idx, a.w = true → a.key ≠ metaKeyOrZero metas 0 := by
  intro a ha _
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj, hnd⟩ := hG e he
  change metaKeyOrZero metas e.1 ≠ metaKeyOrZero metas 0
  rw [metaKeyOrZero_lt hj, metaKeyOrZero_lt h0]
  exact txAccSpecs_nonDup_key_ne c metas sg hj h0 (hne e he) hnd (hNdAll 0 h0)

theorem vault_takeover_linked_core_refines {coreId vaultId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel coreId c w) (hB : AgaveTxBounds c metas sg ix)
    (hPres : WritablePresent c metas) (hMax : SizesOk c metas)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore11 : metaKeyOrZero metas 11 = coreId) (hVSpl : SingleDexHasVaultSpl coreId c dexKey)
    (hV0 : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 2))
    (hDisj : ForeignVaultDistinct coreId dexKey c (metaKeyOrZero metas 2))
    (hOwnA : DexVaultPdaOwned coreId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct coreId dA →
      (dexOf dA).vaultPda ≠ metaKeyOrZero metas 10)
    (hVaultKey : ∀ a, c.accts (metaKeyOrZero metas 2) = some a → IsDexAcct coreId a →
      (dexOf a).vaultPda = metaKeyOrZero metas 7)
    (hVaultRec : ∀ a, c.accts (metaKeyOrZero metas 0) = some a →
      a.owner = vaultId ∧ a.data.size = PvOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVAULT)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ wMid w', AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractCore21Step dexKey w wMid ∧
      (w' = wMid ∨ AbstractCore21Step dexKey wMid w') ∧
      ∀ track, CoreSep coreId track → sharesOf track (commitTx c metas sg post) = sharesOf track c := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c) hB
  obtain ⟨n, mid, gap, preFee, preRaw, vk, accs, qty, count, trail, bump, postFee, s0, s1, s2, s3, u, call, dp,
    hLen, hNdAll, hAbove0, hHi0, hP0, hWire, hOp, hUCpi, hUA, hSpLo, hSpHi, hUL, hSys, _, hFee, hSweep, hFin⟩ :=
    takeover_liq_wire hB hRun
  have h13 : 13 ≤ metas.length := by omega
  have h0 : 0 < metas.length := by omega
  obtain ⟨wMid, hRel1, h21a, hSh1, sk1, hA1, hL1, hH1, hP1, hSp1, hOth1, d, hD, hDexKeep, hVB, hSplKeep⟩ :=
    takeover_liq_step hB hPres hMax hR hCore11 hVSpl hV0 hDisj hLen hNdAll hAbove0 hHi0 hP0 hWire hOp hUCpi hUA hUL
      hSys
  obtain ⟨hTok1, hOwn1, hNoSig1, hNeD, hDisj1⟩ :=
    mid_facts hR hRel1 hVaultKey hOwnA hNoSig hDisj hD hDexKeep hVB hSplKeep
  obtain ⟨hGL, _⟩ := liqIdx_good hLen hNdAll
  have hV1 : (commitTx c metas sg s1).accts (metaKeyOrZero metas 0) = c.accts (metaKeyOrZero metas 0) :=
    hOth1 _ (slot_key_ne0 hNdAll hGL h0 fun e he => by
      simp only [liqIdx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range'_1] at he
      rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
      all_goals dsimp only
      all_goals omega)
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have hS1 : STACK_MEM_HI.toNat - 2200 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp1]
    exact ⟨hSpLo, hSpHi⟩
  rcases hSweep with ⟨_, accs7, u2, hPrep, hCpi2⟩ | ⟨_, rfl⟩
  · obtain ⟨uS, call2, dp2, hAbove, hHi2, hA2, hH2, hL2, hP2, hWire2, hOp2, hUA2, hHiS, hUL2, hSys2⟩ :=
      takeover_sweep_wire hv h13 hNdAll hS1 hFee hPrep hCpi2
    obtain ⟨w', hRel3, h21b, hSh3, sk3, hSp3, hOth3⟩ := takeover_sweep_step hB hMax hCore11 hNe22 h13 hNdAll sk1 hA1
      hL1 hH1 hP1 hRel1 hTok1 hOwn1 hNoSig1 hNeD hDisj1 hAbove hHi2 hA2 hH2 hL2 hP2 hWire2 hOp2 hUA2 hUL2 hHiS
      hSys2
    have hGS : GoodIdx c metas sg sweepIdx := by
      intro e he
      have hlt : e.1 < metas.length := by
        simp only [sweepIdx, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals dsimp only
        all_goals omega
      exact ⟨hlt, hNdAll e.1 hlt⟩
    have hV3 : (commitTx c metas sg s3).accts (metaKeyOrZero metas 0) = c.accts (metaKeyOrZero metas 0) :=
      (hOth3 _ (slot_key_ne0 hNdAll hGS h0 fun e he => by
        simp only [sweepIdx, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals decide)).trans hV1
    obtain ⟨hRelP, hShP⟩ := takeover_finish hB h13 hNdAll sk3 hSp3 hFin hRel3
      (fun a ha => hVaultRec a (hV3 ▸ ha)) hNeCore hNeSpl
    exact ⟨wMid, w', hRelP, h21a, Or.inr h21b, fun track hSep =>
      (hShP track).trans ((hSh3 track hSep).trans (hSh1 track hSep))⟩
  · obtain ⟨fFrame, fStack⟩ := takeover_fee_check_stack (by omega) hS1.2 hFee
    have highF := fStack.2
    have hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s1.mem x := fun x hx =>
      fFrame x (fun h => h.elim (fun lt => Nat.not_lt_of_ge hx lt) False.elim)
    have sk3 := Skel.above hv sk1 hAbove
    have hCM : commitTx c metas sg s3 = commitTx c metas sg s1 := by
      refine chain_eq_of_accts (funext fun k => ?_) rfl rfl rfl rfl rfl rfl
      refine commitTx_accts_eq_of_slot_readEq c metas sg s3 s1 k fun j hj _ _ hnd => ?_
      obtain ⟨b1, b2, b3, _, b5, b6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
      rw [b3] at b5
      have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
          (s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [sk1.len j hj hnd]
        omega
      exact readChainAcct_eq_of_mem_slot hHiJ fun x hx1 _ => hAbove x (by omega)
    obtain ⟨hRelP, hShP⟩ := takeover_finish hB h13 hNdAll sk3 (by omega) hFin (hCM.symm ▸ hRel1)
      (fun a ha => hVaultRec a (hV1 ▸ hCM ▸ ha)) hNeCore hNeSpl
    exact ⟨wMid, wMid, hRelP, h21a, Or.inl rfl, fun track hSep =>
      (hShP track).trans ((congrArg (sharesOf track) hCM).trans (hSh1 track hSep))⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeover."
end Percolator.Verify.AbstractVaultLinkedTakeover
