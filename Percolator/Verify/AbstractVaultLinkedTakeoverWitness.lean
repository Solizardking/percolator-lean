import Percolator.Verify.AbstractVaultLinkedTakeoverWitStep
import Percolator.Verify.AbstractVaultLinkedTakeover
import LeanSVM.Verify.Hygiene

/-!
Non-vacuity of the compiled CPI-backed `PercolatorVault` Op 4 step (Issue #176).

`takeover_linked_run_witness`: on the fixture chain `c0` (slot 100, one liquidatable short leg, paused AMM,
zero liquidation fee) the compiled `handleVaultTakeoverLiquidate` on `serializeLinkedCoreTx` under the
clock-carrying callee `linkedCoreClock pkCore c0` succeeds. Its PDA-signed linked CPI runs the real compiled
`Core.dispatch` with the caller's Clock (Core Op 12 in takeover mode), the fee check finds no realized fee,
so there is no sweep CPI, and the counter tail runs on the post-CPI memory. In the committed chain the
victim portfolio's `totalIm` word went from 100000 to 0, the vault portfolio's from 0 to 100000, and the
vault portfolio's capital from 10000000 to 9950000. The committed chain is not given as a closed term and
the sweep branch is not exercised. `takeover_witness_premises` discharges all fourteen pre-state and static
premises of `vault_takeover_linked_core_refines` for the protected second DEX `pkDex2`, and
`takeover_witness_refines` instantiates that theorem on the witness run.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21ForeignFrame Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedTakeoverMid Percolator.Verify.AbstractVaultLinkedTakeoverLiq
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFix Percolator.Verify.AbstractVaultLinkedTakeoverWitPre
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFwd Percolator.Verify.AbstractVaultLinkedTakeoverWitStep
open Percolator.Verify.AbstractVaultLinkedTakeover

private theorem specs_eq : txAccSpecs c0 metasT [] = specs := by decide +kernel
private def vicAcct : ChainAcct := mkAcct pkVictim pkCore 1 (baOfPieces vicPre)
private def pflAcct : ChainAcct := mkAcct pkPortfolio pkCore 1 (baOfPieces pflPre)
private theorem pre_words :
    byteArrayReadU64 vicAcct.data 104 = 100000 ∧ byteArrayReadU64 pflAcct.data 104 = 0 ∧
    byteArrayReadU64 pflAcct.data 88 = 10000000 := by decide +kernel
private theorem no_wrap : (AccountView.dataPtr (acc 4)).toNat + 104 + 8 ≤ 2 ^ 64 ∧
    (AccountView.dataPtr (acc 9)).toNat + 104 + 8 ≤ 2 ^ 64 := by decide +kernel

/-- Word `off` of the committed account at writable slot `j`, read back from the final memory. -/
private theorem commit_word {j : Nat} {k : Pubkey} (off : Nat) {v : UInt64} (hj : j < metasT.length)
    (hkj : (metasT[j]'hj).key = k) (hw : metaIsWritable metasT k = true)
    (hnd : ((txAccSpecs c0 metasT [])[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hLen : post.readU64 (acc j + ABI.accDataLenOffset) = 976) (hOff : off + 8 ≤ 976)
    (hNW : (AccountView.dataPtr (acc j)).toNat + off + 8 ≤ 2 ^ 64)
    (hV : post.readU64 (AccountView.dataPtr (acc j) + UInt64.ofNat off) = v) :
    ∃ a', (commitTx c0 metasT [] post).accts k = some a' ∧ byteArrayReadU64 a'.data off = v := by
  refine ⟨_, commitTx_writable_at_slot c0 metasT [] post hw hj hkj hnd, ?_⟩
  rw [specs_eq]
  rw [readChainAcctFromSlot_readU64 post k (acc j) _ off (by
    rw [hLen]
    exact hOff) hNW]
  exact hV

/-- **End-to-end linked-CPI run witness** from the canonical linked entry state, with three moved words. -/
theorem takeover_linked_run_witness :
    ∃ s1, handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeLinkedCoreTx pkCore c0 metasT [] ixT pkPv (linkedCoreClock pkCore c0)) = .ok () s1 ∧
      (∃ a a', c0.accts pkVictim = some a ∧ (commitTx c0 metasT [] s1).accts pkVictim = some a' ∧
        byteArrayReadU64 a.data 104 = 100000 ∧ byteArrayReadU64 a'.data 104 = 0) ∧
      (∃ a a', c0.accts pkPortfolio = some a ∧ (commitTx c0 metasT [] s1).accts pkPortfolio = some a' ∧
        byteArrayReadU64 a.data 104 = 0 ∧ byteArrayReadU64 a'.data 104 = 100000) ∧
      (∃ a a', c0.accts pkPortfolio = some a ∧ (commitTx c0 metasT [] s1).accts pkPortfolio = some a' ∧
        byteArrayReadU64 a.data 88 = 10000000 ∧ byteArrayReadU64 a'.data 88 = 9950000) := by
  obtain ⟨hFee, hFin, hL4, hL9, hV4, hV9, hC9⟩ := tail_facts
  obtain ⟨hw1, hw2, hw3⟩ := pre_words
  have hRun : handleVaultTakeoverLiquidate ACC_MEM_LO sT = .ok () post :=
    takeover_forward_flat (t := tArgs) (q1 := (lBuf, lInfos, lSeeds)) (pf := 0) pre_ok st1_ok sys1_ok hFee
      (by decide) hFin
  obtain ⟨a4, hA4, hR4⟩ := commit_word (j := 4) (k := pkVictim) 104 (by decide) rfl (by decide)
    (by decide +kernel) hL4 (by decide) no_wrap.1 hV4
  obtain ⟨a9, hA9, hR9⟩ := commit_word (j := 9) (k := pkPortfolio) 104 (by decide) rfl (by decide)
    (by decide +kernel) hL9 (by decide) no_wrap.2 hV9
  obtain ⟨b9, hB9, hS9⟩ := commit_word (j := 9) (k := pkPortfolio) 88 (by decide) rfl (by decide)
    (by decide +kernel) hL9 (by decide) (Nat.le_trans (by omega) no_wrap.2) hC9
  rw [sT_eq]
  exact ⟨post, hRun, ⟨vicAcct, a4, rfl, hA4, hw1, hR4⟩, ⟨pflAcct, a9, rfl, hA9, hw2, hR9⟩,
    ⟨pflAcct, b9, rfl, hB9, hw3, hS9⟩⟩

private theorem wit_bounds : AgaveTxBounds c0 metasT [] ixT := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [metasT, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def dexA : ChainAcct := mkAcct pkDex pkCore 1 (baOfPieces (dexP pkTv 10040000))
private def dexB : ChainAcct := mkAcct pkDex2 pkCore 1 (baOfPieces (dexP pkTv2 500))
private def tvA : ChainAcct := mkAcct pkTv splTokenProgId 1 (baOfPieces (tokP pkTv 10040000))
private def tvB : ChainAcct := mkAcct pkTv2 splTokenProgId 1 (baOfPieces (tokP pkTv2 500))
private def vaultA : ChainAcct := mkAcct pkVault pkPv 1 (baOfPieces (vaultP 0 0))
private theorem key_words :
    (dexOf dexA).vaultPda = pkTv ∧ (dexOf dexB).vaultPda = pkTv2 ∧ tvA.isInitSplTokenV1 ∧ tvB.isInitSplTokenV1 ∧
    tvB.splOwner = pkTv2 ∧ tvB.splDelegateOpt = 0 ∧ vaultA.data.size = PvOff.size.toNat ∧
    byteArrayReadU32 vaultA.data 0 = MAGIC_PVAULT := by
  unfold ChainAcct.isInitSplTokenV1
  decide +kernel

/-- **Every pre-state and static premise of `vault_takeover_linked_core_refines` holds on the fixture**, for
    the protected DEX `pkDex2`, in the order of the theorem's arguments. -/
theorem takeover_witness_premises :
    pkPv ≠ pkCore ∧ pkPv ≠ splTokenProgId ∧ pkCore ≠ splToken2022ProgId ∧
    AgaveTxBounds c0 metasT [] ixT ∧ WritablePresent c0 metasT ∧ SizesOk c0 metasT ∧
    metaKeyOrZero metasT 11 = pkCore ∧ SingleDexHasVaultSpl pkCore c0 pkDex2 ∧
    SingleDexHasVaultSpl pkCore c0 (metaKeyOrZero metasT 2) ∧
    ForeignVaultDistinct pkCore pkDex2 c0 (metaKeyOrZero metasT 2) ∧ DexVaultPdaOwned pkCore c0 pkDex2 ∧
    (∀ dA, c0.accts pkDex2 = some dA → IsDexAcct pkCore dA → (dexOf dA).vaultPda ≠ metaKeyOrZero metasT 10) ∧
    (∀ a, c0.accts (metaKeyOrZero metasT 2) = some a → IsDexAcct pkCore a →
      (dexOf a).vaultPda = metaKeyOrZero metasT 7) ∧
    (∀ a, c0.accts (metaKeyOrZero metasT 0) = some a →
      a.owner = pkPv ∧ a.data.size = PvOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVAULT) := by
  obtain ⟨kA, kB, iA, iB, oB, dB, vS, vM⟩ := key_words
  have hA : ∀ a, c0.accts pkDex = some a → a = dexA := fun a ha => Option.some.inj (ha.symm.trans rfl)
  have hB : ∀ a, c0.accts pkDex2 = some a → a = dexB := fun a ha => Option.some.inj (ha.symm.trans rfl)
  refine ⟨by decide, by decide, by decide, wit_bounds, ?_, ?_, rfl, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hk
    obtain ⟨hkey, hwr⟩ := Bool.and_eq_true_iff.mp hmk
    obtain rfl := beq_iff_eq.mp hkey
    simp only [metasT, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hwr (by decide)
  · intro m hm
    simp only [metasT, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro a ha _
    obtain rfl := hB a ha
    exact ⟨tvB, kB ▸ rfl, iB⟩
  · intro a ha _
    obtain rfl := hA a ha
    exact ⟨tvA, kA ▸ rfl, iA⟩
  · intro dA hdA _
    obtain rfl := hB dA hdA
    refine ⟨kB ▸ by decide, fun dF hdF _ => ?_⟩
    obtain rfl := hA dF hdF
    rw [kA, kB]
    exact ⟨by decide, by decide⟩
  · intro dA hdA _
    obtain rfl := hB dA hdA
    exact ⟨tvB, kB ▸ rfl, iB, oB.trans kB.symm, dB⟩
  · intro dA hdA _
    obtain rfl := hB dA hdA
    exact kB ▸ by decide
  · intro a ha _
    obtain rfl := hA a ha
    exact kA
  · intro a ha
    obtain rfl : a = vaultA := Option.some.inj (ha.symm.trans rfl)
    exact ⟨rfl, vS, vM⟩

/-- **The refinement theorem is inhabited** on the witness run, from the canonical abstraction of `c0`. -/
theorem takeover_witness_refines :
    ∃ s1 wMid w', handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeLinkedCoreTx pkCore c0 metasT [] ixT pkPv (linkedCoreClock pkCore c0)) = .ok () s1 ∧
      AbsRel pkCore (commitTx c0 metasT [] s1) w' ∧ AbstractCore21Step pkDex2 (abstractOf pkCore c0) wMid ∧
      (w' = wMid ∨ AbstractCore21Step pkDex2 wMid w') := by
  obtain ⟨s1, hRun, -⟩ := takeover_linked_run_witness
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := takeover_witness_premises
  obtain ⟨wMid, w', hR, hS1, hS2, -⟩ := vault_takeover_linked_core_refines (absRel_abstractOf pkCore c0) h4 h5 h6
    h1 h2 h3 h7 h8 h9 h10 h11 h12 h13 h14 hRun
  exact ⟨s1, wMid, w', hRun, hR, hS1, hS2⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitness."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitness
