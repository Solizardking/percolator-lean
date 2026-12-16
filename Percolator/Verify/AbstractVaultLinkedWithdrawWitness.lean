import Percolator.Verify.AbstractVaultLinkedWithdrawWitStep
import Percolator.Verify.AbstractVaultLinkedWithdrawWitShape
import Percolator.Verify.AbstractCompShares
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

/-!
Non-vacuity of the compiled CPI-backed `PercolatorVault` Op 3 step (Issue #176).

`withdraw_linked_run_witness`: on the fixture chain `cw` (slot 150, flat vault, 2000 shares) the compiled
`handleWithdrawVault` on `serializeLinkedCoreTx` under the clock-carrying callee `linkedCoreClock percKey cw`
succeeds and commits the closed chain `cw1`. Its PDA-signed linked CPI runs the real compiled `Core.dispatch`
with the caller's Clock (Core Op 7 with the nested PDA-signed SPL `TransferChecked`), and the exit gate runs
on the post-CPI memory. `withdraw_witness_premises` discharges every pre-state premise of
`AbstractVaultLinkedWithdraw.vault_withdraw_linked_core_refines` on that fixture (eleven accounts, burn 500 of
2000 receipt shares). `withdraw_witness_moves`: the vault supply word goes from 2000 to 1500 shares and the
Core DEX vault balance from 2000 to 1500, so the step is not the identity on either component.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractVaultDepositPre (vaultPieces tokPieces mintPieces vaultKey recKey depositorKey
  tokenKey dexKey pflKey mintKey percKey vaultProgId)
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultLinkedWithdrawFixture Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi
open Percolator.Verify.AbstractVaultLinkedWithdrawWitStep Percolator.Verify.AbstractVaultLinkedWithdrawWitShape

/-- The committed chain of the witness withdrawal. -/
def cw1 : Chain :=
  chainW (vaultPieces 1500 2000) recPost (tokPieces depositorKey 500) (dexP 1500 1500) (pflP 1500)
    (tokPieces dvKey 1500)

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem postRead64 {s : SvmState} (h : s.mem = postMemW) (p v : Ptr)
    (hv : ({ mem := postMemW } : SvmState).readU64 p = v) : s.readU64 p = v := by
  rw [← hv]
  simp only [SvmState.readU64, SvmState.readU32, h]

private theorem post_words :
    ({ mem := postMemW } : SvmState).readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.totalIm) = 0 ∧
    ({ mem := postMemW } : SvmState).readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.capital) = 1500 ∧
    ({ mem := postMemW } : SvmState).readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.totalLockedMm) = 0 := by
  decide +kernel

private theorem gate_ok {s : SvmState}
    (h1 : s.readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.totalIm) = 0)
    (h2 : s.readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.capital) = 1500)
    (h3 : s.readU64 (AccountView.dataPtr accsW.vaultPfl + PflOff.totalLockedMm) = 0) :
    hwGate accsW 500 s = .ok () s := by
  unfold hwGate pvRequireExitGate
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, h1, h2, h3, checkedAdd64, SolanaM.require, Pure.pure,
    SolanaM.pure]
  rfl

private theorem commit_ok :
    commitCheck cw metasW sgW postMemW cw1 [vaultKey, recKey, depositorKey, tokenKey, dexKey, pflKey, dvKey] =
      true := by
  decide +kernel

private theorem commit_clean (k : Pubkey) (h : metaIsWritable metasW k = false) : cw.accts k = cw1.accts k := by
  have hk : ∀ w ∈ [vaultKey, recKey, depositorKey, tokenKey, dexKey, pflKey, dvKey], (w == k) = false :=
    fun w hw => beq_false_of_ne fun heq => by
      have hWr := List.any_eq_true.mpr (List.any_eq_true.mp (List.all_eq_true.mp
        (by decide : [vaultKey, recKey, depositorKey, tokenKey, dexKey, pflKey, dvKey].all
          (metaIsWritable metasW) = true) w hw))
      exact Bool.false_ne_true (h ▸ heq ▸ hWr)
  simp only [cw, cw1, chainW, mkChain_accts, mkAcct, List.find?_cons]
  rw [hk vaultKey (by simp), hk recKey (by simp), hk depositorKey (by simp), hk tokenKey (by simp),
    hk dexKey (by simp), hk pflKey (by simp), hk dvKey (by simp)]

/-- **End-to-end linked-CPI commit witness** from the canonical linked entry state. -/
theorem withdraw_linked_run_witness :
    ∃ s1, handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx percKey cw metasW sgW ixW vaultProgId (linkedCoreClock percKey cw)) = .ok () s1 ∧
      commitTx cw metasW sgW s1 = cw1 := by
  have hS : serializeLinkedCoreTx percKey cw metasW sgW ixW vaultProgId (linkedCoreClock percKey cw) = sw := sw_eq
  rw [hS]
  refine linked_cpi_commit (dirty := [vaultKey, recKey, depositorKey, tokenKey, dexKey, pflKey, dvKey])
    cpiW_bundle ?_ ?_ commit_clean
  · intro sCpi hSys
    obtain ⟨sC, hSys', hMem, -⟩ := cpiW_bundle.invoke
    obtain rfl : sCpi = sC := (SvmStep.ok.inj (hSys.symm.trans hSys')).2
    have hPM : sCpi.mem = postMemW := by
      rw [hMem]
      unfold postMemW sPreN cuN
      rw [over_eq sPreW_regions, over_eq coreW_regions]
    obtain ⟨w1, w2, w3⟩ := post_words
    refine ⟨sCpi, ?_, rfl⟩
    rw [handle_eq_sys, bind_at hSys]
    exact gate_ok (postRead64 hPM _ _ w1) (postRead64 hPM _ _ w2) (postRead64 hPM _ _ w3)
  · have hC := commit_ok
    unfold postMemW sPreN cuN at hC
    rwa [over_eq sPreW_regions, over_eq coreW_regions] at hC

private theorem wit_bounds : AgaveTxBounds cw metasW sgW ixW := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [metasW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def dexPre : ChainAcct := mkAcct dexKey percKey 1 (baOfPieces (dexP 2000 2000))
private def dexPost : ChainAcct := mkAcct dexKey percKey 1 (baOfPieces (dexP 1500 1500))
private def vaultPre : ChainAcct := mkAcct vaultKey vaultProgId 1 (baOfPieces (vaultPieces 2000 2000))
private def vaultPost : ChainAcct := mkAcct vaultKey vaultProgId 1 (baOfPieces (vaultPieces 1500 2000))

private theorem wit_words :
    (dexOf dexPre).vaultBalance = 2000 ∧ (dexOf dexPost).vaultBalance = 1500 ∧
    shareWord vaultPre PvOff.totalShares = 2000 ∧ shareWord vaultPost PvOff.totalShares = 1500 ∧
    (dexOf dexPre).vaultPda = dvKey := by decide +kernel

/-- **Every pre-state premise of `vault_withdraw_linked_core_refines` holds on the fixture.** -/
theorem withdraw_witness_premises :
    AgaveTxBounds cw metasW sgW ixW ∧ vaultProgId ≠ percKey ∧ vaultProgId ≠ splTokenProgId ∧
    percKey ≠ splToken2022ProgId ∧ metasW.length = 11 ∧
    byteArrayReadU64 ixW 1 ≠
      byteArrayReadU64 (cw.acctOrEmpty (metaKeyOrZero metasW 1)).data PvRecOff.shares.toNat ∧
    metaKeyOrZero metasW 10 = percKey ∧ SingleDexHasVaultSpl percKey cw (metaKeyOrZero metasW 4) := by
  refine ⟨wit_bounds, by decide, by decide, by decide, rfl, by decide +kernel, by decide, ?_⟩
  intro a ha _
  have hA : cw.accts dexKey = some dexPre := rfl
  obtain rfl := Option.some.inj (ha.symm.trans hA)
  refine ⟨mkAcct dvKey splTokenProgId 1 (baOfPieces (tokPieces dvKey 2000)), ?_, rfl,
    by decide +kernel, by decide +kernel⟩
  rw [wit_words.2.2.2.2]
  rfl

/-- **The step moves state on both components**: the vault supply word goes from 2000 to 1500 shares and the
    Core DEX vault balance from 2000 to 1500. -/
theorem withdraw_witness_moves :
    (∃ a a', cw.accts vaultKey = some a ∧ cw1.accts vaultKey = some a' ∧
      shareWord a PvOff.totalShares = 2000 ∧ shareWord a' PvOff.totalShares = 1500) ∧
    (∃ d d', cw.accts dexKey = some d ∧ cw1.accts dexKey = some d' ∧
      (dexOf d).vaultBalance = 2000 ∧ (dexOf d').vaultBalance = 1500) :=
  let ⟨hB0, hB1, hS0, hS1, _⟩ := wit_words
  ⟨⟨vaultPre, vaultPost, rfl, rfl, hS0, hS1⟩, ⟨dexPre, dexPost, rfl, rfl, hB0, hB1⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawWitness."
end Percolator.Verify.AbstractVaultLinkedWithdrawWitness
