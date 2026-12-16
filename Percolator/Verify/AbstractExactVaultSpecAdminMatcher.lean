import Percolator.Verify.AbstractExactVaultSpecAdminCpi
import Percolator.Verify.AbstractSameSlotPoolVaultCpi
import Percolator.Verify.AbstractVaultLpVaultGates

/-! # Exact Vault Spec, Admin Group: Set Vault Matcher (Issue #171)

Record-level exact spec of the compiled `handleSetVaultMatcher` (Op 1). The handler stores nothing
into the vault account and involves no receipt, so the pure model `setMatcherVault` is the
identity: the vault record in the FINAL state (after the Core `SetPortfolioMatcher` CPI) equals the
pre-state record, field for field.

The CPI is handled by `cpi_keeps` (no premise on the callee, no byte-frame premise): the vault is
not among the three accounts handed to Core, so under the layout premise `MatcherGeom` no vault
byte is in a write window.

Out of scope: the one write this instruction exists for, Core binding `matcherCtx` inside the
vault PORTFOLIO account (`vaultPfl`), plus any lamport movement. `vaultAuthPda` and `mc` are passed
read-only. `MatcherBound` exports the checks of the existing gate theorem. The handler's remaining
checks (Core program key, market subset, custom-feed ban, spread bounds) are not restated here. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecAdminCpi
open Percolator.Verify.AbstractSameSlotPoolVaultCpi (matcher_split matcherCpi)
open Percolator.Verify.AbstractVaultLpVaultGates (setVaultMatcher_compiled_one_shot_gates)

/-- The six accounts of Op 1, in serialized order. -/
structure MatcherAccs where
  vault : AccountView
  payer : AccountView
  pfl : AccountView
  auth : AccountView
  perc : AccountView
  mc : AccountView

/-- The handler's own parse and cursor walk produced `n`, `ix`, `progId` and the accounts `a`. -/
def MatcherParsed (input : Ptr) (s : SvmState) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (a : MatcherAccs) : Prop :=
  Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧ nextCursor a.vault s = .ok a.payer s ∧
    nextCursor a.payer s = .ok a.pfl s ∧ nextCursor a.pfl s = .ok a.auth s ∧
    nextCursor a.auth s = .ok a.perc s ∧ nextCursor a.perc s = .ok a.mc s

/-- Pure model of Op 1 on the vault record: nothing is written. -/
def setMatcherVault (v : VaultRec) : VaultRec := v

/-- Checks of Op 1 against the pre-state vault record `v`: vault signature, one-shot binding
    (`vaultPfl.matcherCtx` is zero) and the matcher context pinned to this vault's configuration. -/
structure MatcherBound (s : SvmState) (a : MatcherAccs) (v : VaultRec) : Prop where
  signer : s.readU8 (a.vault + ABI.accIsSignerOffset) ≠ 0
  magic : v.magic = MAGIC_PVAULT
  pflKey : readPubkey s (keyPtr a.pfl) = v.vaultPortfolio
  pflOwner : accOwner s a.pfl = accKey s a.perc
  oneShot : readPubkey s (dataPtr a.pfl + PflOff.matcherCtx) = Pubkey.zero
  mcOwner : readPubkey s (ownerPtr a.mc) = v.allowedMatcherProg
  mcSize : s.readU64 (a.mc + ABI.accDataLenOffset) = AmmOff.size
  mcMagic : s.readU32 (dataPtr a.mc + 0) = MAGIC_MRET
  mcProg : readPubkey s (dataPtr a.mc + AmmOff.percolatorProg) = v.percProg
  mcDex : readPubkey s (dataPtr a.mc + AmmOff.dex) = v.dex
  mcLp : readPubkey s (dataPtr a.mc + AmmOff.lpPfl) = v.vaultPortfolio

/-- Layout premise: the vault data span is valid account memory and lies apart from the three
    accounts handed to the Core CPI. -/
structure MatcherGeom (a : MatcherAccs) (s : SvmState) : Prop where
  vspan : SpanValid (dataPtr a.vault) PvOff.size
  apart : ∀ v ∈ [a.pfl, a.auth, a.mc], Apart s (dataPtr a.vault) PvOff.size v

/-- The Core `SetPortfolioMatcher` CPI keeps the vault record. -/
theorem matcher_cpi_keeps {a : MatcherAccs} {s t : SvmState} {vk : Ptr} {bump : UInt8}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (G : MatcherGeom a s)
    (cpi : matcherCpi a.perc a.pfl a.auth a.mc vk bump s = .ok () t) :
    Kept s t (dataPtr a.vault) PvOff.size [] ∧
      VaultRec.read t (dataPtr a.vault) = setMatcherVault (VaultRec.read s (dataPtr a.vault)) := by
  obtain ⟨_, _, wire, ok, _⟩ := AbstractShareLedgerVault.vault_matcher_wire room hi
    (fun v hv => AccWindow.of_inAccMem (G.apart v hv).window) cpi
  exact record_kept (.refl _ _) wire ok hi G.vspan G.apart

/-- **Op 1 exact spec.** A successful compiled `handleSetVaultMatcher` parsed the accounts `a`,
    passed `MatcherBound` on the pre-state record, and ran the Core CPI (`matcherCpi`, the handler's
    own tail) from the entry state `s` itself (the pre-CPI state is `s`) to `t`. Under `MatcherGeom`
    every byte of the vault data span, hence the whole vault record, is unchanged in the final
    state `t`. -/
theorem handleSetVaultMatcher_exact {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : MatcherAccs),
      MatcherParsed input s n ix progId a ∧ 6 ≤ n.toNat ∧
      MatcherBound s a (VaultRec.read s (dataPtr a.vault)) ∧
      matcherCpi a.perc a.pfl a.auth a.mc (keyPtr a.vault) (s.readU8 (dataPtr a.vault + PvOff.pdaBump)) s =
        .ok () t ∧
      (MatcherGeom a s → Kept s t (dataPtr a.vault) PvOff.size [] ∧
        VaultRec.read t (dataPtr a.vault) = setMatcherVault (VaultRec.read s (dataPtr a.vault))) := by
  obtain ⟨n, v, payer, pfl, auth, perc, mc, ix, pid, parse, c1, c2, c3, c4, c5, count, _, owned, cpi⟩ :=
    matcher_split run
  obtain ⟨_, _, _, _, _, _, _, _, _, parse', _, d1, d2, d3, d4, d5, signer, magic, pflKey, oneShot, mcOwner,
    mcSize, mcMagic, mcProg, mcDex, mcLp⟩ := setVaultMatcher_compiled_one_shot_gates run
  cases parse.symm.trans parse'
  cases c1.symm.trans d1
  cases c2.symm.trans d2
  cases c3.symm.trans d3
  cases c4.symm.trans d4
  cases c5.symm.trans d5
  exact ⟨n, ix, pid, ⟨v, payer, pfl, auth, perc, mc⟩, ⟨parse, c1, c2, c3, c4, c5⟩, count,
    ⟨signer, magic, pflKey, owned, oneShot, mcOwner, mcSize, mcMagic, mcProg, mcDex, mcLp⟩,
    cpi, fun G => matcher_cpi_keeps room hi G cpi⟩

/-- Consumer corollary: in the FINAL state the vault record still names the bound portfolio and
    still allows the program that owns the bound matcher context, and its share ledger did not move. -/
theorem set_matcher_binding {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : MatcherAccs),
      MatcherParsed input s n ix progId a ∧ (MatcherGeom a s →
        (VaultRec.read t (dataPtr a.vault)).vaultPortfolio = readPubkey s (keyPtr a.pfl) ∧
        (VaultRec.read t (dataPtr a.vault)).allowedMatcherProg = readPubkey s (ownerPtr a.mc) ∧
        t.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares) ∧
        t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
          s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)) := by
  obtain ⟨n, ix, progId, a, parsed, _, bound, _, keeps⟩ := handleSetVaultMatcher_exact room hi run
  refine ⟨n, ix, progId, a, parsed, fun G => ?_⟩
  have eq := (keeps G).2
  exact ⟨(congrArg VaultRec.vaultPortfolio eq).trans bound.pflKey.symm,
    (congrArg VaultRec.allowedMatcherProg eq).trans bound.mcOwner.symm,
    congrArg VaultRec.totalShares eq, congrArg VaultRec.totalPendingShares eq⟩

end Percolator.Verify.AbstractExactVaultSpecAdminMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminMatcher."
