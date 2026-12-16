import Percolator.Verify.AbstractExactVaultSpecAdminCpi
import Percolator.Verify.AbstractVaultAmmExit
import Percolator.Verify.AbstractShareLedgerVaultG

/-! # Exact Vault Spec, Admin Group: AMM Exit Request And Cancel (Issue #171)

Record-level exact specs of the compiled `handleRequestVaultAmmExit` (Op 7) and
`handleCancelVaultAmmExit` (Op 8). Neither handler stores into the vault account and neither
involves a receipt, so the pure model `ammExitVault` is the identity: the post-state vault record
equals the pre-state record, field for field, in the FINAL state after the matcher CPI.

The CPI is handled by `cpi_keeps` (no premise on the callee, no byte-frame premise): the vault is
not among the three accounts handed to the matcher, so under the layout premise `ExitGeom` no
vault byte is in a write window.

Out of scope: what the matcher CPI does to `ammCtx` (the exit cooldown words), to lamports, and to
any account other than the vault. `vaultPfl` and `vaultAuthPda` are passed read-only. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminExit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecAdminCpi
open Percolator.Verify.AbstractVaultAmmExit (Trigger trigger_iff_guard vault_amm_exit_trigger_iff)

/-- The five accounts of Op 7 / Op 8, in serialized order. -/
structure ExitAccs where
  vault : AccountView
  pfl : AccountView
  auth : AccountView
  matcher : AccountView
  amm : AccountView

/-- The handler's own parse and cursor walk produced `n`, `ix`, `progId` and the accounts `a`. -/
def ExitParsed (input : Ptr) (s : SvmState) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (a : ExitAccs) : Prop :=
  Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧ nextCursor a.vault s = .ok a.pfl s ∧
    nextCursor a.pfl s = .ok a.auth s ∧ nextCursor a.auth s = .ok a.matcher s ∧
    nextCursor a.matcher s = .ok a.amm s

/-- Pure model of Op 7 and Op 8 on the vault record: nothing is written. -/
def ammExitVault (v : VaultRec) : VaultRec := v

/-- Account binding both ops check against the pre-state vault record `v`. -/
structure ExitBound (s : SvmState) (a : ExitAccs) (progId : Ptr) (v : VaultRec) : Prop where
  owner : readPubkey s (ownerPtr a.vault) = readPubkey s progId
  size : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  magic : v.magic = MAGIC_PVAULT
  matcherKey : readPubkey s (keyPtr a.matcher) = v.allowedMatcherProg
  pflKey : readPubkey s (keyPtr a.pfl) = v.vaultPortfolio
  pflOwner : readPubkey s (ownerPtr a.pfl) = v.percProg
  pflSize : s.readU64 (a.pfl + ABI.accDataLenOffset) = PflOff.size
  pflMagic : s.readU32 (dataPtr a.pfl + PflOff.magic) = MAGIC_PORTFOLIO
  pflAuth : readPubkey s (dataPtr a.pfl + PflOff.owner) = readPubkey s (keyPtr a.auth)
  ammOwner : readPubkey s (ownerPtr a.amm) = v.allowedMatcherProg
  ammWritable : s.readU8 (a.amm + ABI.accIsWritableOffset) ≠ 0

/-- Op 7 guard on the pre-state record and the portfolio words `free`, `locked`, `im`: a live
    pending queue and the exact liquidity-shortfall trigger. -/
def RequestGuard (v : VaultRec) (free locked im : UInt64) : Prop :=
  0 < v.totalShares ∧ 0 < v.totalPendingShares ∧ v.totalPendingShares ≤ v.totalShares ∧
    free.toNat + locked.toNat < 2 ^ 64 ∧
    Trigger v.totalPendingShares.toNat v.totalShares.toNat free.toNat locked.toNat im.toNat

/-- Op 8 guard on the pre-state record: the pending queue is empty. -/
def CancelGuard (v : VaultRec) : Prop := v.totalPendingShares = 0

/-- Layout premise: the vault data span is valid account memory and lies apart from the three
    accounts handed to the matcher CPI. -/
structure ExitGeom (a : ExitAccs) (s : SvmState) : Prop where
  vspan : SpanValid (dataPtr a.vault) PvOff.size
  apart : ∀ v ∈ [a.amm, a.pfl, a.auth], Apart s (dataPtr a.vault) PvOff.size v

/-- The shared tail: a stack-only prefix `s → u` followed by the matcher CPI keeps the vault record. -/
theorem exit_cpi_keeps {a : ExitAccs} {s u t : SvmState} {vk : Ptr} {bump op : UInt8}
    (frame : SymFrame (fun _ => False) s u) (room : 337 ≤ u.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (G : ExitGeom a s)
    (cpi : cpiVaultAmmExit a.matcher a.amm a.pfl a.auth vk bump op u = .ok () t) :
    Kept s t (dataPtr a.vault) PvOff.size [] ∧
      VaultRec.read t (dataPtr a.vault) = ammExitVault (VaultRec.read s (dataPtr a.vault)) := by
  obtain ⟨_, _, wire, ok, _⟩ := AbstractShareLedgerVault.vault_amm_exit_wire room (Nat.le_trans frame.spLe hi)
    (fun v hv => AccWindow.of_inAccMem (G.apart v hv).window) cpi
  exact record_kept frame wire ok hi G.vspan G.apart

/-- **Op 7 exact spec.** A successful compiled `handleRequestVaultAmmExit` parsed the accounts `a`,
    passed `ExitBound` and `RequestGuard` on the pre-state record, and reached the named pre-CPI
    state `u` by a stack-only prefix, from which the matcher CPI run produced `t`. The record at `u`
    is the pre-state record given only a valid vault span. Under `ExitGeom` every byte of the vault
    data span, hence the whole vault record, is also unchanged in the final state `t`. -/
theorem handleRequestVaultAmmExit_exact {input : Ptr} {s t : SvmState} (room : 345 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : ExitAccs) (u : SvmState),
      ExitParsed input s n ix progId a ∧ 5 ≤ n.toNat ∧
      ExitBound s a progId (VaultRec.read s (dataPtr a.vault)) ∧
      RequestGuard (VaultRec.read s (dataPtr a.vault)) (s.readU64 (dataPtr a.pfl + PflOff.capital))
        (s.readU64 (dataPtr a.pfl + PflOff.totalLockedMm)) (s.readU64 (dataPtr a.pfl + PflOff.totalIm)) ∧
      SymFrame (fun _ => False) s u ∧
      cpiVaultAmmExit a.matcher a.amm a.pfl a.auth (keyPtr a.vault)
        (u.readU8 (dataPtr a.vault + PvOff.pdaBump)) 3 u = .ok () t ∧
      (SpanValid (dataPtr a.vault) PvOff.size →
        VaultRec.read u (dataPtr a.vault) = ammExitVault (VaultRec.read s (dataPtr a.vault))) ∧
      (ExitGeom a s → Kept s t (dataPtr a.vault) PvOff.size [] ∧
        VaultRec.read t (dataPtr a.vault) = ammExitVault (VaultRec.read s (dataPtr a.vault))) := by
  have room8 : 8 ≤ s.stackSp.toNat := by omega
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  have htot : (s.readU64 (dataPtr vaultPfl + PflOff.capital) +
      s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat =
      (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hadd
  rw [htot] at hmulDiv_2
  have low := hstack.1
  exact ⟨n, _, progId, ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx⟩, s₁,
    ⟨hparse, hcursor, hcursor_1, hcursor_2, hcursor_3⟩, UInt64.le_iff_toNat_le.mp hreq,
    ⟨hreq_6, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12, hreq_13, hreq_14, hreq_15, hreq_16⟩,
    ⟨hreq_17.1.1, hreq_17.1.2, hreq_17.2, hadd,
      (trigger_iff_guard hadd hmulDiv_2).mpr ((vault_amm_exit_trigger_iff _ _ _ _).mp hreq_18)⟩,
    hframe, run, fun valid => VaultRec.read_same
      (Kept.of_frame hframe valid (Nat.le_trans hi valid.1) fun _ _ h => h.elim),
    fun G => exit_cpi_keeps hframe (by omega) hi G run⟩

/-- **Op 8 exact spec.** A successful compiled `handleCancelVaultAmmExit` parsed the accounts `a`,
    passed `ExitBound` and `CancelGuard` (empty pending queue) on the pre-state record, and ran the
    matcher CPI from the entry state `s` itself (the pre-CPI state is `s`) to `t`. Under `ExitGeom`
    the whole vault record is unchanged in the final state `t`. -/
theorem handleCancelVaultAmmExit_exact {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : ExitAccs),
      ExitParsed input s n ix progId a ∧ 5 ≤ n.toNat ∧
      ExitBound s a progId (VaultRec.read s (dataPtr a.vault)) ∧
      CancelGuard (VaultRec.read s (dataPtr a.vault)) ∧
      cpiVaultAmmExit a.matcher a.amm a.pfl a.auth (keyPtr a.vault)
        (s.readU8 (dataPtr a.vault + PvOff.pdaBump)) 4 s = .ok () t ∧
      (ExitGeom a s → Kept s t (dataPtr a.vault) PvOff.size [] ∧
        VaultRec.read t (dataPtr a.vault) = ammExitVault (VaultRec.read s (dataPtr a.vault))) := by
  unfold handleCancelVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  exact ⟨n, _, progId, ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx⟩,
    ⟨hparse, hcursor, hcursor_1, hcursor_2, hcursor_3⟩, UInt64.le_iff_toNat_le.mp hreq,
    ⟨hreq_6, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, hreq_12, hreq_13, hreq_14, hreq_15, hreq_16⟩, hreq_17,
    run, fun G => exit_cpi_keeps (.refl _ _) room hi G run⟩

/-- Consumer corollary of Op 7: in the FINAL state the pending queue is still live and bounded by
    the unchanged share supply (the request does not move the share ledger). -/
theorem request_exit_ledger {input : Ptr} {s t : SvmState} (room : 345 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : ExitAccs),
      ExitParsed input s n ix progId a ∧ (ExitGeom a s →
        0 < t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) ∧
        t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) ≤ t.readU64 (dataPtr a.vault + PvOff.totalShares) ∧
        t.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares) ∧
        t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
          s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)) := by
  obtain ⟨n, ix, progId, a, _, parsed, _, _, ⟨_, live, le, _⟩, _, _, _, keeps⟩ :=
    handleRequestVaultAmmExit_exact room hi run
  refine ⟨n, ix, progId, a, parsed, fun G => ?_⟩
  have eq := (keeps G).2
  have shares : t.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares) :=
    congrArg VaultRec.totalShares eq
  have pending : t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
      s.readU64 (dataPtr a.vault + PvOff.totalPendingShares) := congrArg VaultRec.totalPendingShares eq
  exact ⟨pending ▸ live, pending ▸ shares ▸ le, shares, pending⟩

/-- Consumer corollary of Op 8: in the FINAL state the pending queue is empty and the share supply
    is the pre-state supply. This is the word-level `totalPendingShares = 0` gate of Issue #189,
    re-derived from the record spec and carried through the CPI. -/
theorem cancel_exit_ledger {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : ExitAccs),
      ExitParsed input s n ix progId a ∧
      s.readU64 (dataPtr a.vault + PvOff.totalPendingShares) = 0 ∧ (ExitGeom a s →
        t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) = 0 ∧
        t.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares)) := by
  obtain ⟨n, ix, progId, a, parsed, _, _, empty, _, keeps⟩ := handleCancelVaultAmmExit_exact room hi run
  refine ⟨n, ix, progId, a, parsed, empty, fun G => ?_⟩
  have eq := (keeps G).2
  exact ⟨(congrArg VaultRec.totalPendingShares eq).trans empty, congrArg VaultRec.totalShares eq⟩

end Percolator.Verify.AbstractExactVaultSpecAdminExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminExit."
