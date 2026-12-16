import Percolator.Verify.AbstractExactVaultSpecAdminInitRecord
import Percolator.Verify.AbstractShareLedgerVaultG

/-! # Exact Vault Spec, Admin Group: Init Vault (Issue #171)

Record-level exact spec of the compiled `handleInitVault` (Op 0): in the FINAL state (after the
Core `InitPortfolio` CPI) the vault record is `initRecord`, the pure model `initVault` applied to
the instruction bytes and the five account keys read in the entry state. No receipt is involved.

The record equation is proved on the pre-CPI state by `init_fill_exact` and carried through the
CPI by `cpi_keeps` (no premise on the callee, no byte-frame premise): the vault is not among the
three accounts handed to Core, so under the layout premise `InitGeom` no vault byte is in a write
window.

Out of scope: what the Core CPI does to `dex` and `vaultPfl` (it creates the vault portfolio),
lamports, and the fee-token account, which the handler only reads. `InitGuard` restates the
argument and vault-account checks. The `dex`, fee-token and matcher-program checks and the
`mid > 0` check of each copied market word are not restated here. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminInit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecAdminCpi
open Percolator.Verify.AbstractExactVaultSpecAdminInitFill Percolator.Verify.AbstractExactVaultSpecAdminInitRecord
open Percolator.Verify.AbstractSameSlotPoolVaultInitSplit (initFill init_fill_frame)

/-- The eight accounts of Op 0, in serialized order. -/
structure InitAccs where
  vault : AccountView
  payer : AccountView
  dex : AccountView
  pfl : AccountView
  auth : AccountView
  fee : AccountView
  perc : AccountView
  matcher : AccountView

/-- The handler's own strict parse produced `ix`, `progId` and the accounts `a`. -/
def InitParsed (input : Ptr) (s : SvmState) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : InitAccs) : Prop :=
  Input.parseStrict8 input PErr.aliasedAccounts s =
    .ok (a.vault, a.payer, a.dex, a.pfl, a.auth, a.fee, a.perc, a.matcher, ix, progId) s

/-- The handler's own read of the optional trailing `withdrawDelaySlots` word produced `delay`. -/
def InitDelay (s : SvmState) (ix : LeanSVM.ByteSlice) (delay : UInt64) : Prop :=
  OracleAmmMatcher.ammOptIxU64 ix (28 + (s.readU8 (ix.ptr + 2)).toUInt64 * 8 + 8)
    (28 + (s.readU8 (ix.ptr + 2)).toUInt64 * 8) s = .ok delay s

/-- The record Op 0 writes: `initVault` of the instruction bytes and account keys in state `s`. -/
def initRecord (s : SvmState) (a : InitAccs) (ix : LeanSVM.ByteSlice) (delay : UInt64) : VaultRec :=
  initVault (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (readPubkey s (keyPtr a.perc))
    (readPubkey s (keyPtr a.dex)) (readPubkey s (keyPtr a.pfl)) (readPubkey s (keyPtr a.fee))
    (readPubkey s (keyPtr a.matcher)) (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12))
    (s.readU64 (ix.ptr + 20)) delay (ixWords s (ix.ptr + 28))

/-- Vault-account and argument checks of Op 0 on the entry state. `fresh` is the pre-state record
    being uninitialized. -/
structure InitGuard (s : SvmState) (a : InitAccs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (delay : UInt64) :
    Prop where
  signer : s.readU8 (a.vault + ABI.accIsSignerOffset) ≠ 0
  writable : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  owner : readPubkey s (ownerPtr a.vault) = readPubkey s progId
  size : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  fresh : (VaultRec.read s (dataPtr a.vault)).magic = 0
  countLo : (s.readU8 (ix.ptr + 2)).toUInt64 ≥ 1
  countHi : (s.readU8 (ix.ptr + 2)).toUInt64 ≤ MAX_LEGS
  lockup : s.readU64 (ix.ptr + 4) ≤ MAX_PV_LOCKUP
  minimum : s.readU64 (ix.ptr + 20) ≥ MIN_FIRST_PV_DEPOSIT
  cap : s.readU64 (ix.ptr + 12) = 0 ∨ s.readU64 (ix.ptr + 20) ≤ s.readU64 (ix.ptr + 12)
  delay : delay ≤ MAX_PV_WITHDRAW_DELAY

/-- Layout premise of the fill: the vault data span is valid account memory, and the five key
    sources and the 64 bytes of instruction market slots lie apart from it. -/
structure InitFillGeom (a : InitAccs) (ix : LeanSVM.ByteSlice) : Prop where
  vspan : SpanValid (dataPtr a.vault) PvOff.size
  keys : ∀ k ∈ [keyPtr a.perc, keyPtr a.dex, keyPtr a.pfl, keyPtr a.fee, keyPtr a.matcher],
    k.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (dataPtr a.vault) PvOff.size k 32
  words : (ix.ptr + 28).toNat + 64 ≤ 2 ^ 64 ∧ spansDisjoint (dataPtr a.vault) PvOff.size (ix.ptr + 28) 64

/-- Layout premise of the whole handler: the fill layout, and the vault data span lies apart from
    the three accounts handed to the Core CPI. -/
structure InitGeom (a : InitAccs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  fill : InitFillGeom a ix
  apart : ∀ v ∈ [a.dex, a.pfl, a.auth], Apart s (dataPtr a.vault) PvOff.size v

/-- The handler's own fill kernel ran from the entry state `s` to the pre-CPI state `u`, and its
    own Core `InitPortfolio` CPI ran from `u` to the final state `t`. -/
def InitRuns (s u t : SvmState) (a : InitAccs) (ix : LeanSVM.ByteSlice) (delay : UInt64) : Prop :=
  initFill a.vault a.dex a.pfl a.fee a.perc a.matcher (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
      (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) s =
    .ok () u ∧
  cpiInitPvPortfolio a.perc a.dex a.pfl a.auth (keyPtr a.vault) (s.readU8 (ix.ptr + 1)) u = .ok () t

/-- `Apart` moves along any step that writes only inside the span itself. -/
theorem apart_of_out {s u : SvmState} {p len : Ptr} {a : AccountView} (A : Apart s p len a)
    (out : ∀ x, ¬ inSpan p len x → u.mem x = s.mem x) : Apart u p len a := by
  obtain ⟨window, limit, side⟩ := A
  have data := (AccWindow.field_addrs window).2.2.2
  have nw := window.2
  have addr : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
    u64_add_toNat_noWrap (by
      change a.toNat + 80 < 2 ^ 64
      omega)
  have same : u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => out x fun hin => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hx hin
      omega
  exact ⟨window, same ▸ limit, same ▸ side⟩

/-- **Op 0 exact spec.** A successful compiled `handleInitVault` parsed the accounts `a`, read
    `delay`, passed `InitGuard`, and ran its fill to the named pre-CPI state `u` and its CPI from `u`
    to `t` (`InitRuns`). Under the fill layout alone the record at `u` is `initRecord` and no byte
    outside the vault span moved. Under `InitGeom` the record in the final state `t` is `initRecord`
    too: every field is determined by the entry state. -/
theorem handleInitVault_exact {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleInitVault input s = .ok () t) :
    ∃ (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : InitAccs) (delay : UInt64) (u : SvmState),
      InitParsed input s ix progId a ∧ InitDelay s ix delay ∧ InitGuard s a ix progId delay ∧
      InitRuns s u t a ix delay ∧
      (InitFillGeom a ix → VaultRec.read u (dataPtr a.vault) = initRecord s a ix delay ∧
        ∀ x, ¬ inSpan (dataPtr a.vault) PvOff.size x → u.mem x = s.mem x) ∧
      (InitGeom a ix s → VaultRec.read t (dataPtr a.vault) = initRecord s a ix delay) := by
  unfold handleInitVault at run
  svm_symexec run
  obtain ⟨delay, read, run⟩ := (do_bind_pure_ok_iff (by
    unfold OracleAmmMatcher.ammOptIxU64
    exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _) :
      PureM (OracleAmmMatcher.ammOptIxU64 ix _ _)) ..).mp run
  unfold checkSplTokenOwnerPtr at run
  svm_peel_ext_all run
  have joined : (initFill vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg
      (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU64 (ix.ptr + 4))
      (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) >>= fun _ =>
        cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda vault.keyPtr
          (s.readU8 (ix.ptr + 1))) s = .ok () t := by
    simpa only [initFill, bind_assoc] using run
  obtain ⟨⟨⟩, u, fill, cpi⟩ := (bind_ok_iff ..).mp joined
  refine ⟨ix, progId, ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg⟩,
    delay, u, hparse, read, ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6.1.1, hreq_6.1.2, hreq_7.1.1,
      hreq_7.1.2, hreq_7.2, ‹delay ≤ MAX_PV_WITHDRAW_DELAY›⟩, ⟨fill, cpi⟩,
    fun F => init_fill_exact F.vspan hreq_6.1.2 F.keys F.words fill, fun ⟨F, far⟩ => ?_⟩
  obtain ⟨filled, out⟩ := init_fill_exact F.vspan hreq_6.1.2 F.keys F.words fill
  have stack := (init_fill_frame F.vspan hreq_6.1.2 fill).2.1
  have apart : ∀ v ∈ [dex, vaultPfl, vaultAuthPda], Apart u (dataPtr vault) PvOff.size v :=
    fun v hv => apart_of_out (far v hv) out
  obtain ⟨_, _, wire, ok, _⟩ := AbstractShareLedgerVault.vault_init_wire (stack ▸ room) (stack ▸ hi)
    (fun v hv => AccWindow.of_inAccMem (apart v hv).window) cpi
  have kept := cpi_keeps wire ok (stack ▸ hi) F.vspan apart
  exact (VaultRec.read_same kept).trans filled

/-- Consumer corollary: a successful `InitVault` leaves, in the FINAL state, an initialized vault
    with an empty share ledger that names the passed portfolio and matcher program. -/
theorem init_vault_fresh_ledger {input : Ptr} {s t : SvmState} (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : handleInitVault input s = .ok () t) :
    ∃ (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : InitAccs) (delay : UInt64),
      InitParsed input s ix progId a ∧ InitDelay s ix delay ∧ (InitGeom a ix s →
        t.readU32 (dataPtr a.vault + PvOff.magic) = MAGIC_PVAULT ∧
        t.readU64 (dataPtr a.vault + PvOff.totalShares) = 0 ∧
        t.readU64 (dataPtr a.vault + PvOff.totalPendingShares) = 0 ∧
        t.readU64 (dataPtr a.vault + PvOff.totalDeposited) = 0 ∧
        t.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) = delay ∧
        readPubkey t (dataPtr a.vault + PvOff.vaultPortfolio) = readPubkey s (keyPtr a.pfl) ∧
        readPubkey t (dataPtr a.vault + PvOff.allowedMatcherProg) = readPubkey s (keyPtr a.matcher)) := by
  obtain ⟨ix, progId, a, delay, _, parsed, read, _, _, _, exact⟩ := handleInitVault_exact room hi run
  refine ⟨ix, progId, a, delay, parsed, read, fun G => ?_⟩
  have eq := exact G
  exact ⟨congrArg VaultRec.magic eq, congrArg VaultRec.totalShares eq, congrArg VaultRec.totalPendingShares eq,
    congrArg VaultRec.totalDeposited eq, congrArg VaultRec.withdrawDelaySlots eq,
    congrArg VaultRec.vaultPortfolio eq, congrArg VaultRec.allowedMatcherProg eq⟩

end Percolator.Verify.AbstractExactVaultSpecAdminInit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminInit."
