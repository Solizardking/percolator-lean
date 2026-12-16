import Percolator.Verify.AbstractVaultOpenCpi
import LeanSVM.Verify.Hygiene
/-! # Open-Portfolio Trail Payment Contract & Dispatcher Lifting (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenPay
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator.Verify.AbstractVaultOpenCore Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenCpi

/-- Data lengths and writable metas needed for the three payment/gate accounts. -/
structure TrailPaymentAccess (u : SvmState) (inv : CpiInvocation) : Prop where
  seven : 7 ≤ inv.infos.length
  writable : ∀ i (hi : i < inv.infos.length), i = 1 ∨ i = 3 ∨ i = 5 →
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true
  portfolio : PflOff.size.toNat ≤ (inv.infos[1]'(by omega)).dataLen.toNat
  destination : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (inv.infos[3]'(by omega)).dataLen.toNat
  vault : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (inv.infos[5]'(by omega)).dataLen.toNat

/-- Discharge the explicit 5×IM payment contract using marshaled Core read facts. -/
theorem core_op7_trail_payment5x {s : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64}
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (transport : ∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views →
      let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
      memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
      cpiPrivilegesValid u.mem inv = true →
      TrailCpiTransport u inv (vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) (accKey s a.percProg) ∧ TrailPaymentAccess u inv ∧
      ∀ cs, marshalCpiCalleeState (accKey s a.percProg) u.mem inv = some cs →
        OpenOp7CalleeFacts u inv amount { cs with slot := s.slot }) :
    CoreVaultWithdrawTrailPaymentContract5x s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts amount := by
  intro u tx wire bytes priv
  obtain ⟨geom, access, reads⟩ := transport u tx wire bytes priv
  obtain ⟨cs, marshal⟩ := geom.marshal_exists
  have facts := reads cs marshal
  obtain ⟨t, _, linked, lens, wb, increase, debit, credit, gate⟩ :=
    linked_core_op7_trail_exists_at_slot fallback geom marshal facts priv
  have idxOk (k : Nat) (hk : k < 7) : k < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok
      a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length :=
    Nat.lt_of_lt_of_le hk access.seven
  have rd3 := geom.initial_word marshal 3 (idxOk 3 (by decide)) SPL_TOKEN_AMOUNT_OFF access.destination
  have rd5 := geom.initial_word marshal 5 (idxOk 5 (by decide)) SPL_TOKEN_AMOUNT_OFF access.vault
  have rb3 := geom.committed_word (t := t) marshal 3 (idxOk 3 (by decide))
    (access.writable 3 (idxOk 3 (by decide)) (Or.inr (Or.inl rfl))) SPL_TOKEN_AMOUNT_OFF access.destination
  have rb5 := geom.committed_word (t := t) marshal 5 (idxOk 5 (by decide))
    (access.writable 5 (idxOk 5 (by decide)) (Or.inr (Or.inr rfl))) SPL_TOKEN_AMOUNT_OFF access.vault
  have rb1 (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    geom.committed_word (t := t) marshal 1 (idxOk 1 (by decide))
      (access.writable 1 (idxOk 1 (by decide)) (Or.inl rfl)) off (Nat.le_trans fit access.portfolio)
  have rIm := rb1 PflOff.totalIm (by decide)
  have rCap := rb1 PflOff.capital (by decide)
  have rLocked := rb1 PflOff.totalLockedMm (by decide)
  simp only [vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at rd3 rd5 rb3 rb5 rIm rCap rLocked
  refine ⟨commitCpiCalleeWritable u.mem _ t, lens, handler ▸ linked, fun _ => wb,
    by
      rw [increase, UInt64.add_zero]
      exact UInt64.le_refl _,
    by
      rw [increase, UInt64.add_zero]
      exact budget,
    rb3 ▸ credit.trans (congrArg (· + amount) rd3), rb5 ▸ debit.trans (congrArg (· - amount) rd5),
    rd3 ▸ facts.collateral.spl.credit, rd5 ▸ facts.collateral.spl.debit, ?_⟩
  unfold FiveImGateWords at gate ⊢
  rwa [rIm, rCap, rLocked]

/-- Caller read obligations for the real linked Core program. -/
def CoreOp7TrailReadFacts (s : SvmState) (a : Accs) (mkts : List AccountView) (amount : UInt64) : Prop :=
  ∃ fallback : VerifyCpiHandler,
    s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback ∧
    s.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    (∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views →
      let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
      memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
      cpiPrivilegesValid u.mem inv = true →
      TrailCpiTransport u inv (vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) (accKey s a.percProg) ∧ TrailPaymentAccess u inv ∧
      ∀ cs, marshalCpiCalleeState (accKey s a.percProg) u.mem inv = some cs →
        OpenOp7CalleeFacts u inv amount { cs with slot := s.slot })

/-- The read obligations must survive the vault prefix and its stack allocation. -/
def StableCoreOp7TrailReadFacts (s : SvmState) (a : Accs) (mkts : List AccountView)
    (amount : UInt64) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 → CoreOp7TrailReadFacts P a mkts amount

/-- Derive the caller-stable explicit 5×IM contract from real Core Op 7 read obligations. -/
theorem payContractTrail5x_of_core_op7 {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : StableCoreOp7TrailReadFacts s a mkts amount) :
    PayContractTrail5x a mkts amount s := by
  intro P frame plain stack
  obtain ⟨fallback, handler, budget, transport⟩ := h P frame plain stack
  exact core_op7_trail_payment5x fallback handler budget transport

/-- Derive the ordinary payment contract from the same compiled Core execution. -/
theorem payContractTrail_of_core_op7 {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : StableCoreOp7TrailReadFacts s a mkts amount) :
    PayContractTrail a mkts amount s :=
  (payContractTrail5x_of_core_op7 h).toPayContractTrail

/-- Lift a successful withdrawal handler to the production opcode-3 dispatcher. -/
theorem vault_dispatch_op3_of_handle {n : UInt64} {input : Ptr} {a : Accs}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s t : SvmState}
    (hdr : HdrN n input a ix progId s) (opcode : s.readU8 ix.ptr = 3)
    (run : PercolatorVault.handleWithdrawVault input s = .ok () t) :
    PercolatorVault.dispatch input s = .ok () t := by
  have len9 : ix.len ≥ 9 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdr.g0).2
  have len1 : ix.len ≥ 1 := UInt64.le_trans (by decide) len9
  unfold PercolatorVault.dispatch
  refine bind_step hdr.hp (bind_step (guard (decide_eq_true len1))
    (bind_step ((loadU8_ok_iff ix.ptr 0 3 s s).mpr
      ⟨by simpa only [UInt64.add_zero] using opcode.symm, rfl⟩) run))

end Percolator.Verify.AbstractVaultOpenPay

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenPay."
