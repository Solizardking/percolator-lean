import Percolator.Verify.AbstractVaultDepositNoDilution
import Percolator.Verify.AbstractVaultWithdrawFullM
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.WitnessAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathAuto

/-! Constructive Core collateral deposit execution, linked CPI lifts, and NAV reader reassembly.
Instantiating the complete open-spot dispatch theorem remains outstanding, so this does not yet close issue #108. -/

namespace Percolator.Verify.AbstractVaultDeposit
private theorem collateral_credit_tail_exists {s : SvmState} {dex pfl : AccountView} {amount : UInt64}
    (dexValid : SpanValid dex.dataPtr Dex.size) (pflValid : SpanValid pfl.dataPtr PflOff.size)
    (disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size)
    (vaultRoom : (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff)).toNat + amount.toNat < 2 ^ 64)
    (totalRoom : (s.readU64 (dex.dataPtr + Dex.totalCapitalOff)).toNat + amount.toNat < 2 ^ 64)
    (capitalRoom : (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat < 2 ^ 64) :
    ∃ t, (do
      let _ ← Dex.add_vaultBalance dex.dataPtr amount
      let _ ← Dex.add_totalCapital dex.dataPtr amount
      let _ ← PortfolioHeader.add_capital pfl.dataPtr amount
      pure ()) s = .ok () t := by
  have vb := dexValid.field_noWrap (off := Dex.vaultBalanceOff) (w := 8) (by decide)
  have tc := dexValid.field_noWrap (off := Dex.totalCapitalOff) (w := 8) (by decide)
  have cp := pflValid.field_noWrap (off := PflOff.capital) (w := 8) (by decide)
  have vt : spansDisjoint (dex.dataPtr + Dex.vaultBalanceOff) 8 (dex.dataPtr + Dex.totalCapitalOff) 8 :=
    Or.inl (vb.1 ▸ tc.1 ▸ Nat.le_refl _)
  have dexCap : spansDisjoint dex.dataPtr Dex.size (pfl.dataPtr + PflOff.capital) 8 :=
    spansDisjoint_symm (spansDisjoint_sub_left pflValid (by decide) (spansDisjoint_symm disj))
  let t1 := s.writeU64 (dex.dataPtr + Dex.vaultBalanceOff) (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff) + amount)
  let t2 := t1.writeU64 (dex.dataPtr + Dex.totalCapitalOff) (t1.readU64 (dex.dataPtr + Dex.totalCapitalOff) + amount)
  have r2 : t2.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) :=
    (readU64_writeU64_disjoint_span _ _ _ _ tc.2.1 cp.2.1 (spansDisjoint_sub_left dexValid (by decide) dexCap)).trans
      (readU64_writeU64_disjoint_span _ _ _ _ vb.2.1 cp.2.1 (spansDisjoint_sub_left dexValid (by decide) dexCap))
  have h1 := fwd_addU64AtErr dex.dataPtr Dex.vaultBalanceOff amount Err.arithmeticOverflow s vaultRoom vb.2.1
  have h2 := fwd_addU64AtErr dex.dataPtr Dex.totalCapitalOff amount Err.arithmeticOverflow t1
    (by rwa [readU64_writeU64_disjoint_span _ _ _ _ vb.2.1 tc.2.1 vt]) tc.2.1
  have h3 := fwd_addU64AtErr pfl.dataPtr PflOff.capital amount Err.arithmeticOverflow t2 (by rwa [r2]) cp.2.1
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital
  rw [bind_at h1.run, bind_at h2.run, bind_at h3.run]
  exact ⟨_, rfl⟩
/-- Validation, SPL transfer, and non-overflow conditions for constructive Core deposit execution. -/
structure CoreCollateralSuccessInputs {s : SvmState} (I : CoreDepositInputs s) : Prop where
  len : I.ix.len ≥ 9
  signer : s.readU8 (I.owner + ABI.accIsSignerOffset) ≠ 0
  wd : s.readU8 (I.dex + ABI.accIsWritableOffset) ≠ 0
  wp : s.readU8 (I.pfl + ABI.accIsWritableOffset) ≠ 0
  ownedDex : checkOwnedMagic I.dex I.pid Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s
  ownedPfl : checkOwnedMagic I.pfl I.pid (PortfolioHeader.size + MAX_LEGS * Leg.size) MAGIC_PORTFOLIO
    PErr.invalidMagic s = .ok () s
  dexKey : requireKeyEq I.dex.keyPtr (PortfolioHeader.ptr_dex I.pfl.dataPtr) PErr.dexMismatch s = .ok () s
  vaultMint : Core.Kernels.checkDexVaultAndMint I.dex.dataPtr I.mint I.vault I.tokProg s = .ok () s
  positive : s.readU64 (I.ix.ptr + 1) > 0
  distinct : requireKeyNe I.token.keyPtr I.vault.keyPtr PErr.aliasedAccounts s = .ok () s
  transfer : TransferInputs s I.tokProg I.token I.mint I.vault I.owner (s.readU64 (I.ix.ptr + 1))
    (s.readU8 (I.dex.dataPtr + Dex.decimalsOff))
  transferRoom : MathSpecs.StackRoom s 377
  callerSigner : SplTokenSpecs.accCallerSigner s I.owner = true
  dexAvoid : WireAuto.CpiBufAuto.Avoids I.dex.dataPtr Dex.size (transferBalanceWrites I.token I.vault)
  vaultRoom : (s.readU64 (I.dex.dataPtr + Dex.vaultBalanceOff)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64
  totalRoom : (s.readU64 (I.dex.dataPtr + Dex.totalCapitalOff)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64
  capitalRoom : (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat < 2 ^ 64
/-- Construct the real collateral handler run using the existing SPL transfer success certificate. -/
theorem core_collateral_handler_exists {s : SvmState} (I : CoreDepositInputs s)
    (H : CoreCollateralSuccessInputs I) : ∃ t, Core.VaultOps.handleDepositCollateral ACC_MEM_LO s = .ok () t := by
  rcases H with ⟨len, signer, wd, wp, ownedDex, ownedPfl, dexKey, vaultMint, positive, distinct,
    transfer, transferRoom, callerSigner, dexAvoid, vaultRoom, totalRoom, capitalRoom⟩
  obtain ⟨⟨⟩, t, exec, balances⟩ := tokenTransferChecked_succeeds transfer transferRoom callerSigner
  have dexKeep {off : Ptr} (fit : off.toNat + 8 ≤ Dex.size.toNat) :
      t.readU64 (I.dex.dataPtr + off) = s.readU64 (I.dex.dataPtr + off) :=
    exec.mem.readU64_outside I.dexValid fit (fun x hx => dexAvoid x (I.dexValid.inSpan_sub fit hx))
  have capRead : t.readU64 (I.pfl.dataPtr + PflOff.capital) = s.readU64 (I.pfl.dataPtr + PflOff.capital) :=
    exec.mem.readU64_outside I.valid (by decide) fun x hx dirty => I.avoid x (I.valid.inSpan_sub (by decide) hx)
      (dirty.elim (fun a => Or.inr (Or.inl ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.add_le_add_left (by decide) _)⟩))
        fun dst => Or.inr (Or.inr (Or.inl dst)))
  have rs : (AccountView.requireSigner I.owner) s = .ok () s := by svm_fwd_run
  have rw1 : (AccountView.requireWritable I.dex) s = .ok () s := by svm_fwd_run
  have rw2 : (AccountView.requireWritable I.pfl) s = .ok () s := by svm_fwd_run
  unfold Core.VaultOps.handleDepositCollateral
  rw [bind_at I.unpack]
  dsimp only
  rw [bind_at (require_succeeds _ _ s (by simpa only [decide_eq_true_eq] using len)), bind_at rs, bind_at rw1,
    bind_at rw2, bind_at ownedDex, bind_at ownedPfl, bind_at dexKey, bind_at vaultMint, bind_at distinct,
    bind_at (show loadU64 I.ix.ptr 1 s = .ok (s.readU64 (I.ix.ptr + 1)) s from rfl),
    bind_at (require_succeeds _ _ s (by simpa only [decide_eq_true_eq] using positive)),
    bind_at (show Dex.get_decimals I.dex.dataPtr s = .ok (s.readU8 (I.dex.dataPtr + Dex.decimalsOff)) s from rfl),
    bind_at exec.run]
  exact collateral_credit_tail_exists I.dexValid I.valid I.disj
    (by rwa [dexKeep (off := Dex.vaultBalanceOff) (by decide)])
    (by rwa [dexKeep (off := Dex.totalCapitalOff) (by decide)]) (by rwa [capRead])
/-- Valid collateral input constructs a successful opcode 6 Core dispatch. -/
theorem handleDepositCollateral_exists {s : SvmState} (I : CoreDepositInputs s)
    (H : CoreCollateralSuccessInputs I) : ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t := by
  obtain ⟨t, run⟩ := core_collateral_handler_exists I H
  refine ⟨t, ?_⟩
  unfold Core.dispatch
  rw [bind_at I.parseIx]
  dsimp only
  rw [bind_at (require_succeeds _ _ s (decide_eq_true (UInt64.le_trans (by decide) H.len))),
    bind_at (show loadU8 I.ix.ptr 0 s = .ok (s.readU8 (I.ix.ptr + 0)) s from rfl)]
  simp only [I.opcode]
  simpa [IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio] using run
/-- Lift a successful opcode 6 callee run through the real program-linked handler. -/
theorem linked_core_deposit_handler_succeeds
    {pid : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation} {cs ct : SvmState}
    (program : isProgInv pid mem inv) (resolve : cpiMetasResolveOk mem inv = true)
    (marshal : marshalCpiCalleeState pid mem inv = some cs) (run : Core.dispatch ACC_MEM_LO cs = .ok () ct)
    (diff : cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem (pubkeyToBytes pid) cs.cpiBaselineSlots = true) :
    calleeLinkedProgramCpiHandler pid Core.dispatch defaultCpiHandler mem inv =
      (0, commitCpiCalleeWritable mem inv ct) :=
  calleeLinkedCpiHandler_callee_succeeds pid (calleeEntryOfProgram Core.dispatch) defaultCpiHandler mem inv cs ct
    program resolve marshal ((calleeEntryOfProgram_ok0_iff Core.dispatch cs ct).mpr run) diff
/-- Committed caller syscall state from a real successful Core callee run, under the syscall's own runtime checks. -/
theorem linked_core_deposit_syscall_succeeds
    {s cs ct : SvmState} {pid : Pubkey} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler pid Core.dispatch defaultCpiHandler)
    (program : isProgInv pid s.mem inv) (resolve : cpiMetasResolveOk s.mem inv = true)
    (marshal : marshalCpiCalleeState pid s.mem inv = some cs) (run : Core.dispatch ACC_MEM_LO cs = .ok () ct)
    (diff : cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem (pubkeyToBytes pid) cs.cpiBaselineSlots = true)
    (ixNonzero : ixPtr ≠ 0) (infosNonzero : infosLen = 0 ∨ infosPtr ≠ 0) (len : infosLen ≤ 255)
    (decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (privileges : cpiPrivilegesValid s.mem inv = true) (accounts : cpiAccountInfosValid inv = true)
    (baseline : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true)
    (mode : cpiModeOf s inv = .committed)
    (writeback : cpiCommittedWritebackOk s.mem (commitCpiCalleeWritable s.mem inv ct) inv = true)
    (lengths : cpiDataLensValid s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos = true)
    (noWrap : s.txDataAllocated ≤ s.txDataAllocated +
      cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos)
    (budget : s.txDataAllocated +
      cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv ct) inv inv.infos ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t ∧
      ∀ x, t.mem x =
        if (inv.infos.filterMap
          (cpiWriteWindowOf s.mem (commitCpiCalleeWritable s.mem inv ct) inv · .committed)).any (·.contains x)
        then commitCpiCalleeWritable s.mem inv ct x else s.mem x := by
  refine ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds ixPtr infosPtr infosLen seedsPtr seedsLen s inv
    (commitCpiCalleeWritable s.mem inv ct) ixNonzero infosNonzero len decode privileges accounts baseline
    (handler ▸ linked_core_deposit_handler_succeeds program resolve marshal run diff)
    (fun _ => writeback) lengths noWrap budget, fun x => ?_⟩
  dsimp only
  rw [mode]
/-- Reassemble the NAV reader from its validation and scan stages, using the scan output capital and locked margin. -/
theorem loadFreshPvNav_of_scan_zero {vData mCtx slot : Ptr} {pfl perc : AccountView} {s u : SvmState}
    (key : readPubkey s pfl.keyPtr = readPubkey s (vData + PvOff.vaultPortfolio))
    (owner : readPubkey s pfl.ownerPtr = readPubkey s perc.keyPtr)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (magic : s.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO)
    (scan : scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 s = .ok 0 u)
    (room : (u.readU64 (pfl.dataPtr + PflOff.capital)).toNat + (u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat <
      2 ^ 64) :
    let nav := u.readU64 (pfl.dataPtr + PflOff.capital) + u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)
    loadFreshPvNav vData pfl perc mCtx slot 1 s = .ok (nav, nav) u := by
  have pkOk {a b : Ptr} (h : readPubkey s a = readPubkey s b) : pubkeyEq a b s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp only [h, decide_true], rfl⟩
  have hLen : AccountView.dataLen pfl s = .ok PflOff.size s := congrArg (SvmStep.ok · s) len
  have hMag : loadU32 pfl.dataPtr PflOff.magic s = .ok MAGIC_PORTFOLIO s := congrArg (SvmStep.ok · s) magic
  unfold loadFreshPvNav
  rw [bind_at (pkOk key), bind_at (require_succeeds true VErr.pflMismatch s rfl), bind_at (pkOk owner),
    bind_at (require_succeeds true Err.illegalOwner s rfl), bind_at hLen,
    bind_at (require_succeeds (PflOff.size == PflOff.size) Err.invalidAccountData s (by decide)),
    bind_at hMag,
    bind_at (require_succeeds (MAGIC_PORTFOLIO == MAGIC_PORTFOLIO) PErr.invalidMagic s (by decide)), bind_at scan]
  dsimp only
  svm_fwd
  all_goals first
    | exact (u.readU64 (pfl.dataPtr + PflOff.capital) + u.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat_lt
    | simp [UInt64.add_zero]
    | assumption

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
