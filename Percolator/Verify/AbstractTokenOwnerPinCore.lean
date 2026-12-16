import Percolator.Core.Dispatch
import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.Hygiene

/-!
Issue #126 (Part 1 — Core & CPI invocations): SPL/Token-2022 owner pins at the compiled Core
handler boundary, companion Core CPI dispatch (including linked callee marshaling), and the
authentic SPL/Token-2022 transfer and burn invocation boundaries.
-/

namespace Percolator.Verify.AbstractTokenOwnerPinCore

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto Percolator.Core Percolator.Core.Kernels

/-- Equality to the selected CPI program, including the mint and vault account headers. -/
def OwnerPin (s : SvmState) (mint vault tok : AccountView) : Prop :=
  accKey s tok = accOwner s mint ∧ accOwner s mint = accOwner s vault

theorem OwnerPin.classic {s : SvmState} {mint vault tok : AccountView}
    (pin : OwnerPin s mint vault tok) (classic : accOwner s vault = splTokenProgId) :
    accKey s tok = splTokenProgId :=
  pin.1.trans (pin.2.trans classic)

/-- The common Core guard pins both owners, independently of the CPI implementation. -/
theorem checkDexVaultAndMint_ownerPin {d : Ptr} {mint vault tok : AccountView} {s t : SvmState}
    (run : checkDexVaultAndMint d mint vault tok s = .ok () t) :
    t = s ∧ OwnerPin s mint vault tok ∧
      (accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId) := by
  unfold checkDexVaultAndMint checkTokenProg at run
  svm_symexec run
  exact ⟨hpost, ⟨hkey_2.symm, hkey_2.trans hkey_3.symm⟩,
    ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hcheckTokenOr2022ProgWithErr).2⟩

/-- Serialized-account generalization of the vault-wire guard theorem. -/
theorem checkDexVaultAndMint_accounts_ownerPin
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {mi vi ti : Fin n} {d : Ptr} {hCpi : VerifyCpiHandler}
    (mintND : b.nonDup mi = true) (vaultND : b.nonDup vi = true) (tokND : b.nonDup ti = true)
    (run : checkDexVaultAndMint d (b.slotPtr mi.val) (b.slotPtr vi.val) (b.slotPtr ti.val)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi)) :
    b.key ti = (b.acct mi).owner ∧ (b.acct mi).owner = (b.acct vi).owner := by
  have pin := (checkDexVaultAndMint_ownerPin run).2.1
  have key := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info tokND).2.2.2.1
  have mint := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info mintND).2.2.2.2.1
  have vault := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info vaultND).2.2.2.2.1
  exact ⟨key.symm.trans (pin.1.trans mint), mint.symm.trans (pin.2.trans vault)⟩

/-- For a classic-SPL DEX, successful owner-pinned execution cannot select Token-2022. -/
theorem checkDexVaultAndMint_classic
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {mi vi ti : Fin n} {d : Ptr} {hCpi : VerifyCpiHandler}
    (mintND : b.nonDup mi = true) (vaultND : b.nonDup vi = true) (tokND : b.nonDup ti = true)
    (run : checkDexVaultAndMint d (b.slotPtr mi.val) (b.slotPtr vi.val) (b.slotPtr ti.val)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (classic : (b.acct vi).owner = splTokenProgId) : b.key ti = splTokenProgId :=
  have pin := checkDexVaultAndMint_accounts_ownerPin b mintND vaultND tokND run
  pin.1.trans (pin.2.trans classic)

/-- Exactly the Core operations that issue SPL transfers, including liquidation fees. -/
inductive CoreTransferKind where
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | depositBuffer | withdrawBuffer | claimReward | liquidate

def CoreTransferKind.handler : CoreTransferKind → Ptr → SolanaM Unit
  | .depositCollateral => VaultOps.handleDepositCollateral
  | .withdrawCollateral => VaultOps.handleWithdrawCollateral
  | .depositInsurance => VaultOps.handleDepositInsurance
  | .withdrawInsurance => VaultOps.handleWithdrawInsurance
  | .depositBuffer => VaultOps.handleDepositBuffer
  | .withdrawBuffer => VaultOps.handleWithdrawBuffer
  | .claimReward => VaultOps.handleClaimReward
  | .liquidate => TradeAndLiqOps.handleLiquidate

def CoreTransferKind.code : CoreTransferKind → UInt8
  | .depositCollateral => IxOp.depositCollateral
  | .withdrawCollateral => IxOp.withdrawCollateral
  | .depositInsurance => IxOp.depositInsurance
  | .withdrawInsurance => IxOp.withdrawInsurance
  | .depositBuffer => IxOp.depositBuffer
  | .withdrawBuffer => IxOp.withdrawBuffer
  | .claimReward => IxOp.claimReward
  | .liquidate => IxOp.liquidate

/-- Project the selected accounts from the real parser for each Core transfer ABI. -/
def CoreTransferKind.accounts (kind : CoreTransferKind) (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView) := do
  match kind with
  | .withdrawCollateral =>
    let (_, _, _, _, mint, vault, tok, _, _, _, _) ← parseStrict7Trail input PErr.aliasedAccounts
    pure (mint, vault, tok)
  | .claimReward =>
    let (_, _, _, mint, vault, _, tok, _, _) ← VaultOps.RewardTransferAccs.unpack input
    pure (mint, vault, tok)
  | .liquidate =>
    let (_, _, _, _, mint, vault, tok, _, _) ← TradeAndLiqOps.LiquidateBaseAccs.unpack input
    pure (mint, vault, tok)
  | _ =>
    let (_, _, _, _, mint, vault, tok, _, _) ← VaultOps.VaultTransferAccs.unpack input
    pure (mint, vault, tok)

/-- Every successful Core SPL-transfer handler selects a program equal to both parsed owners. -/
theorem core_spl_transfer_ownerPin (kind : CoreTransferKind) {input : Ptr} {s t : SvmState}
    (run : kind.handler input s = .ok () t) :
    ∃ (mint vault tok : AccountView) (parsed : SvmState),
      kind.accounts input s = .ok (mint, vault, tok) parsed ∧ OwnerPin parsed mint vault tok := by
  cases kind
  · unfold CoreTransferKind.handler VaultOps.handleDepositCollateral at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 8 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleWithdrawCollateral at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 10 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleDepositInsurance at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 10 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleWithdrawInsurance at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 21 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleDepositBuffer at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 10 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleWithdrawBuffer at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 21 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler VaultOps.handleClaimReward at run
    obtain ⟨⟨_, _, _, m, v, _, k, _, _⟩, p, hp, run⟩ := (bind_ok_iff ..).mp run
    svm_symexec run 10 using [pubkeyIsZero]
    obtain ⟨_, _, hvm, _⟩ := (bind_ok_iff ..).mp run
    exact ⟨m, v, k, p, (bind_ok_iff ..).mpr ⟨_, p, hp, rfl⟩, (checkDexVaultAndMint_ownerPin hvm).2.1⟩
  · unfold CoreTransferKind.handler TradeAndLiqOps.handleLiquidate at run
    obtain ⟨⟨_, _, _, _, m, v, k, _, _⟩, hp, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.liqUnpack_pure input) run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (PureM.numAccounts input) run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.loadOptU8_pure _ _ _) run
    obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.loadOptU64_pure _ _ _) run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.checkDMP_pure _ _ _ _) run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.requireDexM_pure _ _ _) run
    obtain ⟨_, _, run⟩ := bind_pureM_ok (AbstractLiqMode1Base.requireDexP_pure _ _ _) run
    obtain ⟨_, checked, _⟩ := bind_pureM_ok (AbstractLiqMode1Base.vaultMint_pure _ _ _ _) run
    exact ⟨m, v, k, s, (bind_ok_iff ..).mpr ⟨_, s, hp, rfl⟩, (checkDexVaultAndMint_ownerPin checked).2.1⟩

/-- Authentic Core dispatch enforces the same owner pins for companion Core CPIs. -/
theorem companion_coreCpi_ownerPin (kind : CoreTransferKind) {input : Ptr} {s t : SvmState}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s) (opcode : s.readU8 ix.ptr = kind.code)
    (run : Core.dispatch input s = .ok () t) :
    ∃ (mint vault tok : AccountView) (parsed : SvmState),
      kind.accounts input s = .ok (mint, vault, tok) parsed ∧ OwnerPin parsed mint vault tok := by
  unfold Core.dispatch at run
  svm_symexec run
  cases parse.symm.trans hparse
  simp only [u64_add_0] at run
  rw [opcode] at run
  cases kind
  all_goals
    simp [CoreTransferKind.code, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
      IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown,
      IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward,
      IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher, IxOp.depositBuffer, IxOp.withdrawBuffer] at run
    exact core_spl_transfer_ownerPin _ run

/-- The linked handler executes Core on the invocation's serialized input and pins both owners. -/
theorem companion_linkedCore_ownerPin (kind : CoreTransferKind)
    {s t : SvmState} {call : CpiCallArgs} {program : Pubkey} {fallback : VerifyCpiHandler}
    (linked : s.cpiHandler = calleeLinkedCpiHandler program
      (do
        Core.dispatch ACC_MEM_LO
        pure 0) fallback)
    (target : isProgInv program s.mem (call.inv s)) (nonempty : 0 < (call.inv s).dataLen.toNat)
    (opcode : s.mem (call.inv s).dataPtr = kind.code) (signed : SignedCpiCallSpec call s t) :
    ∃ (callee post : SvmState) (mint vault tok : AccountView) (parsed : SvmState),
      marshalCpiCalleeState program s.mem (call.inv s) = some callee ∧
      Core.dispatch ACC_MEM_LO callee = .ok () post ∧
      kind.accounts ACC_MEM_LO callee = .ok (mint, vault, tok) parsed ∧
      OwnerPin parsed mint vault tok ∧
      (accOwner parsed vault = splTokenProgId → accKey parsed tok = splTokenProgId) := by
  have success := signed.success
  rw [linked] at success
  obtain ⟨callee, post, marshal, execute, _⟩ := calleeLinkedCpiHandler_callee_ok _ _ _ _ _ _ target success
  obtain ⟨⟨⟩, result, dispatch, finish⟩ := (bind_ok_iff ..).mp execute
  obtain ⟨_, same⟩ := (pure_ok_iff ..).mp finish
  subst post
  have parse := (marshalCpiCalleeState_valid_input marshal).parseIxOnly_valid
  have byte := marshalCpiCalleeState_ix_byte marshal (off := 0) nonempty
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at byte
  obtain ⟨m, v, k, p, accs, pin⟩ := companion_coreCpi_ownerPin kind parse (byte.trans opcode) dispatch
  exact ⟨callee, result, m, v, k, p, marshal, dispatch, accs, pin, pin.classic⟩

/-- An invocation-level pin uses the memory actually passed to the token program. -/
def InvocationOwnerPin (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint vault : CpiAccountInfo) : Prop :=
  readPubkey { mem := mem } inv.progKeyPtr = readPubkey { mem := mem } mint.ownerPtr ∧
    readPubkey { mem := mem } mint.ownerPtr = readPubkey { mem := mem } vault.ownerPtr

theorem InvocationOwnerPin.classic {mem : UInt64 → UInt8} {inv : CpiInvocation} {mint vault : CpiAccountInfo}
    (pin : InvocationOwnerPin mem inv mint vault)
    (classic : readPubkey { mem := mem } vault.ownerPtr = splTokenProgId) :
    readPubkey { mem := mem } inv.progKeyPtr = splTokenProgId :=
  pin.1.trans (pin.2.trans classic)

private theorem transfer22_ownerChecks {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} (infos : inv.infos = [src, mint, dst, auth])
    (checks : Token2022Cpi.transferChecks mem inv src mint dst auth = true) :
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem dst.ownerPtr inv.progKeyPtr = true := by
  simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, and_assoc] at checks
  obtain ⟨_, _, _, _, layout, _, _, _, _, _, source, dest, _, _, _, _, _, _, _, _, _, _, mintOK, _, _, _⟩ := checks
  simp only [Token2022Cpi.layout, cpiAccountInfosValid, Bool.and_eq_true, and_assoc] at layout
  have pinned := (List.all_eq_true.mp layout.1) mint (by simp [infos])
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, beq_iff_eq] at pinned
  unfold Token2022Cpi.mintOK at mintOK
  simp only [Bool.and_eq_true] at mintOK
  have guard := mintOK.2
  change (match Token2022.requireCollateralMint (mint.lamportsPtr - 72) (inv.progKeyPtr - 8)
      (mem (inv.dataPtr + 9)) true 1 1 1 1 { mem := mem } with
    | .ok _ _ => true | .err _ _ => false) = true at guard
  split at guard
  next value state mintRun =>
    cases value
    have owner := (Token2022Specs.requireCollateralMint_sound mintRun).2.1
    have hm : AccountView.ownerPtr (mint.lamportsPtr - 72) = mint.ownerPtr := by
      rw [pinned.1.2]
      exact UInt64.toBitVec_inj.mp (by
        change mint.lamportsPtr.toBitVec - 72 + 40 = mint.lamportsPtr.toBitVec - 32
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc])
    have hk : AccountView.keyPtr (inv.progKeyPtr - 8) = inv.progKeyPtr :=
      UInt64.toBitVec_inj.mp (BitVec.sub_add_cancel inv.progKeyPtr.toBitVec 8)
    change readPubkey { mem := mem } (AccountView.ownerPtr (mint.lamportsPtr - 72)) =
      readPubkey { mem := mem } (AccountView.keyPtr (inv.progKeyPtr - 8)) at owner
    rw [hm, hk] at owner
    exact ⟨source, (memEq32_iff_readPubkey { mem := mem } _ _).mpr owner, dest⟩
  next => cases guard

/-- Every successful checked SPL transfer in the authentic classic/2022 token model pins all three owners. -/
theorem core_and_companion_spl_transfer_ownerPin
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 10) (opcode : mem inv.dataPtr = 12) (infos : inv.infos = [src, mint, dst, auth])
    (resolved : isSplTokenV1Inv mem inv → ∃ auth', resolveDefaultCpiInfos mem inv = some [src, mint, dst, auth'])
    (run : token2022CpiHandler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src ∧ InvocationOwnerPin mem inv mint dst := by
  have owners : memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true := by
    rcases canonical with classic | token2022
    · rw [token2022CpiHandler_agree_default mem inv (fun h => (Token2022Cpi.distinctPrograms h).1 classic)] at run
      obtain ⟨auth', hRes⟩ := resolved classic
      have c := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth' [] classic len opcode hRes run
      exact ⟨c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩
    · simp only [token2022CpiHandler, (isToken2022InvB_iff ..).mpr token2022, ↓reduceIte,
        Token2022Cpi.execToken2022, opcode, show ((12 : UInt8) == 18) = false from rfl,
        Bool.false_eq_true, beq_self_eq_true, infos] at run
      split at run
      next checked => exact transfer22_ownerChecks infos checked
      next => cases run
  have hs := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.1
  have hm := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.2.1
  have hd := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.2.2
  exact ⟨⟨hm.symm, hm.trans hs.symm⟩, hm.symm, hm.trans hd.symm⟩

/-- Invocation owner pin lifts to any authentic SPL/Token-2022 CPI policy handler. -/
theorem percolatorVault_insurance_reward_transfer_ownerPin
    {pid : Pubkey} {handler : VerifyCpiHandler} {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} (policy : CpiPolicyAgaveToken2022 pid handler)
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 10) (opcode : mem inv.dataPtr = 12) (infos : inv.infos = [src, mint, dst, auth])
    (resolved : isSplTokenV1Inv mem inv → ∃ auth', resolveDefaultCpiInfos mem inv = some [src, mint, dst, auth'])
    (run : handler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src ∧ InvocationOwnerPin mem inv mint dst := by
  have agree : handler mem inv = token2022CpiHandler mem inv := by
    rcases canonical with classic | token2022
    · exact (policy.1.1 mem inv (Or.inl classic)).trans
        (token2022CpiHandler_agree_default mem inv (fun h => (Token2022Cpi.distinctPrograms h).1 classic)).symm
    · exact policy.2 mem inv token2022
  exact core_and_companion_spl_transfer_ownerPin canonical len opcode infos resolved (agree ▸ run)

end Percolator.Verify.AbstractTokenOwnerPinCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTokenOwnerPinCore."
