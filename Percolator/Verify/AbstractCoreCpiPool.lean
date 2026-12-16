import Percolator.Verify.AbstractCoreCpiSplTail

/-! Compiled Core `WithdrawInsurance` / `WithdrawBuffer`: handler existence and `Core.dispatch` routing. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator.Core
open Percolator.Verify.AbstractInsWithdrawExists

/-- Core-side premises for `VaultOps.handleWithdrawInsurance` and `VaultOps.handleWithdrawBuffer`. -/
structure CorePoolWithdrawHyps (s : SvmState) (input : Ptr)
    (dex mkt auth destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mAuthOff mCashOff dTotOff amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  unpack : VaultOps.VaultTransferAccs.unpack input s =
    .ok (dex, mkt, auth, destTok, mint, vaultPda, tokProg, ix, progId) s
  mktSpan : inAccMem mkt (88 + MktOff.size.toNat)
  disjDM : spansDisjoint dex 224 mkt (88 + MktOff.size)
  disjMV : spansDisjoint mkt (88 + MktOff.size) vaultPda 253
  disjMM : spansDisjoint mkt (88 + MktOff.size) mint 170
  disjMD : spansDisjoint mkt (88 + MktOff.size) destTok 253
  disjMT : spansDisjoint mkt (88 + MktOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  authSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  mktWr : s.mem (mkt + ABI.accIsWritableOffset) ≠ 0
  destWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0
  vaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  mktOwn : accOwner s mkt = readPubkey s progId
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + mAuthOff) ≠ Pubkey.zero
  authEq : accKey s auth = readPubkey s (AccountView.dataPtr mkt + mAuthOff)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  cashGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + mCashOff)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 449
  baseOk : CoreBaselineOk s dex mkt MktOff.size

abbrev corePoolBody (input mAuthOff mCashOff dTotOff err1 err2 err3 : UInt64) : SolanaM Unit := do
  let (dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix, progId) ← VaultOps.VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  LeanSVM.AccountView.requireSigner pAuth
  LeanSVM.AccountView.requireWritable dex
  LeanSVM.AccountView.requireWritable mkt
  LeanSVM.AccountView.requireWritable destTok
  LeanSVM.AccountView.requireWritable vaultPda
  LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  LeanSVM.requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (mData + mAuthOff))) PErr.unauthorized
  LeanSVM.requireKeyEq (AccountView.keyPtr pAuth) (mData + mAuthOff) PErr.unauthorized
  Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
  LeanSVM.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
  let amt ← loadU64 ix.ptr 1
  SolanaM.require (amt > 0) PErr.invalidParams
  let avail ← loadU64 mData mCashOff
  SolanaM.require (amt <= avail) PErr.insufficientFunds
  let _ ← LeanSVM.subU64At mData mCashOff amt err1
  let _ ← LeanSVM.subU64At dData dTotOff amt err2
  let _ ← LeanSVM.subU64At dData DexOff.vaultBalance amt err3
  let dec ← loadU8 dData DexOff.decimals
  let bump ← loadU8 dData DexOff.vaultBump
  CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

/-- Exact-payment postcondition of `run` over the ambient `s amount dex vaultPda destTok` (cells `cash`, `tot`). -/
local macro "paidPost(" run:term ", " cash:term ", " tot:term ")" : term => do
  let post ← `(∃ s', $run s = .ok () s' ∧
      s'.readU64 ($cash) = s.readU64 ($cash) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + $tot) = s.readU64 (AccountView.dataPtr dex + $tot) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan ($cash) 8 x ∨
        inSpan (AccountView.dataPtr dex + $tot) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem))
  return ⟨post.raw.rewriteBottomUp fun t => if t.isIdent then Lean.mkIdent t.getId.eraseMacroScopes else t⟩

section
variable {s : SvmState} {input : Ptr}
  {n : UInt64} {acc0 dex mkt auth insAuth bufAuth destTok mint vaultPda tokProg : AccountView}
  {ix : LeanSVM.ByteSlice} {progId : Ptr} {mAuthOff mCashOff dTotOff amount err1 err2 err3 : UInt64}
  (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)

private theorem core_pool_withdraw_body
    (hmCash : 88 ≤ mCashOff.toNat ∧ mCashOff.toNat + 8 ≤ 408)
    (hdTot : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (h : CorePoolWithdrawHyps s input dex mkt auth destTok mint vaultPda tokProg ix progId
      mAuthOff mCashOff dTotOff amount) :
    paidPost(corePoolBody input mAuthOff mCashOff dTotOff err1 err2 err3,
      AccountView.dataPtr mkt + mCashOff, dTotOff) := by
  have hMsz : MktOff.size.toNat = 464 := rfl
  have hMCashNW : (AccountView.dataPtr mkt + mCashOff).toNat + 8 ≤ 2 ^ 64 := by
    have := h.mktSpan.2
    have := dataPtr_add_toNat (a := mkt) (off := mCashOff) (by omega)
    omega
  obtain ⟨s', hTail, hM', hD', hV', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.mktSpan (by omega) hmCash hdTot
      (spansDisjoint_symm h.disjDM) h.disjMV h.disjMM h.disjMD h.disjMT
      (memStackOr_writeU64 _ hMCashNW) (CoreCfgEq.refl s).of_writeU64 h.baseOk h.totGe h.vBalGe h.room
  refine ⟨s', ?_, hM'.trans (SvmState.readU64_writeU64_same s (AccountView.dataPtr mkt + mCashOff) _),
    hD', hV', hSpV, hSpD, hFr, hBs⟩
  refine bind_step h.unpack ?_
  dsimp only
  exact bind_step (guard (decide_eq_true h.ixLen))
    (bind_step ((requireSigner_ok_iff ..).mpr ⟨h.authSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.mktWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.destWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.vaultWr, rfl⟩)
    (bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic)
    (bind_step (core_checkOwnedMagic_ok h.mktOwn h.mktLen h.mktMagic)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.mktDex, rfl⟩)
    (bind_step (core_pubkeyIsZero_false h.authNZ)
    (bind_step (guard rfl)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.authEq, rfl⟩)
    (bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
      (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm))
    (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨h.amtLoad.symm, rfl⟩)
    (bind_step (guard (decide_eq_true h.amtPos))
    (bind_step ((fwd_loadU64 (AccountView.dataPtr mkt) mCashOff s).run)
    (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr h.cashGe)))
    (bind_step (fwd_subU64AtErr (AccountView.dataPtr mkt) mCashOff amount err1 s h.cashGe hMCashNW).run
    hTail))))))))))))))))))

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawInsurance`. -/
theorem core_handleWithdrawInsurance_exists
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    paidPost(VaultOps.handleWithdrawInsurance input,
      AccountView.dataPtr mkt + MktOff.insurance, DexOff.totalInsurance) := by
  unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
    Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawBuffer`. -/
theorem core_handleWithdrawBuffer_exists
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    paidPost(VaultOps.handleWithdrawBuffer input, AccountView.dataPtr mkt + MktOff.buffer, DexOff.totalBuffer) := by
  unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
    Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

local macro "solve_route" : tactic =>
  `(tactic| (unfold TypedChainComposition.route
             repeat (rw [ite_eq_right (by decide)])
             simp only [beq_self_eq_true, ↓reduceIte]))

theorem route_withdrawInsurance (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawInsurance input = VaultOps.handleWithdrawInsurance input := by
  solve_route

theorem route_withdrawBuffer (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawBuffer input = VaultOps.handleWithdrawBuffer input := by
  solve_route

theorem route_withdrawCollateral (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawCollateral input = VaultOps.handleWithdrawCollateral input := by
  solve_route

theorem ixLen_ge1_of_ge9 {ix : LeanSVM.ByteSlice} (h : ix.len ≥ 9) : 1 ≤ ix.len.toNat :=
  Nat.le_trans (by decide : 1 ≤ 9) (UInt64.le_iff_toNat_le.mp h)

include hParseIx in
/-- Compiled `Core.dispatch` existence & exact payment for Op 9 (`WithdrawInsurance`). -/
theorem core_dispatch_withdrawInsurance
    (hOp : s.readU8 ix.ptr = IxOp.withdrawInsurance)
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    paidPost(Core.dispatch input, AccountView.dataPtr mkt + MktOff.insurance, DexOff.totalInsurance) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawInsurance]
  exact core_handleWithdrawInsurance_exists h

include hParseIx in
/-- Compiled `Core.dispatch` existence & exact payment for Op 25 (`WithdrawBuffer`). -/
theorem core_dispatch_withdrawBuffer
    (hOp : s.readU8 ix.ptr = IxOp.withdrawBuffer)
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    paidPost(Core.dispatch input, AccountView.dataPtr mkt + MktOff.buffer, DexOff.totalBuffer) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawBuffer]
  exact core_handleWithdrawBuffer_exists h

end

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
