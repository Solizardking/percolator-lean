import Percolator.Verify.AbstractAuthenticModuleLayout
import Percolator.Verify.AbstractShareLedgerInsE

/-! Staged decomposition & single-pass `depPreInit` extraction for `InsuranceModule.handleDepositK`. -/
namespace Percolator.Verify.AbstractAuthenticModuleDepositStage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticModuleCpiStage
  Percolator.Verify.AbstractAuthenticModuleCpiCalls Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.AbstractShareLedgerIns

def depInitReceipt (receipt pool owner : AccountView) : SolanaM Unit := do
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData InsRecOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    CPI.zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool) (AccountView.keyPtr pool)
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
  else
    SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + InsRecOff.pool) (AccountView.keyPtr pool)) IErr.poolMismatch
    SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

theorem cpiFree_depInitReceipt (receipt pool owner : AccountView) :
    CpiHandlerFree (depInitReceipt receipt pool owner) := by
  unfold depInitReceipt
  refine cpiFree_bind (by cpi_free) fun _ => cpiFree_ite _ (cpiFree_bind (by cpi_free) fun _ =>
    cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (cpiFree_zeroWords _ _ _) fun _ => by cpi_free) (by cpi_free)
def depPreInit (kind : UInt8) (input : Ptr) :
    SolanaM (InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64) := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor receipt
  let dex ← AccountView.nextCursor owner
  let mkt ← AccountView.nextCursor dex
  let srcTok ← AccountView.nextCursor mkt
  let mint ← AccountView.nextCursor srcTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  InsuranceModule.requireNonDup pool
  InsuranceModule.requireNonDup receipt
  InsuranceModule.requireNonDup owner
  InsuranceModule.requireNonDup dex
  InsuranceModule.requireNonDup mkt
  InsuranceModule.requireNonDup srcTok
  InsuranceModule.requireNonDup mint
  InsuranceModule.requireNonDup vaultPda
  InsuranceModule.requireNonDup tokProg
  InsuranceModule.requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
  checkInsPool pool progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0
  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (pData + InsPoolOff.dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (pData + InsPoolOff.market)) IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) (pData + InsPoolOff.quoteMint)) IErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireMarketId pData mData
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  let nav ← depositNav kind mData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let totSh ← loadU64 pData InsPoolOff.totalShares
  let (minted, newTotSh) ←
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let nTot ← checkedAdd64 nav amount
      pure (amount - DEAD_INS_SHARES, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← Math.mulDiv64 amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)
  SolanaM.require (minted >= minShares) IErr.minSharesNotMet
  pure (⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    amount, minted, newTotSh, nav)

theorem cpiFree_depPreInit (kind : UInt8) (input : Ptr) : CpiHandlerFree (depPreInit kind input) := by
  unfold depPreInit
  cpi_free
def depWrites (a : InsLiquidityAccounts) (minted newTotSh : UInt64) : SolanaM Ptr := do
  let rData := AccountView.dataPtr a.receipt
  let oldRecSh ← loadU64 rData InsRecOff.shares
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newRecSh ← checkedAdd64 oldRecSh minted
  let curSlot ← InsuranceModule.getClockSlot
  storeU64 (AccountView.dataPtr a.pool) InsPoolOff.totalShares newTotSh
  storeU64 rData InsRecOff.shares newRecSh
  storeU32 rData InsRecOff.lastDepositBucket ((curSlot >>> 4) &&& 0xFFFFFFFF).toUInt32
  storeU64 rData InsRecOff.lastDepositSlot curSlot
  storeU64 rData InsRecOff.startSlot curSlot
  storeU64 rData InsRecOff.minShares
    (if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh)
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex
  storeU64 accs7 8 a.market
  storeU64 accs7 16 a.owner
  storeU64 accs7 24 a.token
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.vault
  storeU64 accs7 48 a.tokenProgram
  pure accs7
theorem cpiFree_depWrites (a : InsLiquidityAccounts) (minted newTotSh : UInt64) :
    CpiHandlerFree (depWrites a minted newTotSh) := by
  unfold depWrites
  cpi_free
theorem handleDepositK_eq_stages (kind : UInt8) (input : Ptr) :
    handleDepositK kind input = (depPreInit kind input >>= fun r =>
      depInitReceipt r.1.receipt r.1.pool r.1.owner >>= fun _ => depWrites r.1 r.2.2.1 r.2.2.2.1 >>= fun accs7 =>
      cpiDepositInsurance r.1.core accs7 r.2.1 (poolDepositOp kind) >>= fun _ =>
      log64 EVT_INS_DEPOSIT r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := by
  simp only [handleDepositK, depPreInit, depInitReceipt, depWrites, bind_assoc, pure_bind, ite_bind]
theorem checkedAdd64_ok {a b r : UInt64} {s t : SvmState} (h : checkedAdd64 a b s = .ok r t) :
    t = s ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd64 at h
  svm_symexec h
  have hNW : a.toNat + b.toNat < 2 ^ 64 := if hLt : a.toNat + b.toNat < 2 ^ 64 then hLt else by
    have := UInt64.le_iff_toNat_le.mp hreq
    have := UInt64.toNat_add a b
    have : UInt64.size = 2 ^ 64 := rfl
    have := a.toNat_lt_size
    have := b.toNat_lt_size
    omega
  exact ⟨hpost, hret, hret ▸ u64_add_toNat_noWrap hNW⟩
private theorem depMinRead {β : Type} {c : Prop} [Decidable c] {ptr : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState} (h : (if c then loadU64 ptr 9 >>= f else pure 0 >>= f) s = .ok r t) :
    f (if c then s.readU64 (ptr + 9) else 0) s = .ok r t :=
  if hc : c then SvmPeel.bind_loadU64_ok (by simpa only [hc, ↓reduceIte] using h) |> fun r' => by
    simpa only [hc, ↓reduceIte] using r'
  else by simpa only [hc, ↓reduceIte, pure_bind] using h
theorem depPreInit_core {kind : UInt8} {input : Ptr} {s priced : SvmState} {a : InsLiquidityAccounts}
    {amount minted newTot nav : UInt64} (hRoom : StackRoom s 16)
    (hRun : depPreInit kind input s = .ok (a, amount, minted, newTot, nav) priced) :
    InsLiquidityAdmission a input s ∧ MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) ∧
    StackStep s priced 16 ∧ SymExec.SymFrame (fun _ => False) s priced ∧
    readPubkey s (AccountView.keyPtr a.market) = readPubkey s (a.pool.dataPtr + InsPoolOff.market) ∧
    readPubkey s (AccountView.ownerPtr a.market) = readPubkey s (AccountView.keyPtr a.core) ∧
    s.readU8 (a.market.dataPtr + MktOff.status) = STATUS_ACTIVE ∧ 0 < amount.toNat ∧
    ∃ navSt, SymExec.SymFrame (fun _ => False) s navSt ∧
      navSt.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      readPubkey navSt (AccountView.ownerPtr a.receipt) = readPubkey navSt a.program ∧
      depositNav kind a.market.dataPtr s = .ok nav navSt ∧
      (0 < (navSt.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat → 0 < nav.toNat ∧ 0 < minted.toNat ∧
        minted.toNat = (amount.toNat * (navSt.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) / nav.toNat ∧
        newTot.toNat = (navSt.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat + minted.toNat) := by
  unfold depPreInit at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  replace hRun := depMinRead hRun
  svm_symexec hRun using [requireMarketId]
  obtain ⟨nav0, navSt, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hRun
  obtain ⟨hSt1, hFr1, _⟩ := ins_deposit_nav_frame ⟨Nat.le_trans (by decide : 8 ≤ 16) hRoom.1, hRoom.2⟩ hNav
  have hR8' := step_room hRoom hSt1
  have hTail : a = ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩ ∧
      amount = s.readU64 (ix.ptr + 1) ∧ nav = nav0 ∧ StackStep navSt priced 8 ∧
      SymExec.SymFrame (fun _ => False) navSt priced ∧
      (0 < (navSt.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat →
        0 < nav0.toNat ∧ 0 < minted.toNat ∧ minted.toNat =
          (amount.toNat * (navSt.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) / nav0.toNat ∧
        newTot.toNat = (navSt.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat + minted.toNat) := by
    split at hRun
    · rename_i hZero
      svm_symexec hRun
      obtain ⟨rfl, rfl, _, _, _, rfl⟩ := hret
      exact ⟨rfl, rfl, rfl, hpost ▸ .refl _ _, hpost ▸ .refl _ _,
        fun hPos => absurd hPos ((of_decide_eq_true hZero) ▸ Nat.lt_irrefl 0)⟩
    · obtain ⟨_, _, hReqN, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hNavPos, hSN⟩ := (require_ok_iff ..).mp hReqN
      obtain ⟨m1, sM, hMulRun, hRun⟩ := (bind_ok_iff ..).mp (hSN ▸ hRun)
      obtain ⟨_, _, hReqM, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hMPos, hSM⟩ := (require_ok_iff ..).mp hReqM
      obtain ⟨nTot1, sT, hAddRun, hRun⟩ := (bind_ok_iff ..).mp (hSM ▸ hRun)
      obtain ⟨hST, _, hAddSum⟩ := checkedAdd64_ok hAddRun
      simp only [pure_bind] at hRun
      obtain ⟨_, _, hReqMin, hRet⟩ := (bind_ok_iff ..).mp (hST ▸ hRun)
      have hInj := SvmStep.ok.inj ((require_ok_iff ..).mp hReqMin |>.2 ▸ hRet)
      cases hInj.1
      cases hInj.2
      have hMul := mulDiv64_full_spec _ _ _ _ _ _ hR8' hMulRun
      exact ⟨rfl, rfl, rfl, hMul.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 hR8'.1 hMulRun,
        fun _ => ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPos),
          UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPos), hMul.2.1, hAddSum⟩⟩
  obtain ⟨rfl, rfl, rfl, hSt2, hFr2, hPos⟩ := hTail
  have hLen9 : 9 ≤ ix.len.toNat := hreq.2.elim (fun eq => eq ▸ by decide)
    (fun lg => Nat.le_trans (by decide : 9 ≤ (17 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp lg))
  refine ⟨⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, hLen9, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals assumption,
      hreq_1, hreq_2, hreq_3, hreq_8, hreq_9, hreq_10⟩, hreq_17, hSt1.trans hSt2, hFr1.trans_same hFr2,
    hreq_14, hreq_16, hreq_20, UInt64.lt_iff_toNat_lt.mp hreq_11, ⟨navSt, hFr1, hreq_22, hreq_21, hNav, hPos⟩⟩
theorem depPreInit_facts {kind : UInt8} {input : Ptr} {s priced : SvmState} {a : InsLiquidityAccounts}
    {amount minted newTot nav : UInt64} (hRoom : StackRoom s 16)
    (hRun : depPreInit kind input s = .ok (a, amount, minted, newTot, nav) priced) :
    InsLiquidityAdmission a input s ∧ MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) ∧
    (∃ navSt, SymExec.SymFrame (fun _ => False) s navSt ∧
      navSt.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size) ∧
    StackStep s priced 16 ∧ SymExec.SymFrame (fun _ => False) s priced :=
  let h := depPreInit_core hRoom hRun
  let ⟨navSt, hF, hSz, _⟩ := h.2.2.2.2.2.2.2.2
  ⟨h.1, h.2.1, ⟨navSt, hF, hSz⟩, h.2.2.1, h.2.2.2.1⟩
end Percolator.Verify.AbstractAuthenticModuleDepositStage
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleDepositStage."
