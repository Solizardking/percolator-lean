import Percolator.Verify.AbstractAuthenticModuleDepositStage

/-! Staged decomposition & single-pass `wdPreWrites` extraction for `InsuranceModule.handleWithdrawK`. -/
namespace Percolator.Verify.AbstractAuthenticModuleWithdrawStage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticModuleCpiCalls
  Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractGovernanceSpecs
  Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
  Percolator.Verify.AbstractShareLedgerIns
def wdInsRead (kind : UInt8) (a0 : InsLiquidityAccounts) (pData : Ptr) : SolanaM UInt64 := do
  if (← pubkeyEq (AccountView.ownerPtr a0.market) (AccountView.keyPtr a0.core)) &&
     (← AccountView.dataLen a0.market) >= MktOff.size &&
     (← loadU32 (AccountView.dataPtr a0.market) MktOff.magic) == MAGIC_MARKET &&
     (← loadU64 (AccountView.dataPtr a0.market) MktOff.marketId) == (← loadU64 pData InsPoolOff.marketId) then
    loadU64 (AccountView.dataPtr a0.market) (poolCashOff kind)
  else pure 0
private theorem wdInsRead_spec {kind : UInt8} {a0 : InsLiquidityAccounts} {pData : Ptr} {ins : UInt64} {s u : SvmState}
    (hRun : wdInsRead kind a0 pData s = .ok ins u) : u = s ∧ ((readPubkey s (AccountView.ownerPtr a0.market) =
      readPubkey s (AccountView.keyPtr a0.core) ∧ ins = s.readU64 (AccountView.dataPtr a0.market + poolCashOff kind)) ∨
      ins = 0) := by
  unfold wdInsRead at hRun
  svm_symexec hRun
  split at hRun
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    cases hRun
    exact ⟨rfl, Or.inl ⟨hCond.1.1.1, rfl⟩⟩
  · cases hRun
    exact ⟨rfl, Or.inr rfl⟩
def wdAfterCd (kind : UInt8) (a0 : InsLiquidityAccounts) (minPay b0 c0 t0 : UInt64) :
    SolanaM (InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let pData := AccountView.dataPtr a0.pool
  let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
  let capLimit ← exitCapLimit (AccountView.dataPtr a0.receipt) delay b0
  let ins ← wdInsRead kind a0 pData
  let livePayout ← Math.mulDiv64 b0 ins t0
  let payout := if livePayout <= capLimit then livePayout else capLimit
  SolanaM.require (payout >= minPay) IErr.minPayoutNotMet
  pure (a0, b0, c0, t0, delay, capLimit, ins, payout, t0 - b0)

def wdPreWrites (kind : UInt8) (input : Ptr) :
    SolanaM (InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
  let receipt ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor receipt
  let dex ← AccountView.nextCursor owner
  let mkt ← AccountView.nextCursor dex
  let destTok ← AccountView.nextCursor mkt
  let mint ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  InsuranceModule.requireNonDup pool
  InsuranceModule.requireNonDup receipt
  InsuranceModule.requireNonDup owner
  InsuranceModule.requireNonDup dex
  InsuranceModule.requireNonDup mkt
  InsuranceModule.requireNonDup destTok
  InsuranceModule.requireNonDup mint
  InsuranceModule.requireNonDup vaultPda
  InsuranceModule.requireNonDup tokProg
  InsuranceModule.requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkInsPool pool progId
  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (pData + InsPoolOff.dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (pData + InsPoolOff.market)) IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) (pData + InsPoolOff.quoteMint)) IErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.pool) (AccountView.keyPtr pool)) IErr.poolMismatch
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let burnShares ← loadU64 ix.ptr 1
  let minPayout ← if ix.len == 17 then loadU64 ix.ptr 9 else pure 0
  SolanaM.require (burnShares > 0) PErr.invalidParams
  let curSh ← loadU64 rData InsRecOff.shares
  let totSh ← loadU64 pData InsPoolOff.totalShares
  SolanaM.require (curSh <= totSh) PErr.nonzeroState
  SolanaM.require (burnShares <= curSh) PErr.insufficientFunds
  SolanaM.require (totSh > 0) PErr.nonzeroState
  let cd ← loadU64 pData InsPoolOff.cooldownSlots
  if cd > 0 then
    let curSlot ← InsuranceModule.getClockSlot
    let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
    let unlockSlot ← checkedAdd64 depSlot cd
    SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
  wdAfterCd kind ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
    minPayout burnShares curSh totSh

theorem cpiFree_wdPreWrites (kind : UInt8) (input : Ptr) : CpiHandlerFree (wdPreWrites kind input) := by
  unfold wdPreWrites wdAfterCd wdInsRead
  cpi_free
def wdBurnWrites (a : InsLiquidityAccounts) (burnShares curSh totSh delay capLimit : UInt64) : SolanaM Unit := do
  let rData := AccountView.dataPtr a.receipt
  let newRecSh := curSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  let oldMin ← loadU64 rData InsRecOff.minShares
  storeU64 rData InsRecOff.minShares (if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh)
  storeU64 (AccountView.dataPtr a.pool) InsPoolOff.totalShares (totSh - burnShares)
  commitExitQueue rData delay burnShares capLimit
theorem cpiFree_wdBurnWrites (a : InsLiquidityAccounts) (b c t d k : UInt64) :
    CpiHandlerFree (wdBurnWrites a b c t d k) := by
  unfold wdBurnWrites
  cpi_free
def wdCpiPrep (a : InsLiquidityAccounts) : SolanaM (Ptr × UInt8) := do
  SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex
  storeU64 accs7 8 a.market
  storeU64 accs7 16 a.pool
  storeU64 accs7 24 a.token
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.vault
  storeU64 accs7 48 a.tokenProgram
  let bump ← loadU8 (AccountView.dataPtr a.pool) InsPoolOff.bump
  pure (accs7, bump)
theorem cpiFree_wdCpiPrep (a : InsLiquidityAccounts) : CpiHandlerFree (wdCpiPrep a) := by
  unfold wdCpiPrep
  cpi_free
theorem handleWithdrawK_eq_stages (kind : UInt8) (input : Ptr) :
    handleWithdrawK kind input = (wdPreWrites kind input >>= fun r =>
      wdBurnWrites r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 >>= fun _ =>
      (if r.2.2.2.2.2.2.2.1 > 0 then wdCpiPrep r.1 >>= fun p =>
        cpiWithdrawInsurance r.1.core p.1 r.2.2.2.2.2.2.2.1 (AccountView.keyPtr r.1.market)
          (AccountView.dataPtr r.1.pool + InsPoolOff.cooldownSlots)
          (AccountView.dataPtr r.1.pool + InsPoolOff.withdrawDelaySlots) p.2 (poolWithdrawOp kind) (poolTag kind)
      else pure ()) >>= fun _ => log64 EVT_INS_WITHDRAW r.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2 r.2.2.2.2.2.2.1) := by
  simp only [handleWithdrawK, wdPreWrites, wdAfterCd, wdInsRead, wdBurnWrites, wdCpiPrep,
    bind_assoc, pure_bind, ite_bind]
private theorem wdAfterCd_core {kind : UInt8} {a0 a : InsLiquidityAccounts}
    {minPay b0 c0 t0 b c t d k ins pay nt : UInt64} {sCd pre : SvmState} (hRoom : StackRoom sCd 80)
    (hRun : wdAfterCd kind a0 minPay b0 c0 t0 sCd = .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    a = a0 ∧ b = b0 ∧ t = t0 ∧ nt = t0 - b0 ∧ StackStep sCd pre 56 ∧ SymExec.SymFrame (fun _ => False) sCd pre ∧
    ∃ sCap, SymExec.SymFrame (fun _ => False) sCd sCap ∧ pay.toNat ≤ (b0.toNat * ins.toNat) / t0.toNat ∧
      ((readPubkey sCap (AccountView.ownerPtr a0.market) = readPubkey sCap (AccountView.keyPtr a0.core) ∧
        ins = sCap.readU64 (AccountView.dataPtr a0.market + poolCashOff kind)) ∨ ins = 0) := by
  unfold wdAfterCd at hRun
  obtain ⟨_, _, hLdD, hRun1⟩ := (bind_ok_iff ..).mp hRun
  cases hLdD
  obtain ⟨cap0, sCap, hCap, hRun2⟩ := (bind_ok_iff ..).mp hRun1
  have hCapSpec : StackStep sCd sCap 48 ∧ SymExec.SymFrame (fun _ => False) sCd sCap := by
    unfold exitCapLimit at hCap
    split at hCap
    · svm_symexec hCap
      obtain ⟨_, st1, fr1, hCap1⟩ := insClockStep (Nat.le_trans (by decide : 41 ≤ 80) hRoom.1) hCap
      svm_symexec hCap1
      have hR8 := step_room ⟨Nat.le_trans (by decide : 48 ≤ 80) hRoom.1, hRoom.2⟩ st1
      have hSp := mulDiv64_full_spec _ _ _ _ _ _ hR8 hmulDiv
      exact ⟨st1.trans hSp.2.2.2.2.1, fr1.trans_same (SymExec.SymFrame.of_mulDiv64 hR8.1 hmulDiv)⟩
    · cases hCap
      exact ⟨.refl _ _, .refl _ _⟩
  obtain ⟨ins0, sIns, hIns, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨rfl, hInsOk⟩ := wdInsRead_spec hIns
  svm_symexec hRun3
  have hR8' := step_room ⟨Nat.le_trans (by decide : 56 ≤ 80) hRoom.1, hRoom.2⟩ hCapSpec.1
  have hMul := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
  obtain ⟨rfl, rfl, _, rfl, _, rfl, rfl, rfl, rfl⟩ := hret
  have hPayLe : (if livePayout <= k then livePayout else k).toNat ≤ livePayout.toNat :=
    if h : livePayout <= k then by simp only [h, ↓reduceIte, Nat.le_refl]
    else by
      simp only [h, ↓reduceIte]
      exact Nat.le_of_not_le fun hLe => h (UInt64.le_iff_toNat_le.mpr hLe)
  exact ⟨rfl, rfl, rfl, rfl, hCapSpec.1.trans hMul.2.2.2.2.1,
    hCapSpec.2.trans_same (SymExec.SymFrame.of_mulDiv64 hR8'.1 hmulDiv),
    sIns, hCapSpec.2, Nat.le_trans hPayLe (Nat.le_of_eq hMul.2.1), hInsOk⟩
private abbrev WdPrePost (kind : UInt8) (input : Ptr) (s pre : SvmState) (a : InsLiquidityAccounts)
    (b t ins pay nt : UInt64) : Prop :=
  InsLiquidityAdmission a input s ∧ s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
  StackStep s pre 96 ∧ SymExec.SymFrame (fun _ => False) s pre ∧
  readPubkey s (AccountView.keyPtr a.market) = readPubkey s (a.pool.dataPtr + InsPoolOff.market) ∧
  readPubkey s (AccountView.ownerPtr a.receipt) = readPubkey s a.program ∧
  b = s.readU64 (a.ix.ptr + 1) ∧ t = s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) ∧
  0 < b.toNat ∧ b ≤ t ∧ nt = t - b ∧ ∃ sCap, SymExec.SymFrame (fun _ => False) s sCap ∧
    pay.toNat ≤ (b.toNat * ins.toNat) / t.toNat ∧
    ((readPubkey sCap (AccountView.ownerPtr a.market) = readPubkey sCap (AccountView.keyPtr a.core) ∧
      ins = sCap.readU64 (AccountView.dataPtr a.market + poolCashOff kind)) ∨ ins = 0)

/-- Unified single-pass extraction for `wdPreWrites`. -/
theorem wdPreWrites_spec {kind : UInt8} {input : Ptr} {s pre : SvmState}
    {a : InsLiquidityAccounts} {b c t d k ins pay nt : UInt64} (hRoom : StackRoom s 120)
    (hRun : wdPreWrites kind input s = .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    WdPrePost kind input s pre a b t ins pay nt := by
  unfold wdPreWrites at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  replace hRun := AbstractInsuranceSpecs.withdrawMinRead hRun
  svm_symexec hRun
  let a0 : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have hBLeT := UInt64.le_iff_toNat_le.mpr
    (Nat.le_trans (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17))
  have hAdm0 : InsLiquidityAdmission a0 input s :=
    ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals assumption,
      hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
  have hAfter (sCd : SvmState) (hStCd : StackStep s sCd 40) (hFrCd : SymExec.SymFrame (fun _ => False) s sCd)
      (hTail : wdAfterCd kind a0 (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) (s.readU64 (ix.ptr + 1))
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares))
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) sCd =
        .ok (a, b, c, t, d, k, ins, pay, nt) pre) : WdPrePost kind input s pre a b t ins pay nt := by
    obtain ⟨rfl, rfl, rfl, rfl, hSt2, hFr2, sCap, hFrC, hPay, hIns⟩ :=
      wdAfterCd_core (a0 := a0) (step_room hRoom hStCd) hTail
    exact ⟨hAdm0, hreq_12, hStCd.trans hSt2, hFrCd.trans_same hFr2, hreq_9, hreq_11, rfl, rfl,
      UInt64.lt_iff_toNat_lt.mp hreq_16, hBLeT, rfl, sCap, hFrCd.trans_same hFrC, hPay, hIns⟩
  split at hRun
  · obtain ⟨w, st, fr, hTail⟩ := insClockStep (Nat.le_trans (by decide : 41 ≤ 120) hRoom.1) hRun
    svm_symexec hTail
    exact hAfter w st fr hTail
  · exact hAfter s (.refl _ _) (.refl _ _) hRun
theorem wdPreWrites_facts {kind : UInt8} {input : Ptr} {s pre : SvmState}
    {a : InsLiquidityAccounts} {b c t d k ins pay nt : UInt64} (hRoom : StackRoom s 120)
    (hRun : wdPreWrites kind input s = .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    InsLiquidityAdmission a input s ∧ s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
    StackStep s pre 96 ∧ SymExec.SymFrame (fun _ => False) s pre :=
  let h := wdPreWrites_spec hRoom hRun
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
end Percolator.Verify.AbstractAuthenticModuleWithdrawStage
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleWithdrawStage."
