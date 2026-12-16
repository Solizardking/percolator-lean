import Percolator.Verify.AbstractAuthenticModuleSlotRead

/-! Extraction helpers for compiled `InsuranceModule.handleDeposit`. -/
namespace Percolator.Verify.AbstractAuthenticModuleDepExtract
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
  Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractShareLedgerIns
  Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractAuthenticModuleDepositStage Percolator.Verify.AbstractAuthenticModuleSlotRead
  Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
  Percolator.Verify.TypedChainComposition

theorem depPreInit_math_facts {kind : UInt8} {input : Ptr} {s priced : SvmState} {a : InsLiquidityAccounts}
    {amount minted newTot nav : UInt64} (hRoom : StackRoom s 16) (hKind : kind = 0 ∨ kind = 1)
    (hRun : depPreInit kind input s = .ok (a, amount, minted, newTot, nav) priced)
    (hTotSp : STACK_MEM_HI.toNat ≤ (a.pool.dataPtr + InsPoolOff.totalShares).toNat ∧
      (a.pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64)
    (hTotPos : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
    0 < nav.toNat ∧ (kind = 0 → nav.toNat = (s.readU64 (a.market.dataPtr + MktOff.insurance)).toNat +
      (s.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat) ∧
    (kind = 1 → nav = s.readU64 (a.market.dataPtr + MktOff.buffer)) ∧
    minted.toNat = (amount.toNat * (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) / nav.toNat ∧
    newTot.toNat = (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat + minted.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, navSt, hFr1, _, _, hNav, hPos⟩ := depPreInit_core hRoom hRun
  have hTotEq := memStackOr_readU64_outside
    (fun x hx => hFr1.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hRoom.2) id))
    hTotSp.1 hTotSp.2 fun _ _ => id
  unfold depositNav at hNav
  have hNavEq : (kind = 0 → nav.toNat = (s.readU64 (a.market.dataPtr + MktOff.insurance)).toNat +
        (s.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat) ∧
      (kind = 1 → nav = s.readU64 (a.market.dataPtr + MktOff.buffer)) := by
    rcases hKind with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hNav
      obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hNav
      cases h1
      obtain ⟨_, _, h2, h3⟩ := (bind_ok_iff ..).mp h2
      cases h2
      obtain ⟨a1, s1, hAdd, hRest⟩ := (bind_ok_iff ..).mp h3
      obtain ⟨rfl, _, hAddSum⟩ := checkedAdd64_ok hAdd
      have h8 : 8 ≤ s1.stackSp.toNat := Nat.le_trans (by decide : 8 ≤ 16) hRoom.1
      svm_symexec hRest
      exact ⟨fun _ => hret ▸ hAddSum, fun h => absurd h (by decide)⟩
    · simp only [show ((1 : UInt8) == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte] at hNav
      cases hNav
      exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  obtain ⟨hNPos, _, hMint, hNewTot⟩ := hPos (hTotEq.symm ▸ hTotPos)
  exact ⟨hNPos, hNavEq.1, hNavEq.2, hTotEq ▸ hMint, hTotEq ▸ hNewTot⟩
private def depWritesCore (a : InsLiquidityAccounts) (newTot newRecSh oldRecSh oldMin curSlot : UInt64) :
    SolanaM Unit := do
  storeU64 a.pool.dataPtr InsPoolOff.totalShares newTot
  storeU64 a.receipt.dataPtr InsRecOff.shares newRecSh
  storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((curSlot >>> 4) &&& 0xFFFFFFFF).toUInt32
  storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot curSlot
  storeU64 a.receipt.dataPtr InsRecOff.startSlot curSlot
  storeU64 a.receipt.dataPtr InsRecOff.minShares
    (if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh)
private def depAccs7 (a : InsLiquidityAccounts) : SolanaM Ptr := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex
  storeU64 accs7 8 a.market
  storeU64 accs7 16 a.owner
  storeU64 accs7 24 a.token
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.vault
  storeU64 accs7 48 a.tokenProgram
  pure accs7
private theorem depWrites_split {a : InsLiquidityAccounts} {minted newTot accs : UInt64}
    {inited cpiStart : SvmState} (hRoom : 41 ≤ inited.stackSp.toNat)
    (hRun : depWrites a minted newTot inited = .ok accs cpiStart) :
    ∃ (oldRecSh oldMin newRecSh : UInt64) (w0 preAcc : SvmState), StackStep inited w0 40 ∧
      SymExec.SymFrame (fun _ => False) inited w0 ∧
      depWritesCore a newTot newRecSh oldRecSh oldMin inited.slot w0 = .ok () preAcc ∧
      depAccs7 a preAcc = .ok accs cpiStart := by
  unfold depWrites at hRun
  obtain ⟨oldRecSh, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  rw [(SvmStep.ok.inj h1).2.symm] at hRun
  obtain ⟨oldMin, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  rw [(SvmStep.ok.inj h2).2.symm] at hRun
  obtain ⟨newRecSh, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hS3, _, _⟩ := checkedAdd64_ok h3
  obtain ⟨w0, hClkSt, hClkFr, hPure⟩ := insClockStep hRoom (hS3 ▸ hRun)
  obtain ⟨⟨⟩, preAcc, hStRun, hTab⟩ := (bind_ok_iff ..).mp (by
    simpa only [depWritesCore, depAccs7, bind_assoc] using hPure :
      (depWritesCore a newTot newRecSh oldRecSh oldMin inited.slot >>= fun _ => depAccs7 a) w0 = .ok accs cpiStart)
  exact ⟨oldRecSh, oldMin, newRecSh, w0, preAcc, hClkSt, hClkFr, hStRun, hTab⟩
theorem depInit_depWrites_pool_only {a : InsLiquidityAccounts} {minted newTot accs : UInt64}
    {priced inited cpiStart : SvmState} (hRoom : 97 ≤ priced.stackSp.toNat)
    (hHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size) (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (hPoolK : SpanValid a.pool.keyPtr 32) (hOwnK : SpanValid a.owner.keyPtr 32)
    (hRecPK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (hRecOK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (hInit : depInitReceipt a.receipt a.pool a.owner priced = .ok () inited)
    (hWr : depWrites a minted newTot inited = .ok accs cpiStart) :
    ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
      ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → cpiStart.mem x = priced.mem x := by
  have hIF := ins_deposit_initialize_frame hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK
    (SvmPeel.bind_loadU32_ok (show (loadU32 a.receipt.dataPtr InsRecOff.magic >>= _) priced = .ok () inited from hInit))
  have hInSp := hIF.2.1
  intro x hxP hxNotT
  have hxNotR : ¬ inSpan a.receipt.dataPtr InsRecOff.size x := by
    unfold inSpan at hxP ⊢
    unfold spansDisjoint at hSep
    omega
  have hxAbove : STACK_MEM_HI.toNat ≤ x.toNat := by
    have := hPoolSp.1
    unfold inSpan at hxP
    omega
  rw [← hIF.1 x fun hOr => hOr.elim (fun hLt => by omega) hxNotR]
  obtain ⟨_, _, _, w0, preAcc, hClkSt, hClkFr, hStRun, hTab⟩ :=
    depWrites_split (hInSp.symm ▸ Nat.le_trans (by decide : 41 ≤ 97) hRoom) hWr
  have hC : InsPoolOff.totalShares.toNat = 16 ∧ InsPoolOff.size.toNat = 168 := by decide
  have ⟨_, hPoolT, _⟩ := hPoolSp.field_noWrap (off := InsPoolOff.totalShares) (w := 8) (by omega)
  have hPreAcc : preAcc.stackSp = w0.stackSp ∧ preAcc.mem x = w0.mem x := by
    simp only [depWritesCore, storeU64, storeU32, rawStoreU64, rawStoreU32, Bind.bind, SolanaM.bind] at hStRun
    cases hStRun
    exact ⟨rfl, by
      rw [writeU64_out_region hRecSp (by decide) hxNotR, writeU64_out_region hRecSp (by decide) hxNotR,
        writeU64_out_region hRecSp (by decide) hxNotR, writeU32_out_region hRecSp (by decide) hxNotR,
        writeU64_out_region hRecSp (by decide) hxNotR, mem_writeU64_outside_span _ _ x newTot hPoolT hxNotT]⟩
  have h1 := hClkSt.1
  have h2 := hClkSt.2
  rw [← hPreAcc.1, hInSp] at h1 h2
  exact ((accs7_table_reads (by omega) (by omega) hTab).2.1 x
    fun hOr => hOr.elim (fun hLt => by omega) False.elim).trans
    (hPreAcc.2.trans (symFrame_mem_above hClkFr hxAbove (hInSp ▸ hHi)))
theorem depWrites_table {a : InsLiquidityAccounts} {minted newTot accs : UInt64} {inited cpiStart : SvmState}
    (hRoom : 97 ≤ inited.stackSp.toNat) (hHi : inited.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : depWrites a minted newTot inited = .ok accs cpiStart) :
    cpiStart.readU64 (accs + 0) = a.dex ∧ cpiStart.readU64 (accs + 8) = a.market ∧
    cpiStart.readU64 (accs + 16) = a.owner ∧ cpiStart.readU64 (accs + 24) = a.token ∧
    cpiStart.readU64 (accs + 32) = a.mint ∧ cpiStart.readU64 (accs + 40) = a.vault ∧
    cpiStart.readU64 (accs + 48) = a.tokenProgram := by
  obtain ⟨_, _, _, w, preAcc, hClkSt, _, hBody, hTab⟩ :=
    depWrites_split (Nat.le_trans (by decide : 41 ≤ 97) hRoom) hRun
  have hSp : preAcc.stackSp = w.stackSp := by
    simp only [depWritesCore, storeU64, storeU32, rawStoreU64, rawStoreU32, Bind.bind, SolanaM.bind] at hBody
    cases hBody
    rfl
  have _ := hClkSt.1
  have _ := hClkSt.2
  rw [← hSp] at *
  exact (accs7_table_reads (by omega) (by omega) hTab).2.2
end Percolator.Verify.AbstractAuthenticModuleDepExtract
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleDepExtract."
