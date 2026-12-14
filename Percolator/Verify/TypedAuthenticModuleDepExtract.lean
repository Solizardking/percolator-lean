import Percolator.Verify.TypedAuthenticModuleLinkedBundle

/-!
Extraction helpers for compiled `InsuranceModule.handleDeposit`:
1. `depPreInit_math_facts`: extracts key/owner/status/NAV/mint/totalShares arithmetic from `depPreInit`.
2. `depInit_depWrites_pool_only`: proves `depInitReceipt >> depWrites` modifies ONLY
   `InsPoolOff.totalShares` (8 bytes) inside `a.pool.dataPtr + [0, InsPoolOff.size)`.
-/
namespace Percolator.Verify.TypedAuthenticModuleDepExtract

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleDepositStage
open Percolator.Verify.TypedShareLedgerIns Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns

private theorem checkedAdd64_ok {a b r : UInt64} {s t : SvmState}
    (h : checkedAdd64 a b s = .ok r t) : t = s ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd64 at h
  svm_symexec h
  have hLe : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp hreq
  have hAdd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have hNW : a.toNat + b.toNat < 2 ^ 64 := by
    by_cases hLt : a.toNat + b.toNat < 2 ^ 64
    · exact hLt
    · have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
      have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
      have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      omega
  exact ⟨hpost, hret, hret ▸ u64_add_toNat_noWrap hNW⟩

theorem depPreInit_math_facts {kind : UInt8} {input : Ptr} {s priced : SvmState}
    {a : InsLiquidityAccounts} {amount minted newTot nav : UInt64}
    (hRoom : StackRoom s 16) (hKind : kind = 0 ∨ kind = 1)
    (hRun : depPreInit kind input s = .ok (a, amount, minted, newTot, nav) priced)
    (hTotSp : STACK_MEM_HI.toNat ≤ (a.pool.dataPtr + InsPoolOff.totalShares).toNat ∧
      (a.pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64)
    (hRecOwnSp : STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr a.receipt).toNat ∧
      (AccountView.ownerPtr a.receipt).toNat + 32 ≤ 2 ^ 64)
    (hProgSp : STACK_MEM_HI.toNat ≤ a.program.toNat ∧ a.program.toNat + 32 ≤ 2 ^ 64)
    (hTotPos : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
    readPubkey s (AccountView.keyPtr a.market) = readPubkey s (a.pool.dataPtr + InsPoolOff.market) ∧
    readPubkey s (AccountView.ownerPtr a.market) = readPubkey s (AccountView.keyPtr a.core) ∧
    readPubkey s (AccountView.ownerPtr a.receipt) = readPubkey s a.program ∧
    s.readU8 (a.market.dataPtr + MktOff.status) = STATUS_ACTIVE ∧
    0 < amount.toNat ∧ 0 < nav.toNat ∧ 0 < minted.toNat ∧
    (kind = 0 → nav.toNat = (s.readU64 (a.market.dataPtr + MktOff.insurance)).toNat +
      (s.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat) ∧
    (kind = 1 → nav = s.readU64 (a.market.dataPtr + MktOff.buffer)) ∧
    minted.toNat = (amount.toNat * (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) / nav.toNat ∧
    newTot.toNat = (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat + minted.toNat := by
  unfold depPreInit at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  have hOpt {β : Type} {cond : Prop} [Decidable cond] {p : Ptr} {off : UInt64}
      {f : UInt64 → SolanaM β} {r : β}
      (h : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r priced) :
      ∃ v, f v s = .ok r priced := by
    by_cases hc : cond
    · simp only [hc, ite_true] at h
      exact ⟨_, SvmPeel.bind_loadU64_ok h⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using h⟩
  obtain ⟨minSh, hRun⟩ := hOpt hRun
  svm_symexec hRun using [requireMarketId]
  obtain ⟨nav0, navSt, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hRun
  have hR8 : StackRoom s 8 := ⟨Nat.le_trans (by decide : 8 ≤ 16) hRoom.1, hRoom.2⟩
  obtain ⟨hSt1, hFr1, _⟩ := ins_deposit_nav_frame hR8 hNav
  have hR8' : StackRoom navSt 8 := ⟨by
    have h1 := hRoom.1
    have h2 := hSt1.1
    omega, Nat.le_trans hSt1.2 hRoom.2⟩
  have hNavEq : (kind = 0 → nav0.toNat = (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) ∧
      (kind = 1 → nav0 = s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)) := by
    unfold depositNav at hNav
    rcases hKind with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hNav
      obtain ⟨_, _, h1, hNav⟩ := (bind_ok_iff ..).mp hNav
      cases h1
      obtain ⟨_, _, h2, hNav⟩ := (bind_ok_iff ..).mp hNav
      cases h2
      obtain ⟨nav1, sA, hAdd, hNav⟩ := (bind_ok_iff ..).mp hNav
      obtain ⟨hSA, _, hSum⟩ := checkedAdd64_ok hAdd
      rw [hSA] at hNav
      obtain ⟨_, _, h3, hNav⟩ := (bind_ok_iff ..).mp hNav
      cases h3
      obtain ⟨_, _, _, hNav⟩ := (bind_ok_iff ..).mp hNav
      obtain ⟨_, _, hReq, hRet⟩ := (bind_ok_iff ..).mp hNav
      obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq
      have hEq := (SvmStep.ok.inj hRet).1
      subst hEq
      exact ⟨fun _ => hSum, fun h => absurd h (by decide)⟩
    · simp only [show ((1 : UInt8) == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte] at hNav
      cases hNav
      exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  have hFrM : MemStackOr s navSt (fun _ => False) := fun x hx =>
    hFr1.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hRoom.2) id)
  have hEqA : a = ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩ := by
    svm_symexec +split hRun
    · exact (Prod.mk.inj hret).1
    · exact (Prod.mk.inj hret).1
  subst hEqA
  have hTotEq : navSt.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    memStackOr_readU64_outside hFrM hTotSp.1 hTotSp.2 fun _ _ => id
  have hRecOwnEq : readPubkey navSt (AccountView.ownerPtr receipt) = readPubkey s (AccountView.ownerPtr receipt) :=
    memStackOr_readPubkey_outside hFrM hRecOwnSp.1 hRecOwnSp.2 fun _ _ => id
  have hProgEq : readPubkey navSt progId = readPubkey s progId :=
    memStackOr_readPubkey_outside hFrM hProgSp.1 hProgSp.2 fun _ _ => id
  have hRecOwn : readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId := by
    rw [← hRecOwnEq, ← hProgEq]
    exact hreq_21
  have hTotNe0 : (navSt.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = false := by
    rw [hTotEq, beq_eq_false_iff_ne]
    intro h0
    rw [h0] at hTotPos
    exact Nat.lt_irrefl 0 hTotPos
  simp only [hTotNe0, Bool.false_eq_true, ↓reduceIte] at hRun
  obtain ⟨_, _, hReqN, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hNavPos, hSN⟩ := (require_ok_iff ..).mp hReqN
  rw [hSN] at hRun
  obtain ⟨m1, sM, hMulRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hReqM, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hMPos, hSM⟩ := (require_ok_iff ..).mp hReqM
  rw [hSM] at hRun
  obtain ⟨nTot1, sT, hAddRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hST, _, hAddSum⟩ := checkedAdd64_ok hAddRun
  rw [hST] at hRun
  obtain ⟨⟨m2, n2⟩, sP, hPure, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hPInj := SvmStep.ok.inj hPure
  obtain ⟨hM2, hN2⟩ := Prod.mk.inj hPInj.1
  rw [← hM2, ← hN2, ← hPInj.2] at hRun
  obtain ⟨_, _, hReqMin, hRet⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hSMin⟩ := (require_ok_iff ..).mp hReqMin
  rw [hSMin] at hRet
  have hInj := Prod.mk.inj (SvmStep.ok.inj hRet).1
  obtain ⟨rfl, rfl, rfl, rfl⟩ : s.readU64 (ix.ptr + 1) = amount ∧ m1 = minted ∧ nTot1 = newTot ∧ nav0 = nav :=
    ⟨(Prod.mk.inj hInj.2).1, (Prod.mk.inj (Prod.mk.inj hInj.2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hInj.2).2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hInj.2).2).2).2⟩
  have hMul := mulDiv64_full_spec _ _ _ _ _ _ hR8' hMulRun
  rw [hTotEq] at hMul hAddSum
  exact ⟨hreq_14, hreq_16, hRecOwn, hreq_20, UInt64.lt_iff_toNat_lt.mp hreq_11,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPos),
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPos),
    hNavEq.1, hNavEq.2, hMul.2.1, hAddSum⟩

private def depWritesTab (a : InsLiquidityAccounts) : SolanaM Ptr :=
  stackAlloc 56 >>= fun accs7 => storeU64 accs7 0 a.dex >>= fun _ => storeU64 accs7 8 a.market >>= fun _ =>
    storeU64 accs7 16 a.owner >>= fun _ => storeU64 accs7 24 a.token >>= fun _ =>
    storeU64 accs7 32 a.mint >>= fun _ => storeU64 accs7 40 a.vault >>= fun _ =>
    storeU64 accs7 48 a.tokenProgram >>= fun _ => pure accs7

private def depWritesStores (a : InsLiquidityAccounts) (newTot newRecSh curSlot newMin : UInt64) :
    SolanaM Unit :=
  storeU64 (AccountView.dataPtr a.pool) InsPoolOff.totalShares newTot >>= fun _ =>
  storeU64 (AccountView.dataPtr a.receipt) InsRecOff.shares newRecSh >>= fun _ =>
  storeU32 (AccountView.dataPtr a.receipt) InsRecOff.lastDepositBucket ((curSlot >>> 4) &&& 0xFFFFFFFF).toUInt32 >>=
    fun _ => storeU64 (AccountView.dataPtr a.receipt) InsRecOff.lastDepositSlot curSlot >>= fun _ =>
  storeU64 (AccountView.dataPtr a.receipt) InsRecOff.startSlot curSlot >>= fun _ =>
  storeU64 (AccountView.dataPtr a.receipt) InsRecOff.minShares newMin

private theorem depWrites_eq_split (a : InsLiquidityAccounts) (minted newTot : UInt64) :
    depWrites a minted newTot = (do
      let oldRecSh ← loadU64 (AccountView.dataPtr a.receipt) InsRecOff.shares
      let oldMin ← loadU64 (AccountView.dataPtr a.receipt) InsRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh minted
      let curSlot ← InsuranceModule.getClockSlot
      let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
      depWritesStores a newTot newRecSh curSlot newMin
      depWritesTab a) := by
  simp only [depWrites, depWritesStores, depWritesTab, bind_assoc]

private theorem depTab_mem_eq {a : InsLiquidityAccounts} {accs : UInt64} {preAcc cpiStart : SvmState}
    {x : Ptr} (hSp : 56 ≤ preAcc.stackSp.toNat ∧ preAcc.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hxAbove : STACK_MEM_HI.toNat ≤ x.toNat) (hTab : depWritesTab a preAcc = .ok accs cpiStart) :
    cpiStart.mem x = preAcc.mem x := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlign56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
  unfold depWritesTab at hTab
  simp only [stackAlloc, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hTab
  cases hTab
  simp only [hAlign56]
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hBase : (preAcc.stackSp - 56).toNat = preAcc.stackSp.toNat - 56 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h56]
  have hStk (st : SvmState) (c v : UInt64) (hc : c.toNat + 8 ≤ 56) :
      (st.writeU64 (preAcc.stackSp - 56 + c) v).mem x = st.mem x := by
    have hpc : (preAcc.stackSp - 56 + c).toNat = (preAcc.stackSp - 56).toNat + c.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine mem_writeU64_outside_span st _ x v (by omega) ?_
    unfold inSpan
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  rw [hStk _ 48 _ (by decide), hStk _ 40 _ (by decide), hStk _ 32 _ (by decide),
    hStk _ 24 _ (by decide), hStk _ 16 _ (by decide), hStk _ 8 _ (by decide), hStk _ 0 _ (by decide)]

private theorem depStores_mem_sp {a : InsLiquidityAccounts} {newTot newRecSh curSlot newMin : UInt64}
    {w preAcc : SvmState} {x : Ptr} (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size)
    (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hxNotR : ¬ inSpan a.receipt.dataPtr InsRecOff.size x)
    (hxNotT : ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x)
    (hRun : depWritesStores a newTot newRecSh curSlot newMin w = .ok () preAcc) :
    preAcc.stackSp = w.stackSp ∧ preAcc.mem x = w.mem x := by
  unfold depWritesStores at hRun
  simp only [storeU64, storeU32, rawStoreU64, rawStoreU32, Bind.bind, SolanaM.bind] at hRun
  cases hRun
  refine ⟨rfl, ?_⟩
  have hRec64 (st : SvmState) (off v : UInt64) (hf : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      (st.writeU64 (a.receipt.dataPtr + off) v).mem x = st.mem x := by
    have hR2 := hRecSp.2
    have hAdd : (a.receipt.dataPtr + off).toNat = a.receipt.dataPtr.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine mem_writeU64_outside_span st _ x v (by omega) fun hIn => hxNotR ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact ⟨by unfold inSpan at hIn
              omega, by unfold inSpan at hIn
                        omega⟩
  have hRec32 (st : SvmState) (off : UInt64) (v : UInt32) (hf : off.toNat + 4 ≤ InsRecOff.size.toNat) :
      (st.writeU32 (a.receipt.dataPtr + off) v).mem x = st.mem x := by
    have hR2 := hRecSp.2
    have hAdd : (a.receipt.dataPtr + off).toNat = a.receipt.dataPtr.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine mem_writeU32_outside st _ x v (by omega) fun hIn => hxNotR ?_
    have h4 : (4 : UInt64).toNat = 4 := rfl
    exact ⟨by unfold inSpan at hIn
              omega, by unfold inSpan at hIn
                        omega⟩
  have hPoolT : (a.pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    have := hPoolSp.2
    have hT : InsPoolOff.totalShares.toNat = 16 := rfl
    have hSz : InsPoolOff.size.toNat = 168 := rfl
    have hAdd : (a.pool.dataPtr + InsPoolOff.totalShares).toNat = a.pool.dataPtr.toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    omega
  rw [hRec64 _ _ _ (by decide), hRec64 _ _ _ (by decide), hRec64 _ _ _ (by decide),
    hRec32 _ _ _ (by decide), hRec64 _ _ _ (by decide),
    mem_writeU64_outside_span _ _ x newTot hPoolT hxNotT]

theorem depInit_depWrites_pool_only {a : InsLiquidityAccounts} {minted newTot accs : UInt64}
    {priced inited cpiStart : SvmState}
    (hRoom : 97 ≤ priced.stackSp.toNat) (hHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size)
    (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (hPoolK : SpanValid a.pool.keyPtr 32) (hOwnK : SpanValid a.owner.keyPtr 32)
    (hRecPK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32)
    (hRecOK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32)
    (hInit : depInitReceipt a.receipt a.pool a.owner priced = .ok () inited)
    (hWr : depWrites a minted newTot inited = .ok accs cpiStart) :
    ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
      ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → cpiStart.mem x = priced.mem x := by
  have hInitBody := SvmPeel.bind_loadU32_ok
    (show (loadU32 a.receipt.dataPtr InsRecOff.magic >>= _) priced = .ok () inited from hInit)
  have hIF := ins_deposit_initialize_frame hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInitBody
  have hInSp : inited.stackSp = priced.stackSp := hIF.2.1
  intro x hxP hxNotT
  have hxNotR : ¬ inSpan a.receipt.dataPtr InsRecOff.size x := fun hxR => by
    unfold inSpan at hxP hxR
    unfold spansDisjoint at hSep
    omega
  have hxAbove : STACK_MEM_HI.toNat ≤ x.toNat := by
    have := hPoolSp.1
    unfold inSpan at hxP
    omega
  rw [← hIF.1 x fun hOr => hOr.elim (fun hLt => by omega) hxNotR]
  rw [depWrites_eq_split] at hWr
  obtain ⟨oldRecSh, s1, h1, hWr⟩ := (bind_ok_iff ..).mp hWr
  cases h1
  obtain ⟨oldMin, s2, h2, hWr⟩ := (bind_ok_iff ..).mp hWr
  cases h2
  obtain ⟨newRecSh, s3, h3, hWr⟩ := (bind_ok_iff ..).mp hWr
  obtain ⟨hS3, _, _⟩ := checkedAdd64_ok h3
  rw [hS3] at hWr
  obtain ⟨curSlot, w, hClk, hWr⟩ := (bind_ok_iff ..).mp hWr
  have hClk' : (LeanSVM.getClockSlot >>= fun v => pure v) inited = .ok curSlot w := by
    refine (bind_ok_iff ..).mpr ⟨curSlot, w, ?_, rfl⟩
    unfold InsuranceModule.getClockSlot at hClk
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hClk
  have hIn41 : 41 ≤ inited.stackSp.toNat := hInSp.symm ▸ Nat.le_trans (by decide : 41 ≤ 97) hRoom
  obtain ⟨w0, _, hClkFr, hClkSt, hPure⟩ := AgaveAuto.step_getClockSlot hIn41 hClk'
  cases hPure
  obtain ⟨⟨⟩, preAcc, hStRun, hTab⟩ := (bind_ok_iff ..).mp hWr
  obtain ⟨hPreSpEq, hPreMemEq⟩ := depStores_mem_sp hPoolSp hRecSp hxNotR hxNotT hStRun
  have hPreSp : 56 ≤ preAcc.stackSp.toNat ∧ preAcc.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hClkSt.1
    have h2 := hClkSt.2
    rw [hPreSpEq]
    rw [hInSp] at h1 h2
    omega
  rw [depTab_mem_eq hPreSp hxAbove hTab, hPreMemEq]
  exact symFrame_mem_above hClkFr hxAbove (hInSp ▸ hHi)

#print axioms depPreInit_math_facts
#print axioms depInit_depWrites_pool_only
end Percolator.Verify.TypedAuthenticModuleDepExtract
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleDepExtract."
