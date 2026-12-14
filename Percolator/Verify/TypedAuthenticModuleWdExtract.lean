import Percolator.Verify.TypedAuthenticModuleDepPost

/-!
Extraction helpers for compiled `InsuranceModule.handleWithdraw`:
1. `wdPreWrites_math_facts`: extracts key/owner/burn/payout/totalShares arithmetic from `wdPreWrites`.
2. `wdBurnWrites_pool_only`: proves `wdBurnWrites` writes `totSh - bSh` at `InsPoolOff.totalShares`
   and leaves all other bytes of `a.pool.dataPtr + [0, InsPoolOff.size)` unchanged.
-/
namespace Percolator.Verify.TypedAuthenticModuleWdExtract

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleWithdrawStage
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns

private theorem insClockStep {β : Type} {f : UInt64 → SolanaM β} {r : β} {s u : SvmState}
    (hr : 41 ≤ s.stackSp.toNat) (h : (InsuranceModule.getClockSlot >>= f) s = .ok r u) :
    ∃ w, StackStep s w 40 ∧ SymExec.SymFrame (fun _ => False) s w ∧ f s.slot w = .ok r u := by
  have h' : (LeanSVM.getClockSlot >>= f) s = .ok r u := by
    obtain ⟨v, w, hc, ht⟩ := (bind_ok_iff ..).mp h
    refine (bind_ok_iff ..).mpr ⟨v, w, ?_, ht⟩
    unfold InsuranceModule.getClockSlot at hc
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc
  obtain ⟨w, _, fr, st, tail⟩ := AgaveAuto.step_getClockSlot hr h'
  exact ⟨w, st, fr, tail⟩

private theorem wdAfterCd_math {kind : UInt8} {a0 a : InsLiquidityAccounts}
    {minPay b0 c0 t0 b c t d k ins pay nt : UInt64} {sCd pre : SvmState} (hRoom : StackRoom sCd 80)
    (hRun : (do
      let pData := AccountView.dataPtr a0.pool
      let rData := AccountView.dataPtr a0.receipt
      let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
      let capLimit ← exitCapLimit rData delay b0
      let ins0 ←
        if (← pubkeyEq (AccountView.ownerPtr a0.market) (AccountView.keyPtr a0.core)) &&
           (← AccountView.dataLen a0.market) >= MktOff.size &&
           (← loadU32 (AccountView.dataPtr a0.market) MktOff.magic) == MAGIC_MARKET &&
           (← loadU64 (AccountView.dataPtr a0.market) MktOff.marketId) ==
             (← loadU64 pData InsPoolOff.marketId) then
          loadU64 (AccountView.dataPtr a0.market) (poolCashOff kind)
        else pure 0
      let livePayout ← Math.mulDiv64 b0 ins0 t0
      let payout := if livePayout <= capLimit then livePayout else capLimit
      SolanaM.require (payout >= minPay) IErr.minPayoutNotMet
      pure (a0, b0, c0, t0, delay, capLimit, ins0, payout, t0 - b0)) sCd =
        .ok (a, b, c, t, d, k, ins, pay, nt) pre) :
    a = a0 ∧ b = b0 ∧ t = t0 ∧ nt = t0 - b0 ∧
    ∃ sCap, SymExec.SymFrame (fun _ => False) sCd sCap ∧
      pay.toNat ≤ (b0.toNat * ins.toNat) / t0.toNat ∧
      ((readPubkey sCap (AccountView.ownerPtr a0.market) = readPubkey sCap (AccountView.keyPtr a0.core) ∧
        ins = sCap.readU64 (AccountView.dataPtr a0.market + poolCashOff kind)) ∨
        ins = 0) := by
  obtain ⟨delay0, sD, hLdD, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases hLdD
  obtain ⟨cap0, sCap, hCap, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hCapSpec : StackStep sCd sCap 48 ∧ SymExec.SymFrame (fun _ => False) sCd sCap := by
    unfold exitCapLimit at hCap
    split at hCap
    · svm_symexec hCap
      have hR41 : 41 ≤ sCd.stackSp.toNat := by
        have := hRoom.1
        omega
      obtain ⟨w, st1, fr1, hCap1⟩ := insClockStep hR41 hCap
      svm_symexec hCap1
      have hR8 : StackRoom w 8 := ⟨by
        have := hRoom.1
        have := st1.1
        omega, Nat.le_trans st1.2 hRoom.2⟩
      have hSp := mulDiv64_full_spec _ _ _ _ _ _ hR8 hmulDiv
      exact ⟨st1.trans hSp.2.2.2.2.1, fr1.trans_same (SymExec.SymFrame.of_mulDiv64 hR8.1 hmulDiv)⟩
    · cases hCap
      exact ⟨.refl _ _, .refl _ _⟩
  svm_symexec hRun
  have hR8' : StackRoom sCap 8 := ⟨by
    have := hRoom.1
    have := hCapSpec.1.1
    omega, Nat.le_trans hCapSpec.1.2 hRoom.2⟩
  split at hRun
  · svm_symexec hRun
    have hMul := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
    have hInj := Prod.mk.inj hret
    have hInj2 := Prod.mk.inj hInj.2
    have hInj3 := Prod.mk.inj hInj2.2
    have hInj4 := Prod.mk.inj hInj3.2
    have hInj5 := Prod.mk.inj hInj4.2
    have hInj6 := Prod.mk.inj hInj5.2
    have hInj7 := Prod.mk.inj hInj6.2
    have hInj8 := Prod.mk.inj hInj7.2
    have hPayLe : pay.toNat ≤ livePayout.toNat := by
      rw [hInj8.1]
      split
      · exact Nat.le_refl _
      · rename_i hNot
        have hLe : cap0 ≤ livePayout := UInt64.le_iff_toNat_le.mpr (by
          have h1 : ¬ livePayout.toNat ≤ cap0.toNat := fun h => hNot (UInt64.le_iff_toNat_le.mpr h)
          omega)
        exact UInt64.le_iff_toNat_le.mp hLe
    have hPkEq : readPubkey sCap (AccountView.ownerPtr a0.market) =
        readPubkey sCap (AccountView.keyPtr a0.core) := by
      rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact hCond.1.1.1
    refine ⟨hInj.1, hInj2.1, hInj4.1, hInj8.2, sCap, hCapSpec.2, ?_, Or.inl ⟨hPkEq, hInj7.1⟩⟩
    rw [hInj7.1]
    exact Nat.le_trans hPayLe (Nat.le_of_eq hMul.2.1)
  · svm_symexec hRun
    have hMul := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
    have hInj := Prod.mk.inj hret
    have hInj2 := Prod.mk.inj hInj.2
    have hInj3 := Prod.mk.inj hInj2.2
    have hInj4 := Prod.mk.inj hInj3.2
    have hInj5 := Prod.mk.inj hInj4.2
    have hInj6 := Prod.mk.inj hInj5.2
    have hInj7 := Prod.mk.inj hInj6.2
    have hInj8 := Prod.mk.inj hInj7.2
    have hPayLe : pay.toNat ≤ livePayout.toNat := by
      rw [hInj8.1]
      split
      · exact Nat.le_refl _
      · rename_i hNot
        have h1 : ¬ livePayout.toNat ≤ cap0.toNat := fun h => hNot (UInt64.le_iff_toNat_le.mpr h)
        omega
    refine ⟨hInj.1, hInj2.1, hInj4.1, hInj8.2, sCap, hCapSpec.2, ?_, Or.inr hInj7.1⟩
    rw [hInj7.1]
    exact Nat.le_trans hPayLe (Nat.le_of_eq hMul.2.1)

theorem wdPreWrites_math_facts {kind : UInt8} {input : Ptr} {s pre : SvmState}
    {a : InsLiquidityAccounts} {b c t d k ins pay nt : UInt64}
    (hRoom : StackRoom s 120)
    (hRun : wdPreWrites kind input s = .ok (a, b, c, t, d, k, ins, pay, nt) pre)
    (hMktOwnSp : STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr a.market).toNat ∧
      (AccountView.ownerPtr a.market).toNat + 32 ≤ 2 ^ 64)
    (hCoreKSp : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr a.core).toNat ∧
      (AccountView.keyPtr a.core).toNat + 32 ≤ 2 ^ 64)
    (hCashSp : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr a.market + poolCashOff kind).toNat ∧
      (AccountView.dataPtr a.market + poolCashOff kind).toNat + 8 ≤ 2 ^ 64) :
    readPubkey s (AccountView.keyPtr a.market) = readPubkey s (a.pool.dataPtr + InsPoolOff.market) ∧
    readPubkey s (AccountView.ownerPtr a.receipt) = readPubkey s a.program ∧
    b = s.readU64 (a.ix.ptr + 1) ∧ t = s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) ∧
    0 < b.toNat ∧ b ≤ t ∧ nt = t - b ∧
    pay.toNat ≤ (b.toNat * ins.toNat) / t.toNat ∧
    (0 < pay.toNat → readPubkey s (AccountView.ownerPtr a.market) = readPubkey s (AccountView.keyPtr a.core) ∧
      ins = s.readU64 (AccountView.dataPtr a.market + poolCashOff kind)) ∧
    ins.toNat ≤ (s.readU64 (AccountView.dataPtr a.market + poolCashOff kind)).toNat := by
  unfold wdPreWrites at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  replace hRun := TypedInsuranceSpecs.withdrawMinRead hRun
  svm_symexec hRun
  let a0 : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have hAfter : a = a0 ∧ b = s.readU64 (ix.ptr + 1) ∧
      t = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
      nt = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      ∃ sCap, SymExec.SymFrame (fun _ => False) s sCap ∧
        pay.toNat ≤ ((s.readU64 (ix.ptr + 1)).toNat * ins.toNat) /
          (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ∧
        ((readPubkey sCap (AccountView.ownerPtr mkt) = readPubkey sCap (AccountView.keyPtr percProg) ∧
          ins = sCap.readU64 (AccountView.dataPtr mkt + poolCashOff kind)) ∨ ins = 0) := by
    split at hRun
    · have hR41 : 41 ≤ s.stackSp.toNat := by
        have := hRoom.1
        omega
      obtain ⟨w, st, fr, hTail⟩ := insClockStep hR41 hRun
      svm_symexec hTail
      have hR80 : StackRoom w 80 := ⟨by
        have := hRoom.1
        have := st.1
        omega, Nat.le_trans st.2 hRoom.2⟩
      obtain ⟨hA, hB, hT, hNt, sCap, hFr2, hPay, hIns⟩ := wdAfterCd_math (a0 := a0) hR80 hTail
      exact ⟨hA, hB, hT, hNt, sCap, fr.trans_same hFr2, hPay, hIns⟩
    · have hR80 : StackRoom s 80 := ⟨Nat.le_trans (by decide : 80 ≤ 120) hRoom.1, hRoom.2⟩
      exact wdAfterCd_math (a0 := a0) hR80 hRun
  obtain ⟨rfl, rfl, rfl, rfl, sCap, hFrCap, hPayLe, hInsDisj⟩ := hAfter
  have hFrM : MemStackOr s sCap (fun _ => False) := fun x hx =>
    hFrCap.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hRoom.2) id)
  have hMO := memStackOr_readPubkey_outside hFrM hMktOwnSp.1 hMktOwnSp.2 fun _ _ => id
  have hCK := memStackOr_readPubkey_outside hFrM hCoreKSp.1 hCoreKSp.2 fun _ _ => id
  have hCa := memStackOr_readU64_outside hFrM hCashSp.1 hCashSp.2 fun _ _ => id
  have hBLeT : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17))
  refine ⟨hreq_9, hreq_11, rfl, rfl, UInt64.lt_iff_toNat_lt.mp hreq_16, hBLeT, rfl, hPayLe, ?_, ?_⟩
  · intro hPos
    rcases hInsDisj with ⟨hOwnC, hInsC⟩ | hIns0
    · exact ⟨hMO.symm.trans (hOwnC.trans hCK), hInsC.trans hCa⟩
    · rw [hIns0] at hPayLe
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, Nat.mul_zero, Nat.zero_div] at hPayLe
      omega
  · rcases hInsDisj with ⟨_, hInsC⟩ | hIns0
    · rw [hInsC.trans hCa]
      exact Nat.le_refl _
    · rw [hIns0]
      exact Nat.zero_le _

theorem wdBurnWrites_pool_only {a : InsLiquidityAccounts} {b c t d k : UInt64} {s u : SvmState}
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size)
    (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (hRun : wdBurnWrites a b c t d k s = .ok () u) :
    u.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = t - b ∧
    ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
      ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → u.mem x = s.mem x := by
  have hOutRec (st : SvmState) (off v : UInt64) (hf : off.toNat + 8 ≤ InsRecOff.size.toNat)
      (x : Ptr) (hxP : inSpan a.pool.dataPtr InsPoolOff.size x) :
      (st.writeU64 (a.receipt.dataPtr + off) v).mem x = st.mem x := by
    have hR2 := hRecSp.2
    have hAdd : (a.receipt.dataPtr + off).toNat = a.receipt.dataPtr.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine mem_writeU64_outside_span st _ x v (by omega) fun hIn => ?_
    unfold inSpan at hxP hIn
    unfold spansDisjoint at hSep
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hPoolT : (a.pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    have hP2 := hPoolSp.2
    have hT : InsPoolOff.totalShares.toNat = 16 := rfl
    have hSz : InsPoolOff.size.toNat = 168 := rfl
    have hAdd : (a.pool.dataPtr + InsPoolOff.totalShares).toNat = a.pool.dataPtr.toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    omega
  have hInPoolT : ∀ y, inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 y →
      inSpan a.pool.dataPtr InsPoolOff.size y := by
    intro y hy
    have hP2 := hPoolSp.2
    have hT : InsPoolOff.totalShares.toNat = 16 := rfl
    have hSz : InsPoolOff.size.toNat = 168 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (a.pool.dataPtr + InsPoolOff.totalShares).toNat = a.pool.dataPtr.toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    unfold inSpan at hy ⊢
    omega
  unfold wdBurnWrites at hRun
  have hSplit : ((do
      storeU64 a.receipt.dataPtr InsRecOff.shares (c - b)
      let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
      storeU64 a.receipt.dataPtr InsRecOff.minShares
        (if c - b == 0 then 0 else if oldMin <= c - b then oldMin else c - b)
      storeU64 a.pool.dataPtr InsPoolOff.totalShares (t - b)) >>= fun _ =>
      commitExitQueue a.receipt.dataPtr d b k) s = .ok () u := by
    simpa only [bind_assoc] using hRun
  obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp hSplit
  have hS2Mem (x : Ptr) (hxP : inSpan a.pool.dataPtr InsPoolOff.size x) : u.mem x = s1.mem x := by
    unfold commitExitQueue at h2
    by_cases hd : d > 0
    · simp only [hd, ↓reduceIte, storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h2
      split at h2
      · cases h2
        rw [hOutRec _ _ _ (by decide) x hxP, hOutRec _ _ _ (by decide) x hxP,
          hOutRec _ _ _ (by decide) x hxP, hOutRec _ _ _ (by decide) x hxP]
      · cases h2
        rw [hOutRec _ _ _ (by decide) x hxP, hOutRec _ _ _ (by decide) x hxP]
    · simp only [hd, ↓reduceIte, Pure.pure, SolanaM.pure] at h2
      cases h2
      rfl
  simp only [storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h1
  cases h1
  refine ⟨?_, fun x hxP hxNotT => ?_⟩
  · have hEq := readU64_eq_of_memEqRange hPoolT fun y hy => hS2Mem y (hInPoolT y hy)
    exact hEq.trans (readU64_writeU64_same' _ _ _)
  · rw [hS2Mem x hxP, mem_writeU64_outside_span _ _ x (t - b) hPoolT hxNotT,
      hOutRec _ _ _ (by decide) x hxP, hOutRec _ _ _ (by decide) x hxP]

#print axioms wdPreWrites_math_facts
#print axioms wdBurnWrites_pool_only
end Percolator.Verify.TypedAuthenticModuleWdExtract
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWdExtract."
