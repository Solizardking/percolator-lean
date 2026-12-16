import Percolator.Verify.AbstractInsuranceSpecsCpi
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
open TypedModuleMathAndIns
private theorem depositNavOfRun {β : Type} {kind : UInt8} {mData : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : (depositNav kind mData >>= f) s = .ok r t) :
    ∃ nav u, StackStep s u 8 ∧ CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      (kind = 0 →
        let ins := s.readU64 (mData + MktOff.insurance)
        let fronted := s.readU64 (mData + MktOff.insFronted)
        let maxFrontBps := s.readU16 (mData + MktOff.maxFrontBps)
        nav.toNat = ins.toNat + fronted.toNat ∧ ins.toNat + fronted.toNat < 2 ^ 64 ∧
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (kind ≠ 0 → nav = s.readU64 (mData + MktOff.buffer)) ∧
      f nav u = .ok r t := by
  unfold depositNav at h
  svm_symexec +split h
  · have hNav := u64_add_toNat_noWrap hadd
    have e := Nat.mul_le_mul_right 10_000 (UInt64.le_iff_toNat_le.mp hreq)
    rw [hmulDiv_2, hNav] at e
    exact ⟨_, s₁, hstack, cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv, hframe,
      fun _ => ⟨hNav, hadd, Nat.le_trans e (Nat.div_mul_le_self _ _)⟩, fun hne => absurd hc hne, h⟩
  · exact ⟨_, s, .refl _ _, ⟨rfl, rfl, rfl⟩, .refl _ _, fun h0 => absurd h0 hc, fun _ => rfl, h⟩
set_option hygiene false in
scoped macro "depositGate% " rest:term : term =>
  `(insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% srcTok, poolChecks%
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧ $rest)
theorem Kit.depositK_run {k : UInt8} {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDepositK k input s = .ok () s') :
    depositGate%
      (k = 0 →
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        ∃ nav minted newTotSh : UInt64,
          (k = 0 → nav.toNat = (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) ∧
          (k ≠ 0 → nav = s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)) ∧
          DepositPricing (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
            nav.toNat minted.toNat newTotSh.toNat ∧
          (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
      (∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) ∧
      (672 < s.stackSp.toNat →
        InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] →
        credit.contract (accKey s percProg) s.cpiHandler (poolDepositOp k) (poolCashOff k) →
        ∃ minted newTotSh : UInt64,
          let amount := s.readU64 (ix.ptr + 1)
          let nav := if k = 0 then (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
              (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
            else (s.readU64 (mkt.dataPtr + MktOff.buffer)).toNat
          credit.allowed (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + poolCashOff k) =
            credit.update (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
            s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
            s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
          (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat =
            recInitShares s receipt.dataPtr + minted.toNat ∧
          s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
            (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
             else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
               (recInitShares s receipt.dataPtr + minted.toNat)) ∧
          DepositPricing amount.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
            nav minted.toNat newTotSh.toNat ∧
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotSh.toNat) := by
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  obtain ⟨nav, s1, hSt1, hCp1, hFr1, hNav0, hNavNe, h⟩ := depositNavOfRun hSp h
  svm_symexec h
  generalize mintTail : (fun x : UInt64 × UInt64 => (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at h
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hFr2, hMRes, hGrow, h⟩ :
      ∃ (minted newTotal : UInt64) (u : SvmState),
        StackStep s1 u 8 ∧ CfgEq s1 u ∧ SymExec.SymFrame (fun _ => False) s1 u ∧
        DepositPricing (s.readU64 (ix.ptr + 1)).toNat
          (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat nav.toNat minted.toNat newTotal.toNat ∧
        (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotal.toNat ∧
        afterMint (minted, newTotal) u = .ok () s' := by
    have room := hSt1.room_after (need := 8) hSp
    svm_symexec +split h
    · have ha := UInt64.lt_iff_toNat_lt.mp hreq_23
      have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
      have hn := u64_add_toNat_noWrap hadd
      exact ⟨_, _, s1, .refl _ _, ⟨rfl, rfl, rfl⟩, .refl _ _, Or.inl ⟨congrArg UInt64.toNat hc, ha, hm, hn, by omega⟩,
        hc ▸ Nat.zero_le _, h⟩
    · exact ⟨_, _, s1₁, hstack, cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv, hframe,
        Or.inr ⟨Nat.pos_of_ne_zero fun hz => hc (UInt64.toNat_inj.mp hz), hmulDiv_1, UInt64.lt_iff_toNat_lt.mp hreq_24,
          hmulDiv_2, u64_add_toNat_noWrap hadd⟩, (u64_add_toNat_noWrap hadd).symm ▸ Nat.le_add_right _ _, h⟩
  rw [← mintTail] at h
  svm_symexec h
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ := peel_receipt_init h
  have f1 : memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have f2 : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, by svm_u64_arith, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16, hreq_18, hreq_20,
    fun hRM hRD hR0 => ?_, UInt64.lt_iff_toNat_lt.mp hreq_11, fun hk0 => (hNav0 hk0).2, fun hTot => ?_, ?_, ?_⟩
  · rw [← stack_frame_readU32 (inAccMem_sub hRD (by decide)) f2] at hR0
    change SvmStep.ok (s.mem (receipt + ABI.accIsSignerOffset) != 0) s = _
    rw [← f2 _ (Nat.not_lt.mpr (inAccMem_sub hRM (off := ABI.accIsSignerOffset) (w := 1) (by decide)).1)]
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr (hSig hR0))
  · exact ⟨nav, minted, newTotSh, fun hk0 => (hNav0 hk0).1, hNavNe, stack_frame_readU64 hTot f1 ▸ hMRes,
      by svm_u64_arith⟩
  · svm_symexec h using [InsuranceModule.getClockSlot, takeAllocation]
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
    exact deposit_cpi_trace (s' := sCpi) hCpi
  · intro hSpLo hL hLink hCore
    have hSpm : StackRoom sm 657 := ((hSt1.trans hst2).trans hsm).room_after ⟨hSpLo, hSp.2⟩
    obtain ⟨vP, vR, marketSpan⟩ := hL.spans
    obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
    svm_symexec h using [ins_clock, peel_accs7_alloc]
    have d := hL.poolRecDisj
    have hS0 : sm₈.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
    have hR0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted := by svm_frame_close
    have hStart0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = sm.slot := by svm_frame_close
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
    have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    obtain ⟨lo7, hi7⟩ := hstack.room_after (need := 617) hSpm
    have ecp : CfgEq s sm₇ := by
      simp only [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂, CfgEq, writeU64_cpi, writeU32_cpi, writeU64_link,
        writeU32_link, writeU64_priv, writeU32_priv]
      exact hgetClockSlot.trans (hcpm.trans (hcp2.trans hCp1))
    obtain ⟨hL', e1, headers, market, wrt⟩ := hL.toLiquidityLayout.transport hMS8 (hstackAlloc_1.2.2.trans ecp.2.2)
      (fun _ h => h) (fun _ h => Or.inr h) (by simp) (by simp)
    have mh := headers mkt (by simp)
    have hLink8 : sm₈.linkedCalleeProgs = [] := hstackAlloc_1.2.1.trans (ecp.2.1.trans hLink)
    obtain ⟨hNW2, hI, hFr, hSt, hP, hR⟩ := cpiDepositCore_ok (poolCashOff_fit k) (by omega) (by omega) hLink8
      hstackAlloc_3 (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17)
      ⟨hL', wrt.trans hL.mktCallerWritable⟩
      (e1 ▸ hstackAlloc_1.1 ▸ ecp.1 ▸ hCore) hCpi
    have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
    rw [← market.readU64 (off := poolCashOff k) marketSpan (poolCashOff_fit k)] at hNW2 hI
    have hS' := congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))
    have hR' (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) := ((logEq _).1).trans (hR roff ho)
    rw [stack_frame_readU32 (inAccMem_sub vR (by decide)) f2, stack_frame_readU64 (inAccMem_sub vR (by decide)) f2]
      at hRsh hRmin
    rw [stack_frame_readU64 (inAccMem_sub vP (by decide)) f1] at hMRes hGrow
    refine ⟨minted, newTotSh, hNW2, ((logEq _).1).trans hI,
      ((logEq _).1).trans (hFr.trans (market.readU64 marketSpan (by decide)).symm),
      ((logEq _).2).trans (hSt.trans (market.readU8 marketSpan (by decide)).symm),
      hS', ?_, ?_, ?_, ?_, hGrow⟩
    · rw [hR' InsRecOff.shares (by decide), hR0, u64_add_toNat_noWrap hadd, hRsh]
      split
      all_goals rfl
    · rw [hR' InsRecOff.startSlot (by decide), hStart0, hF3.slotEq, hFr2.slotEq, hFr1.slotEq]
    · rw [hR' InsRecOff.minShares (by decide), stack_frame_readU64 (inAccMem_sub vR (by decide)) hstackAlloc_2, hsm₇,
        SvmState.readU64_writeU64_same, minShares_deposit_nat, u64_add_toNat_noWrap hadd, hRsh, hRmin]
      by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
      all_goals simp [recInitShares, hM0]
    · split
      · exact (hNav0 ‹_›).1 ▸ hMRes
      · rwa [← hNavNe ‹_›]
theorem Kit.exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock_cpi]
  · refine ⟨_, _, hframe, hstack, (cfgEq_of_swap (.mulDiv64 _ _ _) (.mulDiv64 _ _ _) hmulDiv).trans hgetClockSlot,
      (cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans hgetClockSlot_1,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
theorem Kit.commitExitFrame {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ (SpanValid rData InsRecOff.size → 0 < delay.toNat →
        u.readU64 (rData + InsRecOff.pendingWithdrawShares) =
          s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn = 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = 0 ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = 0 ∧ u.readU64 (rData + InsRecOff.exitCapPayout) = 0) ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ≠ 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = s.readU64 (rData + InsRecOff.withdrawRequestSlot) ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = s.readU64 (rData + InsRecOff.withdrawUnlockSlot) ∧
          u.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 (rData + InsRecOff.exitCapPayout) - cap)) ∧
      f () u = .ok r t := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · exact ⟨_, by svm_frame_close, hstack, ⟨by simp only [hs₄, hs₃, hs₂, hs₁, writeU64_cpi],
      by simp only [hs₄, hs₃, hs₂, hs₁, writeU64_link],
      by simp only [hs₄, hs₃, hs₂, hs₁, writeU64_priv]⟩, fun hv _ =>
      ⟨by svm_frame_close, fun _ => ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩,
      fun h => absurd hc_1 h⟩, run⟩
  · exact ⟨_, by svm_frame_close, hstack, ⟨by simp only [hs₂, hs₁, writeU64_cpi],
      by simp only [hs₂, hs₁, writeU64_link],
      by simp only [hs₂, hs₁, writeU64_priv]⟩, fun hv _ =>
      ⟨by svm_frame_close, fun h => absurd h hc_1, fun _ => ⟨by svm_frame_close, by svm_frame_close, by
        rw [hs₂, SvmState.readU64_writeU64_same, show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by
          svm_frame_close]⟩⟩, run⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, fun _ h => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr h) hc,
      run⟩
theorem Kit.withdrawCooldown {β : Type} {s t : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM β} {r : β}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok r t := by
  svm_symexec +split h using [ins_clock_cpi]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, hgetClockSlot_1,
      fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩
theorem Kit.withdrawPost {I S b p r I' S' r' : UInt64} {F F' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S.toNat)
    (hb : b.toNat ≤ r.toNat) (hr : r.toNat ≤ S.toNat) (hp : p.toNat ≤ b.toNat * I.toNat / S.toNat) (hI : I' = I - p)
    (hF : F' = F) (hS' : S' = S - b) (hres : res' = res) (hR : r' = r - b) (hW : W) :
    p.toNat ≤ I.toNat ∧ I'.toNat = I.toNat - p.toNat ∧ F' = F ∧ S'.toNat = S.toNat - b.toNat ∧ res' = res ∧
      r'.toNat = r.toNat - b.toNat ∧ W ∧ (b.toNat < S.toNat →
        (∀ m : Nat, InsPoolStep m (I.toNat, F, S.toNat, res) (I'.toNat, F', S'.toNat, res')) ∧
        I.toNat * S'.toNat ≤ I'.toNat * S.toNat ∧ (I.toNat + F) * S'.toNat ≤ (I'.toNat + F') * S.toNat) := by
  have ⟨hpI, h1, h2⟩ := withdraw_capped_preserves_both I.toNat F S.toNat b.toNat p.toNat hS (Nat.le_trans hb hr) hp
  subst hI hF hS' hres hR
  rw [u64_sub_toNat_noWrap hpI, u64_sub_toNat_noWrap (Nat.le_trans hb hr), u64_sub_toNat_noWrap hb]
  exact ⟨hpI, rfl, rfl, rfl, rfl, rfl, hW, fun hlt => ⟨fun _ => .withdraw _ _ _ _ _ _ hlt hp, h1, h2⟩⟩
theorem Kit.cappedPayout {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst c
  split
  all_goals svm_u64_arith
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
