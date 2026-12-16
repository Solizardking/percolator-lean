import Percolator.Verify.AbstractInsuranceSpecsWithdraw
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
open TypedModuleMathAndIns
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  unfold InsuranceModule.handleCancelWithdraw at h
  svm_symexec h using [ins_clock]
  exact ⟨receipt, owner, _, progId, hparse, hreq_1, hreq_5, fun (_ : SpanValid _ InsRecOff.size) => by svm_pres_close⟩
/-! ### Reincarnation guard and market transitions -/
theorem compiled_requestWithdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) ≠ 0 →
       accOwner s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (mkt.dataPtr + MktOff.marketId) = s.readU64 (pool.dataPtr + InsPoolOff.marketId)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_13, fun (hvR : SpanValid _ InsRecOff.size) hNz => ?_⟩
  · exact ⟨hc.1.1.1, UInt64.le_iff_toNat_le.mp hc.1.1.2, hc.1.2, hc.2⟩
  · exact absurd ((show s'.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = capPayout from by
      svm_frame_close).trans (UInt64.toNat_inj.mp (hmulDiv_2.trans (by simp)))) hNz
theorem insPoolTrace_res_implies_f_zero {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN)) (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) : FN = 0 := by
  suffices ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st → st.2.2.2 = true → st.2.1 = 0 from this _ hTr hRes
  intro st hT
  induction hT with
  | refl => exact hPre
  | snoc _ hStep ih => cases hStep with
    | fronting => exact nofun
    | repay => exact fun hR => Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (ih hR)) (by omega))
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED → I1 + F1 ≤ I2 + F2 ∧ ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED → acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))
private theorem singleTo {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' := e ▸ .single h
private theorem donateTo {m I F S I' : Nat} {r : Bool} (h : I ≤ I') : InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  singleTo _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])
private theorem repayTo {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  singleTo _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])
private theorem frontTo {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) :=
  have hF : F + (I - I') = F' := by omega
  singleTo _ (.fronting I F S (I - I') (Nat.sub_le I I') (hF.symm ▸ hSum ▸ hCap)) (by rw [Nat.sub_sub_self hI, hF])
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2) (hL1 : isLiveMktAcct percProgId m1)
    (hL2 : isLiveMktAcct percProgId m2) (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
  · rw [decide_eq_true hSt2, hB hSt2 ((Decidable.em _).symm.imp_right hPreResF)]
    exact .trans (.single (.resolveSweep _ _ _ _)) (donateTo (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (repayTo hFLe) (donateTo (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact frontTo hI2Le hSumEq hCap
  · exact .trans (repayTo (by omega)) (donateTo (by omega))
private abbrev poolState (s : SvmState) (market pool : AccountView) :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat, (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat, decide (s.readU8 (market.dataPtr + MktOff.status) =
    STATUS_RESOLVED))
inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler)
      (writable : 0 < withdrawPayoutNat s a.pool a.receipt a.market a.ix MktOff.insurance →
        SplTokenSpecs.accCallerWritable s a.market = true) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat} (hLaw : MktInsStepLaw percProgId signers m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero) (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
abbrev CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop := Star (CombinedInsStep percProgId poolKey maxFrontBps)
theorem combinedInsStep_refines_insPoolTrace {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {st1 st2 : Nat × Nat × Nat × Bool} (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) : InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | @modDeposit input s post a room hi kind run parse _ core init layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := ref layout link contract
    exact .single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 maxFrontBps)
  | @modWithdraw input s post a room hi kind run parse _ core own len magic mktId burn layout link contract writable =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract writable
    exact .single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 maxFrontBps)
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
    subst hAuthEq hMaxBps
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2 hPoolNZ hNoSig
      (fun hSt1 => hPreResF (decide_eq_true hSt1))
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN)
    (hPreResF : st0.2.2.2 = true → st0.2.1 = 0) : InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact Star.refl _
  | @snoc _ _ _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))
/-! ### Issue #98 companion fixes (Item 4) -/
private theorem withdrawK_marketId_run {kind : UInt8} {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdrawK kind input s = .ok () s') :
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → s'.cpiTrace ≠ s.cpiTrace →
       accOwner s mkt = accKey s percProg ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
       inAccMem mkt (88 + MktOff.size.toNat) →
       spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.cpiTrace = s.cpiTrace ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1))) := by
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, _, hCt, _, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have pre := stackOnly_of_memEqOutside hM1
  svm_symexec h
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
    hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_9, fun hPM hMM hCM hNe => ?_⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
    hcursor_5, hcursor_6, hcursor_7, hcursor_8, fun hPM hRM hMM hDisj hIdNe => ?_⟩
  all_goals
    have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
    split at h
    rotate_left
    · unfold commitExitQueue at h
      svm_symexec +split h
      all_goals try exact absurd (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp
        ‹(if livePayout ≤ capLimit then livePayout else capLimit) > 0›)
        (Nat.le_trans (cappedPayout rfl).1 (Nat.le_of_eq (hmulDiv_2.trans (by simp))))) (Nat.lt_irrefl 0)
      all_goals
        have hTr : s'.cpiTrace = s.cpiTrace := by
          subst_vars
          exact (cpiTrace_log64 _ _ _ _ _ _ _ _ hlog).trans
            ((cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans (hexitCapLimit_1.trans hCt))
        try exact absurd hTr hNe
      all_goals
        have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
        have hDp : spansDisjoint (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
            (AccountView.dataPtr receipt) InsRecOff.size := spansDisjoint_sub_left hvP (by decide) hDisj
        have hDr : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.shares) 8
            (AccountView.dataPtr pool) InsPoolOff.size :=
          spansDisjoint_sub_left hvR (by decide) (spansDisjoint_symm hDisj)
        exact ⟨hTr, by svm_frame_close, by svm_frame_close⟩
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide)] at hc
  · have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hMM (by decide))
    exact ⟨mh.owner.symm.trans (hc.1.1.1.trans (stackOnly_preserves_hdr pre hCM).key),
      UInt64.le_iff_toNat_le.mp (mh.dataLen ▸ hc.1.1.2),
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).symm.trans hc.1.2, hc.2⟩
  · exact absurd hc.2 hIdNe
section
variable {kind : UInt8} {input : Ptr} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : InsuranceModule.handleWithdrawK kind input s = .ok () s')
include hSpLo hSpHi h
/-- Issue #98 Item 4 (no cross-marketId payout): if `handleWithdrawK` executes a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`),
    then `mkt` is live (`percProg`-owned, `≥ MktOff.size`, `MAGIC_MARKET`) AND `mkt.marketId = pool.marketId`. -/
theorem insuranceModule_withdrawK_payout_requires_live_matching_marketId :
    type_of% (withdrawK_marketId_run hSpLo hSpHi h).1 :=
  (withdrawK_marketId_run hSpLo hSpHi h).1
/-- Issue #98 Item 4 (zero-cash retirement on mismatched `marketId`): if `mkt.marketId ≠ pool.marketId`
    (e.g. a closed market pubkey reused by a new live market), `handleWithdrawK` treats `ins = 0`,
    sets `payout = 0`, emits ZERO Core CPI (`s'.cpiTrace = s.cpiTrace`), and still burns `burnShares` from
    both the receipt and the pool so LPs can close receipts and reclaim rent. -/
theorem insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi :
    type_of% (withdrawK_marketId_run hSpLo hSpHi h).2 :=
  (withdrawK_marketId_run hSpLo hSpHi h).2
end
/-- Conditional `marketId` binding for `handleWithdraw`: binds `mkt` to `pool.market` unconditionally, and whenever
    `handleWithdraw` emits a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`), `mkt` is live and `mkt.marketId = pool.marketId`. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% (withdrawK_marketId_run hSpLo hSpHi (runOfPoolKind hK h)).1 :=
  (withdrawK_marketId_run hSpLo hSpHi (runOfPoolKind hK h)).1
/-- Issue #98 Item 4 (`RequestWithdraw`): a mismatched `marketId` forces `exitCapPayout = 0` so LPs can still
    queue and complete zero-payout exits. -/
theorem insuranceModule_requestWithdraw_mismatched_marketId_zero_cap {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP, _, hNz⟩ :=
    compiled_requestWithdraw_live_binds_marketId hSpLo hSpHi hK h
  exact ⟨pool, receipt, owner, mkt, ix, progId, hP, fun hR hNe =>
    Decidable.byContradiction fun hNZ => hNe (hNz hR hNZ).2.2.2⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
