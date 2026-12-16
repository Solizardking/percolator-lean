import Percolator.Verify.AbstractRewardDbOp2Tail
/-! Collapsed tail and close-receipt specification (`paySplit`, `closeThen_spec`) for `op4` (`handleClaimQuote`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp4Close
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardTraceInv AbstractRewardDbWorld AbstractRewardDbSlots AbstractRewardDbCpiInv
def closeRoll (cfg ep : AccountView) (totBids newCB : UInt64) (k : SolanaM Unit) : SolanaM Unit := do
  if totBids > 0 && newCB == totBids then
    let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
    if dust > 0 then
      let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust Err.arithmeticOverflow
      let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
      storeU64 cfg.dataPtr RewOff.pendingClaims newPend
      storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
      storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
  k
def closeThen (cfg ep rc bd : AccountView) (totBids bidAmt payout : UInt64) (k : SolanaM Unit) : SolanaM Unit := do
  CPI.zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
  storeU32 rc.dataPtr BidOff.magic MAGIC_CLOSED
  let recLam ← rc.lamports
  let bidLam ← bd.lamports
  bd.setLamports (← checkedAdd64 bidLam recLam)
  rc.setLamports 0
  let newClaimedBids ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedBids) bidAmt
  SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
  storeU64 ep.dataPtr EpochOff.claimedBids newClaimedBids
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
    SolanaM.require (newClaimed <= (← loadU64 ep.dataPtr EpochOff.quotePaid)) Err.arithmeticOverflow
    storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout Err.arithmeticOverflow
    storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  closeRoll cfg ep totBids newClaimedBids k
def payEnd (cfg ep au qv dt qm tp : AccountView) (epId bidAmt payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    CPI.tokenTransferCheckedSigned tp qv qm dt au payout
      (← loadU8 cfg.dataPtr RewOff.quoteDecimals) TAG_REW_AUTH cfg.keyPtr (← loadU8 cfg.dataPtr RewOff.pdaBump)
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)
def CloseFootprint (cfg ep rc bd : AccountView) (x : Ptr) : Prop :=
  inSpan rc.dataPtr 120 x ∨ inSpan (rc + ABI.accLamportsOffset) 8 x ∨
  inSpan (bd + ABI.accLamportsOffset) 8 x ∨ inSpan (ep.dataPtr + 96) 16 x ∨ inSpan (cfg.dataPtr + 368) 16 x
theorem paySplit {cfg ep au qv dt qm tp : AccountView} {id bid pay : UInt64} {s u : SvmState}
    (ok : payEnd cfg ep au qv dt qm tp id bid pay s = .ok () u) :
    (pay = 0 ∧ u.mem = s.mem) ∨ (0 < pay ∧ ∃ z, CPI.tokenTransferCheckedSigned tp qv qm dt au pay
    (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)) TAG_REW_AUTH cfg.keyPtr
    (s.readU8 (cfg.dataPtr + RewOff.pdaBump)) s = .ok () z ∧ u.mem = z.mem) := by
  unfold payEnd at ok
  rcases (do_ite_ok_iff ..).mp ok with ⟨pos, ok⟩ | ⟨neg, ok⟩
  · svm_symexec ok 2
    obtain ⟨_, z, call, ok⟩ := SymExec.step_bind ok
    svm_symexec ok
    exact Or.inr ⟨pos, z, call, by svm_pres_close⟩
  · svm_symexec ok
    exact Or.inl ⟨UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp neg))
      (Nat.zero_le _)), by svm_pres_close⟩
private theorem sk1 (p : Ptr) {s0 s1 : SvmState} {q v : UInt64} (e : s1 = s0.writeU64 q v)
    (hp : p.toNat + 8 ≤ 2 ^ 64 := by omega) (hq : q.toNat + 8 ≤ 2 ^ 64 := by omega)
    (hd : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat := by omega) : s1.readU64 p = s0.readU64 p :=
  e ▸ readU64_writeU64_disjoint_span _ _ _ _ hq hp hd
private theorem sk2 (p : Ptr) {s0 s1 s2 : SvmState} {q1 q2 v1 v2 : UInt64} (e1 : s1 = s0.writeU64 q1 v1)
    (e2 : s2 = s1.writeU64 q2 v2) (hp : p.toNat + 8 ≤ 2 ^ 64 := by omega) (h1 : q1.toNat + 8 ≤ 2 ^ 64 := by omega)
    (h2 : q2.toNat + 8 ≤ 2 ^ 64 := by omega) (d1 : q1.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q1.toNat := by omega)
    (d2 : q2.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q2.toNat := by omega) :
    s2.readU64 p = s0.readU64 p := (sk1 p e2 hp h2 d2).trans (sk1 p e1 hp h1 d1)
private theorem mg_sk {rc : AccountView} {s0 s1 : SvmState} {p v : UInt64} (e : s1 = s0.writeU64 p v)
    (hRc4 : rc.dataPtr.toNat + 4 ≤ 2 ^ 64 := by omega) (hnw : p.toNat + 8 ≤ 2 ^ 64 := by omega)
    (hDisj : rc.dataPtr.toNat + 4 ≤ p.toNat ∨ p.toNat + 8 ≤ rc.dataPtr.toNat := by omega)
    (hMg : s0.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED) :
    s1.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED := by
  have h0 : rc.dataPtr + BidOff.magic = rc.dataPtr := UInt64.add_zero _
  rw [e, h0]
  rw [h0] at hMg
  exact (u32_eq_of_range (by omega) fun x h1 h2 => mem_writeU64_outside_span _ _ _ _ hnw
    (outSp rfl (rfl : (8 : UInt64).toNat = 8) hDisj h1 h2)).trans hMg
private theorem wCF (cfg ep rc bd : AccountView) {s s0 s1 : SvmState} {p b : Ptr} {v : UInt64}
    (e : s1 = s0.writeU64 p v) (hb : b = ep.dataPtr + EpochOff.claimedQuote ∨ b = cfg.dataPtr + RewOff.rolloverQuote)
    (hm : ∀ x, ¬ CloseFootprint cfg ep rc bd x → s0.mem x = s.mem x)
    (hMg : s0.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED)
    (hRc4 : rc.dataPtr.toNat + 4 ≤ 2 ^ 64 := by omega) (hnw : p.toNat + 8 ≤ 2 ^ 64 := by omega)
    (hRng : b.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ b.toNat + 16 := by omega)
    (hDisj : rc.dataPtr.toNat + 4 ≤ p.toNat ∨ p.toNat + 8 ≤ rc.dataPtr.toNat := by omega) :
    (∀ x, ¬ CloseFootprint cfg ep rc bd x → s1.mem x = s.mem x) ∧
    s1.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED :=
  ⟨fun x hx => e ▸ (mem_writeU64_outside_span _ _ _ _ hnw fun h => hx (by
      have := inSp h
      have : (16 : UInt64).toNat = 16 ∧ (8 : UInt64).toNat = 8 := ⟨rfl, rfl⟩
      rcases hb with rfl | rfl
      · rw [show (ep.dataPtr + EpochOff.claimedQuote : Ptr) = ep.dataPtr + 96 from rfl] at hRng
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · rw [show (cfg.dataPtr + RewOff.rolloverQuote : Ptr) = cfg.dataPtr + 368 from rfl] at hRng
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))).trans (hm x hx),
   mg_sk e hRc4 hnw hDisj hMg⟩
private abbrev ClosePost (cfg ep rc bd : AccountView) (totBids bidAmt payout : UInt64)
    (k : SolanaM Unit) (s u : SvmState) : Prop :=
  ∃ z : SvmState, k z = .ok () u ∧ z.stackSp = s.stackSp ∧ z.cpiHandler = s.cpiHandler ∧
    z.callerSlotPrivileges = s.callerSlotPrivileges ∧ (∀ x, ¬ CloseFootprint cfg ep rc bd x → z.mem x = s.mem x) ∧
    z.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧ (z.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ∧
    let dNat := if 0 < totBids.toNat ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat =
      totBids.toNat then ((s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) - payout.toNat else 0
    (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat + dNat ∧
    (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + payout.toNat + dNat =
      (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
    (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dNat
private structure CloseInv (cfg ep rc bd : AccountView) (bidAmt payOff newCB : UInt64) (s m : SvmState) : Prop where
  nw : cfg.dataPtr.toNat + 400 < 2 ^ 64 ∧ ep.dataPtr.toNat + 112 < 2 ^ 64 ∧ rc.dataPtr.toNat + 4 ≤ 2 ^ 64
  disj : (cfg.dataPtr.toNat + 400 ≤ ep.dataPtr.toNat ∨ ep.dataPtr.toNat + 112 ≤ cfg.dataPtr.toNat) ∧
    (cfg.dataPtr.toNat + 400 ≤ rc.dataPtr.toNat ∨ rc.dataPtr.toNat + 4 ≤ cfg.dataPtr.toNat) ∧
    (ep.dataPtr.toNat + 112 ≤ rc.dataPtr.toNat ∨ rc.dataPtr.toNat + 4 ≤ ep.dataPtr.toNat)
  stM : m.stackSp = s.stackSp ∧ m.cpiHandler = s.cpiHandler ∧ m.callerSlotPrivileges = s.callerSlotPrivileges
  mem : ∀ x, ¬ CloseFootprint cfg ep rc bd x → m.mem x = s.mem x
  mg : m.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED
  vals : newCB.toNat = (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ∧
    m.readU64 (ep.dataPtr + EpochOff.quotePaid) = s.readU64 (ep.dataPtr + EpochOff.quotePaid) ∧
    (m.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ∧
    (m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payOff.toNat ∧
    (m.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + payOff.toNat =
      (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
    m.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)
private theorem crAddrs (cfg ep : AccountView) (hc : cfg.dataPtr.toNat + 400 < 2 ^ 64)
    (he : ep.dataPtr.toNat + 112 < 2 ^ 64) : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.dataPtr.toNat + 96 ∧
    (ep.dataPtr + EpochOff.quotePaid).toNat = ep.dataPtr.toNat + 72 ∧
    (ep.dataPtr + EpochOff.claimedBids).toNat = ep.dataPtr.toNat + 104 ∧
    (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.dataPtr.toNat + 368 ∧
    (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.dataPtr.toNat + 376 :=
  ⟨addConst rfl (by omega), addConst rfl (by omega), addConst rfl (by omega),
   addConst rfl (by omega), addConst rfl (by omega)⟩
private theorem closeRoll_spec {cfg ep rc bd : AccountView} {totBids bidAmt payout newCB : UInt64}
    {k : SolanaM Unit} {s m u : SvmState} (ci : CloseInv cfg ep rc bd bidAmt payout newCB s m)
    (run : closeRoll cfg ep totBids newCB k m = .ok () u) : ClosePost cfg ep rc bd totBids bidAmt payout k s u := by
  have ⟨⟨cfgNW, epNW, rc4NW⟩, ⟨dCE, dCR, dER⟩, hMm, hmMem, hmMg, ⟨hNewCB, hmQp, hmCb, hmCq, hmPend, hmRoll⟩⟩ := ci
  obtain ⟨hEp96, hEp72, hEp104, hC368, hC376⟩ := crAddrs cfg ep cfgNW epNW
  have hQpNat := congrArg UInt64.toNat hmQp
  have hRollNat := congrArg UInt64.toNat hmRoll
  unfold closeRoll at run
  rcases (do_ite_ok_iff ..).mp run with ⟨hLast, run⟩ | ⟨hNotLast, run⟩
  · have h1 := Bool.and_eq_true_iff.mp hLast
    have hCond : 0 < totBids.toNat ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat =
        totBids.toNat := ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h1.1),
      hNewCB.symm.trans (congrArg UInt64.toNat (eq_of_beq h1.2))⟩
    svm_symexec run 3
    rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨hD0, run⟩
    · svm_symexec run 7
      have hm1s := wCF cfg ep rc bd hm₁ (Or.inr rfl) hmMem hmMg
      have hm2s := wCF cfg ep rc bd hm₂ (Or.inr rfl) hm1s.1 hm1s.2
      have hm3s := wCF cfg ep rc bd hm₃ (Or.inl rfl) hm2s.1 hm2s.2
      have hSubNat := u64_sub_toNat_noWrap hsub
      have _ := UInt64.le_iff_toNat_le.mp hsub_1
      have hMm3 : m₃.stackSp = s.stackSp ∧ m₃.cpiHandler = s.cpiHandler ∧
          m₃.callerSlotPrivileges = s.callerSlotPrivileges := by
        rw [hm₃, hm₂, hm₁]
        exact hMm
      refine ⟨m₃, run, hMm3.1, hMm3.2.1, hMm3.2.2, hm3s.1, hm3s.2,
        (congrArg UInt64.toNat ((sk1 _ hm₃).trans (sk2 _ hm₁ hm₂))).trans hmCb,
        by rw [ite_eq_left hCond, hm₃, SvmState.readU64_writeU64_same, hQpNat]
           omega,
        by rw [ite_eq_left hCond, sk2 _ hm₂ hm₃, hm₁, SvmState.readU64_writeU64_same,
             u64_sub_toNat_noWrap hsub_1, hSubNat, hQpNat]
           omega,
        by rw [ite_eq_left hCond, sk1 _ hm₃, hm₂, SvmState.readU64_writeU64_same,
             u64_add_toNat_noWrap hadd, hRollNat, hSubNat, hQpNat]
           omega⟩
    · have h0 : (m.readU64 (ep.dataPtr + EpochOff.quotePaid) - m.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          0 := Nat.le_antisymm (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hD0)) (Nat.zero_le _)
      have _ := u64_sub_toNat_noWrap hsub
      refine ⟨m, run, hMm.1, hMm.2.1, hMm.2.2, hmMem, hmMg, hmCb, ?_, ?_, ?_⟩
      all_goals rw [ite_eq_left hCond]
      all_goals omega
  · have hNot : ¬ (0 < totBids.toNat ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat =
        totBids.toNat) := fun ⟨hp, he⟩ => hNotLast (by
      rw [Bool.and_eq_true, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from hp)),
        beq_iff_eq.mpr (UInt64.toNat_inj.mp (hNewCB.trans he))]
      exact ⟨rfl, rfl⟩)
    exact ⟨m, run, hMm.1, hMm.2.1, hMm.2.2, hmMem, hmMg, hmCb,
      by simpa only [ite_eq_right hNot, Nat.add_zero] using hmCq,
      by simpa only [ite_eq_right hNot, Nat.add_zero] using hmPend,
      by simpa only [ite_eq_right hNot, Nat.add_zero] using hRollNat⟩
private theorem closeThen_pos {cfg ep rc bd : AccountView} {totBids bidAmt payout newCB : UInt64}
    {k : SolanaM Unit} {s m0 u : SvmState} (ci : CloseInv cfg ep rc bd bidAmt 0 newCB s m0)
    (run : (do
      let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
      SolanaM.require (newClaimed <= (← loadU64 ep.dataPtr EpochOff.quotePaid)) Err.arithmeticOverflow
      storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
      let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout Err.arithmeticOverflow
      storeU64 cfg.dataPtr RewOff.pendingClaims newPend
      closeRoll cfg ep totBids newCB k) m0 = .ok () u) : ClosePost cfg ep rc bd totBids bidAmt payout k s u := by
  have ⟨⟨cfgNW, epNW, rc4NW⟩, ⟨dCE, dCR, dER⟩, hMm, hmMem, hmMg, ⟨hNewCB, hmQp, hmCb, hmCq, hmPend, hmRoll⟩⟩ := ci
  obtain ⟨hEp96, hEp72, hEp104, hC368, hC376⟩ := crAddrs cfg ep cfgNW epNW
  svm_symexec run 8
  have hs1 := wCF cfg ep rc bd hm0₁ (Or.inl rfl) hmMem hmMg
  have hs2 := wCF cfg ep rc bd hm0₂ (Or.inr rfl) hs1.1 hs1.2
  have hPPre : m0₁.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims) :=
    (sk1 _ hm0₁).trans (UInt64.toNat_inj.mp (by simpa only [UInt64.toNat_zero, Nat.add_zero] using hmPend))
  have hSub6 : (m0₂.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + payout.toNat =
      (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat := by
    rw [hm0₂, SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hsub, hPPre]
    exact Nat.sub_add_cancel (hPPre ▸ UInt64.le_iff_toNat_le.mp hsub)
  have hAdd5 : (m0₂.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat := by
    rw [sk1 _ hm0₂, hm0₁, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hadd]
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMm02 : m0₂.stackSp = s.stackSp ∧ m0₂.cpiHandler = s.cpiHandler ∧
      m0₂.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hm0₂, hm0₁]
    exact hMm
  exact closeRoll_spec ⟨ci.nw, ci.disj, hMm02, hs2.1, hs2.2,
    ⟨hNewCB, (sk2 _ hm0₁ hm0₂).trans hmQp, (congrArg UInt64.toNat (sk2 _ hm0₁ hm0₂)).trans hmCb,
      hAdd5, hSub6, (sk2 _ hm0₁ hm0₂).trans hmRoll⟩⟩ run
theorem closeThen_spec {cfg ep rc bd : AccountView} {totBids bidAmt payout : UInt64} {k : SolanaM Unit} {s u : SvmState}
    (cfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64) (epNW : ep.dataPtr.toNat + 112 < 2 ^ 64)
    (rcNW : rc.toNat + 88 + 120 < 2 ^ 64) (bdNW : bd.toNat + 88 < 2 ^ 64) (hD_rc : rc.dataPtr.toNat = rc.toNat + 88)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112) (dCR : spansDisjoint cfg.dataPtr 400 rc 208)
    (dCB : spansDisjoint cfg.dataPtr 400 bd 88) (dER : spansDisjoint ep.dataPtr 112 rc 208)
    (dEB : spansDisjoint ep.dataPtr 112 bd 88) (dRB : spansDisjoint rc 208 bd 88)
    (run : closeThen cfg ep rc bd totBids bidAmt payout k s = .ok () u) :
    ClosePost cfg ep rc bd totBids bidAmt payout k s u := by
  have ⟨h16, h400, h112, h208, h120, h88, h8, h4, h0, h120u⟩ : (16 : UInt64).toNat = 16 ∧
      (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (208 : UInt64).toNat = 208 ∧
      (120 : UInt64).toNat = 120 ∧ (88 : UInt64).toNat = 88 ∧ (8 : UInt64).toNat = 8 ∧ (4 : UInt64).toNat = 4 ∧
      (0 : UInt64).toNat = 0 ∧ (UInt64.ofNat (8 * 15)).toNat = 120 := by decide
  unfold spansDisjoint at dCE dCR dCB dER dEB dRB
  have hRc72 := addConst (p := rc) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  have hBd72 := addConst (p := bd) (c := ABI.accLamportsOffset) (n := 72) rfl (by omega)
  obtain ⟨hEp96, hEp72, hEp104, hC368, hC376⟩ := crAddrs cfg ep cfgNW epNW
  unfold closeThen at run
  obtain ⟨_, r0, hZero, run⟩ := SymExec.step_bind run
  obtain ⟨hSp1, hHd1, hPr1, hMem1⟩ := zeroWords_inv 15 (BidOff.size >>> 3) rc.dataPtr 0 s r0 (by decide) hZero
  have hRc0N : (rc.dataPtr + 0).toNat = rc.dataPtr.toNat := congrArg UInt64.toNat (UInt64.add_zero _)
  svm_symexec run 10
  have hM3 (x : Ptr) (h1 : ¬ inSpan rc.dataPtr 120 x) (h2 : ¬ inSpan (rc + ABI.accLamportsOffset) 8 x)
      (h3 : ¬ inSpan (bd + ABI.accLamportsOffset) 8 x) : r0₃.mem x = s.mem x := by
    rw [hr0₃, mem_writeU64_outside_span _ _ _ _ (by omega) h2, hr0₂,
      mem_writeU64_outside_span _ _ _ _ (by omega) h3, hr0₁,
      show rc.dataPtr + BidOff.magic = rc.dataPtr from UInt64.add_zero _,
      mem_writeU32_outside _ _ _ _ (by omega) fun hin => have := inSp hin
        h1 ⟨this.1, by omega⟩]
    exact hMem1 (by omega) x fun hin => have hIn' := inSp hin
      h1 ⟨by omega, by omega⟩
  have hs4 := wCF cfg ep rc bd hr0₄ (Or.inl rfl)
    (fun x hx => hM3 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h)))
      (fun h => hx (Or.inr (Or.inr (Or.inl h)))))
    (mg_sk hr0₃ (hMg := mg_sk hr0₂ (hMg := hr0₁.symm ▸ readU32_writeU32_same r0 _ _)))
  have hR3 (p : Ptr) (np : Nat) (hp : p.toNat = np) (hnw : np + 8 ≤ 2 ^ 64)
      (hOut : (np + 8 ≤ rc.toNat ∨ rc.toNat + 208 ≤ np) ∧ (np + 8 ≤ bd.toNat ∨ bd.toNat + 88 ≤ np)) :
      r0₃.readU64 p = s.readU64 p := u64_eq_of_range (by omega) fun x h1 h2 => hM3 x
    (outSp (by omega) h120 (by omega) h1 h2) (outSp hRc72 h8 (by omega) h1 h2) (outSp hBd72 h8 (by omega) h1 h2)
  have hRd4 (p : Ptr) (np : Nat) (hp : p.toNat = np) (hnw : np + 8 ≤ 2 ^ 64)
      (hCB : np + 8 ≤ ep.dataPtr.toNat + 104 ∨ ep.dataPtr.toNat + 112 ≤ np)
      (hOut : (np + 8 ≤ rc.toNat ∨ rc.toNat + 208 ≤ np) ∧ (np + 8 ≤ bd.toNat ∨ bd.toNat + 88 ≤ np)) :
      r0₄.readU64 p = s.readU64 p := (sk1 p hr0₄).trans (hR3 p np hp hnw hOut)
  have hNewCB : (r0₃.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat :=
    (u64_add_toNat_noWrap hadd_1).trans (by rw [hR3 _ _ hEp104 (by omega) ⟨by omega, by omega⟩])
  have hCb4 : (r0₄.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat =
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat :=
    (congrArg UInt64.toNat (hr0₄.symm ▸ SvmState.readU64_writeU64_same r0₃ _ _)).trans hNewCB
  have hCq4 := congrArg UInt64.toNat (hRd4 _ _ hEp96 (by omega) (by omega) ⟨by omega, by omega⟩)
  have hPend4 := congrArg UInt64.toNat (hRd4 _ _ hC376 (by omega) (by omega) ⟨by omega, by omega⟩)
  have ci0 : CloseInv cfg ep rc bd bidAmt 0 (r0₃.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) s r0₄ :=
    ⟨⟨cfgNW, epNW, by omega⟩, ⟨dCE, by omega, by omega⟩, (by
      rw [hr0₄, hr0₃, hr0₂, hr0₁]
      exact ⟨hSp1, hHd1, hPr1⟩),
      hs4.1, hs4.2, ⟨hNewCB, hRd4 _ _ hEp72 (by omega) (by omega) ⟨by omega, by omega⟩, hCb4, hCq4, hPend4,
       hRd4 _ _ hC368 (by omega) (by omega) ⟨by omega, by omega⟩⟩⟩
  by_cases hPos : payout > 0
  · simp only [hPos, ↓reduceIte] at run
    exact closeThen_pos ci0 run
  · simp only [hPos, ↓reduceIte] at run
    have h0 : payout.toNat = 0 := Nat.le_antisymm (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)) (Nat.zero_le _)
    exact closeRoll_spec ⟨ci0.nw, ci0.disj, ci0.stM, hs4.1, hs4.2, ⟨hNewCB, ci0.vals.2.1, hCb4,
      by rw [hCq4, h0, Nat.add_zero], by rw [hPend4, h0, Nat.add_zero], ci0.vals.2.2.2.2.2⟩⟩ run
end Percolator.Verify.AbstractRewardDbOp4Close
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp4Close."
