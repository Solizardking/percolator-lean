import Percolator.Verify.AbstractCoreCpiEndToEnd
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractInsWithdrawMinPayout
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractInsWithdrawPayment
open Percolator.Verify.AbstractCoreCpiDischarge
theorem optional_tail {α : Type} {c : Prop} [Decidable c] {before : SolanaM Unit} {tail : SolanaM α}
    {s t : SvmState} {value : α} (run : (if c then before >>= fun _ => tail else tail) s = .ok value t) :
    ∃ u, tail u = .ok value t := by
  split at run
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    exact ⟨u, run⟩
  · exact ⟨s, run⟩
def PaidAtLeast (minimum : UInt64) (t : SvmState) : Prop :=
  ∃ (burn payout total cash : UInt64) (previous : List String), minimum ≤ payout ∧
    t.logs = previous ++ [s!"{EVT_INS_WITHDRAW} {burn} {payout} {total} {cash}"]
section MinPayout
variable {kind : UInt8} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
  {pData rData progId input : Ptr} {burn payout total cash cur delay cap minimum n ins : UInt64}
  {ix : LeanSVM.ByteSlice} {s t : SvmState}
theorem wdPay_paid (bound : minimum ≤ payout)
    (run : wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn payout total cash s = .ok () t) :
    PaidAtLeast minimum t := by
  unfold wdPay at run
  simp only [← bind_assoc] at run
  obtain ⟨u, log⟩ := optional_tail run
  change SvmStep.ok () { u with logs := u.logs ++ [s!"{EVT_INS_WITHDRAW} {burn} {payout} {total} {cash}"] } =
    SvmStep.ok () t at log
  cases log
  exact ⟨burn, payout, total, cash, u.logs, bound, rfl⟩
theorem wdPost_paid (run : wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
    burn cur total delay cap minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdPost at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨bound, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  exact wdPay_paid (of_decide_eq_true bound) run
theorem wdCap_paid (run : wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
    burn cur total minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdCap at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  exact wdPost_paid run
theorem wdGate_paid (run : wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
    burn cur total minimum s = .ok () t) : PaidAtLeast minimum t := by
  unfold wdGate at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  simp only [← bind_assoc] at run
  obtain ⟨_, run⟩ := optional_tail run
  exact wdCap_paid run
theorem wdGuard_paid (run : wdGuard kind pool receipt owner dex mkt destTok mint vault tokProg percProg
    ix progId s = .ok () t) : PaidAtLeast (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) t := by
  unfold wdGuard at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool, checkInsReceipt]
  replace run := Percolator.Verify.AbstractInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  exact wdGate_paid run
theorem handleWithdrawK_minPayout_enforced (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (length : ix.len = 17) (run : handleWithdrawK kind input s = .ok () t) :
    PaidAtLeast (s.readU64 (ix.ptr + 9)) t := by
  rw [handler_eq, bind_same parsed] at run
  svm_symexec run
  simpa only [beq_iff_eq, length, ↓reduceIte] using wdGuard_paid run
theorem handleWithdrawInsurance_minPayout_enforced (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (length : ix.len = 17) (run : handleWithdrawK 0 input s = .ok () t) : PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length run
theorem handleWithdrawBuffer_minPayout_enforced (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (length : ix.len = 17) (run : handleWithdrawK 1 input s = .ok () t) : PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length run
theorem handleWithdraw_minPayout_enforced (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (length : ix.len = 17) (peek : peekPoolKind input s = .ok kind s) (run : handleWithdraw input s = .ok () t) :
    PaidAtLeast (s.readU64 (ix.ptr + 9)) t :=
  handleWithdrawK_minPayout_enforced parsed length (Percolator.Verify.AbstractInsuranceSpecs.runOfPoolKind peek run)
structure WithdrawPreconditions (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  room : StackRoom s 96
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  market : ∀ t, MemStackOr s t (fun _ => False) → wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t
theorem withdraw_pricing (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt destTok mint vault
    tokProg percProg progId ix ins) : ∃ payout : UInt64,
    payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
    (payout < (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) →
      ∃ tCheck, handleWithdrawK kind input s = .err IErr.minPayoutNotMet tCheck ∧
        MemStackOr s tCheck (fun _ => False)) := by
  obtain ⟨P, G, room, al, hr, hp, hd, cool, delayed, hIns⟩ := H
  have hp' : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 := inAcc_sub hp _ 8 (by decide)
  obtain ⟨t, hGate, k1, al1, room1⟩ := wdGate_run (m := 7) (kind := kind) (pool := pool) (receipt := receipt)
    (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg)
    (percProg := percProg) (burn := s.readU64 (ix.ptr + 1)) (curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares))
    (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) (room.mono (by omega)) al
    (fun hc => ⟨inAcc_sub hr _ 8 (by decide), (cool hc).1, (cool hc).2⟩)
  have rs : ∀ p, inAccMem p 8 → t.readU64 p = s.readU64 p := fun p h => rd64 k1.2.1 ⟨h, fun _ _ h => h⟩
  have iR : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inAccMem (receipt.dataPtr + o) 8 := fun o ho => inAcc_sub hr o 8 ho
  have iP : ∀ o : UInt64, o.toNat + 8 ≤ 168 → inAccMem (pool.dataPtr + o) 8 := fun o ho => inAcc_sub hp o 8 ho
  obtain ⟨capL, tC, hCap, k2, roomC, capPos, capNeg⟩ := wdCap_run (m := 7) (kind := kind) (pool := pool)
    (receipt := receipt) (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault)
    (tokProg := tokProg) (percProg := percProg) (burn := s.readU64 (ix.ptr + 1))
    (curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares))
    (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) room1 al1 (by
      intro hdel
      rw [rs _ (iP _ (by decide))] at hdel
      obtain ⟨a, b, c⟩ := delayed hdel
      rw [rs _ (iR _ (by decide)), rs _ (iR _ (by decide)), rs _ (iR _ (by decide)), k1.1.slot]
      exact ⟨a, b, c, iR _ (by decide), mulDiv_bound b⟩)
  have m12 : MemStackOr s tC (fun _ => False) := (k1.2.1.trans_union k2.2.1).weaken fun _ h => h.elim id id
  obtain ⟨q, tM, _, qv, hPost, _, memM⟩ := wdPost_run (kind := kind) (pool := pool) (receipt := receipt) (dex := dex)
    (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg) (percProg := percProg)
    (curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares))
    (minPayout := if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) (burn := s.readU64 (ix.ptr + 1))
    (totSh := s.readU64 (pool.dataPtr + InsPoolOff.totalShares))
    (delay := t.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (capLimit := capL) (hIns tC m12)
    (roomC.mono (by omega)) hr hp' (UInt64.pos_iff_ne_zero.mp G.totPos)
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp G.burnLeCur)
      (UInt64.le_iff_toNat_le.mp G.curLeTot)))
  have hcap : capL.toNat = capNat (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))
      (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) := by
    unfold capNat
    rw [rs _ (iP _ (by decide)), rs _ (iR _ (by decide)), rs _ (iR _ (by decide))] at capPos
    rw [rs _ (iP _ (by decide))] at capNeg
    split
    next h => exact capPos h
    next h =>
      rw [capNeg h]
      rfl
  have hpay : (if q ≤ capL then q else capL).toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins := by
    unfold wdPayNat
    rw [← qv, ← hcap]
    split
    next h => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
    next h => exact (Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (Std.not_le.mp h)))).symm
  refine ⟨if q ≤ capL then q else capL, hpay, fun below =>
    ⟨tM, ?_, (m12.trans_union memM).weaken fun _ h => h.elim id id⟩⟩
  rw [handler_eq, bind_run P.parse]
  dsimp only
  rw [bind_same (guard P.ok), bind_same P.c1, bind_same P.c2, bind_same P.c3, bind_same P.c4, bind_same P.c5,
    bind_same P.c6, bind_same P.c7, bind_same P.c8, bind_same P.c9, wdGuard_run G, hGate, hCap, hPost,
    ite_eq_right (Std.not_le.mpr below)]
theorem handleWithdrawK_rejects_below_minPayout (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (below : wdPayNat s ix pool.dataPtr receipt.dataPtr ins < (s.readU64 (ix.ptr + 9)).toNat) :
    ∃ tCheck, handleWithdrawK kind input s = .err IErr.minPayoutNotMet tCheck ∧
      MemStackOr s tCheck (fun _ => False) ∧ (∀ p, inAccMem p 8 → tCheck.readU64 p = s.readU64 p) ∧
      (∀ p, STACK_MEM_HI.toNat ≤ p.toNat → tCheck.mem p = s.mem p) := by
  obtain ⟨payout, value, reject⟩ := withdraw_pricing H
  have hlt : payout < (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) := by
    simpa only [beq_iff_eq, length, UInt64.lt_iff_toNat_lt, ↓reduceIte, value] using below
  obtain ⟨tCheck, fail, frame⟩ := reject hlt
  refine ⟨tCheck, fail, frame, (fun p hp => rd64 frame ⟨hp, fun _ _ h => h⟩), fun p hp => frame p ?_⟩
  rintro (h | h)
  · omega
  · exact h
theorem handleWithdrawK_minPayout_priced (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (run : handleWithdrawK kind input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins := by
  by_cases good : (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  · exact good
  · obtain ⟨_, fail, _, _, _⟩ := handleWithdrawK_rejects_below_minPayout H length (Nat.lt_of_not_ge good)
    rw [run] at fail
    cases fail
theorem decoded_minPayout_legacy_zero (s : SvmState) (ix : LeanSVM.ByteSlice) (payout : UInt64) (legacy : ix.len ≠ 17) :
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) = 0 ∧
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) ≤ payout := by
  simp only [beq_iff_eq, legacy, ↓reduceIte]
  exact ⟨True.intro, UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)⟩
def legacyWdPost (kind : UInt8) (pool _receipt dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (pData rData : Ptr) (burnShares curSh totSh delay capLimit : UInt64) : SolanaM Unit := do
  let ins ← wdIns kind percProg mkt pData
  let livePayout ← mulDiv64 burnShares ins totSh
  let payout := if livePayout <= capLimit then livePayout else capLimit
  let newRecSh := curSh - burnShares
  let newTotSh := totSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  let oldMin ← loadU64 rData InsRecOff.minShares
  storeU64 rData InsRecOff.minShares (if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh)
  storeU64 pData InsPoolOff.totalShares newTotSh
  commitExitQueue rData delay burnShares capLimit
  wdPay kind pool dex mkt destTok mint vaultPda tokProg percProg pData burnShares payout newTotSh ins
theorem zero_min_guard {α : Type} (payout : UInt64) (k : Unit → SolanaM α) :
    (SolanaM.require (payout >= 0) IErr.minPayoutNotMet >>= k) = k () := by
  funext u
  rw [bind_same (guard (decide_eq_true (UInt64.zero_le (a := payout))))]
theorem wdPost_zero_eq_legacy : wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
    burn cur total delay cap 0 = legacyWdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData
    burn cur total delay cap := by
  unfold wdPost legacyWdPost
  simp only [zero_min_guard]
theorem handleWithdrawK_legacy9_minPayout_zero (kind : UInt8) (input : Ptr) (s : SvmState)
    (n : UInt64) (pool : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (parsed : parseIxOnly input s = .ok (n, pool, ix, progId) s) (legacy : ix.len ≠ 17) :
    handleWithdrawK kind input s = (do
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
      wdGuard kind pool receipt owner dex mkt destTok mint vaultPda tokProg percProg
        { ix with len := 9 } progId) s := by
  rw [handler_eq, bind_same parsed]
  unfold wdGuard
  simp only [beq_iff_eq, legacy, ↓reduceIte, show (9 : UInt64) ≠ 17 by decide]
theorem handleWithdrawK_17byte_constructive (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl kind s input pool receipt mkt destTok vault ix ins :=
  ⟨length, handleWithdrawK_end_to_end H⟩
theorem handleWithdrawInsurance_minPayout_priced (H : WithdrawPreconditions 0 s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (run : handleWithdrawK 0 input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins :=
  handleWithdrawK_minPayout_priced H length run
theorem handleWithdrawInsurance_17byte_constructive (H : EndToEndPoolHyps 0 s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_17byte_constructive H length
theorem handleWithdrawBuffer_minPayout_priced (H : WithdrawPreconditions 1 s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (run : handleWithdrawK 1 input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins :=
  handleWithdrawK_minPayout_priced H length run
theorem handleWithdrawBuffer_17byte_constructive (H : EndToEndPoolHyps 1 s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17) :
    ix.len = 17 ∧ WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_17byte_constructive H length
theorem handleWithdraw_minPayout_priced (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (peek : peekPoolKind input s = .ok kind s) (run : handleWithdraw input s = .ok () t) :
    (s.readU64 (ix.ptr + 9)).toNat ≤ wdPayNat s ix pool.dataPtr receipt.dataPtr ins :=
  handleWithdrawK_minPayout_priced H length (Percolator.Verify.AbstractInsuranceSpecs.runOfPoolKind peek run)
theorem handleWithdraw_rejects_below_minPayout (H : WithdrawPreconditions kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (peek : peekPoolKind input s = .ok kind s)
    (below : wdPayNat s ix pool.dataPtr receipt.dataPtr ins < (s.readU64 (ix.ptr + 9)).toNat) :
    ∃ tCheck, handleWithdraw input s = .err IErr.minPayoutNotMet tCheck ∧ MemStackOr s tCheck (fun _ => False) := by
  obtain ⟨tCheck, fail, frame, _, _⟩ := handleWithdrawK_rejects_below_minPayout H length below
  refine ⟨tCheck, ?_, frame⟩
  unfold handleWithdraw
  rw [bind_same peek]
  exact fail
theorem handleWithdraw_17byte_constructive (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt
    destTok mint vault tokProg percProg progId ix ins) (length : ix.len = 17)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    ix.len = 17 ∧ ∃ sPost, handleWithdraw input s = .ok () sPost ∧
      sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
        s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
        s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
      (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
        payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
        splBalance sPost destTok = splBalance s destTok + payout ∧
        splBalance sPost vault = splBalance s vault - payout ∧
        sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) :=
  ⟨length, handleWithdraw_end_to_end H kindByte⟩
end MinPayout
end Percolator.Verify.AbstractInsWithdrawMinPayout
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawMinPayout."
