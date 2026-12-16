import Percolator.Verify.AbstractInsWithdrawPay
/-! Cap / gate / guard stage runs, parsed-input and payment
    bundles, receipt frame. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.AbstractInsWithdrawExists

/-- Delay read and exit cap, then the post stage at the resulting stack-only state. -/
theorem wdCap_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh minPayout : UInt64} {t : SvmState} {m : Nat} (room : StackRoom t (49 + m))
    (al : t.stackSp.toNat % 8 = 0)
    (pos : t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
      0 < t.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      burn ≤ t.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      t.readU64 (rData + InsRecOff.withdrawUnlockSlot) ≤ t.slot ∧ inAccMem (rData + InsRecOff.exitCapPayout) 8 ∧
      floorMulDiv burn.toNat (t.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (t.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat < 2 ^ 64) :
    ∃ capLimit tC,
      wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout t =
        wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh
          (t.readU64 (pData + InsPoolOff.withdrawDelaySlots)) capLimit minPayout tC ∧
      WdKept (fun _ => False) 48 t tC ∧ StackRoom tC (1 + m) ∧
      (t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
        capLimit.toNat = floorMulDiv burn.toNat (t.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (t.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧
      (¬ t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 → capLimit = 0xFFFFFFFFFFFFFFFF) := by
  obtain ⟨cap, tC, run, cfg, mem, stk, post⟩ := exitCap_run (room.mono (by omega)) al pos
  refine ⟨cap, tC, ?_, ⟨cfg, mem, stk⟩, stk.room_after (need := 1 + m) (room.mono (by omega)), post⟩
  unfold wdCap
  rw [bind_same (fwd_loadU64 _ _ _).run, bind_run run]

/-- The cooldown gate: an optional clock read, then the stack-only state handed to the exit-cap stage. -/
theorem wdGate_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh minPayout : UInt64} {s : SvmState} {m : Nat} (room : StackRoom s (89 + m))
    (al : s.stackSp.toNat % 8 = 0)
    (cool : s.readU64 (pData + InsPoolOff.cooldownSlots) > 0 → inAccMem (rData + InsRecOff.lastDepositSlot) 8 ∧
      (s.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + (s.readU64 (pData + InsPoolOff.cooldownSlots)).toNat
        < 2 ^ 64 ∧ s.readU64 (rData + InsRecOff.lastDepositSlot) + s.readU64 (pData + InsPoolOff.cooldownSlots) ≤
          s.slot) :
    ∃ t, wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout s =
        wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout t ∧
      WdKept (fun _ => False) 40 s t ∧ t.stackSp.toNat % 8 = 0 ∧ StackRoom t (49 + m) := by
  unfold wdGate
  rw [bind_same (fwd_loadU64 _ _ s).run]
  split
  next hc =>
    obtain ⟨hm, hov, hle⟩ := cool hc
    obtain ⟨cur, t, run, cfg, mem, stk, hcur, hsp⟩ := Run.clock (s := s) (room.mono (by omega)) al
    refine ⟨t, ?_, ⟨cfg, mem, stk⟩, ?_, stk.room_after (need := 49 + m) (room.mono (by omega))⟩
    · rw [bind_run run, bind_same (fwd_loadU64 _ _ t).run, rd64 mem (clr hm),
        bind_same (fwd_checkedAdd64 _ _ t hov).run, bind_same (guard (hcur ▸ decide_eq_true hle))]
    · rw [hsp, sp_sub 40 40 rfl (room.mono (by omega))]
      omega
  next hc =>
    exact ⟨s, rfl, ⟨SameCfg.refl _, MemStackOr.refl _ _, StackStep.refl _ _⟩, al, room.mono (by omega)⟩

/-- The 10-account guards and field conditions of `handleWithdrawK`, read at the entry state. -/
structure WdGuards (s : SvmState) (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) : Prop where
  nd : ∀ a ∈ [pool, receipt, owner, dex, mkt, destTok, mint, vault, tokProg, percProg], requireNonDup a s = .ok () s
  poolW : (s.readU8 (pool + ABI.accIsWritableOffset) != 0) = true
  recW : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  ownerS : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  poolOwn : readPubkey s (AccountView.ownerPtr pool) = readPubkey s progId
  poolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset)
  poolMag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL
  percKey : readPubkey s (AccountView.keyPtr percProg) =
    readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg)
  dexKey : readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.dex)
  mktKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)
  mintKey : readPubkey s (AccountView.keyPtr mint) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.quoteMint)
  recOwn : readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId
  recLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size
  recMag : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT
  recPool : readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = readPubkey s (AccountView.keyPtr pool)
  recOwner : readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = readPubkey s (AccountView.keyPtr owner)
  burnPos : 0 < s.readU64 (ix.ptr + 1)
  curLeTot : s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ≤
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  burnLeCur : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  totPos : 0 < s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)

theorem wdGuard_run {kind : UInt8} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (g : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix) :
    wdGuard kind pool receipt owner dex mkt destTok mint vault tokProg percProg ix progId s =
      wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
        (AccountView.dataPtr receipt) (s.readU64 (ix.ptr + 1))
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares))
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares))
        (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) s := by
  unfold wdGuard
  iterate 10 rw [bind_same (g.nd _ (by simp))]
  rw [bind_wr g.poolW, bind_wr g.recW, bind_same (fwd_isSigner owner s).run, bind_same (guard g.ownerS),
    bind_same (checkInsPool_run g.poolOwn g.poolLen g.poolMag), bind_pk g.percKey, bind_pk g.dexKey,
    bind_pk g.mktKey, bind_pk g.mintKey,
    bind_same (checkInsReceipt_run g.recOwn g.recLen g.recMag g.recPool g.recOwner),
    bind_same (fwd_loadU64 _ _ s).run]
  have dec : (if ix.len == 17 then loadU64 ix.ptr 9 else pure 0) s =
      .ok (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) s := by
    split
    all_goals rfl
  rw [← ite_bind', bind_same dec]
  dsimp only
  rw [bind_same (guard (decide_eq_true g.burnPos)), bind_same (fwd_loadU64 _ _ s).run,
    bind_same (fwd_loadU64 _ _ s).run, bind_same (guard (decide_eq_true g.curLeTot)),
    bind_same (guard (decide_eq_true g.burnLeCur)), bind_same (guard (decide_eq_true g.totPos))]

/-- The ten-account parse and cursor chain at the entry state. -/
structure Parsed10 (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) : Prop where
  parse : Input.parseIxOnly input s = .ok (n, pool, ix, progId) s
  ok : (decide (n ≥ 10) && decide (ix.len ≥ 9)) = true
  c1 : AccountView.nextCursor pool s = .ok receipt s
  c2 : AccountView.nextCursor receipt s = .ok owner s
  c3 : AccountView.nextCursor owner s = .ok dex s
  c4 : AccountView.nextCursor dex s = .ok mkt s
  c5 : AccountView.nextCursor mkt s = .ok destTok s
  c6 : AccountView.nextCursor destTok s = .ok mint s
  c7 : AccountView.nextCursor mint s = .ok vault s
  c8 : AccountView.nextCursor vault s = .ok tokProg s
  c9 : AccountView.nextCursor tokProg s = .ok percProg s

/-- Everything the pay stage reads at the effect state (flags, token program, stack room, CPI contract). -/
structure PayPre (t : SvmState) (kind : UInt8) (pool dex mkt destTok mint vault tokProg percProg : AccountView)
    (pData rData : Ptr) (payNat : Nat) : Prop where
  wDx : (t.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMk : (t.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDt : (t.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVl : (t.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  tok : readPubkey t (AccountView.keyPtr tokProg) =
    ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩
  room : StackRoom t (56 + 736 + 1)
  bump : inAccMem (pData + InsPoolOff.bump) 1
  static : CpiStatic t dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
    (pData + InsPoolOff.cooldownSlots) (pData + InsPoolOff.withdrawDelaySlots) (t.readU8 (pData + InsPoolOff.bump))
    (poolTag kind)
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    SplTokenSpecs.accCallerWritable (payPre t dex mkt pool destTok mint vault tokProg) a = false ∨
    (a.dataPtr.toNat + ((payPre t dex mkt pool destTok mint vault tokProg).readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (rData.toNat + 136 ≤ a.toNat ∨
        a.dataPtr.toNat +
          ((payPre t dex mkt pool destTok mint vault tokProg).readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat))
  callee : ∀ payout : UInt64, payout.toNat = payNat →
    CalleeOk (payPre t dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault tokProg
      (poolWithdrawOp kind) payout

/-- The exit cap as a natural number (`delay = 0` means no cap). -/
def capNat (delay burn exitCap pending : UInt64) : Nat :=
  if delay > 0 then floorMulDiv burn.toNat exitCap.toNat pending.toNat else 2 ^ 64 - 1

theorem WdKept.trans {W V : Ptr → Prop} {k l : Nat} {s t u : SvmState} (h : WdKept W k s t) (g : WdKept V l t u) :
    WdKept (fun x => W x ∨ V x) (k + l) s u := ⟨g.1.trans h.1, h.2.1.trans_union g.2.1, h.2.2.trans g.2.2⟩

theorem WdKept.weaken {W V : Ptr → Prop} {k l : Nat} {s t : SvmState} (h : WdKept W k s t) (hw : ∀ x, W x → V x)
    (hk : k ≤ l) : WdKept V l s t := ⟨h.1, h.2.1.weaken hw, Nat.le_trans (Nat.sub_le_sub_left hk _) h.2.2.1, h.2.2.2⟩

theorem eff_reads {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8)
    (hd : (pData + InsPoolOff.totalShares).toNat + 8 ≤ rData.toNat ∨
      rData.toNat + 136 ≤ (pData + InsPoolOff.totalShares).toNat) :
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.shares) = curSh - burn ∧
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (pData + InsPoolOff.totalShares) =
      totSh - burn := by
  have hr2 := hr.2
  have hp2 := hp.2
  have e8 := addn hr InsRecOff.shares (by decide)
  have o8 : (InsRecOff.shares).toNat = 8 := rfl
  unfold effState effPre
  simp only [InsRecOff.shares, InsRecOff.minShares] at *
  constructor
  all_goals rw [commitState_other hr (by omega) (by omega)]
  all_goals svm_raw_read

theorem inAcc_sub {r : Ptr} {n : Nat} (h : inAccMem r n) (off : UInt64) (m : Nat) (ho : off.toNat + m ≤ n) :
    inAccMem (r + off) m := (Clear.sub (W := fun _ => False) ⟨h, fun _ _ h => h⟩ off m ho).1

/-- The payout of the compiled handler as a natural number: `min (floor (burn * ins / totalShares)) exitCap`. -/
def wdPayNat (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr) (ins : UInt64) : Nat :=
  min (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat (s.readU64 (pData + InsPoolOff.totalShares)).toNat)
    (capNat (s.readU64 (pData + InsPoolOff.withdrawDelaySlots)) (s.readU64 (ix.ptr + 1))
      (s.readU64 (rData + InsRecOff.exitCapPayout)) (s.readU64 (rData + InsRecOff.pendingWithdrawShares)))

/-- Legacy instruction lengths discharge the decoded-minimum premise without any payout assumption. -/
theorem wdMinOk_legacy (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr) (ins : UInt64)
    (legacy : ix.len ≠ 17) :
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤ wdPayNat s ix pData rData ins := by
  simp only [beq_iff_eq, legacy, ↓reduceIte, UInt64.toNat_zero, Nat.zero_le]

/-- The receipt data is not touched by the Core CPI or the event log. -/
theorem recFrame {kind : UInt8} {tE u t sP : SvmState} {pool dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {payNat : Nat}
    (pp : PayPre tE kind pool dex mkt destTok mint vault tokProg percProg pData rData payNat)
    (hr : inAccMem rData 136)
    (spec : CpiForwardSpec (payPre tE dex mkt pool destTok mint vault tokProg) u t
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).call percProg ⟨(payPre tE dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).entries
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).views 736)
    (hmem : sP.mem = t.mem) :
    ∀ o : UInt64, o.toNat + 8 ≤ 136 → sP.readU64 (rData + o) = tE.readU64 (rData + o) := by
  intro o ho
  obtain ⟨-, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (pp.room.mono (by omega))
  have hi := Nat.le_trans (Nat.le_of_eq (sp_sub 56 56 rfl (pp.room.mono (by omega))))
    (Nat.le_trans (Nat.sub_le _ _) pp.room.2)
  have unch : AccMemUnchanged _ sP rData 136 := fun x hx => hmem ▸ spec.wire.preserve_account_span (p := rData)
    (len := 136) spec.frame hi (Nat.le_trans hi hr.1) hr.1 pp.static.mems pp.recOut x hx
  exact (unch.readU64 hr ho).symm.trans (rd64 memP (clr (inAcc_sub hr o 8 ho)))

/-- Hypotheses of `handleWithdrawK_exists`: the parsed ten-account input, the guard and field conditions, stack
    room, disjoint spans, cooldown and queued-exit windows, the market read and the pay-stage contract. -/
structure WdHyps (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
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
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  pay : ∀ tE, WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
    0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
    PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
      (AccountView.dataPtr receipt) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)

end Percolator.Verify.AbstractInsWithdrawExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawExists."
