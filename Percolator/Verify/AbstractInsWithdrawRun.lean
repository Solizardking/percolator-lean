import Percolator.Verify.AbstractInsWithdrawStages
/-! `Run` frame algebra, clock / exit-cap runs, the receipt
    commit state and the CPI static bundle. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.AbstractInsWithdrawExists

/-- A memory span lying above the stack and outside the write footprint `W`. -/
def Clear (W : Ptr → Prop) (p : Ptr) (n : Nat) : Prop := inAccMem p n ∧ ∀ x, inSpanNat p n x → ¬ W x

theorem Clear.notStack {W : Ptr → Prop} {p : Ptr} {n : Nat} (c : Clear W p n) {x : Ptr} (hx : inSpanNat p n x)
    (hR : x.toNat < STACK_MEM_HI.toNat ∨ W x) : False :=
  hR.elim (fun lt => absurd (Nat.le_trans c.1.1 hx.1) (Nat.not_le.mpr lt)) (c.2 x hx)

theorem rd64 {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 8) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

theorem rd8 {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 1) :
    t.readU8 p = s.readU8 p :=
  readU8_eq_of_mem_eq_outside h fun hR => c.notStack ⟨Nat.le_refl _, Nat.lt_add_one _⟩ hR

theorem rdPk {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 32) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

theorem Run.eq {α : Type} {m : SolanaM α} {s : SvmState} {r : α} {P : α → SvmState → Prop} (h : m s = .ok r s)
    (p : P r s) : Run (fun _ => False) 0 m s P :=
  ⟨r, s, h, SameCfg.refl s, MemStackOr.refl s _, StackStep.refl s 0, p⟩

theorem Run.mono {α : Type} {W V : Ptr → Prop} {k l : Nat} {m : SolanaM α} {s : SvmState}
    {P Q : α → SvmState → Prop} (h : Run W k m s P) (hw : ∀ x, W x → V x) (hk : k ≤ l)
    (hp : ∀ r t, P r t → Q r t) : Run V l m s Q :=
  let ⟨r, t, run, c, mem, stk, post⟩ := h
  ⟨r, t, run, c, mem.weaken hw, ⟨Nat.le_trans (Nat.sub_le_sub_left hk _) stk.1, stk.2⟩, hp r t post⟩

theorem Run.mulDiv {s : SvmState} {a b d : UInt64} (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 8) :
    Run (fun _ => False) 8 (Math.mulDiv64 a b d) s (fun q _ => q.toNat = floorMulDiv a.toNat b.toNat d.toNat) := by
  obtain ⟨q, t, cert, val, sp⟩ := fwd_mulDiv64 a b d s hd hq room
  refine ⟨q, t, cert.run, ?_, cert.mem, StackStep.of_mulDiv room sp, val⟩
  rcases mulDiv64_state_eq a b d q s t cert.run with rfl | rfl
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem clr {p : Ptr} {n : Nat} (h : inAccMem p n) : Clear (fun _ => False) p n :=
  ⟨h, fun _ _ h => h⟩

theorem Run.clock {s : SvmState} (room : StackRoom s 41) (al : s.stackSp.toNat % 8 = 0) :
    Run (fun _ => False) 40 InsuranceModule.getClockSlot s (fun r t => r = s.slot ∧ t.stackSp = s.stackSp - 40) := by
  obtain ⟨r, t, cert, rfl, sp⟩ := fwd_getClockSlot s room al
  have run : InsuranceModule.getClockSlot s = .ok s.slot t := by
    simpa only [LeanSVM.getClockSlot, LeanSVM.getClock, InsuranceModule.getClockSlot, bind_ok_iff, require_ok_iff,
      loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using cert.run
  exact ⟨_, t, run, getClockSlot_cfg run, cert.mem, by simp only [StackStep, sp,
    sp_sub 40 40 rfl (room.mono (by omega)), Nat.le_refl, Nat.sub_le, and_self], rfl, sp⟩

theorem exitCap_run {s : SvmState} {rData : Ptr} {delay burn : UInt64} (room : StackRoom s 49)
    (al : s.stackSp.toNat % 8 = 0)
    (pos : delay > 0 → 0 < s.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      burn ≤ s.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      s.readU64 (rData + InsRecOff.withdrawUnlockSlot) ≤ s.slot ∧
      inAccMem (rData + InsRecOff.exitCapPayout) 8 ∧
      floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat < 2 ^ 64) :
    Run (fun _ => False) 48 (exitCapLimit rData delay burn) s (fun cap _ =>
      (delay > 0 → cap.toNat = floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧
      (¬ delay > 0 → cap = 0xFFFFFFFFFFFFFFFF)) := by
  unfold exitCapLimit
  split
  next hd =>
    obtain ⟨hp, hb, hu, hm, hq⟩ := pos hd
    refine Run.bind_eq (fwd_loadU64 _ _ s).run (Run.bind_eq (fwd_loadU64 _ _ s).run
      (Run.bind_eq (guard (decide_eq_true hp)) (Run.bind_eq (guard (decide_eq_true hb)) ?_)))
    refine ((Run.clock (room.mono (by omega)) al).bind (l := 8) fun cur t c mem stk hc => ?_).mono
      (fun _ h => h.elim id id) (by omega) fun _ _ h => ⟨fun _ => h, fun h' => absurd hd h'⟩
    refine Run.bind_eq (guard (decide_eq_true (hc.1 ▸ hu))) (Run.bind_eq (fwd_loadU64 _ _ t).run ?_)
    rw [rd64 mem (clr hm)]
    exact Run.mulDiv (UInt64.pos_iff_ne_zero.mp hp) hq (stk.room_after (need := 8) (room.mono (by omega)))
  next hd => exact ⟨_, s, rfl, .refl s, .refl s _, .refl s 48, fun h' => absurd h' hd, fun _ => rfl⟩

/-! ### `commitExitQueue` -/

/-- Exact state after `commitExitQueue`. -/
def commitState (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) : SvmState :=
  if delay > 0 then
    if s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn == 0 then
      (((s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn)).writeU64
        (rData + InsRecOff.withdrawRequestSlot) 0).writeU64 (rData + InsRecOff.withdrawUnlockSlot) 0).writeU64
        (rData + InsRecOff.exitCapPayout) 0
    else
      let t := s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn)
      t.writeU64 (rData + InsRecOff.exitCapPayout) (t.readU64 (rData + InsRecOff.exitCapPayout) - capLimit)
  else s

theorem sub136 {r : Ptr} {off : UInt64} {x : Ptr} (h : inAccMem r 136) (ho : off.toNat + 8 ≤ 136)
    (hx : inSpan (r + off) 8 x) : inSpanNat r 136 x := by
  have := h.2
  exact inSpan_offset_sub_nat (by omega) ho hx

theorem rdW {s : SvmState} {p q : Ptr} {v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) : (s.writeU64 q v).readU64 p = s.readU64 p := by
  svm_raw_read

theorem bind_store {α : Type} {p off v : UInt64} {k : Unit → SolanaM α} {s : SvmState} :
    (storeU64 p off v >>= k) s = k () (s.writeU64 (p + off) v) := rfl

theorem store_run {p off v : UInt64} {s : SvmState} :
    storeU64 p off v s = .ok () (s.writeU64 (p + off) v) := rfl

theorem commit_eq (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) :
    commitExitQueue rData delay burn capLimit s = .ok () (commitState s rData delay burn capLimit) := by
  unfold commitExitQueue commitState
  split
  · rw [bind_same (fwd_loadU64 _ _ s).run, bind_store]
    split
    all_goals rfl
  · rfl

theorem wr136 {rData : Ptr} (h : inAccMem rData 136) (t : SvmState) (off v : UInt64)
    (ho : off.toNat + 8 ≤ 136) : MemStackOr t (t.writeU64 (rData + off) v) (inSpanNat rData 136) :=
  (WireAuto.CpiBufAuto.memStackOr_writeU64 v (WireAuto.CpiBufAuto.inAccMem_sub h ho).noWrap).weaken fun _ hx =>
    sub136 h ho hx

theorem commitState_frame {s : SvmState} {rData : Ptr} {delay burn capLimit : UInt64} (h : inAccMem rData 136) :
    SameCfg s (commitState s rData delay burn capLimit) ∧
      MemStackOr s (commitState s rData delay burn capLimit) (inSpanNat rData 136) := by
  unfold commitState
  repeat' split
  all_goals refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · exact ((wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide))).trans_same
      ((wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide)))
  · exact (wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide))
  · exact MemStackOr.refl _ _

theorem commitState_sp (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) :
    (commitState s rData delay burn capLimit).stackSp = s.stackSp := by
  unfold commitState
  repeat' split
  all_goals rfl

/-! ### Core withdraw CPI stage -/

theorem bind_run {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {a : α}
    (h : f s = .ok a t) : (f >>= k) s = k a t := by
  simp [bind, SolanaM.bind, h]

theorem Clear.sub {W : Ptr → Prop} {p : Ptr} {n : Nat} (c : Clear W p n) (off : UInt64) (m : Nat)
    (h : off.toNat + m ≤ n) : Clear W (p + off) m := by
  have hn := c.1.add_toNat (off := off) (by omega)
  exact ⟨WireAuto.CpiBufAuto.inAccMem_sub c.1 h, fun x hx => c.2 x (inSpanNat_sub_of_le (by omega) (by omega) hx)⟩

/-- Account-memory and configuration premises of the PDA-signed Core withdraw CPI that do not depend on the
    stack pointer, the stack-dependent ones (`room`, `bufNz`, `callee`) are taken at the marshalling state. -/
structure CpiStatic (s : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) (mk cd dl : Ptr)
    (bump : UInt8) (tag : UInt64) : Prop where
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s dex = true
  wMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wDest : SplTokenSpecs.accCallerWritable s destTok = true
  wVault : SplTokenSpecs.accCallerWritable s vault = true
  hMk : inAccMem mk 32
  hCd : inAccMem cd 8
  hDl : inAccMem dl 8
  callerLen : s.callerProgramId.length = 32
  pda : pdaDerive (insSeedBytes tag (readPubkey s mk) (s.readU64 cd) (s.readU64 dl) bump) s.callerProgramId =
    pubkeyToBytes (accKey s pool)
  offCurve : ConcreteIsOffCurvePda (accKey s pool)
  noBase : s.cpiBaselineMem = none

/-- Transport of `CpiStatic` along a configuration-preserving step that avoids the premises' memory. -/
theorem CpiStatic.mono {s t : SvmState} {W : Ptr → Prop} {dex mkt pool destTok mint vault tokProg : AccountView}
    {mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} (c : CpiStatic s dex mkt pool destTok mint vault tokProg mk cd dl
      bump tag) (cfg : SameCfg s t) (m : MemStackOr s t W)
    (hv : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], Clear W a 88)
    (hmk : Clear W mk 32) (hcd : Clear W cd 8) (hdl : Clear W dl 8) :
    CpiStatic t dex mkt pool destTok mint vault tokProg mk cd dl bump tag := by
  have key : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accKey t a = accKey s a := fun a ha =>
    rdPk m ((hv a ha).sub ABI.accKeyOffset 32 (by decide))
  have wr : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      SplTokenSpecs.accCallerWritable t a = SplTokenSpecs.accCallerWritable s a := fun a ha => by
    simp only [SplTokenSpecs.accCallerWritable, cfg.priv,
      show t.mem _ = s.mem _ from rd8 m ((hv a ha).sub ABI.accIsWritableOffset 1 (by decide))]
  refine ⟨c.mems, fun a ha => by simpa only [CallerAccount, cfg.priv] using c.callerSlots a ha,
    List.map_congr_left key ▸ c.nodup, wr dex (by simp) ▸ c.wDex, wr mkt (by simp) ▸ c.wMkt,
    wr destTok (by simp) ▸ c.wDest, wr vault (by simp) ▸ c.wVault, c.hMk, c.hCd, c.hDl,
    cfg.caller ▸ c.callerLen, ?_, key pool (by simp) ▸ c.offCurve, cfg.base.trans c.noBase⟩
  simpa only [cfg.caller, key pool (by simp), rdPk m hmk, rd64 m hcd, rd64 m hdl] using c.pda

/-- The callee-side contract of the marshalled withdraw CPI at caller state `s`. -/
def CalleeOk (s : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView) (op : UInt8)
    (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call
      percProg ⟨s.stackSp - 736 + 544, 9⟩ (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).entries
      (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).views →
    memReadBytes u.mem ((withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [op] ++ u64ToLeBytes amount →
    let inv := (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u
    cpiPrivilegesValid u.mem inv = true →
      ∃ prop, cpiDataLensValid u.mem prop inv inv.infos = true ∧ s.cpiHandler u.mem inv = (0, prop) ∧
        (cpiModeOf u inv == .committed → cpiCommittedWritebackOk u.mem prop inv = true) ∧
        s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ∧
        s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ≤ MAX_TX_DATA_ALLOC

/-- The caller state right before the CPI: a 56-byte account table on the stack. -/
def payPre (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr) : SvmState :=
  (((((((({ s with stackSp := s.stackSp - 56 }.writeU64 (s.stackSp - 56 + 0) dex).writeU64
    (s.stackSp - 56 + 8) mkt).writeU64 (s.stackSp - 56 + 16) pool).writeU64
    (s.stackSp - 56 + 24) destTok).writeU64 (s.stackSp - 56 + 32) mint).writeU64
    (s.stackSp - 56 + 40) vault).writeU64 (s.stackSp - 56 + 48) tokProg))

theorem log_run (a b c d e : UInt64) (s : SvmState) :
    ∃ t, log64 a b c d e s = .ok () t ∧ t.mem = s.mem ∧ t.stackSp = s.stackSp := ⟨_, rfl, rfl, rfl⟩

theorem wdPay_zero {kind : UInt8} {pool dex mkt destTok mint vault tokProg percProg : AccountView} {pData : Ptr}
    {s : SvmState} {burn newTot ins : UInt64} :
    ∃ t, wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn 0 newTot ins s = .ok () t ∧
      t.mem = s.mem ∧ t.stackSp = s.stackSp :=
  log_run EVT_INS_WITHDRAW burn 0 newTot ins s

end Percolator.Verify.AbstractInsWithdrawExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawExists."
