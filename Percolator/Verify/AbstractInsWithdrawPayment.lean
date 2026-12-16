import Percolator.Verify.AbstractInsWithdrawExists
import LeanSVM.Verify.CpiCommitted
/-! Payment closure for `handleWithdrawK` (#82): committed-CPI readback of SPL balances and market cash,
    then withdraw existence with paid-out balances for the insurance / buffer kinds. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep TxBuilderAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.AbstractInsWithdrawExists
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
namespace Percolator.Verify.AbstractInsWithdrawPayment

/-- `CpiInvokeSpec.preserve_account_span` where a view may also be excluded because its CPI meta is read-only. -/
theorem preserve_span_meta {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (live : s.stackSp.toNat ≤ p.toNat)
    (pHi : STACK_MEM_HI.toNat ≤ p.toNat) (mems : ∀ a ∈ views, inAccMem a 88)
    (disj : ∀ a ∈ views, (∀ ip, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip a) = false) ∨
      SplTokenSpecs.accCallerWritable s a = false ∨
      (a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat <
          2 ^ 64 ∧ (p.toNat + len.toNat ≤ a.toNat ∨
        a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
          p.toNat))) :
    AccMemUnchanged s t p len := by
  have _ := live
  exact CpiCommitted.preserve_span_meta wire frame hi pHi mems disj

/-- The pool PDA is passed read-only (`w = 0`): no decoded CPI meta grants write access to its account. -/
theorem pool_meta_ro {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {dex mkt pool destTok mint vault tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ v ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow v)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup) (ip : Ptr) :
    cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip pool) = false := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at nodup
  obtain ⟨⟨-, d2, -⟩, ⟨m2, -⟩, ⟨p1, -, p3, -⟩, -⟩ := nodup
  refine CpiCommitted.readonly_meta_preserved wire hi pool (windows pool (by simp)) (fun e he _ => windows e.1 ?_)
    (fun e he wnz => ?_) ip
  all_goals
    simp only [withdrawEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl wnz | exact d2 | exact m2 | exact Ne.symm p1 | exact Ne.symm p3 | simp

/-- The marshalled withdraw layout at caller state `P`. -/
abbrev WL (P : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) : CpiBufLayout :=
  withdrawLayout P.stackSp dex mkt pool destTok mint vault tokProg

/-- Core's withdraw payment contract on the callee proposal, for the exact marshalled invocation: the vault is
    debited, the destination credited and the market cash bucket (`insurance`/`buffer`) debited by `payout`. -/
def PayContract (kind : UInt8) (P : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView)
    (payout : UInt64) : Prop :=
  ∀ u prop, CpiInvokeSpec P u (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (WL P dex mkt pool destTok mint vault tokProg).entries
      (WL P dex mkt pool destTok mint vault tokProg).views →
    memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [poolWithdrawOp kind] ++ u64ToLeBytes payout →
    P.cpiHandler u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) = (0, prop) →
    memReadU64 prop (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) - payout ∧
      memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + payout ∧
      memReadU64 prop (AccountView.dataPtr mkt + poolCashOff kind) =
        memReadU64 u.mem (AccountView.dataPtr mkt + poolCashOff kind) - payout

/-- Account geometry at the caller state that the committed writeback readback needs. -/
structure PayFacts (kind : UInt8) (P : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) : Prop where
  lens : ∀ b ∈ [vault, destTok, mkt], b.dataPtr.toNat + (P.readU64 (b + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧ P.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (vault + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (destTok + ABI.accDataLenOffset)).toNat
  mFit : (poolCashOff kind).toNat + 8 ≤ (P.readU64 (mkt + ABI.accDataLenOffset)).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg], SplTokenSpecs.accCallerWritable P a = false ∨
    (a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      ((pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
        a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
          (pool.dataPtr + InsPoolOff.totalShares).toNat))

/-- Committed-mode readback of the forwarded Core withdraw CPI: SPL vault/dest balances and the market cash
    bucket follow the contract, and the read-only pool `totalShares` is untouched. -/
theorem payment_readback {kind : UInt8} {P u t : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {payout : UInt64}
    (spec : CpiForwardSpec P u t (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (WL P dex mkt pool destTok mint vault tokProg).entries
      (WL P dex mkt pool destTok mint vault tokProg).views 736)
    (bytes : memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [poolWithdrawOp kind] ++ u64ToLeBytes payout)
    (hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup)
    (F : PayFacts kind P dex mkt pool destTok mint vault tokProg)
    (C : PayContract kind P percProg dex mkt pool destTok mint vault tokProg payout)
    (hp : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8)
    (com : cpiModeOf u ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) = .committed) :
    t.readU64 (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) = P.readU64 (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) - payout ∧
    t.readU64 (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) = P.readU64 (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) + payout ∧
    t.readU64 (mkt.dataPtr + poolCashOff kind) = P.readU64 (mkt.dataPtr + poolCashOff kind) - payout ∧
    t.readU64 (pool.dataPtr + InsPoolOff.totalShares) = P.readU64 (pool.dataPtr + InsPoolOff.totalShares) := by
  obtain ⟨c1, c2, c3⟩ := C u _ spec.wire bytes (spec.wire.handler ▸ spec.ok.success)
  have rb : ∀ (b : AccountView) (off : UInt64) (i : Nat) (f : UInt64 → UInt64), b ∈ [vault, destTok, mkt] →
      b ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] →
      ((expectedCpiMetasList (WL P dex mkt pool destTok mint vault tokProg).entries)[i]? =
        some (expectedCpiMeta b 1 0)) → off.toNat + 8 ≤ (P.readU64 (b + ABI.accDataLenOffset)).toNat →
      memReadU64 (proposal (WL P dex mkt pool destTok mint vault tokProg).call u) (b.dataPtr + off) =
        f (memReadU64 u.mem (b.dataPtr + off)) → t.readU64 (b.dataPtr + off) = f (P.readU64 (b.dataPtr + off)) :=
    fun b off i f hb hb7 idx fit hc => by
      have mb := mems b hb7
      have := (F.lens b hb).1
      have ge := inAccMem_dataPtr_ge mb
      have := u64_add_toNat_noWrap (a := b.dataPtr) (b := off) (by omega)
      rw [CpiCommitted.read64 spec hi mems nodup hb7 idx (by decide) com (F.lens b hb).2 fit, hc]
      exact congrArg f (readU64_eq_of_memEqRange (by omega) fun y hy =>
        spec.wire.above y (Nat.le_trans (by omega) hy.1))
  exact ⟨rb vault _ 5 (· - payout) (by simp) (by simp) rfl F.vFit c1,
    rb destTok _ 3 (· + payout) (by simp) (by simp) rfl F.dFit c2,
    rb mkt _ 1 (· - payout) (by simp) (by simp) rfl F.mFit c3,
    (readU64_eq_of_memEqRange (Nat.le_of_lt hp.2) (CpiCommitted.preserve_span_meta spec.wire spec.frame hi hp.1 mems
      fun a (ha : a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg]) => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact Or.inl (pool_meta_ro spec.wire hi (fun v hv => AccWindow.of_inAccMem88 (mems v hv)) nodup)
          | exact Or.inr (F.poolOut _ (by simp)))).symm⟩

/-- Payment-side premises at the effect state `tE`: geometry, Core's payment contract for the exact payout, and
    the balance / cash / program-key words lying outside the receipt-and-pool write footprint. -/
structure PayExtra (kind : UInt8) (tE : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView)
    (rData pData : Ptr) (payNat : Nat) : Prop where
  facts : PayFacts kind (payPre tE dex mkt pool destTok mint vault tokProg) dex mkt pool destTok mint vault tokProg
  contract : ∀ payout : UInt64, payout.toNat = payNat →
    PayContract kind (payPre tE dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault
      tokProg payout
  vBal : Clear (Wfoot rData pData) (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  dBal : Clear (Wfoot rData pData) (destTok.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  cash : Clear (Wfoot rData pData) (mkt.dataPtr + poolCashOff kind) 8
  prog : Clear (Wfoot rData pData) percProg.keyPtr 32

/-- Final-state conclusion of `handleWithdrawK_payment_exists`. -/
def WdPayConcl (kind : UInt8) (s : SvmState) (input : Ptr) (pool receipt mkt destTok vault : AccountView)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  ∃ sPost, handleWithdrawK kind input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout)

variable {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
  {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
  {ix : LeanSVM.ByteSlice} {ins : UInt64}

/-- Committed-mode economic closure of `handleWithdrawK`, observed at the final state `sPost`: pool shares and
    the receipt are burned, and, when the payout is positive, the vault is debited, the destination credited and
    the market cash bucket debited by exactly the payout. `link` selects committed CPI mode for Core. -/
theorem handleWithdrawK_payment_exists
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra kind tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl kind s input pool receipt mkt destTok vault ix ins := by
  unfold WdPayConcl
  obtain ⟨tE, sPost, hrun, K, hSh, hTot, -, hz, hpos⟩ := handleWithdrawK_exists (poolWithdrawOp kind) rfl H
  have hp : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8 := inAcc_sub H.poolMem _ 8 (by decide)
  have sp : ∀ {v : SvmState}, sPost.mem = v.mem → ∀ x, x.toNat + 8 ≤ 2 ^ 64 → sPost.readU64 x = v.readU64 x :=
    fun hm x hx => readU64_eq_of_memEqRange hx fun y _ => by rw [hm]
  refine ⟨sPost, hrun, ?_⟩
  by_cases pos : 0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  · obtain ⟨payout, u, t, hpay, hmem, spec, bytes, lk, frame⟩ := hpos pos
    have E := X tE K pos
    have pp := H.pay tE K pos
    have memP := (payPre_frame tE dex mkt pool destTok mint vault tokProg (pp.room.mono (by omega))).2
    have hi := Nat.le_trans (Nat.le_of_eq (sp_sub 56 56 rfl (pp.room.mono (by omega))))
      (Nat.le_trans (Nat.sub_le _ _) pp.room.2)
    have nodupP : ([dex, mkt, pool, destTok, mint, vault, tokProg].map
        (accKey (payPre tE dex mkt pool destTok mint vault tokProg))).Nodup := by
      rw [List.map_congr_left (f := accKey _) (g := accKey tE) fun a ha =>
        rdPk memP (Clear.sub (clr (pp.static.mems a ha)) ABI.accKeyOffset 32 (by decide))]
      exact pp.static.nodup
    obtain ⟨r1, r2, r3, r4⟩ := payment_readback spec bytes hi pp.static.mems nodupP E.facts
      (E.contract payout hpay) hp (by
        unfold cpiModeOf
        rw [lk, K.1.linked, spec.wire.programPtr, memReadBytes_32_eq_pubkeyToBytes, show _ = accKey s percProg from
          (readPubkey_eq_of_memEqRange (Nat.le_of_lt E.prog.1.2) fun x hx =>
            spec.wire.above x (Nat.le_trans hi (Nat.le_trans E.prog.1.1 hx.1))).trans
            ((rdPk memP (clr E.prog.1)).trans (rdPk K.2.1 E.prog)), link]
        rfl)
    have fin : ∀ x (f : UInt64 → UInt64), Clear (Wfoot receipt.dataPtr pool.dataPtr) x 8 →
        t.readU64 x = f ((payPre tE dex mkt pool destTok mint vault tokProg).readU64 x) →
        sPost.readU64 x = f (s.readU64 x) := fun x f c r =>
      (sp hmem x (Nat.le_of_lt c.1.2)).trans (r.trans (congrArg f ((rd64 memP (clr c.1)).trans (rd64 K.2.1 c))))
    exact ⟨(sp hmem _ (Nat.le_of_lt hp.2)).trans (r4.trans ((rd64 memP (clr hp)).trans hTot)),
      (frame _ (by decide)).trans hSh, fun _ => ⟨payout, hpay, fin _ (· + payout) E.dBal r2,
        fin _ (· - payout) E.vBal r1, fin _ (· - payout) E.cash r3⟩⟩
  · have sp0 := sp (hz (Nat.eq_zero_of_not_pos pos))
    exact ⟨(sp0 _ (Nat.le_of_lt hp.2)).trans hTot,
      (sp0 _ (Nat.le_of_lt (inAcc_sub H.receiptMem InsRecOff.shares 8 (by decide)).2)).trans hSh,
      fun h => absurd h pos⟩

/-- `Parsed10` from a serialized transaction input with at least ten accounts and a 9-byte instruction. -/
theorem parsed10_of_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (len : 10 ≤ accs.length) (ixOk : 9 ≤ ixLen.toNat) :
    Parsed10 s input (UInt64.ofNat accs.length) (accPtr input accs 0) (accPtr input accs 1) (accPtr input accs 2)
      (accPtr input accs 3) (accPtr input accs 4) (accPtr input accs 5) (accPtr input accs 6)
      (accPtr input accs 7) (accPtr input accs 8) (accPtr input accs 9) (afterAccsPtr input accs + 8 + ixLen)
      ⟨afterAccsPtr input accs + 8, ixLen⟩ := by
  obtain ⟨hp, hc⟩ := fwd_parse10_valid hv len
  exact ⟨hp, by simp [UInt64.le_iff_toNat_le, Nat.mod_eq_of_lt hv.lenLt64, len, ixOk], hc 0 (by omega),
    hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega), hc 5 (by omega), hc 6 (by omega),
    hc 7 (by omega), hc 8 (by omega)⟩

/-- `kind = 0`: Insurance pool, Core `WithdrawInsurance`, observed at `sPost`. -/
theorem handleWithdrawInsurance_payment_exists
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists H X link

/-- `kind = 1`: Buffer pool, Core `WithdrawBuffer`, observed at `sPost`. -/
theorem handleWithdrawBuffer_payment_exists
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists H X link

end Percolator.Verify.AbstractInsWithdrawPayment

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawPayment."
