import Percolator.Verify.AbstractRewardClaimExists
import LeanSVM.Verify.SplTransport
/-!
Constructive compiled `claimTail` and `handleClaimQuote` existence: from the guard-passing state, the tail
(receipt wipe, rent sweep, accounting stores, PDA-signed SPL transfer, log) succeeds, and the end-to-end
handler succeeds, closes the receipt and pays the model's floor payout.

Assumptions of `handleClaimQuote_exists` / `reward_claim_quote_liveness_and_solvency`: a valid nine-account
serialized entry state, every handler guard (`ClaimGuards`), `StackRoom s 457`, the bidder/receipt lamport sum
below `2^64`, the payout arithmetic bounds, and the PDA / SPL transfer contract (`PosIn`: baseline, caller id,
authority PDA derivation, token inputs -- `handleClaimQuote_exists` requires `PosIn` only when the floor payout is
positive, while `reward_claim_quote_liveness_and_solvency` takes the SPL/baseline/PDA hypotheses uniformly). What
the liveness theorem proves: compiled execution succeeds, the receipt is unconditionally closed (`MAGIC_CLOSED`, so
`handleClaimQuote_closed_no_post` blocks a second claim) and its rent moves to the bidder for zero and
positive payouts alike, a zero payout leaves both SPL balances unchanged and updates `claimedBids`
(sweeping any final-receipt rounding dust from `pendingClaims` to `rolloverQuote` when `claimedBids`
reaches `totalBids`), a positive payout debits the vault, credits the destination, and moves the counters,
and the compiled post-state matches the model successor (`claimed`, `vault`) for this receipt's floor
payout (while moving final-claim rounding dust from `pendingClaims` into `rolloverQuote`). -/
namespace Percolator.Verify.AbstractRewardClaimTail
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
theorem _root_.Percolator.Verify.AbstractRewardClaimExists.TailMeta.refl (s : SvmState) :
    TailMeta s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem _root_.Percolator.Verify.AbstractRewardClaimExists.TailMeta.trans {s t u : SvmState}
    (a : TailMeta s t) (b : TailMeta t u) : TailMeta s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩
theorem tailMeta_w64 (s : SvmState) (a v : UInt64) : TailMeta s (s.writeU64 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem tailMeta_w32 (s : SvmState) (a : UInt64) (v : UInt32) : TailMeta s (s.writeU32 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- `zeroWords` is total and preserves the CPI-relevant metadata and the stack pointer. -/
theorem zeroWords_total (base : Ptr) : ∀ (n : Nat) (off nw : UInt64) (s : SvmState), nw.toNat = n →
    ∃ t, CPI.zeroWords base off nw s = .ok () t ∧ TailMeta s t ∧ t.stackSp = s.stackSp := by
  intro n
  induction n with
  | zero =>
    intro off nw s hn
    obtain rfl : nw = 0 := UInt64.toNat_inj.mp hn
    refine ⟨s, ?_, TailMeta.refl s, rfl⟩
    rw [CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro off nw s hn
    have hne : (nw == 0) = false := beq_eq_false_iff_ne.mpr fun h => Nat.noConfusion (h ▸ hn)
    obtain ⟨t, run, mt, sp⟩ := ih (off + 8) (nw - 1) (s.writeU64 (base + off) 0)
      ((u64_sub_toNat_noWrap (hn ▸ Nat.succ_pos k)).trans (congrArg (· - 1) hn))
    refine ⟨t, ?_, (tailMeta_w64 s _ _).trans mt, sp⟩
    rw [CPI.zeroWords.eq_def]
    simpa only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind] using run
/-- Account-window reads of `t` agree with `s` on the five SPL CPI accounts. -/
theorem acct_reads {s t : SvmState} {tp qv qm dt au : AccountView}
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88)
    (iT : inAccMem tp 88) (iV : inAccMem qv 253) (iM : inAccMem qm 170) (iD : inAccMem dt 253)
    (iA : inAccMem au 88) :
    accKey t tp = accKey s tp ∧ accKey t qv = accKey s qv ∧ accKey t qm = accKey s qm ∧
    accKey t dt = accKey s dt ∧ accKey t au = accKey s au ∧
    accOwner t qv = accOwner s qv ∧ accOwner t qm = accOwner s qm ∧ accOwner t dt = accOwner s dt ∧
    t.readU64 (qv + ABI.accDataLenOffset) = s.readU64 (qv + ABI.accDataLenOffset) ∧
    t.readU64 (qm + ABI.accDataLenOffset) = s.readU64 (qm + ABI.accDataLenOffset) ∧
    t.readU64 (dt + ABI.accDataLenOffset) = s.readU64 (dt + ABI.accDataLenOffset) ∧
    t.mem (qv + ABI.accIsWritableOffset) = s.mem (qv + ABI.accIsWritableOffset) ∧
    t.mem (dt + ABI.accIsWritableOffset) = s.mem (dt + ABI.accIsWritableOffset) ∧
    t.mem (qm.dataPtr + 45) = s.mem (qm.dataPtr + 45) ∧ t.mem (qm.dataPtr + 44) = s.mem (qm.dataPtr + 44) ∧
    t.mem (qv.dataPtr + 108) = s.mem (qv.dataPtr + 108) ∧ t.mem (dt.dataPtr + 108) = s.mem (dt.dataPtr + 108) ∧
    readPubkey t qv.dataPtr = readPubkey s qv.dataPtr ∧ readPubkey t dt.dataPtr = readPubkey s dt.dataPtr ∧
    readPubkey t (qv.dataPtr + 32) = readPubkey s (qv.dataPtr + 32) ∧
    readPubkey t (qv.dataPtr + 76) = readPubkey s (qv.dataPtr + 76) ∧
    t.readU32 (qv.dataPtr + 109) = s.readU32 (qv.dataPtr + 109) ∧
    t.readU32 (dt.dataPtr + 109) = s.readU32 (dt.dataPtr + 109) ∧
    t.readU32 (qv.dataPtr + 72) = s.readU32 (qv.dataPtr + 72) ∧
    splBalance t qv = splBalance s qv ∧ splBalance t dt = splBalance s dt :=
  SplTransport.acct_reads aT aV aM aD aA iT iV iM iD iA
/-- Transport the SPL transfer contract across a state that kept the five account windows and the
CPI metadata, with no baseline snapshot and no linked callee. -/
theorem transfer_transport {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au amt dec) (M : TailMeta s t)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec :=
  SplTransport.transfer_transport I M hBase hLinked aT aV aM aD aA
/-- Byte span `[a, a + n)` as a `Nat` predicate. -/
def Sp (a : Ptr) (n : Nat) (x : Ptr) : Prop := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n
/-- `z` is `t` with metadata kept, stack pointer kept, memory changed only inside `W`. -/
def TInv (t : SvmState) (W : Ptr → Prop) (z : SvmState) : Prop :=
  TailMeta t z ∧ z.stackSp = t.stackSp ∧ ∀ x, ¬ W x → z.mem x = t.mem x
theorem TInv.refl (t : SvmState) (W : Ptr → Prop) : TInv t W t :=
  ⟨TailMeta.refl t, rfl, fun _ _ => rfl⟩
theorem TInv.mono {t z : SvmState} {W V : Ptr → Prop} (h : TInv t W z) (sub : ∀ x, W x → V x) :
    TInv t V z := ⟨h.1, h.2.1, fun x hx => h.2.2 x fun hw => hx (sub x hw)⟩
theorem TInv.w64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (hw : ∀ x, Sp a 8 x → W x) : TInv t W (z.writeU64 a v) :=
  ⟨h.1.trans (tailMeta_w64 z a v), h.2.1, fun x hx =>
    (CPI.mem_writeU64_outside_nat z a x v nw (by
      have hns : ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) := fun hs => hx (hw x hs)
      omega)).trans (h.2.2 x hx)⟩
theorem TInv.w32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64) (v : UInt32)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hw : ∀ x, Sp a 4 x → W x) : TInv t W (z.writeU32 a v) :=
  ⟨h.1.trans (tailMeta_w32 z a v), h.2.1, fun x hx =>
    (mem_writeU32_outside z a x v nw fun hs => hx (hw x hs)).trans (h.2.2 x hx)⟩
theorem TInv.rd64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)
theorem pda_transport {t z : SvmState} {W : Ptr → Prop} (I : TInv t W z) (cfg au : AccountView)
    (rK : readPubkey z cfg.keyPtr = readPubkey t cfg.keyPtr) (kA : accKey z au = accKey t au) (bump : UInt8)
    (h : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr) bump) t.callerProgramId =
      pubkeyToBytes (accKey t au)) :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z cfg.keyPtr) bump) z.callerProgramId =
      pubkeyToBytes (accKey z au) := by
  rwa [rK, I.1.2.1, kA]
/-- Bits of the closing prefix: receipt wipe, stamp, lamport sweep. -/
def Wclose (rc bd : AccountView) (x : Ptr) : Prop :=
  Sp rc.dataPtr 120 x ∨ Sp (bd + ABI.accLamportsOffset) 8 x ∨ Sp (rc + ABI.accLamportsOffset) 8 x
theorem seq_w32 {p o : UInt64} {v : UInt32} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU32 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU32 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU32 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k
theorem seq_w64 {p o : UInt64} {v : UInt64} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU64 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU64 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU64 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k
theorem seq_setl {a : AccountView} {v : UInt64} {f : Unit → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU64 (a + ABI.accLamportsOffset) v) = .ok () u ∧ P u) :
    ∃ u, (a.setLamports v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU64 (a + ABI.accLamportsOffset) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k
theorem seq_lam {a : AccountView} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f (s.readU64 (a + ABI.accLamportsOffset)) s = .ok () u ∧ P u) :
    ∃ u, (a.lamports >>= f) s = .ok () u ∧ P u :=
  seq_ld rfl k
theorem dp_nat (a : AccountView) (h : a.toNat + 88 < 2 ^ 64) : a.dataPtr.toNat = a.toNat + 88 :=
  u64_add_toNat_noWrap h
theorem dp_add (a : AccountView) (o : UInt64) (h : a.toNat + 88 + o.toNat < 2 ^ 64) :
    (a.dataPtr + o).toNat = a.toNat + 88 + o.toNat := by
  have e := dp_nat a (by omega)
  rw [u64_add_toNat_noWrap (by omega), e]
theorem acc_lam (a : AccountView) (h : a.toNat + 80 < 2 ^ 64) :
    (a + ABI.accLamportsOffset).toNat = a.toNat + 72 :=
  u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h)
/-- Account layout: the nine claim accounts are serialized in order and do not overlap. -/
structure Geo (cfg ep rc bd au qv dt qm tp : AccountView) : Prop where
  o0 : cfg.toNat + 488 ≤ ep.toNat
  o1 : ep.toNat + 200 ≤ rc.toNat
  o2 : rc.toNat + 208 ≤ bd.toNat
  o3 : bd.toNat + 80 ≤ au.toNat
  o4 : au.toNat + 88 ≤ qv.toNat
  o5 : qv.toNat + 253 ≤ dt.toNat
  o6 : dt.toNat + 253 ≤ qm.toNat
  o7 : qm.toNat + 170 ≤ tp.toNat
  hi : STACK_MEM_HI.toNat ≤ cfg.toNat
  nw : tp.toNat + 88 < 2 ^ 64
/-- Accounting and dust-sweep arithmetic inputs for `claimTail`, uniform across zero and positive payouts. -/
structure SweepIn (t : SvmState) (cfg ep : AccountView) (totBids bidAmt payout : UInt64) : Prop where
  bids : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat ≤ totBids.toNat
  claim : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
    (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
  pend : payout.toNat +
    (if 0 < totBids.toNat ∧ (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat =
        totBids.toNat
      then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)
      else 0) ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat
  roll : 0 < totBids.toNat →
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat →
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat)) < 2 ^ 64
/-- Inputs of the paying branch, at the state entering the tail. -/
structure PosIn (t : SvmState) (cfg ep au qv dt qm tp : AccountView) (payout : UInt64) : Prop where
  base : t.cpiBaselineMem = none
  linked : t.linkedCalleeProgs = []
  callerLen : t.callerProgramId.length = 32
  claim : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
    (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
  pend : payout.toNat ≤ (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat
  spl : TransferInputsGeneral t tp qv qm dt au payout (t.readU8 (cfg.dataPtr + RewOff.quoteDecimals))
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr)
    (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) t.callerProgramId = pubkeyToBytes (accKey t au)
  off : ConcreteIsOffCurvePda (accKey t au)
theorem seq_sub {a b : UInt64} {err : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop} (h : b.toNat ≤ a.toNat) (k : ∃ u, f (a - b) s = .ok () u ∧ P u) :
    ∃ u, (checkedSub64 a b err >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a - b ∧ t = s)
    ⟨a - b, s, (checkedSub64_ok_iff a b err (a - b) s s).mpr ⟨h, rfl, u64_sub_toNat_noWrap h, rfl⟩, rfl, rfl⟩
    fun _ _ q => q.1 ▸ q.2 ▸ k
theorem TInv.rd8 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (hd : ∀ x, Sp a 1 x → ¬ W x) : z.readU8 a = t.readU8 a :=
  h.2.2 a (hd a ⟨Nat.le_refl _, by omega⟩)
theorem TInv.rdPk {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 32 ≤ 2 ^ 64) (hd : ∀ x, Sp a 32 x → ¬ W x) : readPubkey z a = readPubkey t a :=
  readPubkey_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)
end Percolator.Verify.AbstractRewardClaimTail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardClaimTail."
