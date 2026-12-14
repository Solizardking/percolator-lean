import Percolator.Verify.TypedRewardClaimExists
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
namespace Percolator.Verify.TypedRewardClaimTail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep Percolator.Verify.TypedRewardClaimExists
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto

theorem _root_.Percolator.Verify.TypedRewardClaimExists.TailMeta.refl (s : SvmState) :
    TailMeta s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem _root_.Percolator.Verify.TypedRewardClaimExists.TailMeta.trans {s t u : SvmState}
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
    have h0 : nw = 0 := UInt64.toNat_inj.mp (hn.trans rfl)
    subst h0
    refine ⟨s, ?_, TailMeta.refl s, rfl⟩
    rw [CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro off nw s hn
    have hne : (nw == 0) = false := beq_eq_false_iff_ne.mpr fun h => Nat.noConfusion (h ▸ hn)
    have hSub : (nw - 1).toNat = k := by
      have : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap (by omega), this, hn]
      omega
    obtain ⟨t, run, mt, sp⟩ := ih (off + 8) (nw - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨t, ?_, (tailMeta_w64 s _ _).trans mt, sp⟩
    rw [CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact run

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
    splBalance t qv = splBalance s qv ∧ splBalance t dt = splBalance s dt := by
  exact SplTransport.acct_reads aT aV aM aD aA iT iV iM iD iA

/-- Transport the SPL transfer contract across a state that kept the five account windows and the
CPI metadata, with no baseline snapshot and no linked callee. -/
theorem transfer_transport {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au amt dec) (M : TailMeta s t)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec := by
  exact SplTransport.transfer_transport I M hBase hLinked aT aV aM aD aA

/-- Byte span `[a, a + n)` as a `Nat` predicate. -/
def Sp (a : Ptr) (n : Nat) (x : Ptr) : Prop := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

/-- Two account windows of sizes `m`, `n` do not overlap. -/
def Apart (a b : UInt64) (m n : Nat) : Prop := a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-- `z` is `t` with metadata kept, stack pointer kept, memory changed only inside `W`. -/
def TInv (t : SvmState) (W : Ptr → Prop) (z : SvmState) : Prop :=
  TailMeta t z ∧ z.stackSp = t.stackSp ∧ ∀ x, ¬ W x → z.mem x = t.mem x

theorem TInv.refl (t : SvmState) (W : Ptr → Prop) : TInv t W t :=
  ⟨TailMeta.refl t, rfl, fun _ _ => rfl⟩

theorem TInv.mono {t z : SvmState} {W V : Ptr → Prop} (h : TInv t W z) (sub : ∀ x, W x → V x) :
    TInv t V z := ⟨h.1, h.2.1, fun x hx => h.2.2 x fun hw => hx (sub x hw)⟩

theorem TInv.logs {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (l : List String) :
    TInv t W { z with logs := l } := ⟨h.1, h.2.1, h.2.2⟩

theorem TInv.w64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (hw : ∀ x, Sp a 8 x → W x) : TInv t W (z.writeU64 a v) := by
  refine ⟨h.1.trans (tailMeta_w64 z a v), h.2.1, fun x hx => ?_⟩
  refine (CPI.mem_writeU64_outside_nat z a x v nw ?_).trans (h.2.2 x hx)
  by_cases hs : Sp a 8 x
  · exact absurd (hw x hs) hx
  · unfold Sp at hs
    omega

theorem TInv.w32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64) (v : UInt32)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hw : ∀ x, Sp a 4 x → W x) : TInv t W (z.writeU32 a v) :=
  ⟨h.1.trans (tailMeta_w32 z a v), h.2.1, fun x hx =>
    (mem_writeU32_outside z a x v nw fun hs => hx (hw x ⟨hs.1, by
      have : (4 : UInt64).toNat = 4 := rfl
      have := hs.2
      omega⟩)).trans (h.2.2 x hx)⟩

theorem TInv.rd64 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)

theorem pda_transport {t z : SvmState} {W : Ptr → Prop} (I : TInv t W z) (cfg au : AccountView)
    (rK : readPubkey z cfg.keyPtr = readPubkey t cfg.keyPtr) (kA : accKey z au = accKey t au) (bump : UInt8)
    (h : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr) bump) t.callerProgramId =
      pubkeyToBytes (accKey t au)) :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z cfg.keyPtr) bump) z.callerProgramId =
      pubkeyToBytes (accKey z au) := by
  rw [rK, I.1.2.1, kA]
  exact h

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

theorem dp_add (a : AccountView) (o : UInt64) (h : a.toNat + 88 + o.toNat < 2 ^ 64) :
    (a.dataPtr + o).toNat = a.toNat + 88 + o.toNat := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have e : a.dataPtr.toNat = a.toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  rw [u64_add_toNat_noWrap (by omega), e]

theorem dp_nat (a : AccountView) (h : a.toNat + 88 < 2 ^ 64) : a.dataPtr.toNat = a.toNat + 88 := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold AccountView.dataPtr
  rw [u64_add_toNat_noWrap (by omega), h88]

theorem acc_lam (a : AccountView) (h : a.toNat + 80 < 2 ^ 64) :
    (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  rw [u64_add_toNat_noWrap (by omega), h72]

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

/-- Post-conditions of a successful tail, for every payout: the receipt is permanently closed, its rent
moves to the bidder, `claimedBids` advances by `bidAmt`, the 3-bucket sum `pendingClaims + rolloverQuote`
conserves `payout` exactly, final receipt closure sweeps any rounding dust from `pendingClaims` into
`rolloverQuote` and sets `claimedQuote = quotePaid`, and SPL balances debit/credit `payout`. -/
def TailPost (cfg ep rc bd qv dt : AccountView) (t u : SvmState)
    (totBids bidAmt payout : UInt64) : Prop :=
  let isFinal := 0 < totBids.toNat ∧
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
  let dustNat := if isFinal then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
    ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat) else 0
  u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
  u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (bd + ABI.accLamportsOffset) =
    t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) =
    t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt ∧
  (u.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
    (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat + dustNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + payout.toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - (payout.toNat + dustNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat ∧
  (isFinal → u.readU64 (ep.dataPtr + EpochOff.claimedQuote) =
    t.readU64 (ep.dataPtr + EpochOff.quotePaid)) ∧
  (0 < payout.toNat → splBalance u qv = splBalance t qv - payout ∧
    splBalance u dt = splBalance t dt + payout) ∧
  (payout = 0 → splBalance u qv = splBalance t qv ∧ splBalance u dt = splBalance t dt) ∧
  readPubkey u bd.keyPtr = readPubkey t bd.keyPtr

/-- Appending log lines does not disturb any tail post-condition. -/
theorem TailPost.logs {cfg ep rc bd qv dt : AccountView} {t z : SvmState} {tb ba p : UInt64}
    (l : List String) (h : TailPost cfg ep rc bd qv dt t z tb ba p) :
    TailPost cfg ep rc bd qv dt t { z with logs := l } tb ba p := h

private theorem w64_rd64_ne (z : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (z.writeU64 a v).readU64 b = z.readU64 b :=
  readU64_writeU64_disjoint_span z a b v ha hb (by
    have : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint
    omega)

private theorem w64_rd32_ne (z : SvmState) (a b : UInt64) (v : UInt64)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) :
    (z.writeU64 a v).readU32 b = z.readU32 b :=
  readU32_eq_of_mem_agree hb fun x hx => CPI.mem_writeU64_outside_nat z a x v ha (by
    have : (4 : UInt64).toNat = 4 := rfl
    unfold inSpanNat at hx
    omega)

/-- The closing prefix leaves the receipt closed, empties its lamports, and credits the bidder. -/
theorem close_facts (z : SvmState) (rc bd : AccountView) (X : UInt64) (o2 : rc.toNat + 208 ≤ bd.toNat)
    (nw : bd.toNat + 88 < 2 ^ 64) :
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU64 (rc + ABI.accLamportsOffset) = 0 ∧
    (((z.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset) X).writeU64
      (rc + ABI.accLamportsOffset) 0).readU64 (bd + ABI.accLamportsOffset) = X := by
  have lR := acc_lam rc (by omega)
  have lB := acc_lam bd (by omega)
  have mg : BidOff.magic.toNat = 0 := rfl
  have dpm := dp_add rc BidOff.magic (by omega)
  refine ⟨?_, readU64_writeU64_same' _ _ _, ?_⟩
  · rw [w64_rd32_ne _ _ _ _ (by omega) (by omega) (by omega),
      w64_rd32_ne _ _ _ _ (by omega) (by omega) (by omega)]
    exact readU32_writeU32_same _ _ _
  · rw [w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _

theorem TInv.rd32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hd : ∀ x, Sp a 4 x → ¬ W x) : z.readU32 a = t.readU32 a :=
  readU32_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x ⟨hx.1, by
    have : (4 : UInt64).toNat = 4 := rfl
    have := hx.2
    omega⟩)

theorem TInv.trans {s t u : SvmState} {W : Ptr → Prop} (a : TInv s W t) (b : TInv t W u) :
    TInv s W u :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, fun x hx => (b.2.2 x hx).trans (a.2.2 x hx)⟩

/-- All memory regions possibly modified by `claimTail` before the SPL CPI. -/
def Wepoch (cfg ep rc bd : AccountView) (x : Ptr) : Prop :=
  Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x ∨
    Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
    Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x

private theorem tinv_w64_ext {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) : TInv t (fun x => W x ∨ Sp a 8 x) (z.writeU64 a v) :=
  (h.mono fun _ => Or.inl).w64 a v nw fun _ => Or.inr

private theorem sp_disj {a b : UInt64} {m n : Nat}
    (h : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    ∀ x, Sp b n x → ¬ Sp a m x := fun _ hb ha => by
  unfold Sp at ha hb
  omega

private theorem ce_ptrs {cfg ep : AccountView} (o0 : cfg.toNat + 488 ≤ ep.toNat)
    (_hi : STACK_MEM_HI.toNat ≤ cfg.toNat) (nw : ep.toNat + 200 < 2 ^ 64) :
    (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 160 ∧
    (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 184 ∧
    (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 192 ∧
    (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 456 ∧
    (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 464 := by
  have cP : EpochOff.quotePaid.toNat = 72 := rfl
  have cE : EpochOff.claimedQuote.toNat = 96 := rfl
  have cB : EpochOff.claimedBids.toNat = 104 := rfl
  have cR : RewOff.rolloverQuote.toNat = 368 := rfl
  have cC : RewOff.pendingClaims.toNat = 376 := rfl
  exact ⟨dp_add ep _ (by omega), dp_add ep _ (by omega), dp_add ep _ (by omega),
    dp_add cfg _ (by omega), dp_add cfg _ (by omega)⟩

private theorem claimTail_acct_ok (cfg ep : AccountView) (payout : UInt64) (z : SvmState)
    (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : payout.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hK : ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
        Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x) z' →
      (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat →
      (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - payout.toNat →
      ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if payout > 0 then do
        let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
        let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
          Err.arithmeticOverflow
        let __r ← storeU64 cfg.dataPtr RewOff.pendingClaims newPend
        K __r
      else K ()) z = .ok () u ∧ P u := by
  obtain ⟨hP, hE, _, _, hC⟩ := ce_ptrs o0 hi nw
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have pl := (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat_lt
    have nwCl : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat < 2 ^ 64 :=
      by omega
    refine seq_ld rfl (seq_add nwCl (seq_ld rfl (seq_req (by
      have h1 := u64_add_toNat_noWrap nwCl
      simp only [decide_eq_true_eq]
      exact UInt64.le_iff_toNat_le.mpr (by omega)) (seq_w64 ?_))))
    have I1 := (TInv.refl z _).w64 (ep.dataPtr + EpochOff.claimedQuote)
      (z.readU64 (ep.dataPtr + EpochOff.claimedQuote) + payout) (by omega) fun _ h => h
    have rC := I1.rd64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) fun x hx => by
      unfold Sp at hx ⊢
      omega
    refine seq_ld rfl ?_
    rw [rC]
    refine seq_sub hPd (seq_w64 (hK _ (tinv_w64_ext I1 (cfg.dataPtr + RewOff.pendingClaims) _ (by omega))
      ?_ ?_))
    · rw [w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap nwCl]
    · rw [readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPd]
  · have p0 : payout.toNat = 0 := by
      have : ¬ 0 < payout.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right hc]
    exact hK z (TInv.refl z _) (by omega) (by omega)

private theorem claimTail_sweep_ok (cfg ep : AccountView) (totBids newClaimedBids : UInt64)
    (z : SvmState) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (o0 : cfg.toNat + 488 ≤ ep.toNat) (hi : STACK_MEM_HI.toNat ≤ cfg.toNat)
    (nw : ep.toNat + 200 < 2 ^ 64)
    (hLe : (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hPd : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat ≤
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRl : 0 < totBids.toNat → newClaimedBids = totBids →
      (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        ((z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) < 2 ^ 64)
    (hK : let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
      let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
      ∀ z', TInv z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
          Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
          Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x) z' →
        (z'.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - dustNat →
        (z'.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
          (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat →
        ∃ u, K () z' = .ok () u ∧ P u) :
    ∃ u, (if totBids > 0 && newClaimedBids == totBids then do
        let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then do
          let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
            Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
          storeU64 cfg.dataPtr RewOff.pendingClaims newPend
          storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
          let __r ← storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
          K __r
        else K ()
      else K ()) z = .ok () u ∧ P u := by
  let isFinal := 0 < totBids.toNat ∧ newClaimedBids = totBids
  let dustNat := if isFinal then (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
    (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
  obtain ⟨hP, hE, _, hR, hC⟩ := ce_ptrs o0 hi nw
  have hNil (hz : dustNat = 0) : ∃ u, K () z = .ok () u ∧ P u := by
    change (if 0 < totBids.toNat ∧ newClaimedBids = totBids then
      (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0) = 0 at hz
    refine hK z (TInv.refl z _) ?_ ?_ ?_
    · rw [hz]
      omega
    · rw [hz]
      omega
    · rw [hz]
      omega
  by_cases hf : (totBids > 0 && newClaimedBids == totBids) = true
  · obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp hf
    have htb : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
    have hcb : newClaimedBids = totBids := beq_iff_eq.mp he
    have hdust : dustNat = (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat := ite_eq_left ⟨htb, hcb⟩
    rw [ite_eq_left hf]
    refine seq_ld rfl (seq_ld rfl (seq_sub hLe ?_))
    let dust := z.readU64 (ep.dataPtr + EpochOff.quotePaid) -
      z.readU64 (ep.dataPtr + EpochOff.claimedQuote)
    have hdVal : dust.toNat = dustNat := hdust ▸ u64_sub_toNat_noWrap hLe
    have hPdD : dust.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat :=
      hdVal ▸ hdust ▸ hPd htb hcb
    have hRlD : (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dust.toNat < 2 ^ 64 :=
      hdVal ▸ hdust ▸ hRl htb hcb
    by_cases hdp : dust > 0
    · rw [ite_eq_left hdp]
      refine seq_ld rfl (seq_sub hPdD (seq_ld rfl (seq_add hRlD (seq_w64 (seq_w64 (seq_w64 ?_))))))
      have I1 := (TInv.refl z _).w64 (cfg.dataPtr + RewOff.pendingClaims)
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - dust) (by omega) fun _ h => h
      have I3 := ((tinv_w64_ext I1 (cfg.dataPtr + RewOff.rolloverQuote)
        (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + dust) (by omega)).mono
        fun _ => Or.inr).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)) (by omega) fun _ => Or.inl
      refine hK _ I3 ?_ ?_ ?_
      · rw [readU64_writeU64_same' _ _ _, ite_eq_left ⟨htb, hcb⟩]
        omega
      · rw [w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega),
          w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega),
          readU64_writeU64_same' _ _ _, u64_sub_toNat_noWrap hPdD, hdVal]
      · rw [w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega),
          readU64_writeU64_same' _ _ _, u64_add_toNat_noWrap hRlD, hdVal]
    · rw [ite_eq_right hdp]
      have dz : dust.toNat = 0 := by
        have : ¬ 0 < dust.toNat := fun h => hdp (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      exact hNil (hdVal.symm.trans dz)
  · rw [ite_eq_right hf]
    exact hNil (ite_eq_right fun ⟨htb, hcb⟩ =>
      hf (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr htb), beq_iff_eq.mpr hcb⟩))

private theorem nat_3bucket_conserve (pend roll pay dust : Nat) (h : pay + dust ≤ pend) :
    pend - (pay + dust) + (roll + dust) + pay = pend + roll := by omega

private theorem nat_final_claimed (cl pay paid : Nat) (h : cl + pay ≤ paid) :
    cl + pay + (paid - (cl + pay)) = paid := by omega

private theorem key_nat (a : AccountView) (h : a.toNat + 40 < 2 ^ 64) :
    a.keyPtr.toNat = a.toNat + 8 := by
  have : ABI.accKeyOffset.toNat = 8 := rfl
  unfold AccountView.keyPtr
  rw [u64_add_toNat_noWrap (by omega), this]

private structure GeoPtrs (cfg ep rc bd au qv dt qm tp : AccountView) : Prop where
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
  rcLam : (rc + ABI.accLamportsOffset).toNat = rc.toNat + 72
  bdLam : (bd + ABI.accLamportsOffset).toNat = bd.toNat + 72
  rcDp : rc.dataPtr.toNat = rc.toNat + 88
  rcMag : (rc.dataPtr + BidOff.magic).toNat = rc.toNat + 88
  rcAmt : (rc.dataPtr + BidOff.amount).toNat = rc.toNat + 200
  epTot : (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 152
  epPaid : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 160
  epClQ : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 184
  epClB : (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 192
  cfgBump : (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 92
  cfgDec : (cfg.dataPtr + RewOff.quoteDecimals).toNat = cfg.toNat + 94
  cfgRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 456
  cfgPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 464
  cfgKey : cfg.keyPtr.toNat = cfg.toNat + 8
  bdKey : bd.keyPtr.toNat = bd.toNat + 8
  auKey : au.keyPtr.toNat = au.toNat + 8
  qvBal : (qv.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = qv.toNat + 152
  dtBal : (dt.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = dt.toNat + 152

private theorem geo_ptrs {cfg ep rc bd au qv dt qm tp : AccountView}
    (G : Geo cfg ep rc bd au qv dt qm tp) : GeoPtrs cfg ep rc bd au qv dt qm tp := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  have c0 : BidOff.magic.toNat = 0 := rfl
  have c1 : BidOff.amount.toNat = 112 := rfl
  have c2 : EpochOff.totalBids.toNat = 64 := rfl
  have c3 : EpochOff.quotePaid.toNat = 72 := rfl
  have c4 : EpochOff.claimedQuote.toNat = 96 := rfl
  have c5 : EpochOff.claimedBids.toNat = 104 := rfl
  have c6 : RewOff.pdaBump.toNat = 4 := rfl
  have c7 : RewOff.quoteDecimals.toNat = 6 := rfl
  have c8 : RewOff.rolloverQuote.toNat = 368 := rfl
  have c9 : RewOff.pendingClaims.toNat = 376 := rfl
  have cA : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, acc_lam rc (by omega), acc_lam bd (by omega),
    dp_nat rc (by omega), dp_add rc _ (by omega), dp_add rc _ (by omega),
    dp_add ep _ (by omega), dp_add ep _ (by omega), dp_add ep _ (by omega), dp_add ep _ (by omega),
    dp_add cfg _ (by omega), dp_add cfg _ (by omega), dp_add cfg _ (by omega), dp_add cfg _ (by omega),
    key_nat cfg (by omega), key_nat bd (by omega), key_nat au (by omega),
    dp_add qv _ (by omega), dp_add dt _ (by omega)⟩

private theorem wepoch_disj {cfg ep rc bd au qv dt qm tp : AccountView}
    (gp : GeoPtrs cfg ep rc bd au qv dt qm tp) {a : UInt64} {n : Nat}
    (h : a.toNat + n ≤ cfg.toNat + 456 ∨
      (cfg.toNat + 472 ≤ a.toNat ∧ a.toNat + n ≤ ep.toNat + 184) ∨
      (ep.toNat + 200 ≤ a.toNat ∧ a.toNat + n ≤ rc.toNat + 72) ∨
      (rc.toNat + 208 ≤ a.toNat ∧ a.toNat + n ≤ bd.toNat + 72) ∨
      bd.toNat + 80 ≤ a.toNat) :
    ∀ x, Sp a n x → ¬ Wepoch cfg ep rc bd x := by
  obtain ⟨o0, o1, o2, o3, _, _, _, _, hi, _, rcLam, bdLam, rcDp, _, _, _, _, epClQ, epClB,
    _, _, cfgRoll, cfgPend, _, _, _, _, _⟩ := gp
  intro x hx hw
  simp only [Wepoch, Wclose, Sp] at hx hw
  omega

private theorem tailPost_of_prefix {cfg ep rc bd au qv dt qm tp : AccountView}
    (gp : GeoPtrs cfg ep rc bd au qv dt qm tp) {t zS t2 : SvmState} {tb ba p : UInt64}
    (sw : SweepIn t cfg ep tb ba p) (dustNat : Nat)
    (hDust : dustNat = if 0 < tb.toNat ∧ (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + ba.toNat = tb.toNat
      then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + p.toNat) else 0)
    (hMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ transferBalanceWrites qv dt x → t2.mem x = zS.mem x)
    (hMg : zS.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED)
    (hRcL : zS.readU64 (rc + ABI.accLamportsOffset) = 0)
    (hBdL : zS.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset))
    (hBids : zS.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + ba)
    (hClNat : (zS.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + p.toNat + dustNat)
    (hPdNat : (zS.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - (p.toNat + dustNat))
    (hRlNat : (zS.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat)
    (hBkp : readPubkey zS bd.keyPtr = readPubkey t bd.keyPtr)
    (hPos : 0 < p.toNat → splBalance t2 qv = splBalance t qv - p ∧
      splBalance t2 dt = splBalance t dt + p)
    (hZero : p = 0 → splBalance t2 qv = splBalance t qv ∧ splBalance t2 dt = splBalance t dt) :
    TailPost cfg ep rc bd qv dt t t2 tb ba p := by
  obtain ⟨_, _, _, _, o4, _, _, _, hi, nw, rcLam, bdLam, _, rcMag, _, _, _, epClQ, epClB,
    _, _, cfgRoll, cfgPend, _, bdKey, _, _, _⟩ := gp
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hq64 := dp_add qv 64 (by omega)
  have dt64 := dp_add dt 64 (by omega)
  have ag (a : UInt64) (w : Nat) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (hup : a.toNat + w ≤ qv.toNat) :
      ∀ x : Ptr, inSpanNat a w x → t2.mem x = zS.mem x := fun x hx =>
    hMem x (Nat.le_trans hlo hx.1) fun hw => by
      simp only [transferBalanceWrites, inSpan, h8] at hw
      unfold inSpanNat at hx
      omega
  have e64 (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (hup : a.toNat + 8 ≤ qv.toNat) :
      t2.readU64 a = zS.readU64 a :=
    readU64_eq_of_mem_agree (by omega) (ag a 8 hlo hup)
  have eCl := e64 (ep.dataPtr + EpochOff.claimedQuote) (by omega) (by omega)
  have ePd := e64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) (by omega)
  have eRl := e64 (cfg.dataPtr + RewOff.rolloverQuote) (by omega) (by omega)
  refine ⟨(readU32_eq_of_mem_agree (by omega) (ag _ 4 (by omega) (by omega))).trans hMg,
    (e64 _ (by omega) (by omega)).trans hRcL, (e64 _ (by omega) (by omega)).trans hBdL,
    (e64 _ (by omega) (by omega)).trans hBids,
    hDust ▸ (congrArg UInt64.toNat eCl).trans hClNat, ?_,
    hDust ▸ (congrArg UInt64.toNat ePd).trans hPdNat,
    hDust ▸ (congrArg UInt64.toNat eRl).trans hRlNat, ?_,
    hPos, hZero, (readPubkey_eq_of_mem_agree (by omega) (ag _ 32 (by omega) (by omega))).trans hBkp⟩
  · rw [ePd, eRl, hPdNat, hRlNat]
    exact nat_3bucket_conserve _ _ _ _ (hDust ▸ sw.pend)
  · intro hfin
    apply UInt64.toNat_inj.mp
    change (t2.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
    rw [eCl, hClNat, hDust, ite_eq_left hfin]
    exact nat_final_claimed _ _ _ sw.claim

/-- Memory footprint of `claimTail` including stack, receipt/accounting writes, and token balances. -/
def WclaimMem (cfg ep rc bd qv dt : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Wepoch cfg ep rc bd x ∨ transferBalanceWrites qv dt x

theorem claimTail_succeeds_mem (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout ∧
      (∀ x, ¬ WclaimMem cfg ep rc bd qv dt x → u.mem x = t.mem x) := by
  have gp := geo_ptrs G
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, lR, lB, dpR, dpm, _, _, hP, hE, hCB,
    hB, hQ, hR, hC, hK, hKb, hKa, dq, dd⟩ := gp
  have hw : (BidOff.size >>> 3).toNat * 8 = 120 := rfl
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  unfold claimTail
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  obtain ⟨z, run, mt, sp⟩ := zeroWords_total rc.dataPtr (BidOff.size >>> 3).toNat 0 (BidOff.size >>> 3) t rfl
  obtain ⟨-, -, frame⟩ := CPI.zeroWords_exact rc.dataPtr 0 (BidOff.size >>> 3) t z (by omega) run
  have I0 : TInv t (Sp rc.dataPtr 120) z := ⟨mt, sp, fun x hx => frame x (by
    unfold Sp at hx
    omega)⟩
  refine seq_u ⟨z, run, I0⟩ fun zc I0 => seq_w32 ?_
  have I1 := I0.w32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED (by omega) (fun x hx => by
    unfold Sp at hx ⊢
    omega)
  refine seq_lam ?_
  rw [I1.rd64 (rc + ABI.accLamportsOffset) (by omega) (sp_disj (by omega))]
  refine seq_lam ?_
  rw [I1.rd64 (bd + ABI.accLamportsOffset) (by omega) (sp_disj (by omega))]
  refine seq_add hLam ?_
  refine seq_setl ?_
  refine seq_setl ?_
  have I3 : TInv t (Wclose rc bd) _ :=
    ((I1.mono fun _ => Or.inl).w64 (bd + ABI.accLamportsOffset)
      (t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset)) (by omega)
      fun _ h => Or.inr (Or.inl h)).w64 (rc + ABI.accLamportsOffset) 0 (by omega)
      fun _ h => Or.inr (Or.inr h)
  have eCB := I3.rd64 (ep.dataPtr + EpochOff.claimedBids) (by omega) (fun x hx => by
    simp only [Wclose, Sp] at hx ⊢
    omega)
  refine seq_ld rfl ?_
  rw [eCB]
  have tbLt := totBids.toNat_lt
  have hBidsNW : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt sw.bids tbLt
  refine seq_add hBidsNW (seq_req (by
    have h1 := u64_add_toNat_noWrap hBidsNW
    have hb := sw.bids
    simp only [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by omega)) (seq_w64 ?_))
  let zCB :=
    (((zc.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED).writeU64 (bd + ABI.accLamportsOffset)
      (t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset))).writeU64
      (rc + ABI.accLamportsOffset) 0).writeU64 (ep.dataPtr + EpochOff.claimedBids)
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt)
  have I_CB : TInv t (fun x => Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x) zCB :=
    tinv_w64_ext I3 (ep.dataPtr + EpochOff.claimedBids) _ (by omega)
  have agCB {a : UInt64} (hm : a.toNat + 8 ≤ ep.toNat + 88 + 104) : zCB.readU64 a = t.readU64 a :=
    I_CB.rd64 a (by omega) fun x hx => by
      rintro (hw | hcb)
      · simp only [Wclose, Sp] at hx hw
        omega
      · unfold Sp at hx hcb
        omega
  have zCB_cl := agCB (a := ep.dataPtr + EpochOff.claimedQuote) (by omega)
  have zCB_qp := agCB (a := ep.dataPtr + EpochOff.quotePaid) (by omega)
  have zCB_pd := agCB (a := cfg.dataPtr + RewOff.pendingClaims) (by omega)
  have zCB_rl := agCB (a := cfg.dataPtr + RewOff.rolloverQuote) (by omega)
  refine claimTail_acct_ok cfg ep payout zCB _ _ o0 hi (by omega)
    (by
      rw [zCB_cl, zCB_qp]
      exact sw.claim)
    (by
      rw [zCB_pd]
      exact Nat.le_trans (Nat.le_add_right _ _) sw.pend)
    fun zA IA clA pdA => ?_
  have IA_full : TInv t (Wepoch cfg ep rc bd) zA :=
    (I_CB.mono fun _ h => h.elim Or.inl (fun c => Or.inr (Or.inl c))).trans
      (IA.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
        (fun p => Or.inr (Or.inr (Or.inr (Or.inl p)))))
  have zA_qp : zA.readU64 (ep.dataPtr + EpochOff.quotePaid) =
      t.readU64 (ep.dataPtr + EpochOff.quotePaid) :=
    (IA.rd64 _ (by omega) fun x hx => by
      unfold Sp at hx ⊢
      omega).trans zCB_qp
  have zA_rl : zA.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) :=
    (IA.rd64 _ (by omega) fun x hx => by
      unfold Sp at hx ⊢
      omega).trans zCB_rl
  have hFinEq : (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids) ↔
      ((t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat) := by
    rw [← UInt64.toNat_inj, u64_add_toNat_noWrap hBidsNW]
  refine claimTail_sweep_ok cfg ep totBids
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) zA _ _ o0 hi (by omega)
    (by
      rw [zA_qp, clA, zCB_cl]
      exact sw.claim)
    (fun htb hcb => by
      have hpd' := sw.pend
      rw [ite_eq_left ⟨htb, hFinEq.mp hcb⟩] at hpd'
      rw [zA_qp, clA, pdA, zCB_cl, zCB_pd]
      omega)
    (fun htb hcb => by
      rw [zA_rl, zA_qp, clA, zCB_cl]
      exact sw.roll htb (hFinEq.mp hcb))
    fun zS IS clS pdS rlS => ?_
  have IS_full : TInv t (Wepoch cfg ep rc bd) zS :=
    IA_full.trans (IS.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
      (fun h' => h'.elim (fun p => Or.inr (Or.inr (Or.inr (Or.inl p))))
        (fun r => Or.inr (Or.inr (Or.inr (Or.inr r))))))
  obtain ⟨m3, r3, b3⟩ := close_facts zc rc bd (t.readU64 (bd + ABI.accLamportsOffset) +
    t.readU64 (rc + ABI.accLamportsOffset)) o2 (by omega)
  have IA_IS := (IA.mono fun _ h => h.elim Or.inl (fun p => Or.inr (Or.inl p))).trans IS
  have skipCB64 (a : UInt64) (hLo : ep.toNat + 192 ≤ a.toNat) (hNW : a.toNat + 8 ≤ 2 ^ 64) :
      zS.readU64 a = zCB.readU64 a :=
    IA_IS.rd64 a hNW fun x hx => by
      unfold Sp at hx ⊢
      omega
  have zS_magic : zS.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED :=
    (IA_IS.rd32 _ (by omega) fun x hx => by
      unfold Sp at hx ⊢
      omega).trans
      ((readU32_eq_of_mem_agree (by omega) fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ (by omega)
        (by
          unfold inSpanNat at hx
          omega)).trans m3)
  have zS_rcLam : zS.readU64 (rc + ABI.accLamportsOffset) = 0 :=
    (skipCB64 _ (by omega) (by omega)).trans
      ((w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega)).trans r3)
  have zS_bdLam : zS.readU64 (bd + ABI.accLamportsOffset) =
      t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset) :=
    (skipCB64 _ (by omega) (by omega)).trans
      ((w64_rd64_ne _ _ _ _ (by omega) (by omega) (by omega)).trans b3)
  have zS_bids : zS.readU64 (ep.dataPtr + EpochOff.claimedBids) =
      t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt :=
    (skipCB64 _ (by omega) (by omega)).trans (readU64_writeU64_same' _ _ _)
  let dustNat := if 0 < totBids.toNat ∧
      (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat
    then (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
      ((t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat) else 0
  have zS_clNat : (zS.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat + payout.toNat + dustNat := by
    rw [clS, zA_qp, clA, zCB_cl]
    simp only [hFinEq, dustNat]
  have zS_pdNat : (zS.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat - (payout.toNat + dustNat) := by
    rw [pdS, zA_qp, clA, pdA, zCB_cl, zCB_pd]
    simp only [hFinEq]
    omega
  have zS_rlNat : (zS.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dustNat := by
    rw [rlS, zA_rl, zA_qp, clA, zCB_cl]
    simp only [hFinEq, dustNat]
  have gp' := geo_ptrs G
  have zS_bkp := IS_full.rdPk bd.keyPtr (by omega) (wepoch_disj gp' (by omega))
  have zS_qv : splBalance zS qv = splBalance t qv :=
    IS_full.rd64 _ (by omega) (wepoch_disj gp' (by omega))
  have zS_dt : splBalance zS dt = splBalance t dt :=
    IS_full.rd64 _ (by omega) (wepoch_disj gp' (by omega))
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have hpos : 0 < payout.toNat := UInt64.lt_iff_toNat_lt.mp hc
    have R := hp hpos
    refine seq_ld rfl ?_
    rw [IS_full.rd8 (cfg.dataPtr + RewOff.quoteDecimals) (wepoch_disj gp' (by omega))]
    refine seq_ld rfl ?_
    rw [IS_full.rd8 (cfg.dataPtr + RewOff.pdaBump) (wepoch_disj gp' (by omega))]
    have memS {a sz : UInt64} (h : au.toNat ≤ a.toNat) : memEqRange zS.mem t.mem a sz :=
      fun x hx => IS_full.2.2 x (wepoch_disj gp' (a := x) (n := 1) (Or.inr (Or.inr (Or.inr (Or.inr (by
        have := hx.1
        omega))))) x ⟨Nat.le_refl _, Nat.lt_add_one _⟩)
    obtain ⟨_, _, _, _, kA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bV, bD⟩ :=
      acct_reads (memS (a := tp) (by omega)) (memS (a := qv) (by omega)) (memS (a := qm) (by omega))
        (memS (a := dt) (by omega)) (memS (a := au) (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have spl := transfer_transport R.spl IS_full.1 R.base R.linked (memS (by omega))
      (memS (by omega)) (memS (by omega)) (memS (by omega)) (memS (by omega))
    have rK := IS_full.rdPk cfg.keyPtr (by omega) (wepoch_disj gp' (by omega))
    obtain ⟨t1, run1, post⟩ := tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr) spl
      ⟨IS_full.2.1 ▸ (room hpos).1, IS_full.2.1 ▸ (room hpos).2⟩ ⟨by omega, by omega⟩
      (IS_full.1.2.1 ▸ R.callerLen) (pda_transport IS_full cfg au rK kA _ R.pda) (kA ▸ R.off)
    refine seq_u ⟨t1, run1, post⟩ fun t2 post => seq_ld rfl ⟨_, rfl, ?_, ?_⟩
    · apply TailPost.logs
      exact tailPost_of_prefix gp' sw dustNat rfl (fun x hx hnw => post.memory x fun h =>
          h.elim (fun hl => absurd hx (by omega)) hnw)
        zS_magic zS_rcLam zS_bdLam zS_bids zS_clNat zS_pdNat zS_rlNat zS_bkp
        (fun _ => ⟨by
          show splBalance t2 qv = _
          rw [post.sourceBalance, bV],
          by
          show splBalance t2 dt = _
          rw [post.destBalance, bD]⟩)
        (fun hz => absurd hpos (hz ▸ fun h => absurd h (by decide)))
    · exact fun x hx => (post.memory x fun hw => hx (hw.elim Or.inl (fun h => Or.inr (Or.inr h)))).trans
        (IS_full.2.2 x fun hw => hx (Or.inr (Or.inl hw)))
  · simp only [hc, ↓reduceIte]
    refine seq_ld rfl ⟨_, rfl, ?_, fun x hx => IS_full.2.2 x (fun hw => hx (Or.inr (Or.inl hw)))⟩
    apply TailPost.logs
    exact tailPost_of_prefix gp' sw dustNat rfl (fun _ _ _ => rfl)
      zS_magic zS_rcLam zS_bdLam zS_bids zS_clNat zS_pdNat zS_rlNat zS_bkp
      (fun h => absurd ((UInt64.lt_iff_toNat_lt.mpr (by
        change (0 : UInt64).toNat < payout.toNat
        exact h) : (0 : UInt64) < payout)) hc)
      (fun _ => ⟨zS_qv, zS_dt⟩)

theorem claimTail_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout := by
  obtain ⟨u, hrun, hpost, _⟩ := claimTail_succeeds_mem cfg ep rc bd au qv dt qm tp epId totBids bidAmt
    payout t G hLam sw room hp
  exact ⟨u, hrun, hpost⟩

/-- A payout of zero needs no SPL transfer, and leaves SPL balances untouched while closing the
    receipt and sweeping any final-receipt rounding dust. -/
theorem claimTail_zero_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt 0) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt 0 t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt 0 :=
  claimTail_succeeds cfg ep rc bd au qv dt qm tp epId totBids bidAmt 0 t G hLam sw
    (fun h => absurd h (by decide)) fun h => absurd h (by decide)

/-- A positive payout executes the PDA-signed SPL transfer, debiting the vault. -/
theorem claimTail_pos_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout) (room : StackRoom t 449)
    (R : PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout :=
  claimTail_succeeds cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t G hLam sw
    (fun _ => room) fun _ => R

theorem stride_big {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) {k : Nat} (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false) : 10336 ≤ (accs[k]'hk).stride.toNat := by
  have hs := valid.slotsValid k hk
  unfold ValidAccSlot at hs
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at hs
  have hb := accStride_bounds (accs[k]'hk).dataLen hs.2.2.2.2.2.2.2.2
  have e : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, nd]
  rw [e]
  have h10 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-- Nine non-duplicate serialized slots are laid out in order, so the claim geometry holds. -/
theorem geo_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (nd : ∀ k, (hk : k < accs.length) → k < 9 → (accs[k]'hk).isDup = false) :
    Geo (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
      (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 4) (accPtr ACC_MEM_LO accs 5)
      (accPtr ACC_MEM_LO accs 6) (accPtr ACC_MEM_LO accs 7) (accPtr ACC_MEM_LO accs 8) := by
  have step (k : Nat) (hk : k < 8) :
      (accPtr ACC_MEM_LO accs k).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs (k + 1)).toNat := by
    have hl : k < accs.length := by omega
    have a := valid.accPtr_toNat (Nat.le_of_lt hl)
    have b := valid.accPtr_toNat (show k + 1 ≤ accs.length by omega)
    have c := accOffsetNat_succ hl
    have d := stride_big valid hl (nd k hl (by omega))
    omega
  have s0 : (accPtr ACC_MEM_LO accs 0).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 1).toNat :=
    step 0 (by omega)
  have s1 : (accPtr ACC_MEM_LO accs 1).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 2).toNat :=
    step 1 (by omega)
  have s2 : (accPtr ACC_MEM_LO accs 2).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 3).toNat :=
    step 2 (by omega)
  have s3 : (accPtr ACC_MEM_LO accs 3).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 4).toNat :=
    step 3 (by omega)
  have s4 : (accPtr ACC_MEM_LO accs 4).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 5).toNat :=
    step 4 (by omega)
  have s5 : (accPtr ACC_MEM_LO accs 5).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 6).toNat :=
    step 5 (by omega)
  have s6 : (accPtr ACC_MEM_LO accs 6).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 7).toNat :=
    step 6 (by omega)
  have s7 : (accPtr ACC_MEM_LO accs 7).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 8).toNat :=
    step 7 (by omega)
  have a8 := valid.accPtr_toNat (show 8 ≤ accs.length by omega)
  have a0 := valid.accPtr_toNat (show 0 ≤ accs.length by omega)
  have hl : 8 < accs.length := by omega
  have tot := accOffsetNat_add_stride_le_total hl
  have big := stride_big valid hl (nd 8 hl (by omega))
  have no := valid.noWrap
  have lo := valid.aboveAccLo
  have sep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have o : accOffsetNat accs 0 = 0 := by
    cases accs
    · rfl
    · rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem fr_rd64 {s t : SvmState} (F : MemStackOr s t (fun _ => False)) {a : UInt64}
    (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) : t.readU64 a = s.readU64 a :=
  readU64_eq_of_mem_agree n fun x hx => F x fun h => h.elim (fun ha => absurd (Nat.le_trans hlo hx.1) (by omega)) id

private theorem fr_rdPk {s t : SvmState} (F : MemStackOr s t (fun _ => False)) {a : UInt64}
    (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 32 ≤ 2 ^ 64) : readPubkey t a = readPubkey s a :=
  readPubkey_eq_of_mem_agree n fun x hx => F x fun h => h.elim (fun ha => absurd (Nat.le_trans hlo hx.1) (by omega)) id

/-- The paying-branch inputs survive a stack-only step (`mulDiv64`) that keeps account memory. -/
theorem PosIn.of_fr {s t : SvmState} {cfg ep rc bd au qv dt qm tp : AccountView} {payout : UInt64}
    (G : Geo cfg ep rc bd au qv dt qm tp) (M : TailMeta s t) (F : MemStackOr s t (fun _ => False))
    (R : PosIn s cfg ep au qv dt qm tp payout) : PosIn t cfg ep au qv dt qm tp payout := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, _, _, _, _, _, _, hP, hE, _,
    hB, hQ, _, hC, hK, _, hA, _, _⟩ := geo_ptrs G
  have hE_mem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
    F x fun h => h.elim (fun a => absurd hx (by omega)) id
  have mem {a : UInt64} {sz : UInt64} (h : STACK_MEM_HI.toNat ≤ a.toNat) : memEqRange t.mem s.mem a sz :=
    fun x hx => hE_mem x (Nat.le_trans h hx.1)
  have kA : accKey t au = accKey s au := fr_rdPk F (by omega) (by omega)
  have spl := transfer_transport R.spl M R.base R.linked (mem (by omega)) (mem (by omega))
    (mem (by omega)) (mem (by omega)) (mem (by omega))
  have rQ : t.readU8 (cfg.dataPtr + RewOff.quoteDecimals) =
      s.readU8 (cfg.dataPtr + RewOff.quoteDecimals) := hE_mem _ (by omega)
  rw [← rQ] at spl
  refine ⟨M.2.2.2.2.1.trans R.base, M.2.2.2.2.2.trans R.linked, M.2.1 ▸ R.callerLen, ?_, ?_, spl, ?_, ?_⟩
  · rw [fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega)]
    exact R.claim
  · rw [fr_rd64 F (by omega) (by omega)]
    exact R.pend
  · have rBp : t.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        s.readU8 (cfg.dataPtr + RewOff.pdaBump) := hE_mem _ (by omega)
    rw [fr_rdPk F (by omega) (by omega), rBp, M.2.1, kA]
    exact R.pda
  · rw [kA]
    exact R.off

theorem nodup_of_guard {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) {k : Nat} (hk : k < accs.length)
    (h : (s.readU8 (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = true) :
    (accs[k]'hk).isDup = false := by
  have hs := valid.slotsValid k hk
  unfold ValidAccSlot at hs
  by_cases d : (accs[k]'hk).isDup = true
  · simp only [d, ↓reduceIte] at hs
    have e : s.readU8 (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker := beq_iff_eq.mp h
    exact absurd (hs.1.symm.trans e) hs.2
  · exact Bool.eq_false_iff.mpr d

/-- Accounting and dust-sweep inputs survive a stack-only step (`mulDiv64`) that keeps account memory. -/
theorem SweepIn.of_fr {s t : SvmState} {cfg ep rc bd au qv dt qm tp : AccountView}
    {totBids bidAmt payout : UInt64} (G : Geo cfg ep rc bd au qv dt qm tp)
    (F : MemStackOr s t (fun _ => False)) (S : SweepIn s cfg ep totBids bidAmt payout) :
    SweepIn t cfg ep totBids bidAmt payout := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, _, _, _, _, _, _, hP, hE, hCB,
    _, _, hR, hC, _, _, _, _, _⟩ := geo_ptrs G
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fr_rd64 F (by omega) (by omega)]
    exact S.bids
  · rw [fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega)]
    exact S.claim
  · rw [fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega),
      fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega)]
    exact S.pend
  · rw [fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega),
      fr_rd64 F (by omega) (by omega), fr_rd64 F (by omega) (by omega)]
    exact S.roll

/-- What the tail leaves behind, read at the parsed state `s`: unconditional receipt closure, rent sweep,
and bidder-key preservation, plus the full `TailPost` at the floor payout (or at payout zero otherwise). -/
def ClaimPost (cfg ep rc bd qv dt : AccountView) (s u : SvmState) : Prop :=
  u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
  u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (bd + ABI.accLamportsOffset) =
    s.readU64 (bd + ABI.accLamportsOffset) + s.readU64 (rc + ABI.accLamportsOffset) ∧
  readPubkey u bd.keyPtr = readPubkey s bd.keyPtr ∧
  (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat → 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
    ∀ r : UInt64, r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r) ∧
  (¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
      (s.readU64 (rc.dataPtr + BidOff.amount)) 0)

/-- Tail post-conditions transport from the stack-frame state `t` back to the parsed state `s`. -/
theorem TailPost.to_s {cfg ep rc bd qv dt : AccountView} {s t u : SvmState} {tb ba r : UInt64}
    (e1 : t.readU64 (bd + ABI.accLamportsOffset) = s.readU64 (bd + ABI.accLamportsOffset))
    (e2 : t.readU64 (rc + ABI.accLamportsOffset) = s.readU64 (rc + ABI.accLamportsOffset))
    (e3 : t.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.claimedQuote))
    (e4 : t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims))
    (e5 : t.readU64 (ep.dataPtr + EpochOff.claimedBids) = s.readU64 (ep.dataPtr + EpochOff.claimedBids))
    (e6 : t.readU64 (ep.dataPtr + EpochOff.quotePaid) = s.readU64 (ep.dataPtr + EpochOff.quotePaid))
    (e7 : t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (cfg.dataPtr + RewOff.rolloverQuote))
    (e8 : splBalance t qv = splBalance s qv) (e9 : splBalance t dt = splBalance s dt)
    (e10 : readPubkey t bd.keyPtr = readPubkey s bd.keyPtr) (h : TailPost cfg ep rc bd qv dt t u tb ba r) :
    TailPost cfg ep rc bd qv dt s u tb ba r := by
  unfold TailPost at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at h
  exact h

theorem fr_agree {s t : SvmState} (F : MemStackOr s t (fun _ => False)) :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
  F x fun h => h.elim (fun a => absurd hx (by omega)) id

private theorem tailPost_of_fr {cfg ep rc bd au qv dt qm tp : AccountView} {s t u : SvmState}
    {tb ba r : UInt64} (gp : GeoPtrs cfg ep rc bd au qv dt qm tp)
    (F : MemStackOr s t (fun _ => False)) (h : TailPost cfg ep rc bd qv dt t u tb ba r) :
    TailPost cfg ep rc bd qv dt s u tb ba r := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _⟩ := gp
  exact TailPost.to_s (fr_rd64 F (by omega) (by omega)) (fr_rd64 F (by omega) (by omega))
    (fr_rd64 F (by omega) (by omega)) (fr_rd64 F (by omega) (by omega)) (fr_rd64 F (by omega) (by omega))
    (fr_rd64 F (by omega) (by omega)) (fr_rd64 F (by omega) (by omega))
    (fr_rd64 F (by omega) (by omega)) (fr_rd64 F (by omega) (by omega))
    (fr_rdPk F (by omega) (by omega)) h

theorem handleClaimQuote_exists_mem {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u ∧
      (∀ x, ¬ WclaimMem cfg ep rc bd qv dt x → u.mem x = s.mem x) := by
  have nd : ∀ k, (hk : k < accs.length) → k < 9 → (accs[k]'hk).isDup = false := by
    intro k hk h9
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8
    match k, hk with
    | 0, hk => exact nodup_of_guard valid hk G.nd0
    | 1, hk => exact nodup_of_guard valid hk G.nd1
    | 2, hk => exact nodup_of_guard valid hk G.nd2
    | 3, hk => exact nodup_of_guard valid hk G.nd3
    | 4, hk => exact nodup_of_guard valid hk G.nd4
    | 5, hk => exact nodup_of_guard valid hk G.nd5
    | 6, hk => exact nodup_of_guard valid hk G.nd6
    | 7, hk => exact nodup_of_guard valid hk G.nd7
    | 8, hk => exact nodup_of_guard valid hk G.nd8
    | k + 9, _ => omega
  have geo := geo_of_valid valid len nd
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine handleClaimQuote_reduces_to_tail valid.parseIxOnly_valid
    (valid.nextCursor_at (k := 0) (by omega)) (valid.nextCursor_at (k := 1) (by omega))
    (valid.nextCursor_at (k := 2) (by omega)) (valid.nextCursor_at (k := 3) (by omega))
    (valid.nextCursor_at (k := 4) (by omega)) (valid.nextCursor_at (k := 5) (by omega))
    (valid.nextCursor_at (k := 6) (by omega)) (valid.nextCursor_at (k := 7) (by omega)) G ?_ ?_
  · intro hz
    have hzNat : ¬ (0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 2) + BidOff.amount)).toNat ∧
        0 < (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO accs 1) + EpochOff.totalBids)).toNat) := fun h =>
      hz ⟨UInt64.lt_iff_toNat_lt.mpr h.1, UInt64.lt_iff_toNat_lt.mpr h.2⟩
    obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_mem _ _ _ _ _ _ _ _ _ _ _ _ 0 s geo lam (sw0 hzNat)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    exact ⟨u, run, ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2,
      fun a b => absurd ⟨UInt64.lt_iff_toNat_lt.mpr a, UInt64.lt_iff_toNat_lt.mpr b⟩ hz,
      fun _ => hP⟩, frame⟩
  · intro hA hB
    have ha := UInt64.lt_iff_toNat_lt.mp hA
    have hb := UInt64.lt_iff_toNat_lt.mp hB
    obtain ⟨hsum, hfl⟩ := fit ha hb
    refine ⟨hsum, hfl, room.mono (by decide), fun r t fr mt hr => ?_⟩
    have gp := geo_ptrs geo
    have lamT : (t.readU64 (accPtr ACC_MEM_LO accs 3 + ABI.accLamportsOffset)).toNat +
        (t.readU64 (accPtr ACC_MEM_LO accs 2 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
      obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw, rcLam, bdLam, _⟩ := gp
      rw [fr_rd64 fr.2 (by omega) (by omega), fr_rd64 fr.2 (by omega) (by omega)]
      exact lam
    have roomT : StackRoom t 449 := ⟨by
      have := fr.1.1
      have := room.1
      omega, by
      have := fr.1.2
      have := room.2
      omega⟩
    obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_mem _ _ _ _ _ _ _ _ _ _ _ _ r t geo lamT
      (SweepIn.of_fr geo fr.2 (swPos r ha hb hr)) (fun _ => roomT)
      (fun hr0 => PosIn.of_fr geo mt fr.2 (pos r ha hb hr hr0))
    have hS := tailPost_of_fr gp fr.2 hP
    refine ⟨u, run, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2, fun _ _ r' hr' => ?_,
      fun hh => absurd ⟨ha, hb⟩ hh⟩, fun x hx =>
      (frame x hx).trans (fr_agree fr.2 x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)))⟩
    have e : r' = r := UInt64.toNat_inj.mp (hr'.trans hr.symm)
    subst e
    exact hS

/-- **Constructive compiled `handleClaimQuote` existence.** From a serialized nine-account entry state
whose guards all pass, the real handler succeeds, closes the receipt, sweeps its rent, updates
`claimedBids`, `claimedQuote`, `pendingClaims`, and `rolloverQuote` (sweeping rounding dust on final
receipt closure), and (for a positive floor payout) moves exactly that payout from the vault. -/
theorem handleClaimQuote_exists {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u := by
  obtain ⟨u, run, post, _⟩ :=
    handleClaimQuote_exists_mem valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos
  exact ⟨u, run, post⟩

/-- **Compiled claim liveness, solvency, and 3-bucket dust sweep.** For a reachable settled model epoch
whose unclaimed bidder receipt is mirrored in the serialized entry state, `handleClaimQuote` succeeds,
closes the receipt, refunds its rent to `bidderKey owner`, pays the exact floor payout from `quoteVault`,
conserves `pendingClaims + rolloverQuote + payout` in `Nat`, and sweeps all remaining rounding dust on
final receipt closure (`claimedQuote' = quotePaid`). -/
theorem reward_claim_quote_liveness_and_solvency {m : TypedRewardExitLiveness.St}
    (reach : TypedRewardExitLiveness.Reach m) (settledM : m.settled = true)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) (denom : 0 < m.tot + m.virt)
    (bidderKey : Nat → Pubkey)
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (hBidder : readPubkey s bd.keyPtr = bidderKey owner)
    (hPot : m.pot = (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hVirt : m.virt = (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hTot : m.tot = (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hPaid : m.paid = (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hClaimed : m.claimed = (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat)
    (hVault : m.vault = (splBalance s qv).toNat)
    (hAmt : amount = (s.readU64 (rc.dataPtr + BidOff.amount)).toNat)
    (hBids : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount ≤ m.tot)
    (hsum : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (hPendDust : m.paid - m.claimed ≤ (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRollRoom : 0 < m.tot → (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot →
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) < 2 ^ 64)
    (credit : (splBalance s dt).toNat + m.pot * amount / (m.tot + m.virt) < 2 ^ 64)
    (spl0 : TransferInputsGeneral s tp qv qm dt au 0 (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg.keyPtr)
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u ∧
      u.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (rc + ABI.accLamportsOffset) = 0 ∧
      u.readU64 (bd + ABI.accLamportsOffset) =
        s.readU64 (bd + ABI.accLamportsOffset) + s.readU64 (rc + ABI.accLamportsOffset) ∧
      readPubkey u bd.keyPtr = bidderKey owner ∧
      m.vault + m.claimed = m.pot ∧ m.claimed + m.pot * amount / (m.tot + m.virt) ≤ m.paid ∧
      m.pot * amount / (m.tot + m.virt) ≤ m.vault ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        m.pot * amount / (m.tot + m.virt) =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat ∧
      (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot →
        u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.quotePaid) ∧
        (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
          (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
            m.pot * amount / (m.tot + m.virt) - (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
            (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt)))) ∧
      ∃ t, TypedRewardExitLiveness.Reach t ∧ TypedRewardExitLiveness.Step [owner] m t ∧
        t.claimed = m.claimed + m.pot * amount / (m.tot + m.virt) ∧
        (¬ (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot) →
          t.claimed = (u.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat) ∧
        t.vault = (splBalance u qv).toNat := by
  obtain ⟨cons, claimLe, payLe, t, rt, stp, tc, tv⟩ :=
    TypedRewardClaimExists.reward_claim_model_enabled reach settledM pre post owner amount receipt denom
  have amtLe := TypedRewardClaimExists.reach_receipt_le_tot reach pre post owner amount receipt
  have payLt : m.pot * amount / (m.tot + m.virt) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt payLe (hVault ▸ (splBalance s qv).toNat_lt)
  have hfl : floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      m.pot * amount / (m.tot + m.virt) := by
    unfold floorMulDiv
    rw [u64_add_toNat_noWrap hsum, ← hPot, ← hAmt, ← hTot, ← hVirt]
  have swBuild : ∀ r : UInt64, r.toNat = m.pot * amount / (m.tot + m.virt) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r := by
    intro r hr
    refine ⟨hAmt ▸ hTot ▸ hBids, hClaimed ▸ hPaid ▸ hr ▸ claimLe, ?_, fun htb hcb => ?_⟩
    · rw [← hTot, ← hAmt, ← hPaid, ← hClaimed, hr]
      by_cases hf : 0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot
      · rw [ite_eq_left hf]
        omega
      · rw [ite_eq_right hf]
        omega
    · rw [← hTot] at htb hcb
      rw [← hAmt] at hcb
      rw [← hPaid, ← hClaimed, hr]
      exact hRollRoom htb hcb
  obtain ⟨u, run, CP⟩ := handleClaimQuote_exists valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
    (fun hz => swBuild 0 (by
      have a0 : amount = 0 := by omega
      simp [a0]))
    (fun _ _ => ⟨hsum, hfl ▸ payLt⟩) (fun r _ _ hr => swBuild r (hr.trans hfl))
    (fun r _ _ hr _ => by
      rw [hfl] at hr
      refine ⟨base, linked, callerLen, hClaimed ▸ hPaid ▸ hr ▸ claimLe,
        by
          rw [hr]
          omega,
        spl0.reamount (hVault ▸ hr ▸ payLe) (hr ▸ credit), pda, off⟩)
  have key : ∃ r : UInt64, r.toNat = m.pot * amount / (m.tot + m.virt) ∧
      TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r := by
    by_cases hp : 0 < amount ∧ 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
    · have hr : (UInt64.ofNat (m.pot * amount / (m.tot + m.virt))).toNat = m.pot * amount / (m.tot + m.virt) :=
        UInt64.toNat_ofNat_of_lt payLt
      exact ⟨_, hr, CP.2.2.2.2.1 (by omega) hp.2 _ (hr.trans hfl.symm)⟩
    · refine ⟨0, by
        have a0 : amount = 0 := by omega
        simp [a0], CP.2.2.2.2.2 (fun h => hp ⟨by omega, h.2⟩)⟩
  obtain ⟨r, hr, c1, c2, c3, _, hClQ, hBuck, hPendEq, hRollEq, hFinCl, posImp, zeroImp, kk⟩ := key
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have hFinIff : (0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ∧
      (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat +
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat =
        (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ↔
      (0 < m.tot ∧ (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot) := by
    rw [← hTot, ← hAmt]
  refine ⟨u, run, CP, c1, c2, c3, kk.trans hBidder, cons, claimLe, payLe, hr ▸ hBuck, fun hfin => ?_,
    t, rt, stp, tc, fun hnf => by
      rw [hClQ, ite_eq_right (mt hFinIff.mp hnf), tc, hClaimed, hr, Nat.add_zero], by
      by_cases hrp : 0 < r.toNat
      · rw [(posImp hrp).1, u64_sub_toNat_noWrap (by omega), tv, hVault, hr]
      · rw [(zeroImp (UInt64.toNat_inj.mp (by omega))).1, tv, hVault, ← hr]
        omega⟩
  rw [ite_eq_left (hFinIff.mpr hfin), ← hPaid, ← hClaimed, hr] at hPendEq hRollEq
  exact ⟨hFinCl (hFinIff.mpr hfin), by omega, hRollEq⟩

/-- **Final-receipt dust sweep corollary.** Whenever the final receipt of a settled epoch closes
(`tot > 0` and `claimedBids + amount = tot`), `handleClaimQuote` reduces remaining unclaimed dust to `0`
(`claimedQuote' = quotePaid`) while preserving exact `Nat` 3-bucket conservation
(`pendingClaims' + rolloverQuote' + payout = pendingClaims + rolloverQuote`) and explicitly moving
`dust` from `pendingClaims` into `rolloverQuote`. -/
theorem reward_claim_quote_final_dust_sweep_conserved {m : TypedRewardExitLiveness.St}
    (reach : TypedRewardExitLiveness.Reach m) (settledM : m.settled = true)
    (pre post : List TypedRewardExitLiveness.Rec) (owner amount : Nat)
    (receipt : m.recs = pre ++ ⟨owner, amount, false⟩ :: post) (denom : 0 < m.tot + m.virt)
    (bidderKey : Nat → Pubkey)
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (hBidder : readPubkey s bd.keyPtr = bidderKey owner)
    (hPot : m.pot = (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hVirt : m.virt = (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hTot : m.tot = (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hPaid : m.paid = (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat)
    (hClaimed : m.claimed = (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat)
    (hVault : m.vault = (splBalance s qv).toNat)
    (hAmt : amount = (s.readU64 (rc.dataPtr + BidOff.amount)).toNat)
    (hPos : 0 < m.tot)
    (hFin : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + amount = m.tot)
    (hsum : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (hPendDust : m.paid - m.claimed ≤ (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat)
    (hRollRoom : (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) < 2 ^ 64)
    (credit : (splBalance s dt).toNat + m.pot * amount / (m.tot + m.virt) < 2 ^ 64)
    (spl0 : TransferInputsGeneral s tp qv qm dt au 0 (s.readU8 (cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg.keyPtr)
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧
      u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = s.readU64 (ep.dataPtr + EpochOff.quotePaid) ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat -
          m.pot * amount / (m.tot + m.virt) - (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
      (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
        (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
          (m.paid - (m.claimed + m.pot * amount / (m.tot + m.virt))) ∧
      (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
        (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        m.pot * amount / (m.tot + m.virt) =
        (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
          (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat := by
  obtain ⟨u, run, -, -, -, -, -, -, -, -, hBuck, hFinCl, -⟩ :=
    reward_claim_quote_liveness_and_solvency reach settledM pre post owner amount receipt denom bidderKey
      valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam hBidder hPot hVirt hTot hPaid hClaimed hVault hAmt
      (by omega) hsum hPendDust (fun _ _ => hRollRoom) credit spl0 base linked callerLen pda off
  obtain ⟨hCq, hPd, hRl⟩ := hFinCl ⟨hPos, hFin⟩
  exact ⟨u, run, hCq, hPd, hRl, hBuck⟩

end Percolator.Verify.TypedRewardClaimTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardClaimTail."
