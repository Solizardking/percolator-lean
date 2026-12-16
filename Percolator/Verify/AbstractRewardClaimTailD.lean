import Percolator.Verify.AbstractRewardClaimTailC
namespace Percolator.Verify.AbstractRewardClaimTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimExists
local macro "gp_facts" gp:ident : tactic =>
  `(tactic| have ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩ := $gp)
theorem claimTail_succeeds (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout :=
  (claimTail_succeeds_mem cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t G hLam sw room hp).imp
    fun _ h => ⟨h.1, h.2.1⟩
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
private theorem stride_big {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) {k : Nat} (hk : k < accs.length)
    (h : (s.readU8 (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = true) :
    10336 ≤ (accs[k]'hk).stride.toNat := by
  have hs := valid.slotsValid k hk
  unfold ValidAccSlot at hs
  by_cases d : (accs[k]'hk).isDup = true
  · simp only [d, ↓reduceIte] at hs
    exact absurd (hs.1.symm.trans (beq_iff_eq.mp h)) hs.2
  · have nd := Bool.eq_false_iff.mpr d
    simp only [nd, Bool.false_eq_true, ↓reduceIte] at hs
    have hb := accStride_bounds (accs[k]'hk).dataLen hs.2.2.2.2.2.2.2.2
    have e : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, nd]
    rw [e]
    have h10 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
theorem fr_agree {s t : SvmState} (F : MemStackOr s t (fun _ => False)) :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
  F x fun h => h.elim (fun a => absurd hx (by omega)) id
theorem fr_rd64 {s t : SvmState} (F : MemStackOr s t (fun _ => False)) {a : UInt64}
    (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 8 ≤ 2 ^ 64) : t.readU64 a = s.readU64 a :=
  readU64_eq_of_mem_agree n fun x hx => fr_agree F x (Nat.le_trans hlo hx.1)
private theorem fr_rdPk {s t : SvmState} (F : MemStackOr s t (fun _ => False)) {a : UInt64}
    (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (n : a.toNat + 32 ≤ 2 ^ 64) : readPubkey t a = readPubkey s a :=
  readPubkey_eq_of_mem_agree n fun x hx => fr_agree F x (Nat.le_trans hlo hx.1)
private theorem in_of_fr {s t : SvmState} {cfg ep rc bd au qv dt qm tp : AccountView}
    {totBids bidAmt payout : UInt64} (G : Geo cfg ep rc bd au qv dt qm tp) (M : TailMeta s t)
    (F : MemStackOr s t (fun _ => False)) (S : SweepIn s cfg ep totBids bidAmt payout)
    (hp : 0 < payout.toNat → PosIn s cfg ep au qv dt qm tp payout) :
    SweepIn t cfg ep totBids bidAmt payout ∧ (0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) := by
  have gp := geo_ptrs G
  gp_facts gp
  have eB := fr_rd64 (a := ep.dataPtr + EpochOff.claimedBids) F (by omega) (by omega)
  have eC := fr_rd64 (a := ep.dataPtr + EpochOff.claimedQuote) F (by omega) (by omega)
  have eQ := fr_rd64 (a := ep.dataPtr + EpochOff.quotePaid) F (by omega) (by omega)
  have eP := fr_rd64 (a := cfg.dataPtr + RewOff.pendingClaims) F (by omega) (by omega)
  have eR := fr_rd64 (a := cfg.dataPtr + RewOff.rolloverQuote) F (by omega) (by omega)
  refine ⟨⟨eB ▸ S.bids, eC ▸ eQ ▸ S.claim, by simpa only [eB, eC, eQ, eP] using S.pend,
    by simpa only [eB, eC, eQ, eR] using S.roll⟩, fun h => ?_⟩
  have R := hp h
  have mem {a : UInt64} {sz : UInt64} (h : STACK_MEM_HI.toNat ≤ a.toNat) : memEqRange t.mem s.mem a sz :=
    fun x hx => fr_agree F x (Nat.le_trans h hx.1)
  have kA : accKey t au = accKey s au := fr_rdPk F (by omega) (by omega)
  have spl := transfer_transport R.spl M R.base R.linked (mem (by omega)) (mem (by omega))
    (mem (by omega)) (mem (by omega)) (mem (by omega))
  have rQ : t.readU8 (cfg.dataPtr + RewOff.quoteDecimals) =
      s.readU8 (cfg.dataPtr + RewOff.quoteDecimals) := fr_agree F _ (by omega)
  have rBp : t.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      s.readU8 (cfg.dataPtr + RewOff.pdaBump) := fr_agree F _ (by omega)
  have eCk := fr_rdPk (a := cfg.keyPtr) F (by omega) (by omega)
  exact ⟨M.2.2.2.2.1.trans R.base, M.2.2.2.2.2.trans R.linked, M.2.1 ▸ R.callerLen,
    eC ▸ eQ ▸ R.claim, eP ▸ R.pend, rQ ▸ spl, eCk ▸ rBp ▸ M.2.1 ▸ kA ▸ R.pda, kA ▸ R.off⟩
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
theorem tailPost_of_fr {cfg ep rc bd au qv dt qm tp : AccountView} {s t u : SvmState}
    {tb ba r : UInt64} (gp : GP cfg ep rc bd au qv dt qm tp)
    (F : MemStackOr s t (fun _ => False)) (h : TailPost cfg ep rc bd qv dt t u tb ba r) :
    TailPost cfg ep rc bd qv dt s u tb ba r := by
  gp_facts gp
  unfold TailPost splBalance at h ⊢
  rw [fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F, fr_rd64 F,
    fr_rdPk F] at h
  exact h
  all_goals omega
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
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8
  have geo : Geo (accPtr ACC_MEM_LO accs 0) (accPtr ACC_MEM_LO accs 1) (accPtr ACC_MEM_LO accs 2)
      (accPtr ACC_MEM_LO accs 3) (accPtr ACC_MEM_LO accs 4) (accPtr ACC_MEM_LO accs 5)
      (accPtr ACC_MEM_LO accs 6) (accPtr ACC_MEM_LO accs 7) (accPtr ACC_MEM_LO accs 8) := by
    have step (k : Nat) (hk : k < 8) (g : (s.readU8 (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = true) :
        (accPtr ACC_MEM_LO accs k).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs (k + 1)).toNat := by
      have hl : k < accs.length := by omega
      have := valid.accPtr_toNat (Nat.le_of_lt hl)
      have := valid.accPtr_toNat (show k + 1 ≤ accs.length by omega)
      have := accOffsetNat_succ hl
      have := stride_big valid hl g
      omega
    have s0 : (accPtr ACC_MEM_LO accs 0).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 1).toNat := step 0 (by omega) G.nd0
    have s1 : (accPtr ACC_MEM_LO accs 1).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 2).toNat := step 1 (by omega) G.nd1
    have s2 : (accPtr ACC_MEM_LO accs 2).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 3).toNat := step 2 (by omega) G.nd2
    have s3 : (accPtr ACC_MEM_LO accs 3).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 4).toNat := step 3 (by omega) G.nd3
    have s4 : (accPtr ACC_MEM_LO accs 4).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 5).toNat := step 4 (by omega) G.nd4
    have s5 : (accPtr ACC_MEM_LO accs 5).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 6).toNat := step 5 (by omega) G.nd5
    have s6 : (accPtr ACC_MEM_LO accs 6).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 7).toNat := step 6 (by omega) G.nd6
    have s7 : (accPtr ACC_MEM_LO accs 7).toNat + 10336 ≤ (accPtr ACC_MEM_LO accs 8).toNat := step 7 (by omega) G.nd7
    have a8 := valid.accPtr_toNat (show 8 ≤ accs.length by omega)
    have a0 := valid.accPtr_toNat (show 0 ≤ accs.length by omega)
    have hl : 8 < accs.length := by omega
    have tot := accOffsetNat_add_stride_le_total hl
    have big := stride_big valid hl G.nd8
    have no := valid.noWrap
    have sep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  refine handleClaimQuote_reduces_to_tail valid.parseIxOnly_valid
    (valid.nextCursor_at (k := 0) (by omega)) (valid.nextCursor_at (k := 1) (by omega))
    (valid.nextCursor_at (k := 2) (by omega)) (valid.nextCursor_at (k := 3) (by omega))
    (valid.nextCursor_at (k := 4) (by omega)) (valid.nextCursor_at (k := 5) (by omega))
    (valid.nextCursor_at (k := 6) (by omega)) (valid.nextCursor_at (k := 7) (by omega)) G ?_ ?_
  · intro hz
    obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_mem _ _ _ _ _ _ _ _ _ _ _ _ 0 s geo lam
      (sw0 fun h => hz ⟨UInt64.lt_iff_toNat_lt.mpr h.1, UInt64.lt_iff_toNat_lt.mpr h.2⟩)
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
    have ⟨_, _, _, _, _, _, _, _, hi, nw⟩ := geo
    have := gp.rcLam
    have := gp.bdLam
    have lamT : (t.readU64 (accPtr ACC_MEM_LO accs 3 + ABI.accLamportsOffset)).toNat +
        (t.readU64 (accPtr ACC_MEM_LO accs 2 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
      rw [fr_rd64 fr.2 (by omega) (by omega), fr_rd64 fr.2 (by omega) (by omega)]
      exact lam
    have roomT : StackRoom t 449 := fr.1.room_after room
    have io := in_of_fr geo mt fr.2 (swPos r ha hb hr) (pos r ha hb hr)
    obtain ⟨u, run, hP, frame⟩ := claimTail_succeeds_mem _ _ _ _ _ _ _ _ _ _ _ _ r t geo lamT
      io.1 (fun _ => roomT) io.2
    have hS := tailPost_of_fr gp fr.2 hP
    exact ⟨u, run, ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2,
      fun _ _ _ hr' => UInt64.toNat_inj.mp (hr'.trans hr.symm) ▸ hS,
      fun hh => absurd ⟨ha, hb⟩ hh⟩, fun x hx =>
      (frame x hx).trans (fr_agree fr.2 x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)))⟩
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
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u :=
  (handleClaimQuote_exists_mem valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos).imp
    fun _ h => ⟨h.1, h.2.1⟩
end Percolator.Verify.AbstractRewardClaimTail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardClaimTail."
