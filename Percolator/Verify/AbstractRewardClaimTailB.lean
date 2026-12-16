import Percolator.Verify.AbstractRewardClaimTailA
namespace Percolator.Verify.AbstractRewardClaimTail
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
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
theorem w64_rd32_ne (z : SvmState) (a b : UInt64) (v : UInt64)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) :
    (z.writeU64 a v).readU32 b = z.readU32 b :=
  readU32_eq_of_mem_agree hb fun x hx => CPI.mem_writeU64_outside_nat z a x v ha (by
    unfold inSpanNat at hx
    omega)
theorem disj8 {a b : UInt64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    spansDisjoint a 8 b 8 := h
private theorem dp_val (a : AccountView) (o : UInt64) (k : Nat) (hk : o.toNat = k)
    (h : a.toNat + 88 + k < 2 ^ 64) : (a.dataPtr + o).toNat = a.toNat + 88 + k :=
  hk ▸ dp_add a o (hk ▸ h)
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
  have dpm := dp_val rc BidOff.magic 0 rfl (by omega)
  exact ⟨(w64_rd32_ne _ _ _ _ (by omega) (by omega) (by omega)).trans
      ((w64_rd32_ne _ _ _ _ (by omega) (by omega) (by omega)).trans (readU32_writeU32_same _ _ _)),
    readU64_writeU64_same' _ _ _, (readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (disj8 (by omega))).trans (readU64_writeU64_same' _ _ _)⟩
theorem TInv.rd32 {t z : SvmState} {W : Ptr → Prop} (h : TInv t W z) (a : UInt64)
    (nw : a.toNat + 4 ≤ 2 ^ 64) (hd : ∀ x, Sp a 4 x → ¬ W x) : z.readU32 a = t.readU32 a :=
  readU32_eq_of_mem_agree nw fun x hx => h.2.2 x (hd x hx)
theorem TInv.trans {s t u : SvmState} {W : Ptr → Prop} (a : TInv s W t) (b : TInv t W u) :
    TInv s W u :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, fun x hx => (b.2.2 x hx).trans (a.2.2 x hx)⟩
/-- All memory regions possibly modified by `claimTail` before the SPL CPI. -/
def Wepoch (cfg ep rc bd : AccountView) (x : Ptr) : Prop :=
  Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x ∨
    Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨
    Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x
private theorem key_val (a : AccountView) (h : a.toNat + 40 < 2 ^ 64) :
    a.keyPtr.toNat = a.toNat + 8 :=
  u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h)
structure GP (cfg ep rc bd au qv dt qm tp : AccountView) : Prop where
  G : Geo cfg ep rc bd au qv dt qm tp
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
theorem geo_ptrs {cfg ep rc bd au qv dt qm tp : AccountView}
    (G : Geo cfg ep rc bd au qv dt qm tp) : GP cfg ep rc bd au qv dt qm tp := by
  have ⟨o0, o1, o2, o3, o4, o5, o6, o7, hi, nw⟩ := G
  exact ⟨G, acc_lam rc (by omega), acc_lam bd (by omega), dp_nat rc (by omega),
    dp_val rc _ 0 rfl (by omega), dp_val rc _ 112 rfl (by omega),
    dp_val ep _ 64 rfl (by omega), dp_val ep _ 72 rfl (by omega),
    dp_val ep _ 96 rfl (by omega), dp_val ep _ 104 rfl (by omega),
    dp_val cfg _ 4 rfl (by omega), dp_val cfg _ 6 rfl (by omega),
    dp_val cfg _ 368 rfl (by omega), dp_val cfg _ 376 rfl (by omega),
    key_val cfg (by omega), key_val bd (by omega), key_val au (by omega),
    dp_val qv _ 64 rfl (by omega), dp_val dt _ 64 rfl (by omega)⟩
local macro "gp_facts" gp:ident : tactic =>
  `(tactic| have ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩ := $gp)
local macro "sp_out" : tactic =>
  `(tactic| (
    intro x hx
    simp only [Wepoch, Wclose, Sp] at hx ⊢
    omega))
theorem wepoch_disj {cfg ep rc bd au qv dt qm tp : AccountView}
    (gp : GP cfg ep rc bd au qv dt qm tp) {a : UInt64} {n : Nat}
    (h : a.toNat + n ≤ cfg.toNat + 456 ∨
      (cfg.toNat + 472 ≤ a.toNat ∧ a.toNat + n ≤ ep.toNat + 184) ∨
      (ep.toNat + 200 ≤ a.toNat ∧ a.toNat + n ≤ rc.toNat + 72) ∨
      (rc.toNat + 208 ≤ a.toNat ∧ a.toNat + n ≤ bd.toNat + 72) ∨
      bd.toNat + 80 ≤ a.toNat) :
    ∀ x, Sp a n x → ¬ Wepoch cfg ep rc bd x := by
  gp_facts gp
  sp_out
theorem claimTail_acct_ok {cfg ep rc bd au qv dt qm tp : AccountView}
    (gp : GP cfg ep rc bd au qv dt qm tp) (payout : UInt64) (z : SvmState)
    (K : Unit → SolanaM Unit) (P : SvmState → Prop)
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
  gp_facts gp
  by_cases hc : payout > 0
  · have nwCl := Nat.lt_of_le_of_lt hCl (UInt64.toNat_lt _)
    rw [ite_eq_left hc]
    refine seq_ld rfl (seq_add nwCl (seq_ld rfl (seq_req
      (decide_eq_true (UInt64.le_iff_toNat_le.mpr (u64_add_toNat_noWrap nwCl ▸ hCl))) (seq_w64 ?_))))
    have I1 := (TInv.refl z (Sp (ep.dataPtr + EpochOff.claimedQuote) 8)).w64
      (ep.dataPtr + EpochOff.claimedQuote)
      (z.readU64 (ep.dataPtr + EpochOff.claimedQuote) + payout) (by omega) fun _ h => h
    refine seq_ld rfl ?_
    rw [I1.rd64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) (by sp_out)]
    refine seq_sub hPd (seq_w64 (hK _ ((I1.mono fun _ => Or.inl).w64 _ _ (by omega) fun _ => Or.inr) ?_ ?_))
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega)).symm,
        readU64_writeU64_same', u64_add_toNat_noWrap nwCl]
    · rw [readU64_writeU64_same', u64_sub_toNat_noWrap hPd]
  · have p0 : payout.toNat = 0 := Nat.eq_zero_of_not_pos fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right hc]
    exact hK z (TInv.refl z _) (by omega) (by omega)
theorem claimTail_sweep_ok {cfg ep rc bd au qv dt qm tp : AccountView}
    (gp : GP cfg ep rc bd au qv dt qm tp) (totBids newClaimedBids : UInt64)
    (z : SvmState) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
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
  gp_facts gp
  let dustNat := if 0 < totBids.toNat ∧ newClaimedBids = totBids then
    (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
      (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat else 0
  have hNil : dustNat = 0 → ∃ u, K () z = .ok () u ∧ P u := fun hd =>
    hK z (TInv.refl z _) (by omega) (by omega) (by omega)
  by_cases hf : (totBids > 0 && newClaimedBids == totBids) = true
  · obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp hf
    have htb : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
    have hcb : newClaimedBids = totBids := beq_iff_eq.mp he
    have hdust : dustNat = (z.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat -
        (z.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat := ite_eq_left ⟨htb, hcb⟩
    let dust := z.readU64 (ep.dataPtr + EpochOff.quotePaid) - z.readU64 (ep.dataPtr + EpochOff.claimedQuote)
    have hdVal : dust.toNat = dustNat := hdust ▸ u64_sub_toNat_noWrap hLe
    have hPdD : dust.toNat ≤ (z.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat :=
      hdVal ▸ hdust ▸ hPd htb hcb
    have hRlD : (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + dust.toNat < 2 ^ 64 :=
      hdVal ▸ hdust ▸ hRl htb hcb
    rw [ite_eq_left hf]
    refine seq_ld rfl (seq_ld rfl (seq_sub hLe ?_))
    by_cases hdp : dust > 0
    · rw [ite_eq_left hdp]
      refine seq_ld rfl (seq_sub hPdD (seq_ld rfl (seq_add hRlD (seq_w64 (seq_w64 (seq_w64 ?_))))))
      have I1 := (TInv.refl z (fun x => Sp (ep.dataPtr + EpochOff.claimedQuote) 8 x ∨
          Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x ∨ Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x)).w64
        (cfg.dataPtr + RewOff.pendingClaims)
        (z.readU64 (cfg.dataPtr + RewOff.pendingClaims) - dust) (by omega) fun _ h => Or.inr (Or.inl h)
      have I3 := (I1.w64 (cfg.dataPtr + RewOff.rolloverQuote)
        (z.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + dust) (by omega)
        fun _ h => Or.inr (Or.inr h)).w64 (ep.dataPtr + EpochOff.claimedQuote)
        (z.readU64 (ep.dataPtr + EpochOff.quotePaid)) (by omega) fun _ => Or.inl
      refine hK _ I3 ?_ ?_ ?_
      · rw [readU64_writeU64_same', ite_eq_left ⟨htb, hcb⟩]
        omega
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega)).symm,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega)).symm,
          readU64_writeU64_same', u64_sub_toNat_noWrap hPdD, hdVal]
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega)).symm,
          readU64_writeU64_same', u64_add_toNat_noWrap hRlD, hdVal]
    · rw [ite_eq_right hdp]
      exact hNil (hdVal.symm.trans (Nat.eq_zero_of_not_pos fun h => hdp (UInt64.lt_iff_toNat_lt.mpr h)))
  · rw [ite_eq_right hf]
    exact hNil (ite_eq_right fun ⟨htb, hcb⟩ =>
      hf (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr htb), beq_iff_eq.mpr hcb⟩))
end Percolator.Verify.AbstractRewardClaimTail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardClaimTail."
