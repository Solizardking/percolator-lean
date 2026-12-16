import Percolator.Verify.AbstractRewardClaimTailB
namespace Percolator.Verify.AbstractRewardClaimTail
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
local macro "gp_facts" gp:ident : tactic =>
  `(tactic| have ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩ := $gp)
local macro "sp_out" : tactic =>
  `(tactic| (
    intro x hx
    simp only [Wepoch, Wclose, Sp] at hx ⊢
    omega))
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
  gp_facts gp
  unfold claimTail
  have hw : (BidOff.size >>> 3).toNat * 8 = 120 := rfl
  have z0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨zc, run0, mt0, sp0⟩ := zeroWords_total rc.dataPtr (BidOff.size >>> 3).toNat 0 (BidOff.size >>> 3) t rfl
  obtain ⟨-, -, frame0⟩ := CPI.zeroWords_exact rc.dataPtr 0 (BidOff.size >>> 3) t zc (by omega) run0
  have I0 : TInv t (Sp rc.dataPtr 120) zc := ⟨mt0, sp0, fun x hx => frame0 x (by
    unfold Sp at hx
    omega)⟩
  have I1 := I0.w32 (rc.dataPtr + BidOff.magic) MAGIC_CLOSED (by omega) (by sp_out)
  have rL0 := I1.rd64 (rc + ABI.accLamportsOffset) (by omega) (by sp_out)
  have bL0 := I1.rd64 (bd + ABI.accLamportsOffset) (by omega) (by sp_out)
  have I3 := ((I1.mono (V := Wclose rc bd) fun _ => Or.inl).w64 (bd + ABI.accLamportsOffset)
    (t.readU64 (bd + ABI.accLamportsOffset) + t.readU64 (rc + ABI.accLamportsOffset)) (by omega)
    fun _ h => Or.inr (Or.inl h)).w64 (rc + ABI.accLamportsOffset) 0 (by omega) fun _ h => Or.inr (Or.inr h)
  have eCB := I3.rd64 (ep.dataPtr + EpochOff.claimedBids) (by omega) (by sp_out)
  have hBidsNW := Nat.lt_of_le_of_lt sw.bids totBids.toNat_lt
  have I_CB := (I3.mono (V := fun x => Wclose rc bd x ∨ Sp (ep.dataPtr + EpochOff.claimedBids) 8 x)
    fun _ => Or.inl).w64 (ep.dataPtr + EpochOff.claimedBids)
    (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt) (by omega) fun _ => Or.inr
  obtain ⟨m3, r3, b3⟩ := close_facts zc rc bd (t.readU64 (bd + ABI.accLamportsOffset) +
    t.readU64 (rc + ABI.accLamportsOffset)) gp.G.o2 (by omega)
  refine seq (Q := fun _ y => y = zc) ⟨(), zc, run0, rfl⟩ fun _ _ hzc => hzc ▸ seq_w32 (seq_lam ?_)
  rw [rL0]
  refine seq_lam ?_
  rw [bL0]
  refine seq_add hLam (seq_setl (seq_setl (seq_ld rfl ?_)))
  rw [eCB]
  refine seq_add hBidsNW (seq_req
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr (u64_add_toNat_noWrap hBidsNW ▸ sw.bids))) (seq_w64 ?_))
  have zCB_cl := I_CB.rd64 (ep.dataPtr + EpochOff.claimedQuote) (by omega) (by sp_out)
  have zCB_qp := I_CB.rd64 (ep.dataPtr + EpochOff.quotePaid) (by omega) (by sp_out)
  have zCB_pd := I_CB.rd64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) (by sp_out)
  have zCB_rl := I_CB.rd64 (cfg.dataPtr + RewOff.rolloverQuote) (by omega) (by sp_out)
  refine good_have _ _ _ _ fun jp hjp => ?_
  subst hjp
  refine claimTail_acct_ok gp payout _ _ _
    (by simpa only [zCB_cl, zCB_qp] using sw.claim)
    (by simpa only [zCB_pd] using Nat.le_trans (Nat.le_add_right _ _) sw.pend)
    fun zA IA clA pdA => ?_
  refine good_have _ _ _ _ fun jp hjp => ?_
  subst hjp
  have IA_full : TInv t (Wepoch cfg ep rc bd) zA :=
    (I_CB.mono fun _ h => h.elim Or.inl (fun c => Or.inr (Or.inl c))).trans
      (IA.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
        (fun p => Or.inr (Or.inr (Or.inr (Or.inl p)))))
  have zA_qp := (IA.rd64 (ep.dataPtr + EpochOff.quotePaid) (by omega) (by sp_out)).trans zCB_qp
  have zA_rl := (IA.rd64 (cfg.dataPtr + RewOff.rolloverQuote) (by omega) (by sp_out)).trans zCB_rl
  have hFinEq : (t.readU64 (ep.dataPtr + EpochOff.claimedBids) + bidAmt = totBids) ↔
      ((t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + bidAmt.toNat = totBids.toNat) := by
    rw [← UInt64.toNat_inj, u64_add_toNat_noWrap hBidsNW]
  refine claimTail_sweep_ok gp totBids _ zA _ _
    (by simpa only [zA_qp, clA, zCB_cl] using sw.claim)
    (fun htb hcb => by
      have hpd' := sw.pend
      rw [ite_eq_left ⟨htb, hFinEq.mp hcb⟩] at hpd'
      rw [zA_qp, clA, pdA, zCB_cl, zCB_pd]
      omega)
    (fun htb hcb => by simpa only [zA_rl, zA_qp, clA, zCB_cl] using sw.roll htb (hFinEq.mp hcb))
    fun zS IS clS pdS rlS => ?_
  have IS_full : TInv t (Wepoch cfg ep rc bd) zS :=
    IA_full.trans (IS.mono fun _ h => h.elim (fun c => Or.inr (Or.inr (Or.inl c)))
      (fun h' => h'.elim (fun p => Or.inr (Or.inr (Or.inr (Or.inl p))))
        (fun r => Or.inr (Or.inr (Or.inr (Or.inr r))))))
  have IA_IS := (IA.mono fun _ h => h.elim Or.inl (fun p => Or.inr (Or.inl p))).trans IS
  have zS_magic := (IA_IS.rd32 _ (by omega) (by sp_out)).trans
    ((w64_rd32_ne _ _ _ _ (by omega) (by omega) (by omega)).trans m3)
  have zS_rcLam := (IA_IS.rd64 _ (by omega) (by sp_out)).trans
    ((readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega))).trans r3)
  have zS_bdLam := (IA_IS.rd64 _ (by omega) (by sp_out)).trans
    ((readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (disj8 (by omega))).trans b3)
  have zS_bids := (IA_IS.rd64 _ (by omega) (by sp_out)).trans (readU64_writeU64_same' _ _ _)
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
  have zS_bkp := IS_full.rdPk bd.keyPtr (by omega) (wepoch_disj gp (by omega))
  have fin {t2 : SvmState}
      (hMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ transferBalanceWrites qv dt x → t2.mem x = zS.mem x)
      (hPos : 0 < payout.toNat → splBalance t2 qv = splBalance t qv - payout ∧
        splBalance t2 dt = splBalance t dt + payout)
      (hZero : payout = 0 → splBalance t2 qv = splBalance t qv ∧ splBalance t2 dt = splBalance t dt) :
      TailPost cfg ep rc bd qv dt t t2 totBids bidAmt payout := by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hq64 := dp_add qv 64 (by omega)
    have dt64 := dp_add dt 64 (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have ag {a : UInt64} {n : Nat} (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (hup : a.toNat + n ≤ qv.toNat) :
        ∀ x, inSpanNat a n x → t2.mem x = zS.mem x := fun x ⟨h1, h2⟩ => hMem x (by omega) fun hw => by
      simp only [transferBalanceWrites, inSpan, h8] at hw
      omega
    have e64 (a : UInt64) (hlo : STACK_MEM_HI.toNat ≤ a.toNat) (hup : a.toNat + 8 ≤ qv.toNat) :
        t2.readU64 a = zS.readU64 a := readU64_eq_of_mem_agree (by omega) (ag hlo hup)
    have eCl := e64 (ep.dataPtr + EpochOff.claimedQuote) (by omega) (by omega)
    have ePd := e64 (cfg.dataPtr + RewOff.pendingClaims) (by omega) (by omega)
    have eRl := e64 (cfg.dataPtr + RewOff.rolloverQuote) (by omega) (by omega)
    exact ⟨(readU32_eq_of_mem_agree (by omega) (ag (by omega) (by omega))).trans zS_magic,
      (e64 _ (by omega) (by omega)).trans zS_rcLam, (e64 _ (by omega) (by omega)).trans zS_bdLam,
      (e64 _ (by omega) (by omega)).trans zS_bids, (congrArg UInt64.toNat eCl).trans zS_clNat,
      by
        rw [ePd, eRl, zS_pdNat, zS_rlNat]
        have := sw.pend
        omega,
      (congrArg UInt64.toNat ePd).trans zS_pdNat, (congrArg UInt64.toNat eRl).trans zS_rlNat,
      fun hfin => UInt64.toNat_inj.mp (by
        change (t2.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
          (t.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat
        rw [eCl, zS_clNat, show dustNat = _ from ite_eq_left hfin]
        have := sw.claim
        omega),
      hPos, hZero, (readPubkey_eq_of_mem_agree (by omega) (ag (by omega) (by omega))).trans zS_bkp⟩
  by_cases hc : payout > 0
  · rw [ite_eq_left hc]
    have hpos : 0 < payout.toNat := UInt64.lt_iff_toNat_lt.mp hc
    have R := hp hpos
    have memS {a sz : UInt64} (h : au.toNat ≤ a.toNat) : memEqRange zS.mem t.mem a sz :=
      fun x hx => IS_full.2.2 x (wepoch_disj gp (a := x) (n := 1) (Or.inr (Or.inr (Or.inr (Or.inr (by
        have := hx.1
        omega))))) x ⟨Nat.le_refl _, Nat.lt_add_one _⟩)
    obtain ⟨_, _, _, _, kA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bV, bD⟩ :=
      acct_reads (memS (a := tp) (by omega)) (memS (a := qv) (by omega)) (memS (a := qm) (by omega))
        (memS (a := dt) (by omega)) (memS (a := au) (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have spl := transfer_transport R.spl IS_full.1 R.base R.linked (memS (by omega))
      (memS (by omega)) (memS (by omega)) (memS (by omega)) (memS (by omega))
    have rK := IS_full.rdPk cfg.keyPtr (by omega) (wepoch_disj gp (by omega))
    obtain ⟨t1, run1, post⟩ := tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr) spl
      ⟨IS_full.2.1 ▸ (room hpos).1, IS_full.2.1 ▸ (room hpos).2⟩ ⟨by omega, by omega⟩
      (IS_full.1.2.1 ▸ R.callerLen) (pda_transport IS_full cfg au rK kA _ R.pda) (kA ▸ R.off)
    refine seq_ld rfl ?_
    rw [IS_full.rd8 (cfg.dataPtr + RewOff.quoteDecimals) (wepoch_disj gp (by omega))]
    refine seq_ld rfl ?_
    rw [IS_full.rd8 (cfg.dataPtr + RewOff.pdaBump) (wepoch_disj gp (by omega))]
    refine seq_u ⟨t1, run1, post⟩ fun t2 post => seq_ld rfl ⟨_, rfl, ?_, ?_⟩
    · exact TailPost.logs _ (fin
        (fun x hx hnw => post.memory x fun h => h.elim (fun hl => absurd hx (by omega)) hnw)
        (fun _ => ⟨bV ▸ post.sourceBalance, bD ▸ post.destBalance⟩)
        (fun hz => absurd hpos (hz ▸ fun h => absurd h (by decide))))
    · exact fun x hx => (post.memory x fun hw => hx (hw.elim Or.inl (fun h => Or.inr (Or.inr h)))).trans
        (IS_full.2.2 x fun hw => hx (Or.inr (Or.inl hw)))
  · simp only [hc, ↓reduceIte]
    refine seq_ld rfl ⟨_, rfl, ?_, fun x hx => IS_full.2.2 x (fun hw => hx (Or.inr (Or.inl hw)))⟩
    exact TailPost.logs _ (fin (fun _ _ _ => rfl) (fun h => (hc (UInt64.lt_iff_toNat_lt.mpr h)).elim)
      fun _ => ⟨IS_full.rd64 _ (by omega) (wepoch_disj gp (by omega)),
        IS_full.rd64 _ (by omega) (wepoch_disj gp (by omega))⟩)
end Percolator.Verify.AbstractRewardClaimTail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardClaimTail."
