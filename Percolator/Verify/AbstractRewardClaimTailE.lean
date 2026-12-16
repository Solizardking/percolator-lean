import Percolator.Verify.AbstractRewardClaimTailD
namespace Percolator.Verify.AbstractRewardClaimTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimExists
open LeanSVM.Verify.ConstructiveAuto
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
    AbstractRewardClaimExists.reward_claim_model_enabled reach settledM pre post owner amount receipt denom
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
      split
      all_goals omega
    · rw [← hPaid, ← hClaimed, hr]
      exact hRollRoom (hTot ▸ htb) (hTot ▸ hAmt ▸ hcb)
  have r0 (a0 : amount = 0) : (0 : UInt64).toNat = m.pot * amount / (m.tot + m.virt) := by simp [a0]
  obtain ⟨u, run, CP⟩ := handleClaimQuote_exists valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
    (fun hz => swBuild 0 (r0 (by omega)))
    (fun _ _ => ⟨hsum, hfl ▸ payLt⟩) (fun r _ _ hr => swBuild r (hr.trans hfl))
    (fun r _ _ hr _ => by
      rw [hfl] at hr
      exact ⟨base, linked, callerLen, hClaimed ▸ hPaid ▸ hr ▸ claimLe,
        by
          rw [hr]
          omega,
        spl0.reamount (hVault ▸ hr ▸ payLe) (hr ▸ credit), pda, off⟩)
  have key : ∃ r : UInt64, r.toNat = m.pot * amount / (m.tot + m.virt) ∧
      TailPost cfg ep rc bd qv dt s u (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r := by
    by_cases hp : 0 < amount ∧ 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
    · have hr := UInt64.toNat_ofNat_of_lt payLt
      exact ⟨_, hr, CP.2.2.2.2.1 (by omega) hp.2 _ (hr.trans hfl.symm)⟩
    · exact ⟨0, r0 (by omega), CP.2.2.2.2.2 (fun h => hp ⟨by omega, h.2⟩)⟩
  obtain ⟨r, hr, c1, c2, c3, _, hClQ, hBuck, hPendEq, hRollEq, hFinCl, posImp, zeroImp, kk⟩ := key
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
      · rw [(zeroImp (UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos hrp))).1, tv, hVault, ← hr]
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
end Percolator.Verify.AbstractRewardClaimTail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardClaimTail."
