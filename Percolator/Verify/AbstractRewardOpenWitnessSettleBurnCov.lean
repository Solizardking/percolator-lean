import Percolator.Verify.AbstractRewardBurnStage
import Percolator.Verify.AbstractRewardSinkCover
import Percolator.Verify.AbstractRewardOpenWitnessPost5

/-!
Writable-window coverage for the SPL burn CPI proposal `settlementBurnMem`, exact write-set
isolation of `settleWrites`, and split/geometry lemmas for `SettleEpoch` SPL burn replay.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeStage Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountCpiInputs (settlementBurnMem)
open Percolator.Verify.AbstractRewardBurnPre Percolator.Verify.AbstractRewardBurnFields
open Percolator.Verify.AbstractRewardBurnWire Percolator.Verify.AbstractRewardBurnLens
open Percolator.Verify.AbstractRewardBurnStage
open Percolator.Verify.AbstractRewardSinkCover (cpiMetaAllowsWrite_of_calleeWritable)
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessPost3 Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx Percolator.Verify.AbstractRewardOpenWitnessSettlePre
open Percolator.Verify.AbstractRewardOpenWitnessSettleGuards Percolator.Verify.AbstractRewardOpenWitnessPost5

private theorem subLt (base off : Ptr) (k : Nat) (ho : off.toNat = k)
    (hk : k + 8 < 2 ^ 64) (hNo : base.toNat + k + 8 ≤ 2 ^ 64) {x : Ptr} (hx : inSpanNat (base + off) 8 x) :
    x - base < UInt64.ofNat (k + 8) := by
  have hadd : (base + off).toNat = base.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), ho]
  unfold inSpanNat at hx
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [u64_sub_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  omega

/-- Writable-window coverage for both words modified by `settlementBurnMem`:
escrow token balance (`esc + 64`) and target mint supply (`mint + 36`). -/
theorem burnCovered {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementBurnMem u.mem F0 M0 N0
    let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
    ∀ q ∈ [F0.dataPtr + 64, M0.dataPtr + 36], ∀ x, inSpanNat q 8 x →
      ((I0.infos.filterMap (cpiWriteWindowOf u.mem P0 I0 · (cpiModeOf u I0))).any (·.contains x)) = true := by
  dsimp only
  have hInfos := burnInfosEq hw
  have hSizes := sizes inv pre hz hw
  obtain ⟨_, hW0, hW1, _⟩ := privBurn inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hOwnF := burn_esc_owner inv pre hz hw
  have hOwnM := burn_mint_owner inv pre hz hw
  have hLenF := burn_esc_len inv pre hz hw
  have hLenM := burn_mint_len inv pre hz hw
  have hMemF : expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey) ∈
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).infos := by
    rw [hInfos]
    simp
  have hMemM : expectedCpiInfo z (burnBuf z + 88 + 56) m ∈
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).infos := by
    rw [hInfos]
    simp
  have hPF := (hSizes _ hMemF).1
  have hPM := (hSizes _ hMemM).1
  let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
  let P0 := settlementBurnMem u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))
    (expectedCpiInfo z (burnBuf z + 88 + 56) m)
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
  have coverOne (info : CpiAccountInfo) (len : UInt64) (hMem : info ∈ I0.infos)
      (hAl : cpiMetaAllowsWrite u.mem I0 info = true)
      (hOwn : memEq32 u.mem info.ownerPtr I0.progKeyPtr = true)
      (hLen : info.dataLen = len) (hCpi : cpiWritebackDataLen len len = len)
      (hProp : memReadU64 P0 (info.infoPtr + 16) = info.dataLen)
      (x : Ptr) (hHit : x - info.dataPtr < len) :
      ((I0.infos.filterMap (cpiWriteWindowOf u.mem P0 I0 · (cpiModeOf u I0))).any (·.contains x)) = true := by
    apply List.any_eq_true.mpr
    let w : CpiWriteWindow :=
      { lamportsPtr := info.lamportsPtr, lamportsAllowed := true, ownerPtr := info.ownerPtr
        infoPtr := info.infoPtr, dataPtr := info.dataPtr, maxLen := len, isOwned := true }
    have hwSome : cpiWriteWindowOf u.mem P0 I0 info (cpiModeOf u I0) = some w := by
      unfold cpiWriteWindowOf
      simp only [w, hAl, hOwn, hProp, hLen, Bool.not_true, Bool.false_eq_true, Bool.or_true,
        Bool.true_or, ↓reduceIte]
      rw [hCpi]
    have hCont : w.contains x = true := by
      unfold CpiWriteWindow.contains
      dsimp only [w]
      simp [decide_eq_true hHit]
    exact ⟨w, List.mem_filterMap.mpr ⟨info, hMem, hwSome⟩, hCont⟩
  have hE88 : (v L.targetEscrowKey + 88).toNat = (v L.targetEscrowKey).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hM88 : (m + 88).toNat = m.toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  intro q hq x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · refine coverOne _ 165 hMemF (cpiMetaAllowsWrite_of_calleeWritable hW0) hOwnF hLenF (by decide) hPF x ?_
    have h1 := subLt (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr 64 64 rfl
      (by decide) (by
        change (v L.targetEscrowKey + 88).toNat + 64 + 8 ≤ 2 ^ 64
        omega) hx
    exact UInt64.lt_trans h1 (by decide)
  · refine coverOne _ 82 hMemM (cpiMetaAllowsWrite_of_calleeWritable hW1) hOwnM hLenM (by decide) hPM x ?_
    have h1 := subLt (expectedCpiInfo z (burnBuf z + 88 + 56) m).dataPtr 36 36 rfl
      (by decide) (by
        change (m + 88).toNat + 36 + 8 ≤ 2 ^ 64
        omega) hx
    exact UInt64.lt_trans h1 (by decide)

/-- `settleWrites` modifies only `ep + 4` (1B), `ep + 72` (8B), and `cfg + 344..399` (56B). -/
theorem settleWrites_outside {cfg ep au esc tm tp sink : AccountView} {t z1 : SvmState}
    {qPot qp tot r : UInt64} (G : GeoS cfg ep au esc tm tp sink) {x : Ptr}
    (hSet : ¬ Sp (ep.dataPtr + EpochOff.settled) 1 x)
    (hQp : ¬ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x)
    (hCfg : ¬ Sp (cfg.dataPtr + 344) 56 x) :
    (settleWrites cfg ep t z1 qPot qp tot r).mem x = z1.mem x := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have h0 : FrW z1 z1 (fun _ => False) := fun _ _ => rfl
  have h1 := h0.w8 (ep.dataPtr + EpochOff.settled) 1 (fun _ h => Or.inr h)
  have h2 := h1.w64 (ep.dataPtr + EpochOff.quotePaid) qp (by
    have := hdp.dQp
    have : EpochOff.quotePaid.toNat = 72 := rfl
    omega) (fun _ h => Or.inr h)
  have h3 := h2.w64 (cfg.dataPtr + RewOff.activeQuote) 0 (by
    have := hdp.dAct
    have : RewOff.activeQuote.toNat = 360 := rfl
    omega) (fun _ h => Or.inr h)
  have h4 := h3.w64 (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp)) (by
      have := hdp.dRoll
      have : RewOff.rolloverQuote.toNat = 368 := rfl
      omega) (fun _ h => Or.inr h)
  have h5 := h4.w64 (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) (by
      have := hdp.dPend
      have : RewOff.pendingClaims.toNat = 376 := rfl
      omega) (fun _ h => Or.inr h)
  have h6 := h5.w64 (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp) (by
      have := hdp.dTotQ
      have : RewOff.totalQuoteSpent.toNat = 384 := rfl
      omega) (fun _ h => Or.inr h)
  have h7 := h6.w64 (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot) (by
      have := hdp.dTotB
      have : RewOff.totalTargetBurned.toNat = 392 := rfl
      omega) (fun _ h => Or.inr h)
  have h8 := h7.w64 (cfg.dataPtr + RewOff.reserveRateE6) r (by
    have := hdp.dRate
    have : RewOff.reserveRateE6.toNat = 344 := rfl
    omega) (fun _ h => Or.inr h)
  apply h8 x
  have dCfg := hdp.dCfg
  have h344 : (cfg.dataPtr + 344).toNat = cfg.toNat + 88 + 344 := by
    have : (344 : UInt64).toNat = 344 := rfl
    rw [u64_add_toNat_noWrap (by omega), dCfg, this]
  have dAct := hdp.dAct
  have dRoll := hdp.dRoll
  have dPend := hdp.dPend
  have dTotQ := hdp.dTotQ
  have dTotB := hdp.dTotB
  have dRate := hdp.dRate
  have cAct : RewOff.activeQuote.toNat = 360 := rfl
  have cRoll : RewOff.rolloverQuote.toNat = 368 := rfl
  have cPend : RewOff.pendingClaims.toNat = 376 := rfl
  have cTotQ : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have cTotB : RewOff.totalTargetBurned.toNat = 392 := rfl
  have cRate : RewOff.reserveRateE6.toNat = 344 := rfl
  intro hIn
  rcases hIn with (((((((hF | hS) | hQ) | hA) | hRo) | hPe) | hTQ) | hTB) | hRa
  · exact hF
  · exact hSet hS
  · exact hQp hQ
  · exact hCfg (by
      unfold Sp at hA ⊢
      omega)
  · exact hCfg (by
      unfold Sp at hRo ⊢
      omega)
  · exact hCfg (by
      unfold Sp at hPe ⊢
      omega)
  · exact hCfg (by
      unfold Sp at hTQ ⊢
      omega)
  · exact hCfg (by
      unfold Sp at hTB ⊢
      omega)
  · exact hCfg (by
      unfold Sp at hRa ⊢
      omega)

theorem not_inSpan_of_not_Sp {p x : Ptr} (h : ¬ Sp p 8 x) : ¬ inSpan p 8 x := h

private theorem bind_assoc_m {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok _ _ => rfl
  | err _ _ => rfl

theorem settleBurn_split_w (tp esc tm au : AccountView) (amount : UInt64) (key : Ptr) (bump : UInt8) :
    tokenBurnSigned tp esc tm au amount key bump = (do
      let args ← settleBurnStage tp esc tm au amount key bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc) := by
  unfold tokenBurnSigned settleBurnStage
  simp only [bind_assoc_m]
  rfl

theorem burnGeo {cfg ep au esc tm tp sink : AccountView} (G : GeoS cfg ep au esc tm tp sink) :
    (esc.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 ∧ (tm.dataPtr + 36).toNat = tm.toNat + 88 + 36 ∧
    (tm.dataPtr + 36).toNat + 8 ≤ 2 ^ 64 ∧ spansDisjoint (tm.dataPtr + 36) 8 (esc.dataPtr + 64) 8 := by
  have hdp := settleDpFacts _ _ _ _ _ _ _ G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dEscB := hdp.dEscB
  have dTm := hdp.dTm
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have c36 : (36 : UInt64).toNat = 36 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hTmD : (tm.dataPtr + 36).toNat = tm.toNat + 88 + 36 := by
    rw [u64_add_toNat_noWrap (by omega), dTm, c36]
  refine ⟨by omega, hTmD, by omega, ?_⟩
  unfold spansDisjoint
  omega

end Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov.burnCovered
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov.settleWrites_outside
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleBurnCov."
