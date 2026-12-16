import Percolator.Verify.AbstractRewardSinkFields
/-!
Invariant-derived token and lamport bounds (`debit`, `credit`, `nativeDebit`, `nativeCredit`),
initialization/decimal checks, and settlement footprint separation for native wSOL sink CPI.
-/
namespace Percolator.Verify.AbstractRewardSinkBounds
open LeanSVM LeanSVM.Verify
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardAccountCpiInputs (sinkTokenMem)
open Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardSinkPre
open Percolator.Verify.AbstractRewardSinkFields
private theorem escBacked {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y) :
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat ≤
      ((t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64)).toNat := by
  have htot : ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat =
      (dbWord c e EpochOff.totalBids).toNat :=
    congrArg Epoch.totalBids (pre.reads.activeData e pre.active)
  have htarget : (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) =
      dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF := pre.reads.target
  rw [htot, htarget]
  exact inv.accounting.targetBacking e pre.active
theorem sink_esc_debit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat ≤
      (memReadU64 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64)).toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  change _ ≤ (memReadU64 u.mem ((v L.targetEscrowKey).dataPtr + 64)).toNat
  rw [sinkReadU64_acc hz hw _ hs.1 hs.2]
  exact escBacked inv pre
theorem sink_dst_credit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    (memReadU64 (memWriteU64 u.mem (src.dataPtr + 64)
      (memReadU64 u.mem (src.dataPtr + 64) - amt)) (dst.dataPtr + 64)).toNat +
      amt.toNat < 2 ^ 64 := by
  dsimp only
  have gw := sink_words (z := z) pre
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sinkAmount gw.amounts]
  have hdeb := escBacked inv pre
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hsY := accDataSpan (acc := y) (off := 64) (w := 8) (by omega) (by svm_frame_arith)
  have hY : memReadU64 u.mem ((sinkD0 z y).dataPtr + 64) =
      (t.serialize L c).readU64 (y.dataPtr + 64) :=
    sinkReadU64_acc hz hw _ hsY.1 hsY.2
  rw [hY]
  have hroom := pre.sinkBalHeadroom
  omega
theorem sink_native_debit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    amt.toNat ≤ (memReadU64 (sinkTokenMem u.mem src dst amt) src.lamportsPtr).toNat := by
  dsimp only
  have gw := sink_words (z := z) pre
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount gw.sourceLamports gw.sinkSource,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sourceLamports gw.sourceSource]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsL := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 72) (w := 8)
    (by omega) (by svm_frame_arith)
  have hL : memReadU64 u.mem (sinkF0 z (v L.targetEscrowKey)).lamportsPtr =
      (t.serialize L c).readU64 (v L.targetEscrowKey + 72) :=
    sinkReadU64_acc hz hw _ hsL.1 hsL.2
  rw [hL]
  exact Nat.le_trans (escBacked inv pre) pre.escNativeLamports
theorem sink_native_credit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    (memReadU64 (sinkTokenMem u.mem src dst amt) dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 := by
  dsimp only
  have gw := sink_words (z := z) pre
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount gw.sinkLamports gw.sinkSink,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sinkLamports gw.sourceSink]
  have hdeb := escBacked inv pre
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsYL := accSpanOfBounds (acc := y) (off := 72) (w := 8) (by omega) (by svm_frame_arith)
  have hYL : memReadU64 u.mem (sinkD0 z y).lamportsPtr = (t.serialize L c).readU64 (y + 72) :=
    sinkReadU64_acc hz hw _ hsYL.1 hsYL.2
  rw [hYL]
  have hnat := pre.escNativeLamports
  have hroom := pre.sinkLamHeadroom
  omega
theorem sink_inits {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    u.mem ((sinkM0 z m).dataPtr + 45) = 1 ∧
      u.mem ((sinkM0 z m).dataPtr + 44) =
        u.mem (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).dataPtr + 9) ∧
      u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 108) = 1 ∧
      u.mem ((sinkD0 z y).dataPtr + 108) = 1 ∧
      (sinkA0 z au).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hm45 := accDataSpan (acc := m) (off := 45) (w := 1) (by omega) (by svm_frame_arith)
  have hm44 := accDataSpan (acc := m) (off := 44) (w := 1) (by omega) (by svm_frame_arith)
  have he108 := accDataSpan (acc := v L.targetEscrowKey) (off := 108) (w := 1)
    (by omega) (by svm_frame_arith)
  have hy108 := accDataSpan (acc := y) (off := 108) (w := 1) (by omega) (by svm_frame_arith)
  have hau := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
  refine ⟨(sinkAccMem hz hw _ hm45.1).trans pre.mintInit,
    (sinkAccMem hz hw _ hm44.1).trans (pre.mintDecimals.trans (sinkOpcodeAmtDec hw).2.2.2.symm),
    (sinkAccMem hz hw _ he108.1).trans (pre.escInit.trans inv.custody.targetInitialized),
    (sinkAccMem hz hw _ hy108.1).trans pre.sinkInit, ?_⟩
  change z.readU64 (au + 80) ≤ MAX_ACCOUNT_DATA_LEN
  rw [burnReadU64_z hz _ hau.1 hau.2]
  exact pre.auSizeLe
theorem sink_geometry {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : SinkPre a e L c t v au m p y) :
    (∀ q ∈ settleNativeWords (v L.targetEscrowKey) y, q.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ x, Sp q 8 x → ¬ WsettleAccounts (v L.cfgKey) (v e) x) ∧
    (∀ x, Sp (v L.cfgKey).dataPtr 400 x ∨ Sp (v e).dataPtr 112 x →
      ¬ WsettleNativeCpi (v L.targetEscrowKey) y x) := by
  have dp := settleDpFacts (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p y pre.geo
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have hE64 := dp.dEscB
  have hY64 := dp.dSinkB
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have hE72 := u64_add_toNat_noWrap (a := v L.targetEscrowKey) (b := 72) (by omega)
  have hY72 := u64_add_toNat_noWrap (a := y) (b := 72) (by omega)
  constructor
  · intro q hq
    simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals refine ⟨by omega, fun x hx hacc => ?_⟩
    all_goals rcases hacc with hstk | hcfg | hep
    all_goals unfold Sp at *
    all_goals omega
  · intro x hce hnat
    rcases hnat with hstk | ⟨q, hq, hxq⟩
    · rcases hce with hcfg | hep
      all_goals unfold Sp at *
      all_goals omega
    · simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals rcases hce with hcfg | hep
      all_goals unfold Sp at *
      all_goals omega
end Percolator.Verify.AbstractRewardSinkBounds
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSinkBounds."
