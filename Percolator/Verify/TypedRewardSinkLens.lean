import Percolator.Verify.TypedRewardSinkWire

/-!
Data-length invariance and zero-growth lemmas for the native wSOL sink CPI proposal
`settlementNativeSinkMem`.
-/
namespace Percolator.Verify.TypedRewardSinkLens

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeStage Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountCpiInputs (sinkTokenMem settlementNativeSinkMem)
open Percolator.Verify.TypedRewardBurnPre Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkFields Percolator.Verify.TypedRewardSinkBounds
open Percolator.Verify.TypedRewardSinkSbuf Percolator.Verify.TypedRewardSinkWire

private theorem sinkMem_readU64_disj {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amt q : UInt64} (gw : NativeSinkWordGeometry src dst) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (h1 : q.toNat + 8 ≤ (src.dataPtr + 64).toNat ∨ (src.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h2 : q.toNat + 8 ≤ (dst.dataPtr + 64).toNat ∨ (dst.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h3 : q.toNat + 8 ≤ src.lamportsPtr.toNat ∨ src.lamportsPtr.toNat + 8 ≤ q.toNat)
    (h4 : q.toNat + 8 ≤ dst.lamportsPtr.toNat ∨ dst.lamportsPtr.toNat + 8 ≤ q.toNat) :
    memReadU64 (settlementNativeSinkMem mem src dst amt) q = memReadU64 mem q := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd1 : spansDisjoint (src.dataPtr + 64) 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd2 : spansDisjoint (dst.dataPtr + 64) 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd3 : spansDisjoint src.lamportsPtr 8 q 8 := by
    unfold spansDisjoint
    omega
  have hd4 : spansDisjoint dst.lamportsPtr 8 q 8 := by
    unfold spansDisjoint
    omega
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkLamports hq hd4,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceLamports hq hd3,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount hq hd2,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount hq hd1]

private theorem addOffNat (a b : UInt64) (k : Nat) (hb : b.toNat = k)
    (h : a.toNat + k < 2 ^ 64) : (a + b).toNat = a.toNat + k := by
  rw [u64_add_toNat_noWrap (by omega), hb]

theorem sinkSizes {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementNativeSinkMem u.mem F0 D0 N0
    ∀ i ∈ ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).infos,
      memReadU64 P0 (i.infoPtr + 16) = i.dataLen ∧
      memReadU64 u.mem (i.lamportsPtr + 8) = i.dataLen ∧
      memReadU64 P0 (i.lamportsPtr + 8) = i.dataLen ∧
      i.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  dsimp only
  intro i hi
  have hdec : memReadU64 u.mem (i.infoPtr + 16) = i.dataLen :=
    ConstructiveAuto.decodedDataLen u.mem (sinkBuf z + 104) 4 hi
  have hinfos := sinkInfosEq hw
  rw [hinfos] at hi
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨hS, hB, _, hsp2, hsp1⟩ := sinkBuf_arith hz
  have gw := sink_words (z := z) pre
  have hE88 := addOffNat (v L.targetEscrowKey) 88 88 rfl (by omega)
  have hE152 : ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64).toNat =
      (v L.targetEscrowKey).toNat + 152 := by
    change ((v L.targetEscrowKey + 88) + 64).toNat = _
    have := addOffNat (v L.targetEscrowKey + 88) 64 64 rfl (by omega)
    omega
  have hE72 : (sinkF0 z (v L.targetEscrowKey)).lamportsPtr.toNat =
      (v L.targetEscrowKey).toNat + 72 := by
    change (v L.targetEscrowKey + 72).toNat = _
    exact addOffNat (v L.targetEscrowKey) 72 72 rfl (by omega)
  have hY88 := addOffNat y 88 88 rfl (by omega)
  have hY152 : ((sinkD0 z y).dataPtr + 64).toNat = y.toNat + 152 := by
    change ((y + 88) + 64).toNat = _
    have := addOffNat (y + 88) 64 64 rfl (by omega)
    omega
  have hY72 : (sinkD0 z y).lamportsPtr.toNat = y.toNat + 72 := by
    change (y + 72).toNat = _
    exact addOffNat y 72 72 rfl (by omega)
  have hB104 := addOffNat (sinkBuf z) 104 104 rfl (by omega)
  have hB160 := addOffNat (sinkBuf z + 104) 56 56 rfl (by omega)
  have hB216 := addOffNat (sinkBuf z + 104 + 56) 56 56 rfl (by omega)
  have hB272 := addOffNat (sinkBuf z + 104 + 56 + 56) 56 56 rfl (by omega)
  have lamEq (acc : AccountView) : (acc + 72) + 8 = acc + 80 := by
    simp only [u64_add_assoc]
    rfl
  have infoDisj (ip : Ptr) (dlen : UInt64) (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat)
      (hd : memReadU64 u.mem (ip + 16) = dlen) :
      memReadU64 (settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) (ip + 16) = dlen := by
    have h16 := addOffNat ip 16 16 rfl (by omega)
    exact (sinkMem_readU64_disj gw (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans hd
  have slotOk (ip : Ptr) (acc : AccountView)
      (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
      (hNW : acc.toNat + 88 < 2 ^ 64)
      (hD1 : acc.toNat + 88 ≤ (v L.targetEscrowKey).toNat + 152 ∨
        (v L.targetEscrowKey).toNat + 160 ≤ acc.toNat + 80)
      (hD2 : acc.toNat + 88 ≤ y.toNat + 152 ∨ y.toNat + 160 ≤ acc.toNat + 80)
      (hD3 : acc.toNat + 88 ≤ (v L.targetEscrowKey).toNat + 72 ∨
        (v L.targetEscrowKey).toNat + 80 ≤ acc.toNat + 80)
      (hD4 : acc.toNat + 88 ≤ y.toNat + 72 ∨ y.toNat + 80 ≤ acc.toNat + 80)
      (hLe : (expectedCpiInfo z ip acc).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
      (hU0 : memReadU64 u.mem (acc + 80) = (expectedCpiInfo z ip acc).dataLen)
      (hdec' : memReadU64 u.mem ((expectedCpiInfo z ip acc).infoPtr + 16) =
        (expectedCpiInfo z ip acc).dataLen) :
      memReadU64 (settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)))
        ((expectedCpiInfo z ip acc).infoPtr + 16) = (expectedCpiInfo z ip acc).dataLen ∧
      memReadU64 u.mem ((expectedCpiInfo z ip acc).lamportsPtr + 8) =
        (expectedCpiInfo z ip acc).dataLen ∧
      memReadU64 (settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)))
        ((expectedCpiInfo z ip acc).lamportsPtr + 8) = (expectedCpiInfo z ip acc).dataLen ∧
      (expectedCpiInfo z ip acc).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    have hL8 : ((expectedCpiInfo z ip acc).lamportsPtr + 8).toNat = acc.toNat + 80 := by
      change ((acc + 72) + 8).toNat = _
      rw [lamEq]
      exact addOffNat acc 80 80 rfl (by omega)
    have hU : memReadU64 u.mem ((expectedCpiInfo z ip acc).lamportsPtr + 8) =
        (expectedCpiInfo z ip acc).dataLen := by
      change memReadU64 u.mem ((acc + 72) + 8) = _
      rw [lamEq]
      exact hU0
    exact ⟨infoDisj ip _ hip hdec', hU,
      (sinkMem_readU64_disj gw (by omega) (by omega) (by omega) (by omega) (by omega)).trans hU, hLe⟩
  have accLenU (acc : AccountView) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
      (hNW : acc.toNat + 88 < 2 ^ 64) :
      memReadU64 u.mem (acc + 80) = (t.serialize L c).readU64 (acc + 80) := by
    have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact sinkReadU64_acc hz hw _ hs.1 hs.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · have hLen : (sinkF0 z (v L.targetEscrowKey)).dataLen = 165 :=
      sink_len_eq pre hz (by omega) (by omega) pre.escSize
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (by
        rw [hLen]
        decide) (by
        rw [hLen]
        exact (accLenU _ (by omega) (by omega)).trans pre.escSize) hdec
  · have hLen : (sinkM0 z m).dataLen = 82 := sink_len_eq pre hz (by omega) (by omega) pre.mintSize
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (by
        rw [hLen]
        decide) (by
        rw [hLen]
        exact (accLenU _ (by omega) (by omega)).trans pre.mintSize) hdec
  · have hLen : (sinkD0 z y).dataLen = 165 := sink_len_eq pre hz (by omega) (by omega) pre.sinkSize
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (by
        rw [hLen]
        decide) (by
        rw [hLen]
        exact (accLenU _ (by omega) (by omega)).trans pre.sinkSize) hdec
  · have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (sink_inits inv pre hz hw).2.2.2.2
      ((accLenU _ (by omega) (by omega)).trans (burnReadU64_z hz _ hs.1 hs.2).symm) hdec

theorem sinkLens {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementNativeSinkMem u.mem F0 D0 N0
    let I0 := (sinkLayout z (v L.targetEscrowKey) m y au).call.inv u
    cpiDataLensValid u.mem P0 I0 I0.infos = true ∧
      cpiTotalDataIncrease u.mem P0 I0 I0.infos = 0 := by
  dsimp only
  have h := sinkSizes inv pre hz hw
  refine ⟨?_, ConstructiveAuto.cpiNoGrowth _ _ _ _ (fun i hi => (h i hi).1)⟩
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨a1, a2, a3, a4⟩ := h i hi
  simp [a1, a2, a3, a4]

end Percolator.Verify.TypedRewardSinkLens

#print axioms Percolator.Verify.TypedRewardSinkLens.sinkSizes
#print axioms Percolator.Verify.TypedRewardSinkLens.sinkLens
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkLens."
