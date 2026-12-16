import Percolator.Verify.AbstractRewardSinkWire
/-!
Data-length invariance and zero-growth lemmas for the native wSOL sink CPI proposal
`settlementNativeSinkMem`.
-/
namespace Percolator.Verify.AbstractRewardSinkLens
open LeanSVM LeanSVM.Verify
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountNativePost
open Percolator.Verify.AbstractRewardAccountCpiInputs (sinkTokenMem settlementNativeSinkMem)
open Percolator.Verify.AbstractRewardBurnPre Percolator.Verify.AbstractRewardSinkPre
open Percolator.Verify.AbstractRewardSinkFields Percolator.Verify.AbstractRewardSinkBounds
open Percolator.Verify.AbstractRewardSinkSbuf
private theorem sinkMem_readU64_disj {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amt q : UInt64} (gw : NativeSinkWordGeometry src dst) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (h1 : q.toNat + 8 ≤ (src.dataPtr + 64).toNat ∨ (src.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h2 : q.toNat + 8 ≤ (dst.dataPtr + 64).toNat ∨ (dst.dataPtr + 64).toNat + 8 ≤ q.toNat)
    (h3 : q.toNat + 8 ≤ src.lamportsPtr.toNat ∨ src.lamportsPtr.toNat + 8 ≤ q.toNat)
    (h4 : q.toNat + 8 ≤ dst.lamportsPtr.toNat ∨ dst.lamportsPtr.toNat + 8 ≤ q.toNat) :
    memReadU64 (settlementNativeSinkMem mem src dst amt) q = memReadU64 mem q := by
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkLamports hq h4.symm,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceLamports hq h3.symm,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount hq h2.symm,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount hq h1.symm]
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
  obtain ⟨hS, hB, _, hsp2, hsp1⟩ := sinkBuf_arith hz
  have gw := sink_words (z := z) pre
  have offs (acc : AccountView) (h : acc.toNat + 152 < 2 ^ 64) :
      (acc + 88).toNat = acc.toNat + 88 ∧ ((acc + 88) + 64).toNat = acc.toNat + 152 ∧
      (acc + 72).toNat = acc.toNat + 72 := by
    have h88 := TokenCpiBridge.u64_add_val (a := acc) (b := 88) (k := 88) rfl (by omega)
    have := TokenCpiBridge.u64_add_val (a := acc + 88) (b := 64) (k := 64) rfl (by omega)
    exact ⟨h88, by omega, TokenCpiBridge.u64_add_val rfl (by omega)⟩
  obtain ⟨hE88, (hE152 : ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64).toNat = _),
    (hE72 : (sinkF0 z (v L.targetEscrowKey)).lamportsPtr.toNat = _)⟩ := offs (v L.targetEscrowKey) (by omega)
  obtain ⟨hY88, (hY152 : ((sinkD0 z y).dataPtr + 64).toNat = _),
    (hY72 : (sinkD0 z y).lamportsPtr.toNat = _)⟩ := offs y (by omega)
  have hB104 := TokenCpiBridge.u64_add_val (a := sinkBuf z) (b := 104) (k := 104) rfl (by omega)
  have hB160 := TokenCpiBridge.u64_add_val (a := sinkBuf z + 104) (b := 56) (k := 56) rfl (by omega)
  have hB216 := TokenCpiBridge.u64_add_val (a := sinkBuf z + 104 + 56) (b := 56) (k := 56) rfl (by omega)
  have hB272 := TokenCpiBridge.u64_add_val (a := sinkBuf z + 104 + 56 + 56) (b := 56) (k := 56) rfl (by omega)
  have lamEq (acc : AccountView) : (acc + 72) + 8 = acc + 80 := by
    simp only [u64_add_assoc]
    rfl
  have infoDisj (ip : Ptr) (dlen : UInt64) (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat)
      (hd : memReadU64 u.mem (ip + 16) = dlen) :
      memReadU64 (settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) (ip + 16) = dlen := by
    have h16 := TokenCpiBridge.u64_add_val (a := ip) (b := 16) (k := 16) rfl (by omega)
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
      (hLe : z.readU64 (acc + 80) ≤ MAX_ACCOUNT_DATA_LEN)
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
    have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) hLo (by svm_frame_arith)
    have hL8 : ((expectedCpiInfo z ip acc).lamportsPtr + 8).toNat = acc.toNat + 80 := by
      change ((acc + 72) + 8).toNat = _
      rw [lamEq]
      exact TokenCpiBridge.u64_add_val (a := acc) (b := 80) (k := 80) rfl (by omega)
    have hU : memReadU64 u.mem ((expectedCpiInfo z ip acc).lamportsPtr + 8) =
        (expectedCpiInfo z ip acc).dataLen := by
      change memReadU64 u.mem ((acc + 72) + 8) = _
      rw [lamEq]
      exact (sinkReadU64_acc hz hw _ hs.1 hs.2).trans (burnReadU64_z hz _ hs.1 hs.2).symm
    exact ⟨infoDisj ip _ hip hdec', hU,
      (sinkMem_readU64_disj gw (by omega) (by omega) (by omega) (by omega) (by omega)).trans hU, hLe⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (sink_len_eq pre hz (by omega) (by omega) pre.escSize ▸
        (by decide : (165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN)) hdec
  · exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (sink_len_eq pre hz (by omega) (by omega) pre.mintSize ▸
        (by decide : (82 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN)) hdec
  · exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (sink_len_eq pre hz (by omega) (by omega) pre.sinkSize ▸
        (by decide : (165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN)) hdec
  · exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (sink_inits inv pre hz hw).2.2.2.2 hdec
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
end Percolator.Verify.AbstractRewardSinkLens
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSinkLens."
