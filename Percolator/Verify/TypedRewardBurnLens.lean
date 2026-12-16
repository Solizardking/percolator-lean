import Percolator.Verify.TypedRewardBurnWire

/-!
Data-length invariance and zero-growth lemmas for the SPL burn CPI proposal `settlementBurnMem`.
-/
namespace Percolator.Verify.TypedRewardBurnLens

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeStage Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountCpiInputs (settlementBurnMem)
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardBurnFields
open Percolator.Verify.TypedRewardBurnWire

private theorem burnMem_readU64_disj {mem : UInt64 → UInt8} {src mint : CpiAccountInfo}
    {amt p : UInt64}
    (h1 : p.toNat + 8 ≤ (src.dataPtr + 64).toNat ∨ (src.dataPtr + 64).toNat + 8 ≤ p.toNat)
    (h2 : p.toNat + 8 ≤ (mint.dataPtr + 36).toNat ∨ (mint.dataPtr + 36).toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hs : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hm : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (settlementBurnMem mem src mint amt) p = memReadU64 mem p := by
  unfold settlementBurnMem
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd1 : spansDisjoint (src.dataPtr + 64) 8 p 8 := by
    unfold spansDisjoint
    omega
  have hd2 : spansDisjoint (mint.dataPtr + 36) 8 p 8 := by
    unfold spansDisjoint
    omega
  rw [memReadU64_writeU64_disjoint _ _ _ _ hm hp hd2]
  exact memReadU64_writeU64_disjoint _ _ _ _ hs hp hd1

private theorem addOffNat (a b : UInt64) (k : Nat) (hb : b.toNat = k)
    (h : a.toNat + k < 2 ^ 64) : (a + b).toNat = a.toNat + k := by
  rw [u64_add_toNat_noWrap (by omega), hb]

theorem sizes {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementBurnMem u.mem F0 M0 N0
    ∀ i ∈ ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).infos,
      memReadU64 P0 (i.infoPtr + 16) = i.dataLen ∧
      memReadU64 u.mem (i.lamportsPtr + 8) = i.dataLen ∧
      memReadU64 P0 (i.lamportsPtr + 8) = i.dataLen ∧
      i.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  dsimp only
  intro i hi
  have hdec : memReadU64 u.mem (i.infoPtr + 16) = i.dataLen :=
    ConstructiveAuto.decodedDataLen u.mem (burnBuf z + 88) 3 hi
  have hinfos := burnInfosEq hw
  rw [hinfos] at hi
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have bg := burnScratchBudget hz
  have hb := bg.bNat
  have hsp1 := hz.room.1
  have hsp2 := hz.room.2
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hEscD : ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 64).toNat =
      (v L.targetEscrowKey).toNat + 152 := by
    change ((v L.targetEscrowKey + 88) + 64).toNat = _
    have h88 := addOffNat (v L.targetEscrowKey) 88 88 rfl (by omega)
    have h64 := addOffNat (v L.targetEscrowKey + 88) 64 64 rfl (by omega)
    omega
  have hMintD : ((expectedCpiInfo z (burnBuf z + 88 + 56) m).dataPtr + 36).toNat =
      m.toNat + 124 := by
    change ((m + 88) + 36).toNat = _
    have h88 := addOffNat m 88 88 rfl (by omega)
    have h36 := addOffNat (m + 88) 36 36 rfl (by omega)
    omega
  have hB88 := addOffNat (burnBuf z) 88 88 rfl (by omega)
  have hB144 := addOffNat (burnBuf z + 88) 56 56 rfl (by omega)
  have hB200 := addOffNat (burnBuf z + 88 + 56) 56 56 rfl (by omega)
  have slotOk (ip : Ptr) (acc : AccountView)
      (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
      (hNW : acc.toNat + 88 < 2 ^ 64)
      (hD1 : acc.toNat + 88 ≤ (v L.targetEscrowKey).toNat + 152 ∨
        (v L.targetEscrowKey).toNat + 160 ≤ acc.toNat + 80)
      (hD2 : acc.toNat + 88 ≤ m.toNat + 124 ∨ m.toNat + 132 ≤ acc.toNat + 80)
      (hLe : (expectedCpiInfo z ip acc).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
      (hU0 : memReadU64 u.mem (acc + 80) = (expectedCpiInfo z ip acc).dataLen)
      (hdec' : memReadU64 u.mem ((expectedCpiInfo z ip acc).infoPtr + 16) =
        (expectedCpiInfo z ip acc).dataLen) :
      memReadU64 (settlementBurnMem u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))
        (expectedCpiInfo z (burnBuf z + 88 + 56) m)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)))
        ((expectedCpiInfo z ip acc).infoPtr + 16) = (expectedCpiInfo z ip acc).dataLen ∧
      memReadU64 u.mem ((expectedCpiInfo z ip acc).lamportsPtr + 8) =
        (expectedCpiInfo z ip acc).dataLen ∧
      memReadU64 (settlementBurnMem u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey))
        (expectedCpiInfo z (burnBuf z + 88 + 56) m)
        ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)))
        ((expectedCpiInfo z ip acc).lamportsPtr + 8) = (expectedCpiInfo z ip acc).dataLen ∧
      (expectedCpiInfo z ip acc).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    have hI : ((expectedCpiInfo z ip acc).infoPtr + 16).toNat = ip.toNat + 16 :=
      addOffNat ip 16 16 rfl (by omega)
    have hLamEq : (expectedCpiInfo z ip acc).lamportsPtr + 8 = acc + 80 := by
      change (acc + 72) + 8 = _
      simp only [u64_add_assoc]
      rfl
    have hL : ((expectedCpiInfo z ip acc).lamportsPtr + 8).toNat = acc.toNat + 80 := by
      rw [hLamEq]
      exact addOffNat acc 80 80 rfl (by omega)
    have hU : memReadU64 u.mem ((expectedCpiInfo z ip acc).lamportsPtr + 8) =
        (expectedCpiInfo z ip acc).dataLen := by
      rw [hLamEq]
      exact hU0
    refine ⟨(burnMem_readU64_disj (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)).trans hdec', hU,
      (burnMem_readU64_disj (by omega) (by omega) (by omega) (by omega) (by omega)).trans hU, hLe⟩
  have accLenU (acc : AccountView) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
      (hNW : acc.toNat + 88 < 2 ^ 64) :
      memReadU64 u.mem (acc + 80) = (t.serialize L c).readU64 (acc + 80) := by
    have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact burnReadU64_acc hz hw _ hs.1 hs.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · have hLen := burn_esc_len inv pre hz hw
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (by
        rw [hLen]
        decide)
      (by
        rw [hLen]
        exact (accLenU _ (by omega) (by omega)).trans pre.escSize) hdec
  · have hLen := burn_mint_len inv pre hz hw
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (by
        rw [hLen]
        decide)
      (by
        rw [hLen]
        exact (accLenU _ (by omega) (by omega)).trans pre.mintSize) hdec
  · have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact slotOk _ _ (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (burn_au_len_le inv pre hz hw)
      ((accLenU _ (by omega) (by omega)).trans (burnReadU64_z hz _ hs.1 hs.2).symm) hdec

theorem lens {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let F0 := expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)
    let M0 := expectedCpiInfo z (burnBuf z + 88 + 56) m
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementBurnMem u.mem F0 M0 N0
    let I0 := (burnLayout z (v L.targetEscrowKey) m au).call.inv u
    cpiDataLensValid u.mem P0 I0 I0.infos = true ∧
      cpiTotalDataIncrease u.mem P0 I0 I0.infos = 0 := by
  dsimp only
  have h := sizes inv pre hz hw
  refine ⟨?_, ConstructiveAuto.cpiNoGrowth _ _ _ _ (fun i hi => (h i hi).1)⟩
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨a1, a2, a3, a4⟩ := h i hi
  simp [a1, a2, a3, a4]

end Percolator.Verify.TypedRewardBurnLens

#print axioms Percolator.Verify.TypedRewardBurnLens.sizes
#print axioms Percolator.Verify.TypedRewardBurnLens.lens
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnLens."
