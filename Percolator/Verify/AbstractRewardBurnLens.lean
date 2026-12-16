import Percolator.Verify.AbstractRewardBurnWire
/-!
Data-length invariance and zero-growth lemmas for the SPL burn CPI proposal `settlementBurnMem`.
-/
namespace Percolator.Verify.AbstractRewardBurnLens
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountCpiInputs (settlementBurnMem)
open Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardBurnFields
variable {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
  {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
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
theorem sizes (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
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
  intro F0 M0 N0 P0 i hi
  have hdec : memReadU64 u.mem (i.infoPtr + 16) = i.dataLen :=
    ConstructiveAuto.decodedDataLen u.mem (burnBuf z + 88) 3 hi
  rw [burnInfosEq hw] at hi
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hb := (burnScratchBudget hz).bNat
  have hsp1 := hz.room.1
  have hsp2 := hz.room.2
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hEscD : (F0.dataPtr + 64).toNat = (v L.targetEscrowKey).toNat + 152 := by
    have h88 := addOffNat (v L.targetEscrowKey) 88 88 rfl (by omega)
    exact (addOffNat (v L.targetEscrowKey + 88) 64 64 rfl (by omega)).trans (by omega)
  have hMintD : (M0.dataPtr + 36).toNat = m.toNat + 124 := by
    have h88 := addOffNat m 88 88 rfl (by omega)
    exact (addOffNat (m + 88) 36 36 rfl (by omega)).trans (by omega)
  have hB88 := addOffNat (burnBuf z) 88 88 rfl (by omega)
  have hB144 := addOffNat (burnBuf z + 88) 56 56 rfl (by omega)
  have hB200 := addOffNat (burnBuf z + 88 + 56) 56 56 rfl (by omega)
  have slotOk (ip : Ptr) (acc : AccountView)
      (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
      (hNW : acc.toNat + 88 < 2 ^ 64)
      (hD1 : acc.toNat + 88 ≤ (v L.targetEscrowKey).toNat + 152 ∨
        (v L.targetEscrowKey).toNat + 160 ≤ acc.toNat + 80)
      (hD2 : acc.toNat + 88 ≤ m.toNat + 124 ∨ m.toNat + 132 ≤ acc.toNat + 80)
      (hLe : z.readU64 (acc + 80) ≤ MAX_ACCOUNT_DATA_LEN)
      (hdec' : memReadU64 u.mem (ip + 16) = z.readU64 (acc + 80)) :
      memReadU64 P0 (ip + 16) = z.readU64 (acc + 80) ∧
      memReadU64 u.mem (acc + 72 + 8) = z.readU64 (acc + 80) ∧
      memReadU64 P0 (acc + 72 + 8) = z.readU64 (acc + 80) ∧
      z.readU64 (acc + 80) ≤ MAX_ACCOUNT_DATA_LEN := by
    rw [show acc + 72 + 8 = acc + 80 from u64_add_assoc acc 72 8]
    have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    have hU := (burnReadU64_acc hz hw _ hs.1 hs.2).trans (burnReadU64_z hz _ hs.1 hs.2).symm
    have hI := addOffNat ip 16 16 rfl (by omega)
    have hL := addOffNat acc 80 80 rfl (by omega)
    exact ⟨(burnMem_readU64_disj (by omega) (by omega) (by omega) (by omega) (by omega)).trans hdec',
      hU, (burnMem_readU64_disj (by omega) (by omega) (by omega) (by omega) (by omega)).trans hU,
      hLe⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact slotOk (burnBuf z + 88) (v L.targetEscrowKey) (by omega) (by omega) (by omega)
      (by omega) (by omega) ((show z.readU64 _ = 165 from burn_esc_len inv pre hz hw).symm ▸ by decide) hdec
  · exact slotOk (burnBuf z + 88 + 56) m (by omega) (by omega) (by omega) (by omega) (by omega)
      ((show z.readU64 _ = 82 from burn_mint_len inv pre hz hw).symm ▸ by decide) hdec
  · have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact slotOk (burnBuf z + 88 + 56 + 56) au (by omega) (by omega) (by omega) (by omega)
      (by omega) ((burnReadU64_z hz _ hs.1 hs.2).symm ▸ pre.auSizeLe) hdec
theorem lens (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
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
end Percolator.Verify.AbstractRewardBurnLens
#print axioms Percolator.Verify.AbstractRewardBurnLens.sizes
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardBurnLens."
