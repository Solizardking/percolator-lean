import Percolator.Verify.TypedIncClaimLayout
import Percolator.Verify.TypedGovUnlockPrims

/-!
# Auxiliary Lemmas for Constructive `claimPrefix` Execution

Provides `ClaimMidMeta`, `claimPrefixWrites`, constructive `claimOpenSlot_ok`, and the tight
memory-frame and struct-readback lemma `claimPrefix_frame_and_reads`.
-/

namespace Percolator.Verify.TypedIncClaimPrefixAux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedIncClaimLayout

/-- Runtime fields preserved across `claimPrefix` (`getClockSlot` + `mulDiv64` + 2 writes). -/
structure ClaimMidMeta (s0 mid : SvmState) : Prop where
  stackRoom : StackRoom mid 369
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  txDataAllocated : mid.txDataAllocated = 0
  callerProgramId : mid.callerProgramId = s0.callerProgramId
  callerSlotPrivileges : mid.callerSlotPrivileges = s0.callerSlotPrivileges
  cpiBaselineMem : mid.cpiBaselineMem = none
  linkedCalleeProgs : mid.linkedCalleeProgs = []

/-- Exact two-field account write footprint of `claimPrefix`. -/
def claimPrefixWrites (pool chk : AccountView) (x : Ptr) : Prop :=
  inSpan (AccountView.dataPtr chk + ReceiptCheckpoint.hasClaimedOff) 1 x ∨
  inSpan (AccountView.dataPtr pool + EpochPool.totalMintedOff) 8 x

theorem claimOpenSlot_ok {genesis epochLen epoch : UInt64} {s : SvmState}
    (hFit : claimOpenSlotNat genesis.toNat epochLen.toNat epoch.toNat < 2 ^ 64) :
    ∃ es ee co : UInt64,
      claimOpenSlot genesis epochLen epoch s = .ok (es, ee, co) s ∧
      co.toNat = claimOpenSlotNat genesis.toNat epochLen.toNat epoch.toNat := by
  have h1 : epoch.toNat * epochLen.toNat < 2 ^ 64 := by
    unfold claimOpenSlotNat at hFit
    omega
  have h2 : genesis.toNat + (epoch * epochLen).toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_mul_eq h1]
    unfold claimOpenSlotNat at hFit
    omega
  have h3 : (genesis + epoch * epochLen).toNat + epochLen.toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap h2, MathAuto.toNat_mul_eq h1]
    unfold claimOpenSlotNat at hFit
    omega
  have h4 : (genesis + epoch * epochLen + epochLen).toNat + (submitGraceSlots epochLen).toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap h3, u64_add_toNat_noWrap h2, MathAuto.toNat_mul_eq h1, submitGraceSlots_toNat]
    unfold claimOpenSlotNat at hFit
    omega
  have hMul : checkedMul64 epoch epochLen s = .ok (epoch * epochLen) s :=
    (checkedMul64_ok_iff ..).mpr ⟨h1, rfl, MathAuto.toNat_mul_eq h1, rfl⟩
  have hA1 : checkedAdd64 genesis (epoch * epochLen) s = .ok (genesis + epoch * epochLen) s :=
    (checkedAdd64_ok_iff ..).mpr ⟨h2, rfl, u64_add_toNat_noWrap h2, rfl⟩
  have hA2 : checkedAdd64 (genesis + epoch * epochLen) epochLen s =
      .ok (genesis + epoch * epochLen + epochLen) s :=
    (checkedAdd64_ok_iff ..).mpr ⟨h3, rfl, u64_add_toNat_noWrap h3, rfl⟩
  have hA3 : checkedAdd64 (genesis + epoch * epochLen + epochLen) (submitGraceSlots epochLen) s =
      .ok (genesis + epoch * epochLen + epochLen + submitGraceSlots epochLen) s :=
    (checkedAdd64_ok_iff ..).mpr ⟨h4, rfl, u64_add_toNat_noWrap h4, rfl⟩
  refine ⟨genesis + epoch * epochLen, genesis + epoch * epochLen + epochLen,
    genesis + epoch * epochLen + epochLen + submitGraceSlots epochLen, ?_, ?_⟩
  · unfold claimOpenSlot
    apply bind_step hMul
    apply bind_step hA1
    apply bind_step hA2
    apply bind_step hA3
    rfl
  · rw [u64_add_toNat_noWrap h4, u64_add_toNat_noWrap h3, u64_add_toNat_noWrap h2,
      MathAuto.toNat_mul_eq h1, submitGraceSlots_toNat]
    rfl

theorem claimPrefix_frame_and_reads {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey}
    {c : Chain}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hP : IncPoolLive cfg c) (hK : IncChkLive cfg chkKey ownerKey c)
    (hPoolRec : EpochPool.read b.sPre (b.dataPtr 1) = poolRecord c cfg.poolKey)
    (hChkRec : ReceiptCheckpoint.read b.sPre (b.dataPtr 2) = chkRecord c chkKey)
    {sMd : SvmState} {payout : UInt64}
    (hFrMd : MemStackOr b.sPre sMd (fun _ => False)) :
    let s1 := sMd.writeU8 (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1
    let mid := s1.writeU64 (b.dataPtr 1 + EpochPool.totalMintedOff)
      ((poolRecord c cfg.poolKey).totalMinted + payout)
    MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)) ∧
    ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } ∧
    EpochPool.read mid (b.dataPtr 1) =
      { poolRecord c cfg.poolKey with
        totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } := by
  intro s1 mid
  have hSpan1 : SpanValid (b.dataPtr 1) EpochPool.size := by
    have hv := (b.slot_spanValid (i := 1) (nd 1)).1
    have hSz1 : (b.acct 1).data.size = EpochPool.size.toNat := hP.size
    simpa [hSz1] using hv
  have hSpan2 : SpanValid (b.dataPtr 2) ReceiptCheckpoint.size := by
    have hv := (b.slot_spanValid (i := 2) (nd 2)).1
    have hSz2 : (b.acct 2).data.size = ReceiptCheckpoint.size.toNat := hK.size
    simpa [hSz2] using hv
  have hFr1 : MemStackOr sMd s1 (inSpan (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1) := by
    intro x hx
    unfold s1 SvmState.writeU8
    dsimp only
    split
    · rename_i hEq
      have hX := beq_iff_eq.mp hEq
      subst hX
      have h4 : ReceiptCheckpoint.hasClaimedOff.toNat = 4 := rfl
      have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h2 := hSpan2.2
      have hAdd : (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff).toNat = (b.dataPtr 2).toNat + 4 :=
        u64_add_toNat_noWrap (by omega)
      exfalso
      exact hx (Or.inr ⟨Nat.le_refl _, by omega⟩)
    · rfl
  have hFr2 : MemStackOr s1 mid (inSpan (b.dataPtr 1 + EpochPool.totalMintedOff) 8) := by
    intro x hx
    have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
    have h104 : EpochPool.size.toNat = 104 := rfl
    have h2 := hSpan1.2
    have hAdd : (b.dataPtr 1 + EpochPool.totalMintedOff).toNat = (b.dataPtr 1).toNat + 64 :=
      u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span s1 _ x _ (by omega) fun hIn => hx (Or.inr hIn)
  have hFrAll : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)) :=
    ((hFrMd.weaken fun _ h => False.elim h).trans_same hFr1).trans_union hFr2
  have hSz1 : (b.acct ⟨1, by decide⟩).data.size = 104 := hP.size
  have hSz2 : (b.acct ⟨2, by decide⟩).data.size = 160 := hK.size
  have hDisj12 : spansDisjoint (b.dataPtr 2) ReceiptCheckpoint.size
      (b.dataPtr 1 + EpochPool.totalMintedOff) 8 :=
    slots_disjoint
      (slot_data_span (b := b) (i := ⟨2, by decide⟩) (nd ⟨2, by decide⟩)
        (w := ReceiptCheckpoint.size) (by
          rw [hSz2]
          decide))
      (slot_data_subspan (b := b) (i := ⟨1, by decide⟩) (nd ⟨1, by decide⟩)
        (off := EpochPool.totalMintedOff) (w := 8) (by
          rw [hSz1]
          decide))
      (by decide) (nd ⟨2, by decide⟩) (nd ⟨1, by decide⟩)
  have hDisj21 : spansDisjoint (b.dataPtr 1) EpochPool.size
      (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1 :=
    slots_disjoint
      (slot_data_span (b := b) (i := ⟨1, by decide⟩) (nd ⟨1, by decide⟩)
        (w := EpochPool.size) (by
          rw [hSz1]
          decide))
      (slot_data_subspan (b := b) (i := ⟨2, by decide⟩) (nd ⟨2, by decide⟩)
        (off := ReceiptCheckpoint.hasClaimedOff) (w := 1) (by
          rw [hSz2]
          decide))
      (by decide) (nd ⟨1, by decide⟩) (nd ⟨2, by decide⟩)
  have hChk1 : ReceiptCheckpoint.read s1 (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } := by
    have hChkMd : ReceiptCheckpoint.read sMd (b.dataPtr 2) = chkRecord c chkKey :=
      (ReceiptCheckpoint.read_eq_of_mem_agree hSpan2 fun x hx =>
        (hFrMd x fun hOr => hOr.elim (by
          have hL := hSpan2.1
          unfold inSpan at hx
          omega) id).symm).trans hChkRec
    exact (ReceiptCheckpoint.set_hasClaimed_read (b.dataPtr 2) 1 hSpan2
      (show ReceiptCheckpoint.set_hasClaimed (b.dataPtr 2) 1 sMd = .ok () s1 from rfl)).trans
      (by rw [hChkMd])
  have hChkMid : ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } :=
    (ReceiptCheckpoint.read_eq_of_mem_agree hSpan2 fun x hx =>
      (hFr2 x fun hOr => hOr.elim (by
        have hL := hSpan2.1
        unfold inSpan at hx
        omega) fun hIn => by
        unfold spansDisjoint at hDisj12
        unfold inSpan at hx hIn
        omega).symm).trans hChk1
  have hPool1 : EpochPool.read s1 (b.dataPtr 1) = poolRecord c cfg.poolKey := by
    have hP0 : EpochPool.read sMd (b.dataPtr 1) = poolRecord c cfg.poolKey :=
      (EpochPool.read_eq_of_mem_agree hSpan1 fun x hx =>
        (hFrMd x fun hOr => hOr.elim (by
          have hL := hSpan1.1
          unfold inSpan at hx
          omega) id).symm).trans hPoolRec
    exact (EpochPool.read_eq_of_mem_agree hSpan1 fun x hx =>
      (hFr1 x fun hOr => hOr.elim (by
        have hL := hSpan1.1
        unfold inSpan at hx
        omega) fun hIn => by
        unfold spansDisjoint at hDisj21
        unfold inSpan at hx hIn
        omega).symm).trans hP0
  have hPoolMid : EpochPool.read mid (b.dataPtr 1) =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } :=
    (EpochPool.set_totalMinted_read (b.dataPtr 1) ((poolRecord c cfg.poolKey).totalMinted + payout) hSpan1
      (show EpochPool.set_totalMinted (b.dataPtr 1) _ s1 = .ok () mid from rfl)).trans (by rw [hPool1])
  exact ⟨hFrAll, hChkMid, hPoolMid⟩

end Percolator.Verify.TypedIncClaimPrefixAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimPrefixAux."
