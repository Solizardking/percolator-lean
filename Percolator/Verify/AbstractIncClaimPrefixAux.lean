import Percolator.Verify.AbstractIncClaimLayout
import Percolator.Verify.AbstractGovUnlockPrims

/-!
# Auxiliary Lemmas for Constructive `claimPrefix` Execution

Provides `ClaimMidMeta`, `claimPrefixWrites`, constructive `claimOpenSlot_ok`, and the tight
memory-frame and struct-readback lemma `claimPrefix_frame_and_reads`.
-/

namespace Percolator.Verify.AbstractIncClaimPrefixAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator.IncentivesModule Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.AbstractGovUnlockPrims Percolator.Verify.AbstractIncClaimLayout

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
  unfold claimOpenSlotNat at hFit
  have h1 : epoch.toNat * epochLen.toNat < 2 ^ 64 := by
    omega
  have h2 : genesis.toNat + (epoch * epochLen).toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_mul_eq h1]
    omega
  have h3 : (genesis + epoch * epochLen).toNat + epochLen.toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap h2, MathAuto.toNat_mul_eq h1]
    omega
  have h4 : (genesis + epoch * epochLen + epochLen).toNat + (submitGraceSlots epochLen).toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap h3, u64_add_toNat_noWrap h2, MathAuto.toNat_mul_eq h1, submitGraceSlots_toNat]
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
  have hSz1 : (b.acct 1).data.size = 104 := hP.size
  have hSz2 : (b.acct 2).data.size = 160 := hK.size
  have hSpan := And.intro (b.slot_spanValid (i := 1) (nd 1)).1 (b.slot_spanValid (i := 2) (nd 2)).1
  rw [hSz1, hSz2] at hSpan
  have hSpan1 : SpanValid (b.dataPtr 1) EpochPool.size := hSpan.1
  have hSpan2 : SpanValid (b.dataPtr 2) ReceiptCheckpoint.size := hSpan.2
  have hOk1 : ReceiptCheckpoint.set_hasClaimed (b.dataPtr 2) 1 sMd = .ok () s1 := rfl
  have hOk2 : EpochPool.set_totalMinted (b.dataPtr 1) ((poolRecord c cfg.poolKey).totalMinted + payout) s1 =
      .ok () mid := rfl
  have hFr1 := ReceiptCheckpoint.set_hasClaimed_memStackOr _ _ _ _ hOk1
  have hFr2 := EpochPool.set_totalMinted_memStackOr _ _ _ _
    (hSpan1.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)).2.1 hOk2
  have hFrAll : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)) :=
    ((hFrMd.weaken fun _ h => False.elim h).trans_same hFr1).trans_union hFr2
  have hDisj : spansDisjoint (b.dataPtr 1) EpochPool.size (b.dataPtr 2) ReceiptCheckpoint.size :=
    slots_disjoint
      (slot_data_span (i := 1) (nd 1) (by
        rw [hSz1]
        decide))
      (slot_data_span (i := 2) (nd 2) (by
        rw [hSz2]
        decide)) (by decide) (nd 1) (nd 2)
  have hChkMd : ReceiptCheckpoint.read sMd (b.dataPtr 2) = chkRecord c chkKey :=
    (ReceiptCheckpoint.read_eq_of_memStackOr hSpan2 hFrMd fun _ _ => id).trans hChkRec
  have hChk1 : ReceiptCheckpoint.read s1 (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } :=
    (ReceiptCheckpoint.set_hasClaimed_read (b.dataPtr 2) 1 hSpan2 hOk1).trans (by rw [hChkMd])
  have hChkMid : ReceiptCheckpoint.read mid (b.dataPtr 2) = { chkRecord c chkKey with hasClaimed := 1 } :=
    (ReceiptCheckpoint.read_eq_of_memStackOr hSpan2 (EpochPool.set_totalMinted_memStackOr_struct _ _ _ _ hSpan1 hOk2)
      fun _ => not_inSpan_of_spansDisjoint hDisj).trans hChk1
  have hPool1 : EpochPool.read s1 (b.dataPtr 1) = poolRecord c cfg.poolKey :=
    (EpochPool.read_eq_of_memStackOr hSpan1 (ReceiptCheckpoint.set_hasClaimed_memStackOr_struct _ _ _ _ hSpan2 hOk1)
      fun _ => not_inSpan_of_spansDisjoint (Or.symm hDisj)).trans
      ((EpochPool.read_eq_of_memStackOr hSpan1 hFrMd fun _ _ => id).trans hPoolRec)
  have hPoolMid : EpochPool.read mid (b.dataPtr 1) =
      { poolRecord c cfg.poolKey with totalMinted := (poolRecord c cfg.poolKey).totalMinted + payout } :=
    (EpochPool.set_totalMinted_read (b.dataPtr 1) _ hSpan1 hOk2).trans (by rw [hPool1])
  exact ⟨hFrAll, hChkMid, hPoolMid⟩

end Percolator.Verify.AbstractIncClaimPrefixAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimPrefixAux."
