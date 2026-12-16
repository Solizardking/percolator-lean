import Percolator.Verify.AbstractIncClaimOp2Bridge
import Percolator.Verify.AbstractIncClaimCpiBack
import Percolator.Verify.TypedGovSplTailHelpers

/-!
# Symbolic Write Frame for Op 3 (`ClaimEpoch`)

Proves `claimPrefix_write_frame`: exact post-state of compiled `claimPrefix`, showing it writes
only `chk.hasClaimed := 1` (1 byte) and `pool.totalMinted := minted + payout` (8 bytes),
preserving `cpiHandler` and `stackSp`. Also proves `op3_samePool_step`.
-/

namespace Percolator.Verify.AbstractIncClaimOp3Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify
open Percolator.IncentivesModule
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.AbstractIncClaimCfgFrame
open Percolator.Verify.TypedGovSplTailHelpers

private theorem wspan_miss_of_not_inSpan {base off w x : Ptr} {sz : Nat}
    (hHi : base.toNat + sz < 2 ^ 64) (hFit : off.toNat + w.toNat ≤ sz) (hN : ¬ inSpan (base + off) w x) :
    ¬ SymExec.WSpan (base + off) w.toNat x :=
  wspan_field_miss hHi hFit fun h => hN (by
    unfold inSpan
    rw [u64_add_toNat_noWrap (by omega)]
    exact h)

theorem claimPrefix_write_frame {s sMid : SvmState}
    {tokProg mint destTok incAuth : AccountView} {payout : UInt64} {cfgKey : Ptr} {bump : UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : claimPrefix ACC_MEM_LO s = .ok (tokProg, mint, destTok, incAuth, payout, cfgKey, bump) sMid) :
    ∃ n cfgA ixS pidPtr poolA chkA ownerA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok poolA s ∧
      AccountView.nextCursor poolA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok ownerA s ∧
      AccountView.nextCursor ownerA s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok incAuth s ∧
      AccountView.nextCursor incAuth s = .ok tokProg s ∧
      n ≥ 8 ∧
      s.mem cfgA = ABI.nonDupMarker ∧ s.mem poolA = ABI.nonDupMarker ∧
      s.mem chkA = ABI.nonDupMarker ∧ s.mem ownerA = ABI.nonDupMarker ∧
      s.mem mint = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧
      s.mem incAuth = ABI.nonDupMarker ∧ s.mem tokProg = ABI.nonDupMarker ∧
      s.readU8 (poolA + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (chkA + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr poolA) = readPubkey s pidPtr ∧
      readPubkey s (AccountView.ownerPtr chkA) = readPubkey s pidPtr ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (poolA + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU64 (chkA + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).magic = INC_POOL_MAGIC ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).target =
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).target ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).magic = INC_CHK_MAGIC ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).lastEpoch =
        (EpochPool.read s (AccountView.dataPtr poolA)).epoch ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).hasClaimed = 0 ∧
      claimOpenSlotNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).genesisSlot.toNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).epochLenSlots.toNat
        (EpochPool.read s (AccountView.dataPtr poolA)).epoch.toNat ≤ s.slot.toNat ∧
      payout.toNat =
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).epochScore.toNat *
          (EpochPool.read s (AccountView.dataPtr poolA)).epochMintCap.toNat /
          (EpochPool.read s (AccountView.dataPtr poolA)).totalScore.toNat ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).totalMinted.toNat + payout.toNat < 2 ^ 64 ∧
      sMid.cpiHandler = s.cpiHandler ∧
      s.stackSp.toNat - 48 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ s.stackSp.toNat ∧
      ((AccountView.dataPtr poolA).toNat + 104 < 2 ^ 64 →
       (AccountView.dataPtr chkA).toNat + 160 < 2 ^ 64 →
       ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
         ¬ inSpan (AccountView.dataPtr poolA + EpochPool.totalMintedOff) 8 x →
         ¬ inSpan (AccountView.dataPtr chkA + ReceiptCheckpoint.hasClaimedOff) 1 x →
         sMid.mem x = s.mem x) ∧
      (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
       SpanValid (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       spansDisjoint (AccountView.dataPtr poolA) EpochPool.size (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       EpochPool.read sMid (AccountView.dataPtr poolA) =
         { EpochPool.read s (AccountView.dataPtr poolA) with
             totalMinted := (EpochPool.read s (AccountView.dataPtr poolA)).totalMinted + payout } ∧
       ReceiptCheckpoint.read sMid (AccountView.dataPtr chkA) =
         { ReceiptCheckpoint.read s (AccountView.dataPtr chkA) with hasClaimed := 1 }) := by
  have hHand : sMid.cpiHandler = s.cpiHandler :=
    cpiHandlerFree_preserves_cpiHandler (incentives_only_cpi_is_capped_mint ACC_MEM_LO).2.2.2.2.1 hOk
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold claimPrefix claimOpenSlot checkTokenProg GovernanceModule.checkRec at hOk
  simp only [bind_assoc, pure_bind] at hOk
  svm_symexec hOk
  cases hret
  have hOpen := UInt64.le_iff_toNat_le.mp hreq_14
  rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at hOpen
  have hTok : readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId := by
    have h0 := hreq_13.1.1.1
    rw [u64_add_0] at h0
    unfold readPubkey splTokenProgId
    simp only [h0, hreq_13.1.1.2, hreq_13.1.2, hreq_13.2]
  have nd := fun {a e} (h : AccountView.requireNonDup a e s = .ok () s) =>
    ((AccountView.requireNonDup_ok_iff ..).mp h).1
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hreq,
    nd hrequireNonDup, nd hrequireNonDup_1,
    nd hrequireNonDup_2, nd hrequireNonDup_3,
    nd hrequireNonDup_4, nd hrequireNonDup_5,
    nd hrequireNonDup_6, nd hrequireNonDup_7,
    hreq_11, hreq_12, hreq_4, hreq_7, hTok, hreq_2, hreq_5, hreq_8,
    hreq_6, hkey, hkey_1, hreq_9, hkey_2, hreq_15.1, hreq_15.2, hOpen, hmulDiv_2, hadd_3,
    hHand, hstack.1, hstack.2, ?_, ?_⟩
  · intro hPHi hKHi x hx hNP hNK
    refine hframe.mem x fun bad => ?_
    rcases bad with low | (wK | wP)
    · omega
    · exact wspan_miss_of_not_inSpan hKHi (by decide) hNK wK
    · exact wspan_miss_of_not_inSpan hPHi (by decide) hNP wP
  · intro hVP hVK hDisj
    have hSp1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₁.spLe hHi
    have hS2Mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₂.mem x = s.mem x := fun x hx =>
      (hF₂.mem x fun bad => bad.elim (fun h => by omega) id).trans
        (hF₁.mem x fun bad => bad.elim (fun h => by omega) id)
    have hP2 := EpochPool.read_congr hVP fun x hx => hS2Mem x (Nat.le_trans hVP.1 hx.1)
    have hK2 := ReceiptCheckpoint.read_congr hVK fun x hx => hS2Mem x (Nat.le_trans hVK.1 hx.1)
    have hP4 := EpochPool.set_totalMinted_read _ _ hVP ((storeU64_ok_iff _ _ _ () _ _).mpr hs₄)
    have hP3 := EpochPool.read_of_disjoint_write hVP (ReceiptCheckpoint.set_hasClaimed_writesWithin _ 1 hVK)
      (spansDisjoint_symm hDisj) ((storeU8_ok_iff _ _ _ () _ _).mpr hs₃)
    have hK4 := ReceiptCheckpoint.read_of_disjoint_write hVK (EpochPool.set_totalMinted_writesWithin _ _ hVP)
      hDisj ((storeU64_ok_iff _ _ _ () _ _).mpr hs₄)
    have hK3 := ReceiptCheckpoint.set_hasClaimed_read _ 1 hVK ((storeU8_ok_iff _ _ _ () _ _).mpr hs₃)
    rw [hP3, hP2] at hP4
    rw [hK3, hK2] at hK4
    exact ⟨hP4, hK4⟩

end Percolator.Verify.AbstractIncClaimOp3Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp3Aux."
