import Percolator.Verify.AbstractRewardOpenWitnessBidTx

/-!
Instantiates `TransferInputs` for the concrete `SubmitBid` (Op 2, `amount = 510`) transaction
`wBidTx` on `wDb2`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBidInst

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessBidPre
open Percolator.Verify.AbstractRewardOpenWitnessBidTx

theorem wBid_xfer :
    TransferInputs wBidS0 (wBidSlot 7) (wBidSlot 4) (wBidSlot 6) (wBidSlot 5) (wBidSlot 3)
      510 (wBidS0.mem ((wBidSlot 0).dataPtr + RewOff.targetDecimals)) := by
  have hDec : wBidS0.mem ((wBidSlot 0).dataPtr + RewOff.targetDecimals) = 6 := by
    have hS : (wDb2.acctOrEmpty (wBidTx.metas[0]'(by decide)).key).data.size = 400 := wDb2_cfg_size
    dsimp only [wBidS0, wBidSlot]
    rw [txSlot_u8 (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))
      RewOff.targetDecimals (by
        rw [hS]
        decide)]
    change byteArrayRead (dbData wDb2 wCfgKey) RewOff.targetDecimals.toNat = 6
    rw [wDb2_cfg_byte (Or.inl (by decide))]
    unfold wCfgData
    rw [baOfFn_read 400 wCfgFn RewOff.targetDecimals.toNat (by decide)]
    decide
  rw [hDec]
  have hI3 := txSlot_info (L := wLayout2) wBid_bounds (j := 3) (by decide) (wBid_nd (by decide))
  have hI4 := txSlot_info (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide))
  have hI5 := txSlot_info (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
  have hI6 := txSlot_info (L := wLayout2) wBid_bounds (j := 6) (by decide) (wBid_nd (by decide))
  have hI7 := txSlot_info (L := wLayout2) wBid_bounds (j := 7) (by decide) (wBid_nd (by decide))
  have hS4 : (wDb2.acctOrEmpty (wBidTx.metas[4]'(by decide)).key).data.size = 165 := by
    change (wDb2.acctOrEmpty wBidderTargetTok).data.size = 165
    rw [wDb2_bTT]
    exact baOfFn_size 165 _
  have hS5 : (wDb2.acctOrEmpty (wBidTx.metas[5]'(by decide)).key).data.size = 165 := by
    change (wDb2.acctOrEmpty wTargetEscrow).data.size = 165
    rw [wDb2_esc]
    exact baOfFn_size 165 _
  have hS6 : (wDb2.acctOrEmpty (wBidTx.metas[6]'(by decide)).key).data.size = 82 := by
    change (wDb2.acctOrEmpty wTargetMint).data.size = 82
    rw [wDb2_tMint]
    exact baOfFn_size 82 _
  have hCw {j : Nat} (hj : j < 8) (hw : metaIsWritable wBidTx.metas (wBidTx.metas[j]'hj).key = true) :
      SplTokenSpecs.accCallerWritable wBidS0 (wBidSlot j) = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable wDb2 wBidTx.metas wBidTx.signers
      wBidTx.ix wProgId wBid_bounds rfl hj (wBid_nd hj)).mpr hw
  have hD4 : dbData wDb2 wBidderTargetTok = wSplAcctData wTargetMint wBidder 510 := by
    unfold dbData
    rw [wDb2_bTT]
    rfl
  have hD5 : dbData wDb2 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
    unfold dbData
    rw [wDb2_esc]
    rfl
  have hD6 : dbData wDb2 wTargetMint = wTargetMintData := by
    unfold dbData
    rw [wDb2_tMint]
    rfl
  have hBal4 : splBalance wBidS0 (wBidSlot 4) = 510 := by
    unfold splBalance
    rw [txSlot_u64 (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide))
      SPL_TOKEN_AMOUNT_OFF (by
        rw [hS4]
        decide)]
    exact wDb_word_eq hD4 SPL_TOKEN_AMOUNT_OFF (by decide) 510 (by decide)
  have hBal5 : splBalance wBidS0 (wBidSlot 5) = 0 := by
    unfold splBalance
    rw [txSlot_u64 (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
      SPL_TOKEN_AMOUNT_OFF (by
        rw [hS5]
        decide)]
    exact wDb_word_eq hD5 SPL_TOKEN_AMOUNT_OFF (by decide) 0 (by decide)
  have hU8 {j : Nat} (hj : j < 8) {n : Nat} {f : Nat → UInt8}
      (hd : dbData wDb2 (wBidTx.metas[j]'hj).key = baOfFn n f)
      (off : UInt64) (hn : off.toNat < n) (v : UInt8) (hv : f off.toNat = v) :
      wBidS0.mem ((wBidSlot j).dataPtr + off) = v := by
    have hf : off.toNat < (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size := by
      change off.toNat < (dbData wDb2 (wBidTx.metas[j]'hj).key).size
      rw [hd, baOfFn_size]
      exact hn
    dsimp only [wBidS0, wBidSlot]
    rw [txSlot_u8 (L := wLayout2) wBid_bounds hj (wBid_nd hj) off hf]
    unfold dbByte
    rw [hd, baOfFn_read n f off.toNat hn]
    exact hv
  have hU32 {j : Nat} (hj : j < 8) {n : Nat} {f : Nat → UInt8}
      (hd : dbData wDb2 (wBidTx.metas[j]'hj).key = baOfFn n f)
      (off : UInt64) (hn : off.toNat + 3 < n) (v : UInt32) (hv : fnU32 f off.toNat = v) :
      wBidS0.readU32 ((wBidSlot j).dataPtr + off) = v := by
    have hf : off.toNat + 4 ≤ (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size := by
      change off.toNat + 4 ≤ (dbData wDb2 (wBidTx.metas[j]'hj).key).size
      rw [hd, baOfFn_size]
      omega
    dsimp only [wBidS0, wBidSlot]
    rw [txSlot_u32 (L := wLayout2) wBid_bounds hj (wBid_nd hj) off hf, hd, baOfFn_readU32 n f off.toNat hn]
    exact hv
  have hPk {j : Nat} (hj : j < 8) {n : Nat} {f : Nat → UInt8}
      (hd : dbData wDb2 (wBidTx.metas[j]'hj).key = baOfFn n f)
      (off : UInt64) (hn : off.toNat + 31 < n) (pk : Pubkey)
      (hv : Pubkey.mk (fnU64 f off.toNat) (fnU64 f (off.toNat + 8))
        (fnU64 f (off.toNat + 16)) (fnU64 f (off.toNat + 24)) = pk) :
      readPubkey wBidS0 ((wBidSlot j).dataPtr + off) = pk := by
    have hf : off.toNat + 32 ≤ (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size := by
      change off.toNat + 32 ≤ (dbData wDb2 (wBidTx.metas[j]'hj).key).size
      rw [hd, baOfFn_size]
      omega
    dsimp only [wBidS0, wBidSlot]
    rw [txSlot_pk (L := wLayout2) wBid_bounds hj (wBid_nd hj) off hf, hd, baOfFn_readPk n f off.toNat hn]
    exact hv
  have hK4 : accKey wBidS0 (wBidSlot 4) = wBidderTargetTok := hI4.2.2.2.1
  have hK5 : accKey wBidS0 (wBidSlot 5) = wTargetEscrow := hI5.2.2.2.1
  have hK6 : accKey wBidS0 (wBidSlot 6) = wTargetMint := hI6.2.2.2.1
  have hK3 : accKey wBidS0 (wBidSlot 3) = wBidder := hI3.2.2.2.1
  refine
    { handler := rfl
      budget := by decide
      tokenSpan := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 7) (by decide)
        (wBid_nd (by decide)) (by omega)
      sourceSpan := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 4) (by decide)
        (wBid_nd (by decide)) (by omega)
      mintSpan := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 6) (by decide)
        (wBid_nd (by decide)) (by omega)
      destSpan := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 5) (by decide)
        (wBid_nd (by decide)) (by omega)
      authoritySpan := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 3) (by decide)
        (wBid_nd (by decide)) (by omega)
      tokenKey := hI7.2.2.2.1
      sourceOwner := hI4.2.2.2.2.1.trans (by
        change (wDb2.acctOrEmpty wBidderTargetTok).owner = _
        rw [wDb2_bTT]
        rfl)
      mintOwner := hI6.2.2.2.2.1.trans (by
        change (wDb2.acctOrEmpty wTargetMint).owner = _
        rw [wDb2_tMint]
        rfl)
      destOwner := hI5.2.2.2.2.1.trans (by
        change (wDb2.acctOrEmpty wTargetEscrow).owner = _
        rw [wDb2_esc]
        rfl)
      sourceSize := hI4.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS4)
      mintSize := hI6.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS6)
      destSize := hI5.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS5)
      sourceWritable := hCw (j := 4) (by decide) (by decide)
      destWritable := hCw (j := 5) (by decide) (by decide)
      mintInitialized := hU8 (j := 6) (by decide) hD6 45 (by decide) 1 (by decide)
      mintDecimals := hU8 (j := 6) (by decide) hD6 44 (by decide) 6 (by decide)
      sourceInitialized := hU8 (j := 4) (by decide) hD4 108 (by decide) 1 (by decide)
      destInitialized := hU8 (j := 5) (by decide) hD5 108 (by decide) 1 (by decide)
      sourceMint := by
        rw [← u64_add_0 (wBidSlot 4).dataPtr, hK6]
        exact hPk (j := 4) (by decide) hD4 0 (by decide) wTargetMint (by decide)
      destMint := by
        rw [← u64_add_0 (wBidSlot 5).dataPtr, hK6]
        exact hPk (j := 5) (by decide) hD5 0 (by decide) wTargetMint (by decide)
      sourceNonNative := hU32 (j := 4) (by decide) hD4 109 (by decide) 0 (by decide)
      destNonNative := hU32 (j := 5) (by decide) hD5 109 (by decide) 0 (by decide)
      sourceAuthority := by
        rw [hK3]
        exact hPk (j := 4) (by decide) hD4 32 (by decide) wBidder (by decide)
      noMatchingDelegate := Or.inl (by
        rw [hU32 (j := 4) (by decide) hD4 72 (by decide) 0 (by decide)]
        decide)
      distinct := by
        rw [hK4, hK5]
        decide
      canonical := fun a ha b hb hEq => by
        have hIdx : ∀ x ∈ [wBidSlot 4, wBidSlot 6, wBidSlot 5, wBidSlot 3],
            ∃ i : Fin 4, x = [wBidSlot 4, wBidSlot 6, wBidSlot 5, wBidSlot 3][i] ∧
              accKey wBidS0 x = [wBidderTargetTok, wTargetMint, wTargetEscrow, wBidder][i] := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl, hK4⟩
          · exact ⟨1, rfl, hK6⟩
          · exact ⟨2, rfl, hK5⟩
          · exact ⟨3, rfl, hK3⟩
        obtain ⟨⟨i, hi⟩, rfl, hki⟩ := hIdx a ha
        obtain ⟨⟨j, hj⟩, rfl, hkj⟩ := hIdx b hb
        have hEqK : ([wBidderTargetTok, wTargetMint, wTargetEscrow, wBidder][i]'hi) =
            ([wBidderTargetTok, wTargetMint, wTargetEscrow, wBidder][j]'hj) :=
          hki.symm.trans (hEq.trans hkj)
        have hNdK : ([wBidderTargetTok, wTargetMint, wTargetEscrow, wBidder]).Nodup := by decide
        have hIj : i = j := Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact List.pairwise_iff_getElem.mp hNdK i j hi hj h hEqK
          · exact List.pairwise_iff_getElem.mp hNdK j i hj hi h hEqK.symm
        exact congrArg (fun k : Fin 4 => [wBidSlot 4, wBidSlot 6, wBidSlot 5, wBidSlot 3][k])
          (Fin.ext hIj)
      balanceDisjoint := by
        dsimp only [wBidSlot]
        have hP4 : (V wBidTx wDb2 4).dataPtr.toNat = (V wBidTx wDb2 4).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have hP5 : (V wBidTx wDb2 5).dataPtr.toNat = (V wBidTx wDb2 5).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have hA4 : ((V wBidTx wDb2 4).dataPtr + 64).toNat = (V wBidTx wDb2 4).dataPtr.toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        have hA5 : ((V wBidTx wDb2 5).dataPtr + 64).toNat = (V wBidTx wDb2 5).dataPtr.toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact txSlot_spansDisjoint wBid_bounds (i := 4) (j := 5) (by decide) (by decide) (by decide)
          (wBid_nd (by decide)) (wBid_nd (by decide)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      srcDstDisjoint := by
        dsimp only [wBidSlot]
        have h253 : (253 : UInt64).toNat = 253 := rfl
        exact txSlot_spansDisjoint wBid_bounds (i := 4) (j := 5) (by decide) (by decide)
          (by decide) (wBid_nd (by decide)) (wBid_nd (by decide))
          ⟨Nat.le_refl _, by omega⟩ ⟨Nat.le_refl _, by omega⟩
      debit := by
        rw [hBal4]
        decide
      credit := by
        rw [hBal5]
        decide
      baseline := fun h => by
        change Option.isSome none = true at h
        cases h
      directMode := by
        change ¬ List.contains [] (pubkeyToBytes splTokenProgId)
        decide
      callerSlots := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact txSlot_callerAccount (L := wLayout2) wBid_bounds (fun _ hk => wBid_nd hk) (j := 4) (by decide)
        · exact txSlot_callerAccount (L := wLayout2) wBid_bounds (fun _ hk => wBid_nd hk) (j := 6) (by decide)
        · exact txSlot_callerAccount (L := wLayout2) wBid_bounds (fun _ hk => wBid_nd hk) (j := 5) (by decide)
        · exact txSlot_callerAccount (L := wLayout2) wBid_bounds (fun _ hk => wBid_nd hk) (j := 3) (by decide) }

end Percolator.Verify.AbstractRewardOpenWitnessBidInst

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBidInst.wBid_xfer
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBidInst."
