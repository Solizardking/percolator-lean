import Percolator.Verify.AbstractRewardOpenWitnessClaimQGuards

/-!
`ConstructiveAuto.TransferInputsGeneral` on `wClaimTx` (`wDb5`) for Step 6 (`ClaimQuote`, Op 4).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessBidTx (baOfFn_readPk)
open Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessPost5 Percolator.Verify.AbstractRewardOpenWitnessSettleBurn
open Percolator.Verify.AbstractRewardOpenWitnessClaimQTx
open Percolator.Verify.AbstractRewardOpenWitnessClaimQGuards

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem hSzFit {j n m : Nat} (hj : j < 10)
    (h1 : (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size = n) (h2 : m ≤ 88 + n) :
    m ≤ 88 + (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size := h1 ▸ h2

private noncomputable def wClaimBundle :
    TxSlotBundle wDb5 wClaimTx.metas wClaimTx.signers wClaimTx.ix wProgId 10 :=
  { hB := wClaim_bounds, hLen := by decide, hNonDup := fun i _ => wClaim_nd i.isLt }

private theorem wClaim_wr_priv {j : Nat} (hj : j < 10)
    (hw : metaIsWritable wClaimTx.metas (wClaimTx.metas[j]'hj).key = true) :
    SplTokenSpecs.accCallerWritable wClaimS0 (wClaimSlot j) = true := by
  have hP := wClaimBundle.bundle_callerSlotPrivileges_at (i := ⟨j, hj⟩) rfl
  unfold SplTokenSpecs.accCallerWritable
  dsimp only [wClaimS0, wClaimSlot, V]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  change (match wClaimBundle.sPre.callerSlotPrivileges
    (wClaimBundle.slotPtr ↑(⟨j, hj⟩ : Fin 10) + ABI.accLamportsOffset) with
    | some p => p.2 | none => _) = true
  rw [hP]
  exact hw

theorem wClaim_spl0 :
    ConstructiveAuto.TransferInputsGeneral wClaimS0 (wClaimSlot 8) (wClaimSlot 5) (wClaimSlot 7)
      (wClaimSlot 6) (wClaimSlot 4) 0 (wClaimS0.readU8 ((wClaimSlot 0).dataPtr + RewOff.quoteDecimals)) := by
  have hI4 := txSlot_info (L := wLayout5) wClaim_bounds (j := 4) (by decide) (wClaim_nd (by decide))
  have hI5 := txSlot_info (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide))
  have hI6 := txSlot_info (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
  have hI7 := txSlot_info (L := wLayout5) wClaim_bounds (j := 7) (by decide) (wClaim_nd (by decide))
  have hI8 := txSlot_info (L := wLayout5) wClaim_bounds (j := 8) (by decide) (wClaim_nd (by decide))
  have hK4 : accKey wClaimS0 (wClaimSlot 4) = wRewAuth := hI4.2.2.2.1
  have hK5 : accKey wClaimS0 (wClaimSlot 5) = wQuoteVault := hI5.2.2.2.1
  have hK6 : accKey wClaimS0 (wClaimSlot 6) = wBidderQuoteTok := hI6.2.2.2.1
  have hK7 : accKey wClaimS0 (wClaimSlot 7) = wQuoteMint := hI7.2.2.2.1
  have hK8 : accKey wClaimS0 (wClaimSlot 8) = splTokenProgId := hI8.2.2.2.1
  have hDec : wClaimS0.readU8 ((wClaimSlot 0).dataPtr + RewOff.quoteDecimals) = 6 := by
    unfold SvmState.readU8
    rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide))
      RewOff.quoteDecimals (hFit (by decide) wClaim_S0)]
    change byteArrayRead (dbData wDb5 wCfgKey) RewOff.quoteDecimals.toNat = 6
    rw [wDb5_cfg_byte_lo (by decide), show wCfgData = baOfFn 400 wCfgFn from rfl,
      baOfFn_read 400 wCfgFn RewOff.quoteDecimals.toNat (by decide)]
    decide
  have hQmD : dbData wDb5 wQuoteMint = wQuoteMintData := by
    unfold dbData
    rw [wDb5_qMint, wDb3_qMint, wDb2_qMint]
    rfl
  have hBqtD : dbData wDb5 wBidderQuoteTok = wSplAcctData wQuoteMint wBidder 0 := by
    unfold dbData
    rw [wDb5_bQT, wDb3_bQT, wDb2_bQT]
    rfl
  have hQvD : dbData wDb5 wQuoteVault = dbData wDb2 wQuoteVault := by
    unfold dbData
    rw [wDb5_qv, wDb3_qv]
  have hInAcc (j : Nat) (hj : j < 10) (sz : Nat)
      (hSz : sz ≤ 88 + (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size) :
      inAccMem (wClaimSlot j) sz := by
    have hIj := txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)
    have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine ⟨?_, ?_⟩
    · dsimp only [wClaimSlot]
      omega
    · dsimp only [wClaimSlot]
      omega
  have hDisj (j k : Nat) (hj : j < 10) (hk : k < 10) (hne : j ≠ k) (wj wk : UInt64)
      (hSj : wj.toNat ≤ 88 + (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size)
      (hSk : wk.toNat ≤ 88 + (wDb5.acctOrEmpty (wClaimTx.metas[k]'hk).key).data.size) :
      spansDisjoint (wClaimSlot j) wj (wClaimSlot k) wk := by
    have hD := txSlot_disj wClaim_bounds hj hk hne (wClaim_nd hj) (wClaim_nd hk)
    unfold spansDisjoint
    dsimp only [wClaimSlot]
    omega
  refine
    { handler := rfl
      budget := by decide
      tokenSpan := hInAcc 8 (by decide) 88 (hSzFit (j := 8) (by decide) wClaim_S8 (by decide))
      sourceSpan := hInAcc 5 (by decide) 253 (hSzFit (j := 5) (by decide) wClaim_S5 (by decide))
      mintSpan := hInAcc 7 (by decide) 170 (hSzFit (j := 7) (by decide) wClaim_S7 (by decide))
      destSpan := hInAcc 6 (by decide) 253 (hSzFit (j := 6) (by decide) wClaim_S6 (by decide))
      authoritySpan := hInAcc 4 (by decide) 88 (hSzFit (j := 4) (by decide) wClaim_S4 (by decide))
      tokenKey := hK8
      sourceOwner := hI5.2.2.2.2.1.trans (by
        change (wDb5.acctOrEmpty wQuoteVault).owner = splTokenProgId
        rw [wDb5_qv, wDb3_qv]
        exact wDb2_qv_owner)
      mintOwner := hI7.2.2.2.2.1.trans (by
        change (wDb5.acctOrEmpty wQuoteMint).owner = splTokenProgId
        rw [wDb5_qMint, wDb3_qMint, wDb2_qMint]
        rfl)
      destOwner := hI6.2.2.2.2.1.trans (by
        change (wDb5.acctOrEmpty wBidderQuoteTok).owner = splTokenProgId
        rw [wDb5_bQT, wDb3_bQT, wDb2_bQT]
        rfl)
      sourceSize := hI5.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S5)
      mintSize := hI7.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S7)
      destSize := hI6.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S6)
      sourceWritable := wClaim_wr_priv (j := 5) (by decide) (by decide)
      destWritable := wClaim_wr_priv (j := 6) (by decide) (by decide)
      mintInitialized := by
        rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 7) (by decide) (wClaim_nd (by decide))
          45 (hFit (by decide) wClaim_S7)]
        change byteArrayRead (dbData wDb5 wQuoteMint) 45 = 1
        rw [hQmD]
        unfold wQuoteMintData
        rw [baOfFn_read 82 _ 45 (by decide)]
        decide
      mintDecimals := by
        rw [hDec, txSlot_u8 (L := wLayout5) wClaim_bounds (j := 7) (by decide)
          (wClaim_nd (by decide)) 44 (hFit (by decide) wClaim_S7)]
        change byteArrayRead (dbData wDb5 wQuoteMint) 44 = 6
        rw [hQmD]
        unfold wQuoteMintData
        rw [baOfFn_read 82 _ 44 (by decide)]
        decide
      sourceInitialized := by
        rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide))
          108 (hFit (by decide) wClaim_S5)]
        change byteArrayRead (dbData wDb5 wQuoteVault) 108 = 1
        rw [hQvD, wDb2_qv_byte (Or.inr (by decide))]
        unfold wSplAcctData
        rw [baOfFn_read 165 _ 108 (by decide)]
        decide
      destInitialized := by
        rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
          108 (hFit (by decide) wClaim_S6)]
        change byteArrayRead (dbData wDb5 wBidderQuoteTok) 108 = 1
        rw [hBqtD]
        unfold wSplAcctData
        rw [baOfFn_read 165 _ 108 (by decide)]
        decide
      sourceMint := by
        have hZ : (wClaimSlot 5).dataPtr = (wClaimSlot 5).dataPtr + 0 := (UInt64.add_zero _).symm
        rw [hK7, hZ]
        exact wClaim_qv_pk 0 (by decide) wQuoteMint (by
          unfold wSplAcctData
          change byteArrayReadPubkey (baOfFn 165 _) 0 = wQuoteMint
          rw [baOfFn_readPk 165 _ 0 (by decide)]
          decide)
      destMint := by
        have hZ : (wClaimSlot 6).dataPtr = (wClaimSlot 6).dataPtr + 0 := (UInt64.add_zero _).symm
        rw [hK7, hZ, txSlot_pk (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
          0 (hFit (by decide) wClaim_S6)]
        change byteArrayReadPubkey (dbData wDb5 wBidderQuoteTok) 0 = wQuoteMint
        rw [hBqtD]
        unfold wSplAcctData
        rw [baOfFn_readPk 165 _ 0 (by decide)]
        decide
      sourceNonNative := by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide))
          109 (hFit (by decide) wClaim_S5)]
        change byteArrayReadU32 (dbData wDb5 wQuoteVault) 109 = 0
        rw [hQvD]
        have hEq : byteArrayReadU32 (dbData wDb2 wQuoteVault) 109 =
            byteArrayReadU32 (wSplAcctData wQuoteMint wRewAuth 10) 109 := by
          unfold byteArrayReadU32
          rw [wDb2_qv_byte (Or.inr (by decide)), wDb2_qv_byte (Or.inr (by decide)),
            wDb2_qv_byte (Or.inr (by decide)), wDb2_qv_byte (Or.inr (by decide))]
        rw [hEq]
        unfold wSplAcctData
        rw [baOfFn_readU32 165 _ 109 (by decide)]
        decide
      destNonNative := by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
          109 (hFit (by decide) wClaim_S6)]
        change byteArrayReadU32 (dbData wDb5 wBidderQuoteTok) 109 = 0
        rw [hBqtD]
        unfold wSplAcctData
        rw [baOfFn_readU32 165 _ 109 (by decide)]
        decide
      sourceAuthority := by
        change readPubkey wClaimS0 ((wClaimSlot 5).dataPtr + 32) = accKey wClaimS0 (wClaimSlot 4)
        rw [hK4]
        exact wClaim_qv_pk 32 (by decide) wRewAuth (by
          unfold wSplAcctData
          change byteArrayReadPubkey (baOfFn 165 _) 32 = wRewAuth
          rw [baOfFn_readPk 165 _ 32 (by decide)]
          decide)
      noMatchingDelegate := Or.inl (by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide))
          72 (hFit (by decide) wClaim_S5)]
        change byteArrayReadU32 (dbData wDb5 wQuoteVault) 72 ≠ 1
        rw [hQvD]
        have hEq : byteArrayReadU32 (dbData wDb2 wQuoteVault) 72 =
            byteArrayReadU32 (wSplAcctData wQuoteMint wRewAuth 10) 72 := by
          unfold byteArrayReadU32
          rw [wDb2_qv_byte (Or.inr (by decide)), wDb2_qv_byte (Or.inr (by decide)),
            wDb2_qv_byte (Or.inr (by decide)), wDb2_qv_byte (Or.inr (by decide))]
        rw [hEq]
        unfold wSplAcctData
        rw [baOfFn_readU32 165 _ 72 (by decide)]
        decide)
      distinct := by
        rw [hK5, hK6]
        decide
      mintDistinct := by
        rw [hK7, hK6]
        decide
      srcMintDistinct := by
        rw [hK5, hK7]
        decide
      authCanonical := ⟨fun h => absurd (hK4.symm.trans (h.trans hK5)) (by decide),
        fun h => absurd (hK4.symm.trans (h.trans hK6)) (by decide),
        fun h => absurd (hK4.symm.trans (h.trans hK7)) (by decide)⟩
      balanceDisjoint := by
        have hD := txSlot_disj wClaim_bounds (i := 5) (j := 6) (by decide) (by decide) (by decide)
          (wClaim_nd (by decide)) (wClaim_nd (by decide))
        have hS5 := wClaim_S5
        have hS6 := wClaim_S6
        have hD5 : ((wClaimSlot 5).dataPtr + 64).toNat = (wClaimSlot 5).toNat + 152 := by
          have h1 : (V wClaimTx wDb5 5).dataPtr.toNat = (V wClaimTx wDb5 5).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h2 : ((V wClaimTx wDb5 5).dataPtr + 64).toNat = (V wClaimTx wDb5 5).dataPtr.toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          dsimp only [wClaimSlot]
          omega
        have hD6 : ((wClaimSlot 6).dataPtr + 64).toNat = (wClaimSlot 6).toNat + 152 := by
          have h1 : (V wClaimTx wDb5 6).dataPtr.toNat = (V wClaimTx wDb5 6).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h2 : ((V wClaimTx wDb5 6).dataPtr + 64).toNat = (V wClaimTx wDb5 6).dataPtr.toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          dsimp only [wClaimSlot]
          omega
        unfold spansDisjoint
        have : (8 : UInt64).toNat = 8 := rfl
        dsimp only [wClaimSlot] at hD5 hD6 ⊢
        omega
      srcDstDisjoint := hDisj 5 6 (by decide) (by decide) (by decide) 253 253
        (hSzFit (j := 5) (by decide) wClaim_S5 (by decide)) (hSzFit (j := 6) (by decide) wClaim_S6 (by decide))
      srcMintDisjoint := hDisj 5 7 (by decide) (by decide) (by decide) 253 170
        (hSzFit (j := 5) (by decide) wClaim_S5 (by decide)) (hSzFit (j := 7) (by decide) wClaim_S7 (by decide))
      dstMintDisjoint := hDisj 6 7 (by decide) (by decide) (by decide) 253 170
        (hSzFit (j := 6) (by decide) wClaim_S6 (by decide)) (hSzFit (j := 7) (by decide) wClaim_S7 (by decide))
      debit := Nat.zero_le _
      credit := by
        have hB : splBalance wClaimS0 (wClaimSlot 6) = 0 := by
          unfold splBalance
          rw [txSlot_u64 (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
            64 (hFit (by decide) wClaim_S6)]
          change byteArrayReadU64 (dbData wDb5 wBidderQuoteTok) 64 = 0
          rw [hBqtD]
          unfold wSplAcctData
          rw [baOfFn_readU64 165 _ 64 (by decide)]
          decide
        rw [hB]
        decide
      baseline := fun h => by cases h
      directMode := by decide
      callerSlots := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact txSlot_callerAccount (L := wLayout5) wClaim_bounds (fun _ hk => wClaim_nd hk) (j := 5) (by decide)
        · exact txSlot_callerAccount (L := wLayout5) wClaim_bounds (fun _ hk => wClaim_nd hk) (j := 7) (by decide)
        · exact txSlot_callerAccount (L := wLayout5) wClaim_bounds (fun _ hk => wClaim_nd hk) (j := 6) (by decide)
        · exact txSlot_callerAccount (L := wLayout5) wClaim_bounds (fun _ hk => wClaim_nd hk) (j := 4) (by decide) }

end Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl

#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl.wClaim_spl0
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessClaimQSpl."
