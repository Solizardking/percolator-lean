import Percolator.Verify.TypedRewardOpenWitnessClaimQTx
import Percolator.Verify.TypedRewardOpenWitnessBidTx

/-!
`ClaimGuards` on `wClaimTx` (`wDb5`) for Step 6 (`ClaimQuote`, Op 4).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessClaimQGuards

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessBidTx
open Percolator.Verify.TypedRewardOpenWitnessPost3
open Percolator.Verify.TypedRewardOpenWitnessPost3B
open Percolator.Verify.TypedRewardOpenWitnessPost5
open Percolator.Verify.TypedRewardOpenWitnessSettleBurn
open Percolator.Verify.TypedRewardOpenWitnessClaimQTx

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

theorem wClaim_cfg_pk (off : UInt64) (ho : off.toNat + 32 ≤ 296) (pk : Pubkey)
    (hv : Pubkey.mk (fnU64 wCfgFn off.toNat) (fnU64 wCfgFn (off.toNat + 8))
      (fnU64 wCfgFn (off.toNat + 16)) (fnU64 wCfgFn (off.toNat + 24)) = pk) :
    readPubkey wClaimS0 ((wClaimSlot 0).dataPtr + off) = pk := by
  rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide)) off
    (hFit (by omega) wClaim_S0)]
  change byteArrayReadPubkey (dbData wDb5 wCfgKey) off.toNat = pk
  have hW (k : Nat) (hk : k + 8 ≤ 296) :
      byteArrayReadU64 (dbData wDb5 wCfgKey) k = byteArrayReadU64 wCfgData k :=
    byteArrayReadU64_eq_of_bytes fun i hi => wDb5_cfg_byte_lo (by omega)
  have hEq : byteArrayReadPubkey (dbData wDb5 wCfgKey) off.toNat =
      byteArrayReadPubkey wCfgData off.toNat := by
    unfold byteArrayReadPubkey
    rw [hW off.toNat (by omega), hW (off.toNat + 8) (by omega),
      hW (off.toNat + 16) (by omega), hW (off.toNat + 24) (by omega)]
  exact hEq.trans ((baOfFn_readPk 400 wCfgFn off.toNat (by omega)).trans hv)

theorem wClaim_qv_pk (off : UInt64) (ho : off.toNat + 32 ≤ 64) (pk : Pubkey)
    (hv : byteArrayReadPubkey (wSplAcctData wQuoteMint wRewAuth 10) off.toNat = pk) :
    readPubkey wClaimS0 ((wClaimSlot 5).dataPtr + off) = pk := by
  rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide)) off
    (hFit (by omega) wClaim_S5)]
  change byteArrayReadPubkey (dbData wDb5 wQuoteVault) off.toNat = pk
  have hD : dbData wDb5 wQuoteVault = dbData wDb2 wQuoteVault := by
    unfold dbData
    rw [wDb5_qv, wDb3_qv]
  rw [hD]
  have hW (k : Nat) (hk : k + 8 ≤ 64) :
      byteArrayReadU64 (dbData wDb2 wQuoteVault) k =
        byteArrayReadU64 (wSplAcctData wQuoteMint wRewAuth 10) k :=
    byteArrayReadU64_eq_of_bytes fun i hi => wDb2_qv_byte (Or.inl (by omega))
  have hEq : byteArrayReadPubkey (dbData wDb2 wQuoteVault) off.toNat =
      byteArrayReadPubkey (wSplAcctData wQuoteMint wRewAuth 10) off.toNat := by
    unfold byteArrayReadPubkey
    rw [hW off.toNat (by omega), hW (off.toNat + 8) (by omega),
      hW (off.toNat + 16) (by omega), hW (off.toNat + 24) (by omega)]
  exact hEq.trans hv

private theorem hNd {j : Nat} (hj : j < 10) :
    (wClaimS0.readU8 (wClaimSlot j) == ABI.nonDupMarker) = true := by
  unfold SvmState.readU8
  exact beq_iff_eq.mpr (txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)).2.2.1

private theorem hWr {j : Nat} (hj : j < 10)
    (hw : metaIsWritable wClaimTx.metas (wClaimTx.metas[j]'hj).key = true) :
    (wClaimS0.readU8 (wClaimSlot j + ABI.accIsWritableOffset) != 0) = true := by
  unfold SvmState.readU8
  exact bne_iff_ne.mpr
    ((txSlot_info (L := wLayout5) wClaim_bounds hj (wClaim_nd hj)).2.2.2.2.2.2.2.2.1.mpr hw)

theorem wClaim_guards :
    ClaimGuards wClaimS0 10 (wClaimSlot 0) (wClaimSlot 1) (wClaimSlot 2) (wClaimSlot 3)
      (wClaimSlot 4) (wClaimSlot 5) (wClaimSlot 6) (wClaimSlot 7) (wClaimSlot 8)
      wClaim_dispatchAt.pid := by
  have hI0 := txSlot_info (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide))
  have hI1 := txSlot_info (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
  have hI2 := txSlot_info (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
  have hI3 := txSlot_info (L := wLayout5) wClaim_bounds (j := 3) (by decide) (wClaim_nd (by decide))
  have hI5 := txSlot_info (L := wLayout5) wClaim_bounds (j := 5) (by decide) (wClaim_nd (by decide))
  have hI6 := txSlot_info (L := wLayout5) wClaim_bounds (j := 6) (by decide) (wClaim_nd (by decide))
  have hI7 := txSlot_info (L := wLayout5) wClaim_bounds (j := 7) (by decide) (wClaim_nd (by decide))
  have hI8 := txSlot_info (L := wLayout5) wClaim_bounds (j := 8) (by decide) (wClaim_nd (by decide))
  have hK0 : readPubkey wClaimS0 (wClaimSlot 0).keyPtr = wCfgKey := hI0.2.2.2.1
  have hK1 : readPubkey wClaimS0 (wClaimSlot 1).keyPtr = wEpKey := hI1.2.2.2.1
  have hK2 : readPubkey wClaimS0 (wClaimSlot 2).keyPtr = wBidRec := hI2.2.2.2.1
  have hK3 : readPubkey wClaimS0 (wClaimSlot 3).keyPtr = wBidder := hI3.2.2.2.1
  have hK5 : readPubkey wClaimS0 (wClaimSlot 5).keyPtr = wQuoteVault := hI5.2.2.2.1
  have hK6 : readPubkey wClaimS0 (wClaimSlot 6).keyPtr = wBidderQuoteTok := hI6.2.2.2.1
  have hK7 : readPubkey wClaimS0 (wClaimSlot 7).keyPtr = wQuoteMint := hI7.2.2.2.1
  have hK8 : readPubkey wClaimS0 (wClaimSlot 8).keyPtr = splTokenProgId := hI8.2.2.2.1
  have hRcD : dbData wDb5 wBidRec = dbData wDb3 wBidRec := congrArg ChainAcct.data wDb5_bidRec
  refine
    { nd0 := hNd (j := 0) (by decide)
      nd1 := hNd (j := 1) (by decide)
      nd2 := hNd (j := 2) (by decide)
      nd3 := hNd (j := 3) (by decide)
      nd4 := hNd (j := 4) (by decide)
      nd5 := hNd (j := 5) (by decide)
      nd6 := hNd (j := 6) (by decide)
      nd7 := hNd (j := 7) (by decide)
      nd8 := hNd (j := 8) (by decide)
      nine := by decide
      signer := by
        unfold SvmState.readU8
        exact bne_iff_ne.mpr (hI3.2.2.2.2.2.2.2.1.mpr (by decide))
      wCfg := hWr (j := 0) (by decide) (by decide)
      wEp := hWr (j := 1) (by decide) (by decide)
      wRc := hWr (j := 2) (by decide) (by decide)
      wBd := hWr (j := 3) (by decide) (by decide)
      rcNeBd := by
        rw [hK2, hK3]
        decide
      cfgOwn := decide_eq_true (hI0.2.2.2.2.1.trans (wDb5_cfg_owner.trans wClaim_pid.symm))
      cfgLen := beq_iff_eq.mpr (hI0.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S0))
      cfgMagic := beq_iff_eq.mpr (by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 0) (by decide) (wClaim_nd (by decide))
          RewOff.magic (hFit (by decide) wClaim_S0)]
        change byteArrayReadU32 (dbData wDb5 wCfgKey) 0 = MAGIC_REWARD
        have hEq : byteArrayReadU32 (dbData wDb5 wCfgKey) 0 = byteArrayReadU32 wCfgData 0 := by
          unfold byteArrayReadU32
          rw [wDb5_cfg_byte_lo (by decide), wDb5_cfg_byte_lo (by decide),
            wDb5_cfg_byte_lo (by decide), wDb5_cfg_byte_lo (by decide)]
        rw [hEq, show wCfgData = baOfFn 400 wCfgFn from rfl, baOfFn_readU32 400 wCfgFn 0 (by decide)]
        decide)
      epOwn := decide_eq_true (hI1.2.2.2.2.1.trans (wDb5_ep_owner.trans wClaim_pid.symm))
      epLen := beq_iff_eq.mpr (hI1.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S1))
      epMagic := beq_iff_eq.mpr (by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.magic (hFit (by decide) wClaim_S1)]
        exact wDb5_ep_magic)
      epCfg := decide_eq_true (by
        rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.cfg (hFit (by decide) wClaim_S1), hK0]
        exact wDb5_ep_cfg)
      settled := beq_iff_eq.mpr (by
        unfold SvmState.readU8
        rw [txSlot_u8 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.settled (hFit (by decide) wClaim_S1)]
        exact wDb5_ep_settled)
      rcOwn := decide_eq_true (hI2.2.2.2.2.1.trans (by
        change (wDb5.acctOrEmpty wBidRec).owner = readPubkey wClaimS0 wClaim_dispatchAt.pid
        rw [wDb5_bidRec, wClaim_pid]
        exact wDb3_bidRec_owner))
      rcLen := beq_iff_eq.mpr (hI2.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wClaim_S2))
      rcMagic := beq_iff_eq.mpr (by
        rw [txSlot_u32 (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
          BidOff.magic (hFit (by decide) wClaim_S2)]
        change byteArrayReadU32 (dbData wDb5 wBidRec) 0 = MAGIC_BID
        rw [hRcD]
        exact wDb3_bidRec_magic)
      rcCfg := decide_eq_true (by
        rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
          BidOff.cfg (hFit (by decide) wClaim_S2), hK0]
        change byteArrayReadPubkey (dbData wDb5 wBidRec) BidOff.cfg.toNat = wCfgKey
        rw [hRcD]
        exact wDb3_bidRec_cfg)
      rcEp := decide_eq_true (by
        rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
          BidOff.epochAcc (hFit (by decide) wClaim_S2), hK1]
        change byteArrayReadPubkey (dbData wDb5 wBidRec) BidOff.epochAcc.toNat = wEpKey
        rw [hRcD]
        exact wDb3_bidRec_ep)
      rcBidder := decide_eq_true (by
        rw [txSlot_pk (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
          BidOff.bidder (hFit (by decide) wClaim_S2), hK3]
        change byteArrayReadPubkey (dbData wDb5 wBidRec) BidOff.bidder.toNat = wBidder
        rw [hRcD]
        exact wDb3_bidRec_bidder)
      rcEpoch := beq_iff_eq.mpr (by
        rw [txSlot_u64 (L := wLayout5) wClaim_bounds (j := 2) (by decide) (wClaim_nd (by decide))
          BidOff.epochId (hFit (by decide) wClaim_S2),
          txSlot_u64 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (by decide))
          EpochOff.epochId (hFit (by decide) wClaim_S1)]
        change byteArrayReadU64 (dbData wDb5 wBidRec) BidOff.epochId.toNat =
          dbWord wDb5 wEpKey EpochOff.epochId
        rw [hRcD, wDb5_ep_epochId]
        exact wDb3_bidRec_epochId)
      vault := decide_eq_true (by
        rw [hK5, wClaim_cfg_pk RewOff.quoteVault (by decide) wQuoteVault (by decide)])
      mint := decide_eq_true (by
        rw [hK7, wClaim_cfg_pk RewOff.quoteMint (by decide) wQuoteMint (by decide)])
      vaultNeDest := by
        rw [hK5, hK6]
        decide
      mintOwner := decide_eq_true (hI7.2.2.2.2.1.trans (by
        rw [hK8]
        change (wDb5.acctOrEmpty wQuoteMint).owner = splTokenProgId
        rw [wDb5_qMint, wDb3_qMint, wDb2_qMint]
        rfl))
      vaultOwner := decide_eq_true (hI5.2.2.2.2.1.trans (by
        rw [hK8]
        change (wDb5.acctOrEmpty wQuoteVault).owner = splTokenProgId
        rw [wDb5_qv, wDb3_qv]
        exact wDb2_qv_owner))
      tokProg := hK8 }

end Percolator.Verify.TypedRewardOpenWitnessClaimQGuards

#print axioms Percolator.Verify.TypedRewardOpenWitnessClaimQGuards.wClaim_guards
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessClaimQGuards."
