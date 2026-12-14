import Percolator.Verify.TypedRewardLinkedKeySafe

/-!
Post-payout link-equivalence tail for `RewardModule` Op 4 (`handleClaimQuote`): closes the receipt,
refunds lamports, updates accounting + dust sweep, and executes the PDA-signed quote payout CPI
with `tokenTransferCheckedSigned_link_eq`.
-/
namespace Percolator.Verify.TypedRewardLinkedOp4Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq
open Percolator.Verify.TypedRewardLinkedCpiEq2
open Percolator.Verify.TypedRewardLinkedOp02
open Percolator.Verify.TypedRewardLinkedKeySafe

private theorem agnostic_op4_tail (eData : Ptr) (epId bidAmt payout : UInt64) :
    Agnostic (do
      log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 eData EpochOff.claimedQuote)) :=
  agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_log64 _ _ _ _ _

theorem keySafe_dataU64 {s0 s s' : SvmState} {acc tok : AccountView} {sz : Nat}
    {o v : UInt64} (hNW : acc.toNat + 88 + sz < 2 ^ 64) (hFit : o.toNat + 8 ≤ sz)
    (hDisj : acc.toNat + 88 + sz ≤ tok.keyPtr.toNat ∨ tok.keyPtr.toNat + 32 ≤ acc.toNat)
    (h : KeySafe s0 s tok 448) (hOk : storeU64 acc.dataPtr o v s = .ok () s') :
    KeySafe s0 s' tok 448 := by
  have hD : acc.dataPtr.toNat = acc.toNat + 88 := add_nat_of 88 (by omega)
  have hPO : (acc.dataPtr + o).toNat = acc.toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD]
  exact keySafe_storeU64 (by omega) (fun x hx hin => by
    unfold inSpan at hx hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega) h hOk

theorem keySafe_lam {s0 s s' : SvmState} {acc tok : AccountView} {sz : Nat} {v : UInt64}
    (hNW : acc.toNat + 88 + sz < 2 ^ 64)
    (hDisj : acc.toNat + 88 + sz ≤ tok.keyPtr.toNat ∨ tok.keyPtr.toNat + 32 ≤ acc.toNat)
    (h : KeySafe s0 s tok 448) (hOk : AccountView.setLamports acc v s = .ok () s') :
    KeySafe s0 s' tok 448 := by
  have hL : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := add_nat_of 72 (by omega)
  exact keySafe_setLamports (by omega) (fun x hx hin => by
    unfold inSpan at hx hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega) h hOk

def claimAfterPayout (cfg ep rc bd au qv bq qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) : SolanaM Unit := do
  zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
  storeU32 rc.dataPtr BidOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rc
  let bidLam ← AccountView.lamports bd
  AccountView.setLamports bd (← checkedAdd64 bidLam recLam)
  AccountView.setLamports rc 0
  let newClaimedBids ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedBids) bidAmt
  SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
  storeU64 ep.dataPtr EpochOff.claimedBids newClaimedBids
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.claimedQuote) payout
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 ep.dataPtr EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) payout
      Err.arithmeticOverflow
    storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  if totBids > 0 && newClaimedBids == totBids then
    let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
    let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
    let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
    if dust > 0 then
      let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
        Err.arithmeticOverflow
      let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
      storeU64 cfg.dataPtr RewOff.pendingClaims newPend
      storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
      storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
  if payout > 0 then
    let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
    let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
    tokenTransferCheckedSigned tp qv qm bq au payout qDec TAG_REW_AUTH cfg.keyPtr bump
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)

private theorem claimCpi_link_eq {coreProgId : Pubkey} {s0 sx : SvmState}
    {cfg ep au qv bq qm tp : AccountView} {epId bidAmt payout : UInt64}
    (hLo8 : ACC_MEM_LO.toNat ≤ tp.toNat) (hNW8 : tp.toNat + 88 < 2 ^ 64)
    (hNe0 : accKey s0 tp ≠ coreProgId) (hKSx : KeySafe s0 sx tp 448) :
    (do
      if payout > 0 then
        let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
        let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
        tokenTransferCheckedSigned tp qv qm bq au payout qDec TAG_REW_AUTH cfg.keyPtr bump
      log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote))
      (addLink coreProgId sx) =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      ((do
        if payout > 0 then
          let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
          let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
          tokenTransferCheckedSigned tp qv qm bq au payout qDec TAG_REW_AUTH cfg.keyPtr bump
        log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)) sx) := by
  by_cases hPos : (payout > 0)
  · simp only [hPos, ↓reduceIte]
    refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun qDec _ => ?_
    refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun bump _ => ?_
    have hNeX : accKey sx tp ≠ coreProgId := by
      rw [keySafe_accKey hNW8 hKSx]
      exact hNe0
    exact step_tail
      (tokenTransferCheckedSigned_link_eq hKSx.1 hKSx.2.1 hKSx.2.2.1 hKSx.2.2.2.1 hLo8 hNW8 hNeX)
      (fun _ => agnostic_op4_tail ep.dataPtr epId bidAmt payout)
  · simp only [hPos, ↓reduceIte]
    exact agnostic_op4_tail ep.dataPtr epId bidAmt payout sx _ _

private theorem claimDust_link_eq {coreProgId : Pubkey} {s0 sy : SvmState}
    {cfg ep au qv bq qm tp : AccountView} {epId totBids bidAmt payout newCB : UInt64}
    (hLo8 : ACC_MEM_LO.toNat ≤ tp.toNat) (hNW8 : tp.toNat + 88 < 2 ^ 64)
    (hNe0 : accKey s0 tp ≠ coreProgId)
    (hNW0 : cfg.toNat + 88 + 400 < 2 ^ 64) (hNW1 : ep.toNat + 88 + 112 < 2 ^ 64)
    (hDisj0 : cfg.toNat + 88 + 400 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ cfg.toNat)
    (hDisj1 : ep.toNat + 88 + 112 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ ep.toNat)
    (hKSy : KeySafe s0 sy tp 448) :
    (do
      if totBids > 0 && newCB == totBids then
        let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
        let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
        let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then
          let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
            Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
          storeU64 cfg.dataPtr RewOff.pendingClaims newPend
          storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
          storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
      if payout > 0 then
        let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
        let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
        tokenTransferCheckedSigned tp qv qm bq au payout qDec TAG_REW_AUTH cfg.keyPtr bump
      log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote))
      (addLink coreProgId sy) =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      ((do
        if totBids > 0 && newCB == totBids then
          let curClaimedQ ← loadU64 ep.dataPtr EpochOff.claimedQuote
          let quotePaid ← loadU64 ep.dataPtr EpochOff.quotePaid
          let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if dust > 0 then
            let newPend ← checkedSub64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) dust
              Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) dust
            storeU64 cfg.dataPtr RewOff.pendingClaims newPend
            storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
            storeU64 ep.dataPtr EpochOff.claimedQuote quotePaid
        if payout > 0 then
          let qDec ← loadU8 cfg.dataPtr RewOff.quoteDecimals
          let bump ← loadU8 cfg.dataPtr RewOff.pdaBump
          tokenTransferCheckedSigned tp qv qm bq au payout qDec TAG_REW_AUTH cfg.keyPtr bump
        log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 ep.dataPtr EpochOff.claimedQuote)) sy) := by
  by_cases hLast : (decide (totBids > 0) && newCB == totBids) = true
  · simp only [hLast, ↓reduceIte]
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_checkedSub64 _ _ _) (PureM.checkedSub64 _ _ _) fun dust _ => ?_
    by_cases hDust : (dust > 0)
    · simp only [hDust, ↓reduceIte]
      refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
      refine step_pure (agnostic_checkedSub64 _ _ _) (PureM.checkedSub64 _ _ _) fun _ _ => ?_
      refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
      refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun _ _ => ?_
      refine step_link (agnostic_storeU64 _ _ _) fun _ sy1 hw1 => ?_
      have hKy1 := keySafe_dataU64 hNW0 (by decide) hDisj0 hKSy hw1
      refine step_link (agnostic_storeU64 _ _ _) fun _ sy2 hw2 => ?_
      have hKy2 := keySafe_dataU64 hNW0 (by decide) hDisj0 hKy1 hw2
      refine step_link (agnostic_storeU64 _ _ _) fun _ sy3 hw3 => ?_
      exact claimCpi_link_eq hLo8 hNW8 hNe0 (keySafe_dataU64 hNW1 (by decide) hDisj1 hKy2 hw3)
    · simp only [hDust, ↓reduceIte]
      exact claimCpi_link_eq hLo8 hNW8 hNe0 hKSy
  · simp only [hLast]
    exact claimCpi_link_eq hLo8 hNW8 hNe0 hKSy

theorem claimAfterPayout_link_eq {coreProgId : Pubkey} {s0 s1 : SvmState}
    {cfg ep rc bd au qv bq qm tp : AccountView} {sz3 : Nat}
    {epId totBids bidAmt payout : UInt64}
    (hLo8 : ACC_MEM_LO.toNat ≤ tp.toNat) (hNW8 : tp.toNat + 88 < 2 ^ 64)
    (hNe0 : accKey s0 tp ≠ coreProgId)
    (hNW0 : cfg.toNat + 88 + 400 < 2 ^ 64)
    (hNW1 : ep.toNat + 88 + 112 < 2 ^ 64)
    (hNW2 : rc.toNat + 88 + 120 < 2 ^ 64)
    (hNW3 : bd.toNat + 88 + sz3 < 2 ^ 64)
    (hDisj0 : cfg.toNat + 88 + 400 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ cfg.toNat)
    (hDisj1 : ep.toNat + 88 + 112 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ ep.toNat)
    (hDisj2 : rc.toNat + 88 + 120 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ rc.toNat)
    (hDisj3 : bd.toNat + 88 + sz3 ≤ tp.keyPtr.toNat ∨ tp.keyPtr.toNat + 32 ≤ bd.toNat)
    (hKS1 : KeySafe s0 s1 tp 448) :
    claimAfterPayout cfg ep rc bd au qv bq qm tp epId totBids bidAmt payout
        (addLink coreProgId s1) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (claimAfterPayout cfg ep rc bd au qv bq qm tp epId totBids bidAmt payout s1) := by
  unfold claimAfterPayout
  have hRD2 : rc.dataPtr.toNat = rc.toNat + 88 := add_nat_of 88 (by omega)
  refine step_link (agnostic_zeroWords _ _ _) fun _ sa hZw => ?_
  have hKa := keySafe_zeroWords
    (by
      change rc.dataPtr.toNat + 0 + 8 * 15 < 2 ^ 64
      omega)
    (fun x hx hin => by
      unfold inSpan at hx
      have h32 : (32 : UInt64).toNat = 32 := rfl
      change _ + 0 ≤ _ ∧ _ < _ + 0 + 8 * 15 at hin
      omega) hKS1 hZw
  refine step_link (agnostic_storeU32 _ _ _) fun _ sb hW0 => ?_
  have hP0 : (rc.dataPtr + BidOff.magic).toNat = rc.dataPtr.toNat := by
    rw [show BidOff.magic = 0 from rfl, u64_add_0]
  have hKb := keySafe_storeU32 (by omega) (fun x hx hin => by
    unfold inSpan at hx hin
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega) hKa hW0
  refine step_pure (agnostic_lamports _) (PureM.lamports _) fun _ _ => ?_
  refine step_pure (agnostic_lamports _) (PureM.lamports _) fun _ _ => ?_
  refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun _ _ => ?_
  refine step_link (agnostic_setLamports _ _) fun _ sc hL3 => ?_
  have hKc := keySafe_lam hNW3 hDisj3 hKb hL3
  refine step_link (agnostic_setLamports _ _) fun _ sd hL2 => ?_
  have hKd := keySafe_lam hNW2 hDisj2 hKc hL2
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
  refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun newCB _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_link (agnostic_storeU64 _ _ _) fun _ se hWe1 => ?_
  have hKe := keySafe_dataU64 hNW1 (by decide) hDisj1 hKd hWe1
  by_cases hPos : (payout > 0)
  · simp only [hPos, ↓reduceIte]
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_link (agnostic_storeU64 _ _ _) fun _ sf hwf => ?_
    have hKf := keySafe_dataU64 hNW1 (by decide) hDisj1 hKe hwf
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_checkedSub64 _ _ _) (PureM.checkedSub64 _ _ _) fun _ _ => ?_
    refine step_link (agnostic_storeU64 _ _ _) fun _ sg hwg => ?_
    have hDust := claimDust_link_eq (epId := epId) (totBids := totBids) (bidAmt := bidAmt)
      (payout := payout) (newCB := newCB) (au := au) (qv := qv) (bq := bq) (qm := qm)
      hLo8 hNW8 hNe0 hNW0 hNW1 hDisj0 hDisj1 (keySafe_dataU64 hNW0 (by decide) hDisj0 hKf hwg)
    simp only [hPos, ↓reduceIte] at hDust
    exact hDust
  · simp only [hPos, ↓reduceIte]
    have hDust := claimDust_link_eq (epId := epId) (totBids := totBids) (bidAmt := bidAmt)
      (payout := payout) (newCB := newCB) (au := au) (qv := qv) (bq := bq) (qm := qm)
      hLo8 hNW8 hNe0 hNW0 hNW1 hDisj0 hDisj1 hKe
    simp only [hPos, ↓reduceIte] at hDust
    exact hDust

end Percolator.Verify.TypedRewardLinkedOp4Tail

#print axioms Percolator.Verify.TypedRewardLinkedOp4Tail.claimAfterPayout_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp4Tail."
