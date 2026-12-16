import Percolator.Verify.AbstractRewardAccountOpClaim

/-!
Verified compiled database step and trace relations (`VerifiedRewardDbStep`,
`VerifiedRewardDbTrace`) preserving all four components of `CompleteRewardDbInv`.
-/
namespace Percolator.Verify.AbstractRewardAccountVerifiedTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim

/-- Verified compiled executions with persistent readback and explicit write footprints. -/
inductive VerifiedRewardDbStep (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | init {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {cfg : AccountView}
      (entry : DispatchAt ACC_MEM_LO (tx.serialize L c) cfg 0)
      (magic : (tx.serialize L c).readU32 (cfg.dataPtr + 0) = (dbWord c L.cfgKey RewOff.magic).toUInt32) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | startEpoch {epKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
      {view : Pubkey → AccountView} {dex mkt auth mint vault tok prog : AccountView}
      {dexKey mktKey dexVaultKey : Pubkey}
      (idle : L.activeEpoch? = none) (fresh : epKey ∉ L.settledEpochs.map Prod.fst)
      (inputs : CompiledStartInput (tx.serialize L c) (L.atViews view) (view epKey) dex mkt auth mint vault tok prog)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c)) (after : RewardDbReadback (L.start epKey) d view post)
      (epochOwner : dbOwner c epKey = L.progId) (owners : ∀ key, dbOwner d key = dbOwner c key)
      (foreign : ∀ key ∈ [dexKey, mktKey, dexVaultKey], dbOwner c key ≠ L.progId)
      (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.quoteVaultKey →
        key ∉ [dexKey, mktKey, dexVaultKey] → dbData d key = dbData c key)
      (cfgFrame : ∀ off : Nat, (off < 296 ∨ 328 ≤ off ∧ off < 352 ∨ 376 ≤ off) →
        byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
      (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
      (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
      (epochBlank : (dbWord c epKey EpochOff.magic).toUInt32 = 0)
      (epochMagic : (dbWord d epKey EpochOff.magic).toUInt32 = MAGIC_EPOCH)
      (epochCfg : dbPubkey d epKey EpochOff.cfg = L.cfgKey) (epochSettled : dbByte d epKey EpochOff.settled = 0)
      (activeKey : dbPubkey d L.cfgKey RewOff.activeEpochAcc = epKey) :
      VerifiedRewardDbStep authPda L c (L.start epKey) d
  | submitBid {epKey bidRecKey bidderTokKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView} {bidder mint tok : AccountView}
      (_unsigned : authPda ∉ tx.signers) (active : L.activeEpoch? = some epKey)
      (inputs : CompiledBidInput (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bidder
        (view bidderTokKey) mint tok)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c)) (after : RewardDbReadback (L.bid bidRecKey) d view post)
      (freshOwner : bidRecKey ∉ L.activeReceipts → dbOwner c bidRecKey = L.progId)
      (owners : ∀ key, dbOwner d key = dbOwner c key) (bidderForeign : dbOwner c bidderTokKey ≠ L.progId)
      (footprint : ∀ key, key ≠ epKey → key ≠ bidRecKey → key ≠ bidderTokKey →
        key ≠ L.targetEscrowKey → dbData d key = dbData c key)
      (cfgFrame : dbData d L.cfgKey = dbData c L.cfgKey)
      (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
      (epochFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.targetEscrowKey) off = byteArrayRead (dbData c L.targetEscrowKey) off)
      (receiptRead : (tx.serialize L c).readU32 ((view bidRecKey).dataPtr + BidOff.magic) =
        (dbWord c bidRecKey BidOff.magic).toUInt32)
      (receiptCase : ((dbWord c bidRecKey BidOff.magic).toUInt32 = 0 ∧ bidRecKey ∉ L.activeReceipts) ∨
        bidRecKey ∈ L.activeReceipts)
      (freshFields : bidRecKey ∉ L.activeReceipts →
        (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_BID ∧ dbPubkey d bidRecKey BidOff.cfg = L.cfgKey ∧
        dbPubkey d bidRecKey BidOff.epochAcc = epKey ∧
        dbWord d bidRecKey BidOff.epochId = dbWord c epKey EpochOff.epochId)
      (topupFrame : bidRecKey ∈ L.activeReceipts → ∀ off : Nat, off < 112 →
        byteArrayRead (dbData d bidRecKey) off = byteArrayRead (dbData c bidRecKey) off) :
      VerifiedRewardDbStep authPda L c (L.bid bidRecKey) d
  | settleEpoch {epKey mintKey sinkKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView} {au tp : AccountView}
      (active : L.activeEpoch? = some epKey)
      (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
        (view epKey) au (view mintKey) tp (view sinkKey))
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
      (before : RewardDbReadback L c view (tx.serialize L c)) (after : RewardDbReadback (L.settle epKey) d view post)
      (owners : ∀ key, dbOwner d key = dbOwner c key)
      (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
      (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
        key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
      (cfgFrame : ∀ off : Nat, off < 344 →
        byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
      (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
      (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.targetEscrowKey) off = byteArrayRead (dbData c L.targetEscrowKey) off) :
      VerifiedRewardDbStep authPda L c (L.settle epKey) d
  | claimQuote {epKey bidRecKey destKey : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
      {tx : RewardDbTxn} {post : SvmState} {view : Pubkey → AccountView} {bd au qm tp : AccountView}
      {beforeKeys afterKeys : List (Pubkey × List Pubkey)} {preKeys restKeys : List Pubkey}
      {beforeViews afterViews : List (AccountView × List AccountView)} {preViews restViews : List AccountView}
      (split : L.settledEpochs = beforeKeys ++ (epKey, preKeys ++ bidRecKey :: restKeys) :: afterKeys)
      (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view) (view epKey) (view bidRecKey) bd au
        (view destKey) qm tp beforeViews afterViews preViews restViews)
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
      (committed : d = commitTx c tx.metas tx.signers post)
      (before : RewardDbReadback L c view (tx.serialize L c))
      (after : RewardDbReadback
        { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d view post)
      (layout : ({ L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys }).atViews view =
        { L.atViews view with settledEpochs := beforeViews ++ (view epKey, preViews ++ restViews) :: afterViews })
      (owners : ∀ key, dbOwner d key = dbOwner c key) (foreign : dbOwner c destKey ≠ L.progId)
      (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ bidRecKey →
        key ≠ L.quoteVaultKey → key ≠ destKey → dbData d key = dbData c key)
      (cfgFrame : ∀ off : Nat, off < 328 →
        byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
      (epochFrame : ∀ off : Nat, off < 96 →
        byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
      (quoteFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
        byteArrayRead (dbData d L.quoteVaultKey) off = byteArrayRead (dbData c L.quoteVaultKey) off)
      (targetFrame : dbData d L.targetEscrowKey = dbData c L.targetEscrowKey)
      (closed : (dbWord d bidRecKey BidOff.magic).toUInt32 = MAGIC_CLOSED) :
      VerifiedRewardDbStep authPda L c
        { L with settledEpochs := beforeKeys ++ (epKey, preKeys ++ restKeys) :: afterKeys } d
  | revert {L : RewardDbLayout} {c : AccountDb} {tx : RewardDbTxn} {code : UInt64} {failed : SvmState}
      (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .err code failed) :
      VerifiedRewardDbStep authPda L c L (tx.execute L c)
  | slot (L : RewardDbLayout) (c : AccountDb) (next : UInt64) (mono : c.slot ≤ next) :
      VerifiedRewardDbStep authPda L c L { c with slot := next }
  | donation {L : RewardDbLayout} {c d : AccountDb} (increase : RewardDbDonation L c d) :
      VerifiedRewardDbStep authPda L c L d

/-- Every verified compiled step preserves all four components of the complete invariant. -/
theorem verifiedRewardDbStep_preserves_inv {authPda : Pubkey} {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c) (step : VerifiedRewardDbStep authPda L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init entry magic => exact (complete_op0_init_preserves inv entry magic).choose_spec.choose_spec.2
  | startEpoch idle fresh inputs run committed before after epochOwner owners foreign footprint cfgFrame
      quoteFrame targetFrame epochBlank epochMagic epochCfg epochSettled activeKey =>
    exact complete_op1_startEpoch_preserves inv idle fresh inputs run committed before after epochOwner
      owners foreign footprint cfgFrame quoteFrame targetFrame epochBlank epochMagic epochCfg epochSettled activeKey
  | submitBid _unsigned active inputs run committed before after freshOwner owners bidderForeign footprint
      cfgFrame quoteFrame epochFrame targetFrame receiptRead receiptCase freshFields topupFrame =>
    exact complete_op2_submitBid_preserves inv _unsigned active inputs run committed before after freshOwner
      owners bidderForeign footprint cfgFrame quoteFrame epochFrame targetFrame receiptRead receiptCase
      freshFields topupFrame
  | settleEpoch active inputs run committed frame before after owners foreign footprint cfgFrame quoteFrame
      epochFrame targetFrame =>
    exact complete_op3_settleEpoch_preserves inv active inputs run committed frame before after owners
      foreign footprint cfgFrame quoteFrame epochFrame targetFrame
  | claimQuote split inputs run committed before after layout owners foreign footprint cfgFrame epochFrame
      quoteFrame targetFrame closed =>
    exact complete_op4_claimQuote_preserves inv split inputs run committed before after layout owners
      foreign footprint cfgFrame epochFrame quoteFrame targetFrame closed
  | revert run => exact completeRewardDb_revert_preserves_inv inv run
  | slot => exact inv.slot _
  | donation increase => exact completeRewardDb_donation_preserves_inv inv increase

/-- Reflexive transitive closure of verified database executions. -/
inductive VerifiedRewardDbTrace (authPda : Pubkey) :
    RewardDbLayout → AccountDb → RewardDbLayout → AccountDb → Prop
  | refl (L : RewardDbLayout) (c : AccountDb) : VerifiedRewardDbTrace authPda L c L c
  | step {L₀ L₁ L₂ : RewardDbLayout} {c d e : AccountDb}
      (previous : VerifiedRewardDbTrace authPda L₀ c L₁ d)
      (next : VerifiedRewardDbStep authPda L₁ d L₂ e) : VerifiedRewardDbTrace authPda L₀ c L₂ e

/-- Complete database safety follows by induction over freshly serialized compiled executions. -/
theorem verifiedRewardDbTrace_preserves_inv {authPda : Pubkey} {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀) (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c) :
    CompleteRewardDbInv authPda L c := by
  induction trace with
  | refl => exact initial
  | step _ next ih => exact verifiedRewardDbStep_preserves_inv (ih initial) next

end Percolator.Verify.AbstractRewardAccountVerifiedTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountVerifiedTrace."
