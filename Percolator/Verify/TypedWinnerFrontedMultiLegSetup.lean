import Percolator.Verify.TypedWinnerFrontedMultiLegOp23
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.TypedWinnerPayoutSetup
import LeanSVM.Verify.Hygiene

/-!
Multi-leg trace predicates (`WinnerFrontedMultiLegTrace` for 3-tx Op 23 → Op 10 → Op 7,
`WinnerFrontedMultiLegDirectTrace` for 2-tx Op 23 → Op 7 when Op 23 realizes directly),
remaining-open-legs pre-state predicate (`OpenSiblingLegsPre`), and shared Op 7 multi-leg
partial-withdrawal step helper (Issue #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegSetup

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (AT withdrawIx withdrawIx_size withdrawIx_op withdrawIx_amount)
open Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedWinnerPayoutSetup (nodup_of_map)

/-- Structured 3-transaction compiled `Core.dispatch` + `commitTx` trace for multi-leg partial
    withdrawal (`withdrawMultiMetas ... trailKeys`, amount `w`). -/
structure WinnerFrontedMultiLegTrace
    (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cRealized cFinal : Chain) : Prop where
  op23CalleeLinked :
    let metas23 := op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey
    let hCpi := oracleAmmCpiHandler K.matcherProgKey c0.slot
    let s0 := serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi
    ∃ f sM sC cs cs' t1,
      matcherFront ACC_MEM_LO s0 = .ok f sM ∧
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      isProgInv K.matcherProgKey sM.mem inv ∧
      marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () t1 ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, t1) ∧
      cClose = commitTx c0 metas23 [K.ownerWKey] t1
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cClose cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cRealized cFinal

/-- Structured 2-transaction compiled `Core.dispatch` + `commitTx` trace when Op 23 directly
    realizes the winning PnL (e.g., short taker closing second after long LP loss replenishes
    fronting capacity) and frees the closed slot, followed directly by multi-leg Op 7. -/
structure WinnerFrontedMultiLegDirectTrace
    (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (ix23 : ByteArray) (w : UInt64)
    (c0 cClose cFinal : Chain) : Prop where
  op23CalleeLinked :
    let metas23 := op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey
    let hCpi := oracleAmmCpiHandler K.matcherProgKey c0.slot
    let s0 := serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi
    ∃ f sM sC cs cs' t1,
      matcherFront ACC_MEM_LO s0 = .ok f sM ∧
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      isProgInv K.matcherProgKey sM.mem inv ∧
      marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () t1 ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, t1) ∧
      cClose = commitTx c0 metas23 [K.ownerWKey] t1
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey
      trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral cClose cFinal

/-- Pre-state obligations on the remaining open sibling legs (`j ≠ slotT`) and their trailing
    active, fresh-priced market accounts `trailKeys`. -/
def OpenSiblingLegsPre (c0 : Chain) (K : WinnerFrontedKeys) (fW0 : ChainAcct)
    (slotT : UInt64) (trailKeys : List Pubkey) (mktAcct : Nat → ChainAcct) : Prop :=
  1 ≤ trailKeys.length ∧ trailKeys.length ≤ 8 ∧
  (∀ r (hr : r < trailKeys.length), c0.accts trailKeys[r] = some (mktAcct r)) ∧
  (∀ r, r < trailKeys.length → (mktAcct r).owner = K.pid) ∧
  (∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat) ∧
  (∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET) ∧
  (∀ i : Fin 8, i.val ≠ slotT.toNat →
    let l := portfolioLayout.readSlotBytes fW0.data i.val
    l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
    let M := Market.readBytes (mktAcct r.val).data
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧
    l.lastRefreshSlot = c0.slot ∧ l.bankruptMark = 0 ∧
    l.cachedMm.toNat ≤ l.lockedMm.toNat ∧
    l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
    l.cachedIm.toNat = newMarginNat l M M.imBps ∧
    l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
    (M.lastOracleSlot ≠ c0.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
    LiveMarginFits l M ∧
    (if c0.slot ≥ M.lastOracleSlot then c0.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
    M.status = STATUS_ACTIVE)

/-- Shared Op 7 multi-leg partial withdrawal step from a post-realization chain `c` with closed
    slot `slotT` freed to `zeroLeg` and sibling legs preserved from `fW0`. -/
theorem op7_multiLeg_step_from_realized
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerFrontedKeys) {c0 c : Chain} {d0 d fW0 fW tokW0 mnt0 vlt0 : ChainAcct}
    {trailKeys : List Pubkey} {mktAcct : Nat → ChainAcct} {slotT w : UInt64}
    (hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
      K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup)
    (hTrailNd : trailKeys.Nodup)
    (hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
      K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey])
    (hc : ChainDataBounded c) (hSlotEq : c.slot = c0.slot)
    (hd : c.accts K.dexKey = some d) (hfW : c.accts K.pflWKey = some fW)
    (htok : c.accts K.tokWKey = some tokW0) (hmnt : c.accts K.mintKey = some mnt0)
    (hvlt : c.accts K.vaultKey = some vlt0)
    (hmkt : ∀ r (hr : r < trailKeys.length), c.accts trailKeys[r] = some (mktAcct r))
    (hOwn : d.owner = K.pid ∧ fW.owner = K.pid)
    (hSz : d.data.size = Dex.size.toNat ∧ fW.data.size = portfolioLayout.totalSize.toNat)
    (hDMeta : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Dex.readBytes d.data).quoteMint = K.mintKey ∧
      (Dex.readBytes d.data).vaultPda = K.vaultKey ∧
      (Dex.readBytes d.data).decimals = (Dex.readBytes d0.data).decimals ∧
      (Dex.readBytes d.data).vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hHMeta : (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fW.data).dex = K.dexKey ∧
      (PortfolioHeader.readBytes fW.data).owner = K.ownerWKey)
    (hZero : portfolioLayout.readSlotBytes fW.data slotT.toNat = zeroLeg)
    (hSib : ∀ j, j < 8 → j ≠ slotT.toNat →
      portfolioLayout.readSlotBytes fW.data j = portfolioLayout.readSlotBytes fW0.data j)
    (hOpenSibs : OpenSiblingLegsPre c0 K fW0 slotT trailKeys mktAcct)
    (hSpl : WinnerFrontedSplPre K d0 tokW0 mnt0 vlt0)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (hwPos : 0 < w.toNat)
    (hwCap : w.toNat ≤ (PortfolioHeader.readBytes fW.data).capital.toNat)
    (hwIm : (PortfolioHeader.readBytes fW.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes fW.data).capital.toNat - w.toNat) +
        (PortfolioHeader.readBytes fW.data).totalLockedMm.toNat)
    (hwNoOv : ((PortfolioHeader.readBytes fW.data).capital.toNat - w.toNat) +
      (PortfolioHeader.readBytes fW.data).totalLockedMm.toNat < 2 ^ 64)
    (hwTotCap : w.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hwVltBal : w.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (hwSplBal : w.toNat ≤ vlt0.splAmount.toNat)
    (hwSplNoOv : tokW0.splAmount.toNat + w.toNat < 2 ^ 64) :
    ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
      CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
          K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w) IxOp.withdrawCollateral c cFinal ∧
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = (PortfolioHeader.readBytes fW.data).capital - w ∧
      tokWFinal.splAmount = tokW0.splAmount + w ∧
      vltFinal.splAmount = vlt0.splAmount - w ∧
      (∀ j : UInt64, j.toNat < 8 →
        portfolioLayout.readSlotBytes fWFinal.data j.toNat =
          portfolioLayout.readSlotBytes fW.data j.toNat) := by
  have hDist7Base : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey].Nodup :=
    nodup_of_map hDistinct (idxs := [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩,
      ⟨8, by simp⟩, ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩]) (by simp)
  have hDist7 : (K.dexKey :: K.pflWKey :: K.ownerWKey :: K.tokWKey :: K.mintKey ::
      K.vaultKey :: K.tokProgKey :: trailKeys).Nodup := by
    change ([K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey] ++ trailKeys).Nodup
    refine List.nodup_append.mpr ⟨hDist7Base, hTrailNd, fun a ha b hb hab => ?_⟩
    subst hab
    refine hTrailDisj a hb ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
  have hTrailLen : (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey trailKeys).length ≤ MAX_TX_ACCOUNTS := by
    have h8 := hOpenSibs.2.1
    simp only [withdrawMultiMetas, TypedOutageExit.withdrawMetas, List.length_append, List.length_map,
      List.length_cons, List.length_nil, MAX_TX_ACCOUNTS]
    omega
  have hB7 : AgaveTxBounds c (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w) :=
    agaveTxBounds_of_chainDataBounded c _ _ _ hc hTrailLen
      (by simp [withdrawIx_size, PACKET_DATA_SIZE])
  obtain ⟨t3, hDisp3, _, hSt3, _, d3, fW3, vlt3, tokW3, hd3, hfW3, hvlt3, htok3,
      _, _, _, _, _, _, _, _, _, _, hCap3, hVlt3, hTok3, hLegs3⟩ :=
    op7_withdraw_open_multiLeg_live_constructive c K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey
      K.mintKey K.vaultKey K.tokProgKey trailKeys d fW tokW0 mnt0 vlt0 mktAcct (withdrawIx w) w
      hB7 hDist7 hd hfW htok hmnt hvlt hmkt (withdrawIx_op w) (by simp [withdrawIx_size])
      (withdrawIx_amount w) hwPos hOwn hOpenSibs.2.2.2.1 hOpenSibs.2.2.2.2.1
      hOpenSibs.2.2.2.2.2.1 hOpenSibs.1 hOpenSibs.2.1 hSz ⟨hDMeta.1, hHMeta.1⟩
      ⟨hHMeta.2.1, hHMeta.2.2⟩ hSpl.tokId hDMeta.2.1 hDMeta.2.2.1
      (fun i => by
        by_cases he : i.val = slotT.toNat
        · left
          rw [he, hZero]
          rfl
        · rw [hSib i.val i.isLt he, hSlotEq]
          exact hOpenSibs.2.2.2.2.2.2 i he)
      hwCap hwNoOv hwIm hwTotCap hwVltBal hSpl.splOwn hSpl.splSz hSpl.mintInit
      (hSpl.mintDec.trans hDMeta.2.2.2.1.symm)
      hSpl.vaultSt hSpl.destSt hSpl.vaultMint hSpl.destMint hSpl.vaultNN hSpl.destNN hSpl.vaultAuth
      hwSplBal hwSplNoOv (by
        rw [hDMeta.2.2.2.2]
        exact hSpl.pda) hSpl.offCurve hSpl.vaultDelegate
  let c3 := commitTx c (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
    K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] t3
  have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard (withdrawMultiMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
        K.vaultKey K.tokProgKey trailKeys) [K.ownerWKey] (withdrawIx w)
      IxOp.withdrawCollateral c c3 :=
    ⟨hSt3 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW,
      hB7, by simp [withdrawIx_size], withdrawIx_op w, ⟨t3, hDisp3, rfl⟩⟩
  exact ⟨c3, d3, fW3, tokW3, vlt3, hStep7, hStep7.toAT, hd3, hfW3, htok3, hvlt3,
    hCap3, hTok3, hVlt3, hLegs3⟩

#print axioms op7_multiLeg_step_from_realized
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegSetup."

end Percolator.Verify.TypedWinnerFrontedMultiLegSetup
