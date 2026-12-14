import Percolator.Verify.TypedWinnerFrontedOp23
import Percolator.Verify.TypedLiveWinnerFlat
import Percolator.Verify.TypedExactTrace
import LeanSVM.Verify.Hygiene

/-!
Account-key bundle, compiled 3-transaction trace predicate (`WinnerFrontedTrace`), and SPL/Vault
pre-state obligations for the fronting-enabled Op 23 → Op 10 → Op 7 winner payout chain (Issue #162).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedSetup

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWinnerFrontedOp23Helpers
open Percolator.Verify.TypedWindDownAndLiveness (op17Metas)
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedOutageExit (withdrawMetas withdrawIx)
open Percolator.Verify.TypedExactTrace

/-- All 13 public keys participating in the fronting-enabled Op 23 → Op 10 → Op 7 winner payout chain. -/
structure WinnerFrontedKeys where
  pid : Pubkey
  dexKey : Pubkey
  mktKey : Pubkey
  pflWKey : Pubkey
  ownerWKey : Pubkey
  lpPflKey : Pubkey
  matcherProgKey : Pubkey
  matcherCtxKey : Pubkey
  feedKey : Pubkey
  tokWKey : Pubkey
  mintKey : Pubkey
  vaultKey : Pubkey
  tokProgKey : Pubkey

/-- Structured 3-transaction compiled `Core.dispatch` + `commitTx` trace retaining:
    - Tx 1: compiled `OracleAmmMatcher.entrypoint` + Op 23 `Core.dispatch` + `commitTx`
    - Tx 2: permissionless Op 10 `RefreshLeg` `CompiledTxStep` (`signers = []`)
    - Tx 3: PDA-signed Op 7 `WithdrawCollateral` `CompiledTxStep` (`signers = [ownerWKey]`). -/
structure WinnerFrontedTrace
    (K : WinnerFrontedKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (ix23 : ByteArray) (hCpi : VerifyCpiHandler)
    (ammInput : Ptr) (sAmm0 tAmm : SvmState) (payout : UInt64)
    (c0 cClose cRealized cFinal : Chain) : Prop where
  ammEntry : OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm)
  op23Dispatched : ∃ t1,
    let metas23 := op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi) = .ok () t1 ∧
    Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi) = (0, t1) ∧
    cClose = commitTx c0 metas23 [K.ownerWKey] t1
  op10Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg cClose cRealized
  op7Step : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
    [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral cRealized cFinal

/-- SPL Token & Vault PDA obligations for the Op 7 withdrawal leg. -/
structure WinnerFrontedSplPre (K : WinnerFrontedKeys) (d0 tokW0 mnt0 vlt0 : ChainAcct) : Prop where
  tokId : K.tokProgKey = splTokenProgId
  splOwn : vlt0.owner = splTokenProgId ∧ mnt0.owner = splTokenProgId ∧ tokW0.owner = splTokenProgId
  splSz : vlt0.data.size = 165 ∧ mnt0.data.size = 82 ∧ tokW0.data.size = 165
  mintInit : byteArrayRead mnt0.data 45 = 1
  mintDec : byteArrayRead mnt0.data 44 = (Dex.readBytes d0.data).decimals
  vaultSt : byteArrayRead vlt0.data 108 = 1
  destSt : byteArrayRead tokW0.data 108 = 1
  vaultMint : byteArrayReadPubkey vlt0.data 0 = K.mintKey
  destMint : byteArrayReadPubkey tokW0.data 0 = K.mintKey
  vaultNN : byteArrayReadU32 vlt0.data 109 = 0
  destNN : byteArrayReadU32 tokW0.data 109 = 0
  vaultAuth : byteArrayReadPubkey vlt0.data 32 = K.vaultKey
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d0.data).vaultBump)
    (pubkeyToBytes K.pid) = pubkeyToBytes K.vaultKey
  offCurve : ConcreteIsOffCurvePda K.vaultKey
  vaultDelegate : byteArrayReadU32 vlt0.data 72 = 1 → byteArrayReadPubkey vlt0.data 76 ≠ K.vaultKey

/-- Preserves `ChainDataBounded` across a 3-account update keeping data sizes fixed. -/
theorem cdb_update3_local {c c' : Chain} {k0 k1 k2 : Pubkey} {a0 a1 a2 a0' a1' a2' : ChainAcct}
    (hc : ChainDataBounded c)
    (h0 : c.accts k0 = some a0) (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (h0' : c'.accts k0 = some a0') (h1' : c'.accts k1 = some a1') (h2' : c'.accts k2 = some a2')
    (s0 : a0'.data.size = a0.data.size) (s1 : a1'.data.size = a1.data.size)
    (s2 : a2'.data.size = a2.data.size)
    (hFr : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k2 → c'.accts k = c.accts k) :
    ChainDataBounded c' := by
  intro k a ha
  by_cases e0 : k = k0
  · subst e0
    rw [h0'] at ha
    cases ha
    rw [s0]
    exact hc k a0 h0
  · by_cases e1 : k = k1
    · subst e1
      rw [h1'] at ha
      cases ha
      rw [s1]
      exact hc k a1 h1
    · by_cases e2 : k = k2
      · subst e2
        rw [h2'] at ha
        cases ha
        rw [s2]
        exact hc k a2 h2
      · rw [hFr k e0 e1 e2] at ha
        exact hc k a ha

open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedOp23SettledDeltas Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedAdlReduceMath

private theorem settleFull_meta_eq (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    (settleFullD D M H L).magic = D.magic ∧ (settleFullD D M H L).quoteMint = D.quoteMint ∧
    (settleFullD D M H L).vaultPda = D.vaultPda ∧ (settleFullD D M H L).decimals = D.decimals ∧
    (settleFullD D M H L).vaultBump = D.vaultBump ∧
    (settleFullM M H L).magic = M.magic ∧ (settleFullM M H L).dex = M.dex ∧
    (settleFullM M H L).status = M.status ∧ (settleFullM M H L).marketId = M.marketId ∧
    (settleFullH M H L).magic = H.magic ∧ (settleFullH M H L).dex = H.dex ∧
    (settleFullH M H L).owner = H.owner := by
  have hMidD : (settleMidD D M H L).magic = D.magic ∧ (settleMidD D M H L).quoteMint = D.quoteMint ∧
      (settleMidD D M H L).vaultPda = D.vaultPda ∧ (settleMidD D M H L).decimals = D.decimals ∧
      (settleMidD D M H L).vaultBump = D.vaultBump := by
    unfold settleMidD TypedWindDownLosingLeg.waterfallD TypedWindDownLosingLeg.creditedD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hMidM : (settleMidM M H L).magic = M.magic ∧ (settleMidM M H L).dex = M.dex ∧
      (settleMidM M H L).status = M.status ∧ (settleMidM M H L).marketId = M.marketId := by
    unfold settleMidM TypedWindDownLosingLeg.waterfallM TypedWindDownLosingLeg.creditedM
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRealD (D' : Dex) (M' : Market) (pp : UInt64) :
      (TypedOp23SettledMath.realizeD D' M' pp).magic = D'.magic ∧
      (TypedOp23SettledMath.realizeD D' M' pp).quoteMint = D'.quoteMint ∧
      (TypedOp23SettledMath.realizeD D' M' pp).vaultPda = D'.vaultPda ∧
      (TypedOp23SettledMath.realizeD D' M' pp).decimals = D'.decimals ∧
      (TypedOp23SettledMath.realizeD D' M' pp).vaultBump = D'.vaultBump := by
    unfold TypedOp23SettledMath.realizeD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRealM (M' : Market) (pp : UInt64) :
      (TypedOp23SettledMath.realizeM M' pp).magic = M'.magic ∧
      (TypedOp23SettledMath.realizeM M' pp).dex = M'.dex ∧
      (TypedOp23SettledMath.realizeM M' pp).status = M'.status ∧
      (TypedOp23SettledMath.realizeM M' pp).marketId = M'.marketId := by
    unfold TypedOp23SettledMath.realizeM
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRealH (H' : PortfolioHeader) (M' : Market) (pp : UInt64) :
      (TypedOp23SettledMath.realizeH H' M' pp).magic = H'.magic ∧
      (TypedOp23SettledMath.realizeH H' M' pp).dex = H'.dex ∧
      (TypedOp23SettledMath.realizeH H' M' pp).owner = H'.owner := by
    unfold TypedOp23SettledMath.realizeH
    refine ⟨?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have rD := hRealD (settleMidD D M H L) (settleMidM M H L) (settleMidPnl L M)
  have rM := hRealM (settleMidM M H L) (settleMidPnl L M)
  have rH := hRealH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)
  exact ⟨rD.1.trans hMidD.1, rD.2.1.trans hMidD.2.1, rD.2.2.1.trans hMidD.2.2.1,
    rD.2.2.2.1.trans hMidD.2.2.2.1, rD.2.2.2.2.trans hMidD.2.2.2.2,
    rM.1.trans hMidM.1, rM.2.1.trans hMidM.2.1, rM.2.2.1.trans hMidM.2.2.1, rM.2.2.2.trans hMidM.2.2.2,
    rH.1, rH.2.1, rH.2.2⟩

/-- Metadata preservation across `postTradeDex`, `postTradeMkt`, and `postTradeHdrL`. -/
theorem postTrade_meta_eq (D : Dex) (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) :
    let D1 := postTradeDex D M HL HS LL LS
    let M1 := postTradeMkt M HL HS LL LS fq
    let H1 := postTradeHdrL M HL HS LL LS fq px curSlot
    D1.magic = D.magic ∧ D1.quoteMint = D.quoteMint ∧ D1.vaultPda = D.vaultPda ∧
    D1.decimals = D.decimals ∧ D1.vaultBump = D.vaultBump ∧
    M1.magic = M.magic ∧ M1.dex = M.dex ∧ M1.status = M.status ∧ M1.marketId = M.marketId ∧
    H1.magic = HL.magic ∧ H1.dex = HL.dex ∧ H1.owner = HL.owner := by
  have sL := settleFull_meta_eq D M HL LL
  have sS := settleFull_meta_eq (settleFullD D M HL LL) (settleFullM M HL LL) HS LS
  have hRedM (M' : Market) (redL redS : UInt64) :
      (reducedMktAdl M' LL LS fq redL redS).magic = M'.magic ∧
      (reducedMktAdl M' LL LS fq redL redS).dex = M'.dex ∧
      (reducedMktAdl M' LL LS fq redL redS).status = M'.status ∧
      (reducedMktAdl M' LL LS fq redL redS).marketId = M'.marketId := by
    unfold reducedMktAdl TypedReduceOnlyOffMark.debitedMkt baseRedMktAdl
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRedH (H' : PortfolioHeader) (L' : Leg) (M' : Market) (red : UInt64) :
      (applySpreadToLongHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).magic = H'.magic ∧
      (applySpreadToLongHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).dex = H'.dex ∧
      (applySpreadToLongHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).owner = H'.owner := by
    unfold applySpreadToLongHdr reducedHdrAdl
    refine ⟨?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have rM := hRedM (settleFullM (settleFullM M HL LL) HS LS)
    (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)
    (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)
  have rH := hRedH (settleFullH M HL LL) (settleFullL M HL LL curSlot)
    (postTradeMkt M HL HS LL LS fq) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)
  exact ⟨sS.1.trans sL.1, sS.2.1.trans sL.2.1, sS.2.2.1.trans sL.2.2.1,
    sS.2.2.2.1.trans sL.2.2.2.1, sS.2.2.2.2.1.trans sL.2.2.2.2.1,
    rM.1.trans (sS.2.2.2.2.2.1.trans sL.2.2.2.2.2.1),
    rM.2.1.trans (sS.2.2.2.2.2.2.1.trans sL.2.2.2.2.2.2.1),
    rM.2.2.1.trans (sS.2.2.2.2.2.2.2.1.trans sL.2.2.2.2.2.2.2.1),
    rM.2.2.2.trans (sS.2.2.2.2.2.2.2.2.1.trans sL.2.2.2.2.2.2.2.2.1),
    rH.1.trans sL.2.2.2.2.2.2.2.2.2.1,
    rH.2.1.trans sL.2.2.2.2.2.2.2.2.2.2.1,
    rH.2.2.trans sL.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Arithmetic lemma: when `M1.realizedPool < pp` and `M1.totalPosPnl ≤ M1.realizedPool + frontAvail M1`,
    the insurance-fronted slice `fromIns = pp - minU pp M1.realizedPool` is strictly positive and
    `M1.insFronted + fromIns > 0` without `UInt64` wrap. -/
theorem fronted_slice_pos {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {pp : UInt64}
    (hLt : M1.realizedPool.toNat < pp.toNat)
    (hCap : M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat)
    (hFits : PayoutFits D1 M1 H1 pp) :
    let fromIns := pp - minU pp M1.realizedPool
    0 < fromIns.toNat ∧ 0 < (M1.insFronted + fromIns).toNat := by
  dsimp only
  have hMin : (minU pp M1.realizedPool).toNat = M1.realizedPool.toNat := by
    rw [minU_toNat, Nat.min_eq_right (Nat.le_of_lt hLt)]
  have hLe : minU pp M1.realizedPool ≤ pp :=
    UInt64.le_iff_toNat_le.mpr (hMin.symm ▸ Nat.le_of_lt hLt)
  have hSub : (pp - minU pp M1.realizedPool).toNat = pp.toNat - M1.realizedPool.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hLe, hMin]
  have hNoOv : M1.insFronted.toNat + (pp - minU pp M1.realizedPool).toNat < 2 ^ 64 :=
    hFits.fronted (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hFits.available]
      exact hCap))
  refine ⟨by omega, ?_⟩
  rw [u64_add_toNat_noWrap hNoOv]
  omega

#print axioms cdb_update3_local
#print axioms fronted_slice_pos
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedSetup."

end Percolator.Verify.TypedWinnerFrontedSetup
