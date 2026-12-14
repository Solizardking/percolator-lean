import Percolator.Verify.TypedWinnerFrontedOp23
import Percolator.Verify.TypedVaultLpOracleAmmHandler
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
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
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

/-- Agave-marshaling callee-linked `VerifyCpiHandler` executing compiled `OracleAmmMatcher.dispatch`
    at `slot` on `marshalCpiCalleeState`, committing only `oracleAmmWriteAllowed` bytes via
    `commitCpiCalleeWritable`, and delegating all non-matcher targets to `defaultCpiHandler`. -/
def oracleAmmCpiHandler (ammProg : Pubkey) (slot : UInt64) : VerifyCpiHandler := fun mem inv =>
  if isProgInvBool ammProg mem inv then
    match marshalCpiCalleeState ammProg mem inv with
    | none => (1, mem)
    | some cs0 =>
      match OracleAmmMatcher.dispatch ACC_MEM_LO { cs0 with slot := slot } with
      | .ok () cs' =>
        let raw := commitCpiCalleeWritable mem inv cs'
        (0, fun x =>
          if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x then raw x else mem x)
      | .err e _ => (if e == 0 then 1 else e, mem)
  else
    defaultCpiHandler mem inv

/-- Structured 3-transaction compiled `Core.dispatch` + `commitTx` trace retaining:
    - Tx 1: callee-linked Op 23 `Core.dispatch` + `commitTx` executing compiled
      `OracleAmmMatcher.entrypoint` on the exact marshaled CPI callee state from `decodeCpiInvocation`
    - Tx 2: permissionless Op 10 `RefreshLeg` `CompiledTxStep` (`signers = []`)
    - Tx 3: PDA-signed Op 7 `WithdrawCollateral` `CompiledTxStep` (`signers = [ownerWKey]`). -/
structure WinnerFrontedTrace
    (K : WinnerFrontedKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (ix23 : ByteArray) (payout : UInt64)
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
    (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
    [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral cRealized cFinal

/-- SPL Token & Vault PDA obligations for the Op 7 withdrawal leg, including trader wallet ownership. -/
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
  destOwner : tokW0.splOwner = K.ownerWKey
  vaultNN : byteArrayReadU32 vlt0.data 109 = 0
  destNN : byteArrayReadU32 tokW0.data 109 = 0
  vaultAuth : byteArrayReadPubkey vlt0.data 32 = K.vaultKey
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d0.data).vaultBump)
    (pubkeyToBytes K.pid) = pubkeyToBytes K.vaultKey
  offCurve : ConcreteIsOffCurvePda K.vaultKey
  vaultDelegate : byteArrayReadU32 vlt0.data 72 = 1 → byteArrayReadPubkey vlt0.data 76 ≠ K.vaultKey

/-- Derives the marshaled `OracleAmmMatcher.entrypoint` execution and authorized
    `commitCpiCalleeWritable` writeback directly from the decoded Op 23 CPI invocation. -/
theorem op23_callee_linked_amm_entry
    (K : WinnerFrontedKeys) {c0 : Chain} {ix23 : ByteArray}
    {f : MatcherFront} {sM sC : SvmState}
    (b : TxSlotBundle c0 (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
      K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey) [K.ownerWKey] ix23 K.pid 8)
    (front : matcherFront ACC_MEM_LO (b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC) :
    let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    isProgInv K.matcherProgKey sM.mem inv ∧
    ∃ cs cs',
      marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
      OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
      sM.cpiHandler sM.mem inv = (0, fun x =>
        if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
          commitCpiCalleeWritable sM.mem inv cs' x
        else sM.mem x) := by
  have hW := TypedVaultLpOracleAmmFront.matcherFront_wire b.hB (by simp [op23AmmMetas]) front
  have hCpiEq : sM.cpiHandler = oracleAmmCpiHandler K.matcherProgKey c0.slot := hW.1
  have hProgPtr := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProgKey := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  have hProg : isProgInv K.matcherProgKey sM.mem inv := by
    have hLen6 : 6 ≤ (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey
        K.matcherProgKey K.matcherCtxKey K.mktKey K.feedKey).length := by simp [op23AmmMetas]
    have hPtrEq : inv.progKeyPtr =
        AccountView.keyPtr ((mkCanonBundle (progId := K.pid) b.hB hLen6).slotPtr 4) := hProgPtr
    have hK4 : (mkCanonBundle (progId := K.pid) b.hB hLen6).key 4 = K.matcherProgKey := rfl
    rw [hK4] at hProgKey
    unfold isProgInv
    rw [hPtrEq]
    exact ⟨congrArg Pubkey.w0 hProgKey, congrArg Pubkey.w1 hProgKey,
      congrArg Pubkey.w2 hProgKey, congrArg Pubkey.w3 hProgKey⟩
  obtain ⟨_, _, _, proposal, hCall, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC syscall
  have hCall' : oracleAmmCpiHandler K.matcherProgKey c0.slot sM.mem inv = (0, proposal) :=
    hCpiEq ▸ hCall
  unfold oracleAmmCpiHandler at hCall'
  rw [(isProgInvBool_eq_true_iff K.matcherProgKey sM.mem inv).mpr hProg] at hCall'
  simp only [↓reduceIte] at hCall'
  cases hM : marshalCpiCalleeState K.matcherProgKey sM.mem inv with
  | none =>
    rw [hM] at hCall'
    exact absurd (Prod.mk.inj hCall').1 (by decide)
  | some cs =>
    rw [hM] at hCall'
    dsimp only at hCall'
    cases hD : OracleAmmMatcher.dispatch ACC_MEM_LO { cs with slot := c0.slot } with
    | ok u cs' =>
      cases u
      rw [hD] at hCall'
      have hEntry : OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') := by
        unfold OracleAmmMatcher.entrypoint SolanaM.runEntry
        rw [hD]
      exact ⟨hProg, cs, cs', hM, hEntry, hCall.trans (congrArg (0, ·) (Prod.mk.inj hCall').2.symm)⟩
    | err e _ =>
      rw [hD] at hCall'
      have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hCall').1
      split at hE0
      · exact absurd hE0 (by decide)
      · exact absurd (beq_iff_eq.mpr hE0) (by assumption)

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
      let rd := TypedOp23SettledMath.realizeD D' M' pp
      rd.magic = D'.magic ∧ rd.quoteMint = D'.quoteMint ∧ rd.vaultPda = D'.vaultPda ∧
      rd.decimals = D'.decimals ∧ rd.vaultBump = D'.vaultBump := by
    unfold TypedOp23SettledMath.realizeD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRealM (M' : Market) (pp : UInt64) :
      let rm := TypedOp23SettledMath.realizeM M' pp
      rm.magic = M'.magic ∧ rm.dex = M'.dex ∧ rm.status = M'.status ∧ rm.marketId = M'.marketId := by
    unfold TypedOp23SettledMath.realizeM
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRealH (H' : PortfolioHeader) (M' : Market) (pp : UInt64) :
      let rh := TypedOp23SettledMath.realizeH H' M' pp
      rh.magic = H'.magic ∧ rh.dex = H'.dex ∧ rh.owner = H'.owner := by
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

#print axioms op23_callee_linked_amm_entry
#print axioms fronted_slice_pos
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedSetup."

end Percolator.Verify.TypedWinnerFrontedSetup
