import Percolator.Verify.TypedAuthenticCorePoolCpi
import Percolator.Verify.AbstractAuthenticModuleWithdraw
import LeanSVM.Verify.Hygiene

/-!
# Authentic `InsuranceExecution.modWithdraw` Constructor for `#148`

Derives `InsuranceExecution.modWithdraw` directly from `AuthenticCpi w hCpi` and `AgaveTxBounds`
via `cpiCallsWithin_handleWithdraw` and `authenticCpi_coreWithdrawAt_ins`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitAuthExec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.AbstractAuthenticModuleWithdraw
open Percolator.Verify.AbstractAuthenticModuleCpiStage
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns

private theorem dispatch_op_run {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState} {op : UInt8}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    (op = 1 → handleDeposit ACC_MEM_LO s = .ok () t) ∧
    (op = 2 → handleWithdraw ACC_MEM_LO s = .ok () t) ∧
    ∃ n a0 slice pid, parseIxOnly ACC_MEM_LO s = .ok (n, a0, slice, pid) s ∧
      1 ≤ slice.len.toNat ∧ s.readU8 (slice.ptr + 0) = op := by
  intro s
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  have hP := hv.parseIxOnly_valid
  have hIxLt : ix.size < 2 ^ 64 := by
    have := bounds.2.2
    omega
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have h1Le : 1 ≤ (UInt64.ofNat ix.size).toNat := by omega
  have hRd0 : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = op := by
    have hr := ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds 0 hLen
    rw [show UInt64.ofNat 0 = 0 from rfl] at hr
    exact hr.trans hOp
  have hStep : (if (op == 0) = true then handleInitPool ACC_MEM_LO
      else if (op == 1) = true then handleDeposit ACC_MEM_LO
      else if (op == 2) = true then handleWithdraw ACC_MEM_LO
      else if (op == 3) = true then handleCloseReceipt ACC_MEM_LO
      else if (op == 4) = true then handleRequestWithdraw ACC_MEM_LO
      else if (op == 5) = true then handleCancelWithdraw ACC_MEM_LO
      else SolanaM.fail PErr.invalidInstruction) s = .ok () t := by
    unfold InsuranceModule.dispatch at hDisp
    obtain ⟨⟨n, a0, slice, pid⟩, s1, hP1, hRest⟩ := (bind_ok_iff ..).mp hDisp
    have hInj := SvmStep.ok.inj (hP1.symm.trans hP)
    cases hInj.1
    cases hInj.2
    obtain ⟨⟨⟩, s2, hReq, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hc : decide ((UInt64.ofNat ix.size) ≥ 1) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr h1Le)
    unfold SolanaM.require at hReq
    simp only [hc, ↓reduceIte, SolanaM.pure] at hReq
    cases hReq
    obtain ⟨op0, s3, hLd, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hInj2 := SvmStep.ok.inj hLd
    cases hInj2.1
    cases hInj2.2
    rw [hRd0] at hRest
    exact hRest
  refine ⟨fun h1 => ?_, fun h2 => ?_, _, _, _, _, hP, h1Le, hRd0⟩
  · subst h1
    simpa only [show ((1 : UInt8) == 0) = false from by decide,
      show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep
  · subst h2
    simpa only [show ((2 : UInt8) == 0) = false from by decide,
      show ((2 : UInt8) == 1) = false from by decide,
      show ((2 : UInt8) == 2) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep

/-- Construct `InsuranceExecution.modWithdraw` directly from `AuthenticCpi w hCpi` and `AgaveTxBounds`. -/
theorem authentic_insuranceExecution_withdraw {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {modId poolKey trackedKey : Pubkey} {cap : Nat}
    {hCpi : VerifyCpiHandler} {post : SvmState} {a : InsLiquidityAccounts}
    (bounds : AgaveTxBounds c metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hModNe : modId ≠ w.progId) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () post)
    (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok 0
      (serializeTxWithCpi c metas sg ix modId hCpi))
    (hParse : a.Parsed ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi))
    (hPool : accKey (serializeTxWithCpi c metas sg ix modId hCpi) a.pool = poolKey)
    (hCore : accKey (serializeTxWithCpi c metas sg ix modId hCpi) a.core = w.progId)
    (hMkt : accKey (serializeTxWithCpi c metas sg ix modId hCpi) a.market = trackedKey)
    (hOwn : accOwner (serializeTxWithCpi c metas sg ix modId hCpi) a.market = w.progId)
    (hMktLen : MktOff.size.toNat ≤
      ((serializeTxWithCpi c metas sg ix modId hCpi).readU64 (a.market + ABI.accDataLenOffset)).toNat)
    (hMagic : (serializeTxWithCpi c metas sg ix modId hCpi).readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (hMktId : (serializeTxWithCpi c metas sg ix modId hCpi).readU64 (a.market.dataPtr + MktOff.marketId) =
      (serializeTxWithCpi c metas sg ix modId hCpi).readU64 (a.pool.dataPtr + InsPoolOff.marketId))
    (hBurn : ((serializeTxWithCpi c metas sg ix modId hCpi).readU64 (a.ix.ptr + 1)).toNat <
      ((serializeTxWithCpi c metas sg ix modId hCpi).readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    InsuranceExecution w.progId poolKey trackedKey cap s post
      (moduleInsState s a.market a.pool) (moduleInsState post a.market a.pool) := by
  intro s
  have hRun := (dispatch_op_run bounds hLen hOp hDisp).2.1 rfl
  obtain ⟨hCalls, a0, hP0, hLayFn⟩ := cpiCallsWithin_handleWithdraw bounds hRun
  have hEq : a0 = a := hP0.unique hParse
  subst hEq
  have hLay := hLayFn hMktLen (hCore.symm ▸ hModNe)
  have hRoom : 888 < s.stackSp.toNat := by
    change 888 < STACK_MEM_HI.toNat
    decide
  have hInv := cpiRunWithin_weaken (fun _ _ hw => authenticCpi_coreWithdrawAt_ins hAuth hw) hCalls
  exact .modWithdraw rfl hDisp hRoom (Nat.le_refl _) hKind hRun hParse hPool hCore hMkt hOwn hMktLen
    hMagic hMktId hBurn hLay rfl hInv

#print axioms authentic_insuranceExecution_withdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitAuthExec."

end Percolator.Verify.TypedInsDelayedExitAuthExec
