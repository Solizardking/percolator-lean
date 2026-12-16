import Percolator.Verify.AbstractCorePoolNavTrace
namespace Percolator.Verify.AbstractCorePoolNav
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveFields
open TypedModuleMathAndIns AbstractCoreInsBufLink
open InsuranceModule LeanSVM.Verify.MathSpecs
/-- The compiled buffer withdrawal burns exactly the instruction's share count, including queued claims. -/
theorem compiled_buffer_withdraw_exact_share_burn
    {input : Ptr} {s post : SvmState} {v : InsLiquidityAccounts} {pid : Pubkey}
    (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s)
    (run : handleWithdraw input s = .ok () post) (parse : v.Parsed input s)
    (core : accKey s v.core = pid) (own : accOwner s v.market = pid)
    (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
    (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
      s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
      v.vault v.tokenProgram v.core)
    (link : s.linkedCalleeProgs = []) (contract : CoreBufWithdrawCpiContract pid s.cpiHandler) :
    (post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat =
      (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - (s.readU64 (v.ix.ptr + 1)).toNat := by
  obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
    (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
  cases parse.unique (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
    ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  subst core
  obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
  exact facts.2.2.2.2.2.2.2.2.2.1
private def positivePoolMarket : ChainAcct :=
  ⟨Pubkey.zero, concreteTypedWorld.progId, 0,
    mkMktBytes fun | 184 => 100 | 368 => 1 | 400 => 7 | 408 => 2 | _ => 0, false⟩
/-- A concrete live market starts both kinds with 100 existing shares and exact buffer cash seven.
This instantiates the trace theorem at its reflexive base, without a zero-share genesis premise. -/
theorem compiled_core_and_pool_trace_nav_positive_witness :
    ∃ a : PoolNavState, isLiveMktAcct concreteTypedWorld.progId a.market ∧
      a.insuranceShares = 100 ∧ a.buffer.totalShares = 100 ∧ a.buffer.cash = 7 ∧
      0 < a.insuranceShares ∧ 0 < a.buffer.totalShares ∧
      acctMktInsuranceAuth a.market ≠ Pubkey.zero ∧ acctMktBufferAuth a.market ≠ Pubkey.zero ∧
      CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
        (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a ∧
      InsPoolTrace 5000 a.insurance a.insurance ∧ BufferTrace a.buffer a.buffer ∧ a.Good := by
  let a : PoolNavState := ⟨positivePoolMarket, 100, ⟨7, 100, 0, 0, 0⟩⟩
  have live : isLiveMktAcct concreteTypedWorld.progId a.market := by
    unfold isLiveMktAcct
    decide +kernel
  have trace : CompiledCorePoolTrace concreteTypedWorld Pubkey.zero
      (acctMktInsuranceAuth a.market) (acctMktBufferAuth a.market) 5000 a [] a := .refl a
  have result := compiled_core_and_pool_trace_nav trace (resolvedFrontedZero_of_active (by decide +kernel))
    (by decide +kernel) (by decide) (by decide)
  exact ⟨a, live, rfl, rfl, rfl, by decide, by decide, by decide +kernel, by decide +kernel,
    trace, result.1, result.2.1, result.2.2.1⟩
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
