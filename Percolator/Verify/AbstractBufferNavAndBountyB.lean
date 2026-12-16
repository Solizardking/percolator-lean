import Percolator.Verify.AbstractBufferNavAndBountyA
namespace Percolator.Verify.AbstractBufferNavAndBounty
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf MktGlobalInv IsMktAcct)
open Percolator.Verify.TypedPnlSolvent (D_PNL TypedMktPnlSolventInv marketLegs unrealLong unrealShort)
/-- Actual compiled memory with opcode-specific ghost updates. -/
def moduleBufPost (s : SvmState) (pool market : AccountView) (inn outw : Nat)
    (a : BufferState) : BufferState :=
  { cash := (s.readU64 (market.dataPtr + MktOff.buffer)).toNat
    totalShares := (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    cumIn := a.cumIn + inn
    cumOut := a.cumOut + outw
    cumCharged := a.cumCharged }
/-- Core charges are exactly the settlement and resolution opcodes. -/
def BufChargeOp (op : LiveOp) : Prop :=
  op = .refreshLeg ∨ op = .trade ∨ op = .liquidate ∨ op = .clearDeadLeg ∨
    op = .tradeWithMatcher ∨ op = .startWindDown ∨ op = .resolveMarket ∨ op = .claimResolved
/-- All other Core opcodes preserve the buffer record and every ghost counter. -/
def BufKeepOp (op : LiveOp) : Prop :=
  op ≠ .depositBuffer ∧ op ≠ .withdrawBuffer ∧ ¬ BufChargeOp op
/-- Exact handler market-account slot for each Core LiveOp: slot 0 for `startWindDown` and `updateOracle`, slots
    `6 .. 6 + ix[1] - 1` for `tradeWithMatcher`, slot 1 for every other market-mutating op, none for marketless ops. -/
def CoreMktSlotOk (op : LiveOp) (pre : SvmState) (ix : LeanSVM.ByteSlice)
    (index : UInt64) : Prop :=
  match op with
  | .startWindDown | .updateOracle => index = 0
  | .tradeWithMatcher =>
      6 ≤ index.toNat ∧ index.toNat < 6 + (pre.readU8 (ix.ptr + 1)).toNat
  | .createMarket | .depositInsurance | .withdrawInsurance | .refreshLeg
  | .trade | .liquidate | .clearDeadLeg | .resolveMarket | .claimResolved
  | .claimReward | .depositBuffer | .withdrawBuffer => index = 1
  | _ => True
/-- The record's opcode is the byte parsed by the successful Core dispatch, and
`market` is bound to the exact handler market account slot for `op`. -/
def CoreBufExecution (op : LiveOp) (m1 m2 : ChainAcct) : Prop :=
  ∃ (input : Ptr) (pre post : SvmState) (n : UInt64) (first market : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (index : UInt64),
    Core.dispatch input pre = .ok () post ∧
    parseIxOnly input pre = .ok (n, first, ix, pid) pre ∧
    pre.readU8 ix.ptr = op.code ∧
    CoreMktSlotOk op pre ix index ∧
    Market.read pre market.dataPtr = mktOf m1 ∧
    Market.read post market.dataPtr = mktOf m2 ∧
    index < n ∧ skipAccounts first index pre = .ok market pre
inductive CombinedBufStep (percProgId poolKey : Pubkey) : BufferState → BufferState → Prop
  | modInitPool {input : Ptr} {s s' : SvmState}
      {pool payer market dex mint core sys : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
      {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleInitPool input s = .ok () s')
      (parse : parseStrict7 input PErr.aliasedAccounts s =
        .ok (pool, payer, market, dex, mint, core, sys, ix, pid) s)
      (coreEq : accKey s core = percProgId)
      (marketOwner : readPubkey s market.ownerPtr = percProgId)
      (poolEq : accKey s pool = poolKey)
      (hKind : s'.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (virgin : a.totalShares = 0)
      (hCash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (cashFrame : s'.readU64 (market.dataPtr + MktOff.buffer) =
        s.readU64 (market.dataPtr + MktOff.buffer))
      (sharesZero : s'.readU64 (pool.dataPtr + InsPoolOff.totalShares) = 0) :
      CombinedBufStep percProgId poolKey a a
  | modDeposit {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleDeposit input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (layout : InsDepositLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufDepositCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      CombinedBufStep percProgId poolKey a
        (moduleBufPost s' v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a)
  | modWithdraw {input : Ptr} {s s' : SvmState} {v : InsLiquidityAccounts} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleWithdraw input s = .ok () s')
      (parse : v.Parsed input s) (poolEq : accKey s v.pool = poolKey)
      (coreEq : accKey s v.core = percProgId)
      (marketOwner : readPubkey s v.market.ownerPtr = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (v.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (v.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (v.market.dataPtr + MktOff.marketId) =
        s.readU64 (v.pool.dataPtr + InsPoolOff.marketId))
      (layout : InsWithdrawLayoutOk s v.pool v.receipt v.owner v.dex v.market v.token v.mint
        v.vault v.tokenProgram v.core)
      (link : s.linkedCalleeProgs = [])
      (contract : CoreBufWithdrawCpiContract percProgId s.cpiHandler)
      (hCash : a.cash = (s.readU64 (v.market.dataPtr + MktOff.buffer)).toNat)
      (hShares : a.totalShares = (s.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat) :
      CombinedBufStep percProgId poolKey a
        (moduleBufPost s' v.pool v.market 0
          (a.cash - (s'.readU64 (v.market.dataPtr + MktOff.buffer)).toNat) a)
  | modRequestWithdraw {input : Ptr} {s s' : SvmState} {pool market : AccountView}
      {n : UInt64} {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (kind : peekPoolKind input s = .ok 1 s)
      (run : InsuranceModule.handleRequestWithdraw input s = .ok () s')
      (parse : parseIxOnly input s = .ok (n, pool, ix, pid) s)
      (marketKey : accKey s market = readPubkey s (pool.dataPtr + InsPoolOff.market))
      (marketOwner : readPubkey s market.ownerPtr = percProgId)
      (poolEq : accKey s pool = poolKey)
      (hCash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (hCash' : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (hShares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (hShares' : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | modCancelWithdraw {input : Ptr} {s s' : SvmState} {pool receipt owner market : AccountView}
      {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleCancelWithdraw input s = .ok () s')
      (parse : parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s)
      (poolEq : accKey s pool = poolKey)
      (receiptPool : readPubkey s (receipt.dataPtr + InsRecOff.pool) = poolKey)
      (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (cash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (shares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (cashFrame : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (sharesFrame : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | modCloseReceipt {input : Ptr} {s s' : SvmState} {pool receipt owner market : AccountView}
      {ix : LeanSVM.ByteSlice} {pid : Ptr} {a : BufferState}
      (runD : InsuranceModule.dispatch input s = .ok () s')
      (run : InsuranceModule.handleCloseReceipt input s = .ok () s')
      (parse : parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s)
      (poolEq : accKey s pool = poolKey)
      (receiptPool : readPubkey s (receipt.dataPtr + InsRecOff.pool) = poolKey)
      (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
      (cash : a.cash = (s.readU64 (market.dataPtr + MktOff.buffer)).toNat)
      (shares : a.totalShares = (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (cashFrame : (s'.readU64 (market.dataPtr + MktOff.buffer)).toNat = a.cash)
      (sharesFrame : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = a.totalShares) :
      CombinedBufStep percProgId poolKey a a
  | coreDeposit (amt : Nat) {sg : List Pubkey} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution .depositBuffer m1 m2)
      (record : CoreBufLiveOpRecord .depositBuffer sg m1 m2)
      (net : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat + amt)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash + amt, cumIn := a.cumIn + amt}
  | coreWithdraw (amt : Nat) {sg : List Pubkey} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution .withdrawBuffer m1 m2)
      (record : CoreBufLiveOpRecord .withdrawBuffer sg m1 m2)
      (net : (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash - amt, cumOut := a.cumOut + amt}
  | coreCharge (amt : Nat) {sg : List Pubkey} {op : LiveOp} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution op m1 m2)
      (opcode : BufChargeOp op) (record : CoreBufLiveOpRecord op sg m1 m2)
      (net : (acctMktBuffer m2).toNat + amt = (acctMktBuffer m1).toNat)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a
        {a with cash := a.cash - amt, cumCharged := a.cumCharged + amt}
  | coreKeep {sg : List Pubkey} {op : LiveOp} {m1 m2 : ChainAcct} {a : BufferState}
      (execution : CoreBufExecution op m1 m2)
      (opcode : BufKeepOp op) (record : CoreBufLiveOpRecord op sg m1 m2)
      (cash : a.cash = (acctMktBuffer m1).toNat) :
      CombinedBufStep percProgId poolKey a a
/-- Every combined buffer step refines to a `BufferStep` trace. -/
theorem combinedBufStep_refines_bufferTrace {percProgId poolKey : Pubkey}
    {a b : BufferState} (h : CombinedBufStep percProgId poolKey a b) :
    BufferTrace a b := by
  cases h with
  | @modDeposit input s post v a _ room hi kind run parse _ core _ layout link contract cash shares =>
    obtain ⟨w, parsed, facts⟩ := compiled_bufferDeposit_growth room hi kind run
    cases parse.unique parsed
    subst core
    obtain ⟨hCash, hShares⟩ := facts layout link contract
    have eqPost : moduleBufPost post v.pool v.market (s.readU64 (v.ix.ptr + 1)).toNat 0 a =
        { a with
          cash := a.cash + (s.readU64 (v.ix.ptr + 1)).toNat
          totalShares := a.totalShares +
            ((post.readU64 (v.pool.dataPtr + InsPoolOff.totalShares)).toNat - a.totalShares)
          cumIn := a.cumIn + (s.readU64 (v.ix.ptr + 1)).toNat} := by
      simp only [moduleBufPost, Nat.add_zero]
      rw [hCash, ← cash, Nat.add_sub_cancel' (shares ▸ hShares)]
    exact eqPost ▸ .step (.refl _) (.deposit _ _)
  | @modWithdraw input s post v a _ room hi kind run parse _ core own len magic mktId
      layout link contract cash shares =>
    obtain ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid, hp, hn, hl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, ref⟩ :=
      (compiled_buffer_pool_withdraw_cpi_op25 room hi kind run).1
    cases parse.unique (a := v) (b := ⟨n, pool, r, o, d, m, t, q, vault, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    dsimp only at cash shares
    obtain ⟨payout, _, hb, hr, hS, _, hprice, hpay, hcash, _, hshares, _⟩ :=
      ref own len magic mktId layout link contract
    have hprop : payout.toNat * a.totalShares ≤ (s.readU64 (ix.ptr + 1)).toNat * a.cash := by
      rw [shares, cash]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hprice.1) (Nat.div_mul_le_self _ _)
    have hpayout : payout.toNat ≤ a.cash := by omega
    have eqPost : moduleBufPost post pool m 0
        (a.cash - (post.readU64 (m.dataPtr + MktOff.buffer)).toNat) a =
        { a with
          cash := a.cash - payout.toNat
          totalShares := a.totalShares - (s.readU64 (ix.ptr + 1)).toNat
          cumOut := a.cumOut + payout.toNat} := by
      simp only [moduleBufPost, Nat.add_zero]
      rw [hcash, hshares, ← cash, ← shares, Nat.sub_sub_self hpayout]
    exact eqPost ▸ .step (.refl _) (.withdraw _ _ (by omega) hpayout hprop)
  | coreDeposit amt => exact .step (.refl _) (.donate amt)
  | coreWithdraw amt _ _ net cash => exact .step (.refl _) (.authWithdraw amt (by omega))
  | coreCharge amt _ _ _ net cash =>
    have le : amt ≤ a.cash := by omega
    simpa only [Nat.min_eq_left le] using BufferTrace.step (.refl a) (BufferStep.charge amt)
  | _ => exact .refl _
/-- `BufferTrace` is transitive. -/
theorem bufferTrace_trans {a b c : BufferState}
    (h1 : BufferTrace a b) (h2 : BufferTrace b c) : BufferTrace a c := by
  induction h2 with
  | refl => exact h1
  | step _ hStep ih => exact .step ih hStep
/-- Combined buffer traces, snoc-built. -/
inductive CombinedBufTrace (percProgId poolKey : Pubkey) :
    BufferState → BufferState → Prop
  | refl (a : BufferState) : CombinedBufTrace percProgId poolKey a a
  | snoc {a b c : BufferState}
      (tr : CombinedBufTrace percProgId poolKey a b)
      (h : CombinedBufStep percProgId poolKey b c) :
      CombinedBufTrace percProgId poolKey a c
/-- Unconditional buffer refinement: every combined trace (compiled kind-1
module handlers plus all 21 record-carrying Core ops) is a `BufferTrace`. -/
theorem combinedBufTrace_refines_bufferTrace {percProgId poolKey : Pubkey}
    {a b : BufferState} (h : CombinedBufTrace percProgId poolKey a b) :
    BufferTrace a b := by
  induction h with
  | refl => exact .refl _
  | snoc _ hStep ih => exact bufferTrace_trans ih (combinedBufStep_refines_bufferTrace hStep)
/-- Before resolution, a positive-share insurance trace preserves combined NAV.
Resolution is excluded by the final status, rather than by a fronting cap. -/
theorem insPoolTrace_nav_nondecreasing {cap I F S : Nat} {last : Nat × Nat × Nat × Bool}
    (positive : 0 < S) (trace : InsPoolTrace cap (I, F, S, false) last) :
    0 < last.2.2.1 ∧
      (last.2.2.2 = false → (I + F) * last.2.2.1 ≤ (last.1 + last.2.1) * S) := by
  induction trace with
  | refl => exact ⟨positive, fun _ => Nat.le_refl _⟩
  | @snoc pre post _ step ih =>
    rcases pre with ⟨i, f, sh, resolved⟩
    obtain ⟨hS, hNav⟩ := ih
    dsimp only at hS hNav ⊢
    cases step with
    | deposit _ _ _ amt _ hn =>
      have hN := (deposit_at_combined_nav_preserves_both i f sh amt hn hS).1
      exact ⟨Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
        fun hR => SharePool.nav_monotone_trans (hNav hR)
        (Nat.add_right_comm i f amt ▸ hN) hS⟩
    | donate _ _ _ amt =>
      exact ⟨hS, fun hR => Nat.le_trans (hNav hR) (Nat.mul_le_mul_right S (show i + f ≤ i + amt + f by omega))⟩
    | withdraw _ _ _ burn payout _ hb hp =>
      have hN := (withdraw_capped_preserves_both i f sh burn payout hS (Nat.le_of_lt hb) hp).2.2
      exact ⟨Nat.sub_pos_of_lt hb, fun hR => SharePool.nav_monotone_trans (hNav hR) hN hS⟩
    | fronting _ _ _ mv hle =>
      have eq : i - mv + (f + mv) = i + f := by omega
      exact ⟨hS, fun _ => eq ▸ hNav rfl⟩
    | repay _ _ _ rep _ hle =>
      have eq : i + rep + (f - rep) = i + f := by omega
      exact ⟨hS, fun hR => eq ▸ hNav hR⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR⟩
/-- Full trace-to-bounty statement: the compiled insurance trace supplies the exact
NAV-preservation premise `hnav`, with no fronting-cap premise and no manual NAV bound. -/
theorem typed_chain_bounty_not_claimable_from_insTrace
    {prog dex key pool : Pubkey} {db : Percolator.Verify.TypedChainComposition.AccountDb}
    {keys : List Pubkey} {a : ChainAcct} {cap I0 SN S0 : Nat}
    (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) (global : MktGlobalInv (mktOf a))
    (positive : 0 < S0)
    (trace : CombinedInsTrace prog pool cap (I0, 0, S0, false)
      ((mktOf a).insurance.toNat, (mktOf a).insFronted.toNat, SN, false)) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
          unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have nav := (insPoolTrace_nav_nondecreasing positive
    (combinedInsTrace_refines_insPoolTrace trace nofun)).2 rfl
  apply typed_chain_bounty_not_claimable_unconditional h ha live sameDex active global
  simpa only [Nat.add_zero] using nav
end Percolator.Verify.AbstractBufferNavAndBounty
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferNavAndBounty."
