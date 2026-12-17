/-
  Percolator.Verify.PromiseCoreMktInsLaw
  `MktInsStepLaw` derived from the compiled `Core.dispatch` for all 21 live Core opcodes (#206 row E, #200 G5),
  and insurance LP share conservation on compiled traces with no `MktInsStepLaw` hypothesis.
  PROVED here:
  * `law_of_insRel`, `law_of_resolveRel`, `law_deposit`, `law_withdraw`: the four record-level shapes that imply
    `MktInsStepLaw` on a pair of accounts. `InsRel` (`AbstractKernelSpecs`) is the insurance-ledger relation the
    settlement kernels carry: `insurance + insFronted` conserved outside `RESOLVED`, a net repayment or a fronting
    that ends within `maxFrontBps`, `RESOLVED` neither entered nor left.
  * `core_op_mktInsStepLaw`: ONE statement over `LiveOp`. For the committed run of handler `o`, the accounts stored
    at any key `k` before and after satisfy `MktInsStepLaw w.progId signers`, with `signers` the transaction's own
    signer list. Source per opcode:
    - 0, 2, 4, 5, 14, 19, 22 (`PromiseCoreWaveHandlersSimple`) and 10, 11, 12, 13, 17, 23
      (`PromiseCoreWaveHandlersTrade`, `...TradeCore`, `...TradeMatcher`, `...Liq`): `HandlerRel InsRel`.
    - 16 (`ResolveMarket`): `HandlerRel ResolveRel`, the market ends `RESOLVED` with `insFronted = 0`.
    - 6, 7, 21, 24, 25: the vault post-state summary `PostGen` rewrites no insurance-ledger field of a `Market`.
    - 8 (`DepositInsurance`): `insurance` rises by the deposited amount without wrapping.
    - 9 (`WithdrawInsurance`): the signer branch of the law, `insuranceAuth` is nonzero and signs.
  * `core_dispatch_mktInsStepLaw`: the same for a successful `Core.dispatch`, 21 of 21 opcodes, no opcode excluded.
  * `CompiledInsStep`, `ins_lp_share_conservation_unconditional_core`: on any interleaving of serialized
    InsuranceModule `Deposit` / `Withdraw` transactions and committed `Core.dispatch` transactions started with
    `0 < S₀` and `resolved₀ = true → F₀ = 0`, any live final ledger (`b.resolved = false`) has `0 < S` and
    `(I₀ + F₀) * S ≤ (I + F) * S₀`. No step assumes `MktInsStepLaw`.
  ASSUMED by `core_op_mktInsStepLaw` and `core_dispatch_mktInsStepLaw`: the premises of `HandlerPres`, which are
  `AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave w.progId hCpi`, `Token2022NoOwnerEscalation w.progId hCpi`,
  `ExtendedSignerOk` and the vault seed scope (`VaultSeedScope`, for dispatch `TxVaultScope`).
  ASSUMED per Core step of `CompiledInsStep` (`core`), besides those: the tracked market account is a live market
  before and after (`isLiveMktAcct`), its `insuranceAuth` is the pool key, the pool key is nonzero and is not a
  signer of the transaction, and its `maxFrontBps` is the trace's cap. `w.Inv c` is a premise of every Core step. It
  is not derived along the trace, whose states are ledger tuples and not account databases.
-/
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseInsuranceLp

set_option autoImplicit false
namespace Percolator.Verify.PromiseCoreMktInsLaw

open LeanSVM LeanSVM.Verify Percolator.Core.VaultOps Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers Percolator.Verify.PromiseCoreWaveHandlersSimple
open Percolator.Verify.PromiseCoreWaveHandlersTrade Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher Percolator.Verify.PromiseCoreWaveHandlersLiq
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Core.Kernels.Specs (InsRel)

/-! ### Record-level shapes of the law -/
section Law
variable {pid : Pubkey} {sg : List Pubkey} {a a' : ChainAcct}

/-- `InsRel` on the typed records of two accounts is `MktInsStepLaw`. -/
theorem law_of_insRel (h : InsRel (mktOf a) (mktOf a')) : MktInsStepLaw pid sg a a' := fun _ _ =>
  ⟨h.st.mpr, fun r f => (h.res (h.st.mp r)).1 (f.resolve_left (not_not_intro (h.st.mp r))),
    .inr ⟨fun n => let ⟨sum, mv⟩ := h.live (mt h.st.mpr n)
      ⟨Nat.le_of_eq sum.symm, mv.imp_right fun cap => ⟨sum, cap⟩⟩, fun r => (h.res (h.st.mp r)).2⟩⟩

/-- `ResolveRel` (`InsRel`, or the market ends `RESOLVED` with `insFronted = 0`) is `MktInsStepLaw`. -/
theorem law_of_resolveRel (h : ResolveRel (mktOf a) (mktOf a')) : MktInsStepLaw pid sg a a' :=
  h.elim law_of_insRel fun ⟨r, f, i⟩ _ _ => ⟨fun _ => r, fun _ _ => f, .inr ⟨fun n => absurd r n, fun _ => i⟩⟩

/-- A typed update `M` of the record of `a` that keeps the five insurance-ledger fields. -/
theorem law_kept {M : Market} (hr : mktOf a' = M)
    (h : (M.status, M.insurance, M.insFronted, M.maxFrontBps, M.insuranceAuth) = ((mktOf a).status,
      (mktOf a).insurance, (mktOf a).insFronted, (mktOf a).maxFrontBps, (mktOf a).insuranceAuth)) :
    MktInsStepLaw pid sg a a' := law_of_insRel (.ofEq (hr ▸ h))

/-- `DepositInsurance`: `insurance` rises by `amt` without wrapping, every other ledger field is kept. -/
theorem law_deposit {amt : UInt64} (hr : mktOf a' = { mktOf a with insurance := (mktOf a).insurance + amt })
    (nw : (mktOf a).insurance.toNat + amt.toNat < 2 ^ 64) : MktInsStepLaw pid sg a a' := fun _ _ => by
  have s : (mktOf a').status = (mktOf a).status := by rw [hr]
  have f : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have i : (mktOf a).insurance.toNat ≤ (mktOf a').insurance.toNat := by
    rw [hr]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (MathAuto.toNat_add_eq nw).symm)
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inr ⟨fun _ => ⟨Nat.add_le_add i (Nat.le_of_eq f.symm), .inl ⟨i, Nat.le_of_eq f⟩⟩, fun _ _ => i⟩⟩

/-- `WithdrawInsurance`: `insurance` falls by `amt ≤ insurance`, and the nonzero `insuranceAuth` signs. -/
theorem law_withdraw {amt : UInt64} (hr : mktOf a' = { mktOf a with insurance := (mktOf a).insurance - amt })
    (le : amt ≤ (mktOf a).insurance) (nz : (mktOf a).insuranceAuth ≠ Pubkey.zero)
    (sig : (mktOf a).insuranceAuth ∈ sg) : MktInsStepLaw pid sg a a' := fun _ _ => by
  have s : (mktOf a').status = (mktOf a).status := by rw [hr]
  have f : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have i : (mktOf a').insurance.toNat ≤ (mktOf a).insurance.toNat := by
    rw [hr]
    exact Nat.le_trans (Nat.le_of_eq (MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp le))) (Nat.sub_le _ _)
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inl ⟨nz, sig, f, i⟩⟩
end Law

/-! ### One law statement over `LiveOp` -/
section Ops
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {k : Pubkey} {a a' : ChainAcct}

/-- The law for a vault handler from its post-state summary: a market other than the state account keeps its
    bytes, and `hSt` gives the law for the state account (slot 1) from its typed update `au`. -/
theorem postGen_law {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi sPost)
    (hSt : ∀ a', IsMktAcct w.progId (b.acct 1) → codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      MktInsStepLaw w.progId signers (b.acct 1) a')
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' := fun l l' => by
  obtain ⟨a2, h2, -, -, h⟩ := postGen_markets w.hProgNe2022 pre pg ha l
  cases Option.some.inj (h2.symm.trans ha')
  rcases h with hd | ⟨rfl, hr⟩
  · exact law_of_insRel (.ofEq (by rw [mktOf, mktOf, hd])) l l'
  · exact hSt _ l hr l l'

/-- **`MktInsStepLaw` for every live Core opcode.** If handler `o` succeeds on a serialized transaction from a
    state satisfying `w.Inv`, the accounts stored at any key `k` before and after the commit satisfy
    `MktInsStepLaw w.progId signers`, for the transaction's own `signers`. -/
theorem core_op_mktInsStepLaw (w : TypedWorld) (o : LiveOp) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' := by
  have rel {R : Market → Market → Prop} (law : R (mktOf a) (mktOf a') → MktInsStepLaw w.progId signers a a')
      (h : HandlerRel R w o) : MktInsStepLaw w.progId signers a a' := fun l l' =>
    law ((h c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope).2 k a a' ha ha' l l') l l'
  have ne := w.hProgNe2022
  have pfl {b : TxSlotBundle c metas signers ix w.progId 7}
      (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO) {a' : ChainAcct}
      (m : IsMktAcct w.progId (b.acct 1)) : MktInsStepLaw w.progId signers (b.acct 1) a' :=
    absurd (pre.stSize.symm.trans m.2.1) (by decide)
  cases o
  case initDex => exact rel law_of_insRel (initDex_both w).rel
  case createMarket => exact rel law_of_insRel (createMarket_both w).rel
  case updateOracle => exact rel law_of_insRel (updateOracle_both w).rel
  case initPortfolio => exact rel law_of_insRel (initPortfolio_both w).rel
  case startWindDown => exact rel law_of_insRel (startWindDown_both w).rel
  case resolveMarket => exact rel law_of_resolveRel (resolveMarket_both w).rel
  case closeAccount => exact rel law_of_insRel (closeAccount_both w).rel
  case setPortfolioMatcher => exact rel law_of_insRel (setPortfolioMatcher_both w).rel
  case refreshLeg => exact rel law_of_insRel (refreshLeg_both w).rel
  case trade => exact rel law_of_insRel (trade_both w).rel
  case liquidate => exact rel law_of_insRel (liquidate_both w).rel
  case clearDeadLeg => exact rel law_of_insRel (clearDeadLeg_both w).rel
  case claimResolved => exact rel law_of_insRel (claimResolved_both w).rel
  case tradeWithMatcher => exact rel law_of_insRel (tradeWithMatcher_both w).rel
  case depositCollateral =>
    obtain ⟨b, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol ne run
    exact postGen_law pre pg.1 (fun _ m _ => pfl pre m) ha ha'
  case withdrawCollateral =>
    obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol ne run
    exact postGen_law pre pg.1 (fun _ m _ => pfl pre m) ha ha'
  case depositInsurance =>
    obtain ⟨b, -, -, -, -, -, pre, pg, nw⟩ := handleDepositInsurance_gen_noWrap hB hPol ne run
    exact postGen_law pre pg (fun _ _ hr => law_deposit hr nw) ha ha'
  case withdrawInsurance =>
    obtain ⟨b, auth, -, nz, key, -, le, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol ne run
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := pre.stRead
    rw [← rd] at nz key le
    exact postGen_law pre pg (fun _ _ hr => law_withdraw hr le nz (key ▸ auth.signer)) ha ha'
  case claimReward =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol ne run
    exact postGen_law pre pg.1 (fun _ _ hr => law_kept hr rfl) ha ha'
  case depositBuffer =>
    obtain ⟨b, -, -, -, -, -, pre, pg⟩ := handleDepositBuffer_gen hB hPol ne run
    exact postGen_law pre pg (fun _ _ hr => law_kept hr rfl) ha ha'
  case withdrawBuffer =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol ne run
    exact postGen_law pre pg (fun _ _ hr => law_kept hr rfl) ha ha'

/-- **`MktInsStepLaw` from the compiled `Core.dispatch`, 21 of 21 opcodes.** If `Core.dispatch` succeeds on a
    serialized transaction from a state satisfying `w.Inv`, the accounts stored at any key `k` before and after
    the commit satisfy `MktInsStepLaw w.progId signers`. No opcode is excluded and none has a side condition of its
    own. -/
theorem core_dispatch_mktInsStepLaw (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' :=
  have ⟨o, code, handler⟩ := routeOK hB run
  core_op_mktInsStepLaw w o hB hInv hPol h22 hSig (hScope o sPost code run) handler ha ha'
end Ops

/-! ### Share conservation on compiled traces -/
open Percolator.Verify.PromiseInsuranceLp (Ledger ins_lp_share_conservation_compiled)

/-- One compiled transaction seen on the pool ledger `(I, F, S, resolved)` of the market whose `insuranceAuth` is
    `poolKey`: an InsuranceModule `Deposit` / `Withdraw`, or a committed `Core.dispatch` under which the market
    account at `k` goes from `m1` to `m2` (`S` is not a Core field and is carried unchanged). -/
inductive CompiledInsStep (w : TypedWorld) (poolKey : Pubkey) (maxFrontBps : Nat) : Ledger → Ledger → Prop
  | module {st1 st2 : Ledger} (h : ModuleInsStep w.progId poolKey st1 st2) :
      CompiledInsStep w poolKey maxFrontBps st1 st2
  | core {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
      {sPost : SvmState} {k : Pubkey} {m1 m2 : ChainAcct} {S : Nat} (bounds : AgaveTxBounds c metas signers ix)
      (inv : w.Inv c) (policy : CpiPolicyAgave w.progId hCpi) (guard : Token2022NoOwnerEscalation w.progId hCpi)
      (sigs : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : w.TxVaultScope c metas signers ix hCpi)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (pre : c.accts k = some m1) (post : (commitTx c metas signers sPost).accts k = some m2)
      (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
      (auth : acctMktInsuranceAuth m1 = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
      (cap : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CompiledInsStep w poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))

/-- A compiled step is a `CombinedInsStep`: the Core case discharges `MktInsStepLaw` from the compiled run. -/
theorem CompiledInsStep.combined {w : TypedWorld} {poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Ledger}
    (h : CompiledInsStep w poolKey maxFrontBps st1 st2) : CombinedInsStep w.progId poolKey maxFrontBps st1 st2 := by
  cases h with
  | module h => exact .module h
  | core bounds inv policy guard sigs scope run pre post live1 live2 auth poolNZ noSig cap =>
    exact .coreMktStep (core_dispatch_mktInsStepLaw w bounds inv policy guard sigs scope run pre post) live1 live2
      auth poolNZ noSig cap

/-- **Insurance LP share conservation on compiled traces, no `MktInsStepLaw` hypothesis.** Along any interleaving
    of serialized InsuranceModule `Deposit` / `Withdraw` transactions and committed `Core.dispatch` transactions
    (`CompiledInsStep`), started with `S > 0` and with `F = 0` if already resolved, a live final ledger has `S > 0`
    and per-share value `(I + F) / S` no lower than at the start: `(I₀ + F₀) * S ≤ (I + F) * S₀`. -/
theorem ins_lp_share_conservation_unconditional_core {w : TypedWorld} {poolKey : Pubkey} {bps : Nat} {a b : Ledger}
    (hTr : Star (CompiledInsStep w poolKey bps) a b) (hRes : a.2.2.2 = true → a.2.1 = 0) (hS : 0 < a.2.2.1)
    (hLive : b.2.2.2 = false) : 0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 := by
  refine ins_lp_share_conservation_compiled (percProgId := w.progId) (poolKey := poolKey) (bps := bps) ?_ hRes hS
    hLive
  clear hRes hS hLive
  induction hTr with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih step.combined

end Percolator.Verify.PromiseCoreMktInsLaw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMktInsLaw."
