/-
  Percolator.Verify.PromiseCoreMktInsLaw — `MktInsStepLaw` and `MktBufStepLaw` from compiled `Core.dispatch`
  across all 21 live Core opcodes (#206 row E, #200 G5, #220), discharging both hypotheses in unconditional
  insurance (`ins_lp_share_conservation_unconditional_core`) and buffer (`buf_lp_share_conservation_unconditional_core`)
  LP share-conservation theorems.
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
open Percolator.Verify.PromiseInsuranceTxSpecs Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns (InsLiquidityAccounts)
open Percolator.Verify.PromiseLpExitGame (ratio_trans)
open Percolator.Core.Kernels.Specs (InsRel BufRel)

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
  have i : (mktOf a).insurance.toNat ≤ (mktOf a').insurance.toNat :=
    hr ▸ (MathAuto.toNat_add_eq nw).symm ▸ Nat.le_add_right _ _
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inr ⟨fun _ => ⟨Nat.add_le_add i (Nat.le_of_eq f.symm), .inl ⟨i, Nat.le_of_eq f⟩⟩, fun _ _ => i⟩⟩

/-- `WithdrawInsurance`: `insurance` falls by `amt ≤ insurance`, and the nonzero `insuranceAuth` signs. -/
theorem law_withdraw {amt : UInt64} (hr : mktOf a' = { mktOf a with insurance := (mktOf a).insurance - amt })
    (le : amt ≤ (mktOf a).insurance) (nz : (mktOf a).insuranceAuth ≠ Pubkey.zero)
    (sig : (mktOf a).insuranceAuth ∈ sg) : MktInsStepLaw pid sg a a' := fun _ _ => by
  have s : (mktOf a').status = (mktOf a).status := by rw [hr]
  have f : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have i : (mktOf a').insurance.toNat ≤ (mktOf a).insurance.toNat :=
    hr ▸ (MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp le)).symm ▸ Nat.sub_le _ _
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inl ⟨nz, sig, f, i⟩⟩

/-- `BufRel` on the typed records of two accounts is `MktBufStepLaw`. -/
theorem bufLaw_of_bufRel (h : BufRel (mktOf a) (mktOf a')) : MktBufStepLaw pid sg a a' := fun _ _ =>
  ⟨h.st, .inr ⟨fun ns => by
    obtain ⟨le, eq⟩ := h.live ns
    rcases Nat.eq_or_lt_of_le le with e | lt
    · rw [UInt64.toNat_inj.mp e.symm, UInt64.sub_self, UInt64.add_zero] at eq
      exact .inl ⟨Nat.le_of_eq e.symm, eq⟩
    · exact .inr ⟨lt, eq⟩, h.res⟩⟩

/-- A typed update `M` of the record of `a` that keeps the four buffer-ledger fields. -/
theorem bufLaw_kept {M : Market} (hr : mktOf a' = M)
    (h : (M.status, M.bufferAuth, M.buffer, M.cumBadDebtPaid) = ((mktOf a).status, (mktOf a).bufferAuth,
      (mktOf a).buffer, (mktOf a).cumBadDebtPaid)) : MktBufStepLaw pid sg a a' :=
  bufLaw_of_bufRel (.ofEq (hr ▸ h))

/-- `DepositBuffer`: `buffer` rises by `amt` without wrapping, every other ledger field is kept. -/
theorem bufLaw_deposit {amt : UInt64} (hr : mktOf a' = { mktOf a with buffer := (mktOf a).buffer + amt })
    (nw : (mktOf a).buffer.toNat + amt.toNat < 2 ^ 64) : MktBufStepLaw pid sg a a' := fun _ _ => by
  have hs : (mktOf a').status = (mktOf a).status := by rw [hr]
  have hd : (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by rw [hr]
  have bLe : (mktOf a).buffer.toNat ≤ (mktOf a').buffer.toNat :=
    hr ▸ (MathAuto.toNat_add_eq nw).symm ▸ Nat.le_add_right _ _
  exact ⟨fun r => hs.trans r, .inr ⟨fun _ => .inl ⟨bLe, hd⟩, fun _ _ => bLe⟩⟩

/-- `WithdrawBuffer`: `buffer` falls by `amt ≤ buffer`, and the nonzero `bufferAuth` signs. -/
theorem bufLaw_withdraw {amt : UInt64} (hr : mktOf a' = { mktOf a with buffer := (mktOf a).buffer - amt })
    (le : amt ≤ (mktOf a).buffer) (nz : (mktOf a).bufferAuth ≠ Pubkey.zero) (sig : (mktOf a).bufferAuth ∈ sg) :
    MktBufStepLaw pid sg a a' := fun _ _ => by
  have hs : (mktOf a').status = (mktOf a).status := by rw [hr]
  have hd : (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by rw [hr]
  have bLe : (mktOf a').buffer.toNat ≤ (mktOf a).buffer.toNat :=
    hr ▸ (MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp le)).symm ▸ Nat.sub_le _ _
  exact ⟨fun r => hs.trans r, .inl ⟨nz, sig, hd, bLe⟩⟩
end Law

/-! ### One law statement over `LiveOp` -/
section Ops
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {k : Pubkey} {a a' : ChainAcct}

private theorem postGen_one {Law : ChainAcct → ChainAcct → Prop} (hEq : ∀ a b, mktOf b = mktOf a → Law a b)
    {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi sPost)
    (hSt : ∀ a', isLiveMktAcct w.progId (b.acct 1) → codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      Law (b.acct 1) a')
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a')
    (l : isLiveMktAcct w.progId a) : Law a a' := by
  obtain ⟨a2, h2, -, -, h⟩ := postGen_markets w.hProgNe2022 pre pg ha l
  cases Option.some.inj (h2.symm.trans ha')
  rcases h with hd | ⟨rfl, hr⟩
  · exact hEq a a' (by rw [mktOf, mktOf, hd])
  · exact hSt _ l hr

private theorem postGen_laws {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi sPost)
    (hSt : ∀ a', isLiveMktAcct w.progId (b.acct 1) → codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      MktInsStepLaw w.progId signers (b.acct 1) a' ∧ MktBufStepLaw w.progId signers (b.acct 1) a')
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a' :=
  ⟨fun l l' => postGen_one (Law := MktInsStepLaw w.progId signers)
      (fun _ _ e => law_of_insRel (.ofEq (e ▸ rfl))) pre pg (fun _ l1 hr => (hSt _ l1 hr).1) ha ha' l l l',
   fun l l' => postGen_one (Law := MktBufStepLaw w.progId signers)
      (fun _ _ e => bufLaw_of_bufRel (.ofEq (e ▸ rfl))) pre pg (fun _ l1 hr => (hSt _ l1 hr).2) ha ha' l l l'⟩

/-- Shared proof of both `MktInsStepLaw` and `MktBufStepLaw` across all 21 live Core opcodes. -/
theorem core_op_mktStepLaws (w : TypedWorld) (o : LiveOp) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a' := by
  have relBoth {R : Market → Market → Prop} (law : R (mktOf a) (mktOf a') → MktInsStepLaw w.progId signers a a')
      (h : HandlerBoth R w o) : MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a' :=
    ⟨fun l l' => law ((h.rel c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope).2 k a a' ha ha' l l') l l',
     fun l l' => bufLaw_of_bufRel ((h c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope).2.2.1
       k a a' ha ha' l l') l l'⟩
  have ne := w.hProgNe2022
  have pfl {b : TxSlotBundle c metas signers ix w.progId 7}
      (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO) {a' : ChainAcct}
      (m : isLiveMktAcct w.progId (b.acct 1)) :
      MktInsStepLaw w.progId signers (b.acct 1) a' ∧ MktBufStepLaw w.progId signers (b.acct 1) a' :=
    absurd (pre.stSize.symm.trans m.2.1) (by decide)
  cases o
  case initDex => exact relBoth law_of_insRel (initDex_both w)
  case createMarket => exact relBoth law_of_insRel (createMarket_both w)
  case updateOracle => exact relBoth law_of_insRel (updateOracle_both w)
  case initPortfolio => exact relBoth law_of_insRel (initPortfolio_both w)
  case startWindDown => exact relBoth law_of_insRel (startWindDown_both w)
  case resolveMarket => exact relBoth law_of_resolveRel (resolveMarket_both w)
  case closeAccount => exact relBoth law_of_insRel (closeAccount_both w)
  case setPortfolioMatcher => exact relBoth law_of_insRel (setPortfolioMatcher_both w)
  case refreshLeg => exact relBoth law_of_insRel (refreshLeg_both w)
  case trade => exact relBoth law_of_insRel (trade_both w)
  case liquidate => exact relBoth law_of_insRel (liquidate_both w)
  case clearDeadLeg => exact relBoth law_of_insRel (clearDeadLeg_both w)
  case claimResolved => exact relBoth law_of_insRel (claimResolved_both w)
  case tradeWithMatcher => exact relBoth law_of_insRel (tradeWithMatcher_both w)
  case depositCollateral =>
    obtain ⟨b, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol ne run
    exact postGen_laws pre pg.1 (fun _ m _ => pfl pre m) ha ha'
  case withdrawCollateral =>
    obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol ne run
    exact postGen_laws pre pg.1 (fun _ m _ => pfl pre m) ha ha'
  case depositInsurance =>
    obtain ⟨b, -, -, -, -, -, pre, pg, nw, -⟩ := handleDepositInsurance_gen_noWrap hB hPol ne run
    exact postGen_laws pre pg (fun _ _ hr => ⟨law_deposit hr nw, bufLaw_kept hr rfl⟩) ha ha'
  case withdrawInsurance =>
    obtain ⟨b, auth, -, nz, key, -, le, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol ne run
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := pre.stRead
    rw [← rd] at nz key le
    exact postGen_laws pre pg (fun _ _ hr => ⟨law_withdraw hr le nz (key ▸ auth.signer), bufLaw_kept hr rfl⟩) ha ha'
  case claimReward =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol ne run
    exact postGen_laws pre pg.1 (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_kept hr rfl⟩) ha ha'
  case depositBuffer =>
    obtain ⟨b, -, -, -, -, -, pre, pg, nw, -⟩ := handleDepositBuffer_gen_noWrap hB hPol ne run
    exact postGen_laws pre pg (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_deposit hr nw⟩) ha ha'
  case withdrawBuffer =>
    obtain ⟨b, auth, -, nz, key, -, le, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol ne run
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := pre.stRead
    rw [← rd] at nz key le
    exact postGen_laws pre pg (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_withdraw hr le nz (key ▸ auth.signer)⟩) ha ha'

/-- **`MktInsStepLaw` for every live Core opcode (21 of 21).** -/
theorem core_op_mktInsStepLaw (w : TypedWorld) (o : LiveOp) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' :=
  (core_op_mktStepLaws w o hB hInv hPol h22 hSig hScope run ha ha').1

/-- **`MktInsStepLaw` from compiled `Core.dispatch` (21 of 21 opcodes).** -/
theorem core_dispatch_mktInsStepLaw (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' :=
  have ⟨o, code, handler⟩ := routeOK hB run
  core_op_mktInsStepLaw w o hB hInv hPol h22 hSig (hScope o sPost code run) handler ha ha'

/-- **`MktBufStepLaw` for every live Core opcode (21 of 21, #220).** -/
theorem core_op_mktBufStepLaw (w : TypedWorld) (o : LiveOp) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktBufStepLaw w.progId signers a a' :=
  (core_op_mktStepLaws w o hB hInv hPol h22 hSig hScope run ha ha').2

/-- **`MktBufStepLaw` from compiled `Core.dispatch` (21 of 21 opcodes, #220).** -/
theorem core_dispatch_mktBufStepLaw (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktBufStepLaw w.progId signers a a' :=
  have ⟨o, code, handler⟩ := routeOK hB run
  core_op_mktBufStepLaw w o hB hInv hPol h22 hSig (hScope o sPost code run) handler ha ha'

/-- When `bufferAuth` is nonzero and does not sign, `Core.dispatch` (all 21 opcodes) lowers `buffer` only by the
    exact increase in `cumBadDebtPaid`. -/
theorem core_dispatch_buf_drop_only_authed_or_badDebt (w : TypedWorld) (poolKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a')
    (live1 : isLiveMktAcct w.progId a) (live2 : isLiveMktAcct w.progId a')
    (auth : acctMktBufferAuth a = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
    (noBadDebt : acctMktCumBadDebtPaid a' = acctMktCumBadDebtPaid a) :
    (acctMktStatus a = STATUS_RESOLVED → acctMktStatus a' = STATUS_RESOLVED) ∧
      (acctMktBuffer a).toNat ≤ (acctMktBuffer a').toNat := by
  obtain ⟨resMono, hRest⟩ := core_dispatch_mktBufStepLaw w hB hInv hPol h22 hSig hScope run ha ha' live1 live2
  refine ⟨resMono, ?_⟩
  rcases hRest with ⟨_, sig, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd (auth ▸ sig) noSig
  by_cases hSt2 : acctMktStatus a' = STATUS_RESOLVED
  · exact hRes hSt2 (auth ▸ poolNZ)
  · rcases hNonRes hSt2 with ⟨hLe, _⟩ | ⟨hLt, hEq⟩
    · exact hLe
    · rw [noBadDebt] at hEq
      have hMod : (acctMktCumBadDebtPaid a).toNat =
          ((acctMktCumBadDebtPaid a).toNat + (acctMktBuffer a - acctMktBuffer a').toNat) % 2 ^ 64 :=
        congrArg UInt64.toNat hEq
      have hDlt := (acctMktCumBadDebtPaid a).toNat_lt
      have hXlt := (acctMktBuffer a - acctMktBuffer a').toNat_lt
      have hZero : (acctMktBuffer a - acctMktBuffer a').toNat = 0 := by
        cases Nat.lt_or_ge ((acctMktCumBadDebtPaid a).toNat + (acctMktBuffer a - acctMktBuffer a').toNat) (2 ^ 64) with
        | inl hL =>
          rw [Nat.mod_eq_of_lt hL] at hMod
          omega
        | inr hG =>
          rw [Nat.mod_eq_sub_mod hG, Nat.mod_eq_of_lt (by omega)] at hMod
          omega
      rw [MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)] at hZero
      omega
end Ops

/-! ### Share conservation on compiled traces -/
open Percolator.Verify.PromiseInsuranceLp (Ledger ins_lp_share_conservation_compiled)

/-- Compiled insurance pool step (`ModuleInsStep` or committed `Core.dispatch` at market `k`). -/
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

/-- A compiled step is a `CombinedInsStep` with `MktInsStepLaw` discharged from the compiled run. -/
theorem CompiledInsStep.combined {w : TypedWorld} {poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Ledger}
    (h : CompiledInsStep w poolKey maxFrontBps st1 st2) : CombinedInsStep w.progId poolKey maxFrontBps st1 st2 := by
  cases h with
  | module h => exact .module h
  | core bounds inv policy guard sigs scope run pre post live1 live2 auth poolNZ noSig cap =>
    exact .coreMktStep (core_dispatch_mktInsStepLaw w bounds inv policy guard sigs scope run pre post) live1 live2
      auth poolNZ noSig cap

/-- **Unconditional insurance LP share conservation on compiled traces (0 `MktInsStepLaw` premise).** -/
theorem ins_lp_share_conservation_unconditional_core {w : TypedWorld} {poolKey : Pubkey} {bps : Nat} {a b : Ledger}
    (hTr : Star (CompiledInsStep w poolKey bps) a b) (hRes : a.2.2.2 = true → a.2.1 = 0) (hS : 0 < a.2.2.1)
    (hLive : b.2.2.2 = false) : 0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 := by
  refine ins_lp_share_conservation_compiled (percProgId := w.progId) (poolKey := poolKey) (bps := bps) ?_ hRes hS
    hLive
  clear hRes hS hLive
  induction hTr with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih step.combined

/-! ### Buffer LP share conservation on compiled traces (`MktBufStepLaw` discharged across 21/21 Core opcodes) -/

/-- Buffer pool ledger state: `(bufferCash, totalShares, resolved)`. -/
abbrev BufLedger := Nat × Nat × Bool

private abbrev bufPoolState (s : SvmState) (market pool : AccountView) : BufLedger :=
  ((s.readU64 (market.dataPtr + MktOff.buffer)).toNat, (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))

/-- One InsuranceModule `Deposit` / `Withdraw` on a buffer pool (`poolKind = 1`), run on a serialized tx. -/
inductive ModuleBufStep (percProgId poolKey : Pubkey) : BufLedger → BufLedger → Prop
  | modDeposit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 1 s) (run : handleDeposit ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : LiquidityLayout s a.pool a.receipt a.dex a.market a.core
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram])
      (contract : CoreBufDepositCpiContract percProgId cpi) :
      ModuleBufStep percProgId poolKey (bufPoolState s a.market a.pool) (bufPoolState s' a.market a.pool)
  | modWithdraw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 1 s) (run : handleWithdraw ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (contract : CoreBufWithdrawCpiContract percProgId cpi) :
      ModuleBufStep percProgId poolKey (bufPoolState s a.market a.pool) (bufPoolState s' a.market a.pool)

/-- Compiled buffer pool step (`ModuleBufStep` or non-bad-debt `Core.dispatch` at market `k`). -/
inductive CompiledBufStep (w : TypedWorld) (poolKey : Pubkey) : BufLedger → BufLedger → Prop
  | module {st1 st2 : BufLedger} (h : ModuleBufStep w.progId poolKey st1 st2) : CompiledBufStep w poolKey st1 st2
  | core {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
      {sPost : SvmState} {k : Pubkey} {m1 m2 : ChainAcct} {S : Nat} (bounds : AgaveTxBounds c metas signers ix)
      (inv : w.Inv c) (policy : CpiPolicyAgave w.progId hCpi) (guard : Token2022NoOwnerEscalation w.progId hCpi)
      (sigs : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : w.TxVaultScope c metas signers ix hCpi)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (pre : c.accts k = some m1) (post : (commitTx c metas signers sPost).accts k = some m2)
      (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
      (auth : acctMktBufferAuth m1 = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
      (noBadDebt : acctMktCumBadDebtPaid m2 = acctMktCumBadDebtPaid m1) :
      CompiledBufStep w poolKey
        ((acctMktBuffer m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktBuffer m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))

private theorem moduleBufStep_conserves {percProgId poolKey : Pubkey} {st1 st2 : BufLedger}
    (h : ModuleBufStep percProgId poolKey st1 st2) (hS : 0 < st1.2.1) :
    0 < st2.2.1 ∧ st1.1 * st2.2.1 ≤ st2.1 * st1.2.1 := by
  cases h with
  | @modDeposit c ms sg ix pid cpi _ s' a tx bounds kind run parse _ core init layout contract =>
    subst tx
    obtain ⟨_, parse', _, tail⟩ := tx_insDeposit_refines_gen bounds kind run
    cases parse.unique parse'
    rw [core] at tail
    obtain ⟨minted, newTotSh, hAllow, hB', _, _, hS', _, _, _, hPr, _⟩ := tail layout contract
    rcases hPr with ⟨hS0, _⟩ | ⟨_, _, _, hM, hNew⟩
    · exact absurd hS0 (Nat.ne_of_gt init)
    · have hCash := (congrArg UInt64.toNat hB').trans (u64_add_toNat_noWrap hAllow)
      rw [poolCashOff_one] at hCash
      simp only [show (1 : UInt8) = 0 ↔ False by decide, ↓reduceIte] at hM
      have hNav := (deposit_at_combined_nav_preserves_both
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.market.dataPtr + MktOff.buffer)).toNat 0
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.ix.ptr + 1)).toNat).2
      dsimp only
      rw [hS', hNew, hM, hCash]
      exact ⟨by omega, hNav⟩
  | @modWithdraw _ _ _ _ _ _ _ s' a tx bounds kind run parse _ core own len magic mktId burn
      layout contract =>
    subst tx
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := (tx_buffer_pool_withdraw_cpi_op25 bounds kind run).1
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout contract
    obtain ⟨_, _, _, _, _, _, _, _, _, hS', _, _, _, hInq⟩ := facts
    refine ⟨?_, (hInq burn).2.1⟩
    dsimp only
    rw [hS']
    exact Nat.sub_pos_of_lt burn

/-- **Unconditional buffer LP share conservation on compiled traces (`MktBufStepLaw` discharged across 21/21 ops).** -/
theorem buf_lp_share_conservation_unconditional_core {w : TypedWorld} {poolKey : Pubkey} {a b : BufLedger}
    (hTr : Star (CompiledBufStep w poolKey) a b) (hS : 0 < a.2.1) : 0 < b.2.1 ∧ a.1 * b.2.1 ≤ b.1 * a.2.1 := by
  induction hTr with
  | refl => exact ⟨hS, Nat.le_refl _⟩
  | snoc _ step ih =>
    obtain ⟨hPos, hLe⟩ := ih
    cases step with
    | module h =>
      obtain ⟨hPos', hLe'⟩ := moduleBufStep_conserves h hPos
      exact ⟨hPos', ratio_trans hPos hLe hLe'⟩
    | core bounds inv policy guard sigs scope run pre post live1 live2 auth poolNZ noSig noBadDebt =>
      have hB := (core_dispatch_buf_drop_only_authed_or_badDebt w poolKey bounds inv policy guard sigs scope run
        pre post live1 live2 auth poolNZ noSig noBadDebt).2
      exact ⟨hPos, ratio_trans hPos hLe (Nat.mul_le_mul_right _ hB)⟩

end Percolator.Verify.PromiseCoreMktInsLaw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMktInsLaw."
