/-
  Percolator.Verify.PromiseCoreOracleFrame
  Issue #139 (oracle-field frame) over `Core.dispatch`, on top of the Core write-footprint layer.
  PROVED here:
  * `core_dispatch_keeps`: for a serialized transaction on which `Core.dispatch` succeeds, every pre-existing
    `pid`-owned `Market` keeps owner, size and the `u64` read at each field offset in `F` (`MarketsKeep`),
    provided the opcode is accepted for `(N, F)` (`OpKeeps`). 17 of the 21 live opcodes are covered: wall-bounded
    handlers through `inputWall_frozen`, the seven vault handlers through their existing `PostGen` summaries.
  * `core_dispatch_oracle_field_frame`: the instance for `markPrice`, `lastOracleSlot`, `kLong`, `kShort`.
    It holds for every covered opcode except 4 (`UpdateOracle`), including 2 (`CreateMarket`), which only
    writes an account that was not a `Market` before.
  ASSUMED: `AgaveTxBounds`, `CpiPolicyAgave pid hCpi` and `pid ≠ splToken2022ProgId` (the vault summaries need
  the last two).
  NOT COVERED (`OpKeeps = False`, so the theorems say nothing about them): opcodes 0 (`InitDex`),
  12 (`Liquidate`), 19 (`CloseAccount`, which tombstones a `Market`) and 23 (`TradeWithMatcher`).
-/
import Percolator.Verify.PromiseCoreSimpleFootprints

namespace Percolator.Verify.PromiseCoreOracleFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreHandlerFootprints
open Percolator.Verify.PromiseCoreSimpleFootprints

/-- Every account that was an initialised `pid`-owned `Market` in `c` still exists in `c'` with the same owner
    and size and the same `u64` at each field of `F`. -/
def MarketsKeep (pid : Pubkey) (F : List FieldSpan) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → IsMktAcct pid a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧
    a'.data.size = a.data.size ∧
    ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat

/-- The vault handlers' post-state summary keeps every `Market` field its state update `au` keeps. -/
theorem postGen_keeps {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas sg ix pid 7} {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7}
    {amount : UInt64} {du : Dex → Dex} {au : α → α} {F : List FieldSpan} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi post)
    (hState : IsMktAcct pid (b.acct 1) → ∀ a' : ChainAcct,
      codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 (b.acct 1).data f.off.toNat) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  intro k a hOld hMkt
  have acct (i : Fin 7) (e : k = b.key i) : b.acct i = a := by
    rw [TxSlotBundle.acct, ← e, Chain.acctOrEmpty, hOld]
  by_cases h0 : k = b.key 0
  · have := pre.dexSize
    rw [acct 0 h0, hMkt.2.1] at this
    exact absurd this (by decide)
  by_cases h1 : k = b.key 1
  · obtain ⟨a', hc, ho, hs, hr⟩ := pg.stateCommit
    rw [acct 1 h1] at ho hs
    exact ⟨a', h1 ▸ hc, ho, hs, acct 1 h1 ▸ hState (acct 1 h1 ▸ hMkt) a' hr⟩
  by_cases hsd : k = b.key src ∨ k = b.key dst
  · rcases pg.tokProg with spl | t22
    · have sz := hsd.elim (fun e => acct src e ▸ (pg.spl spl).srcSize) fun e => acct dst e ▸ (pg.spl spl).dstSize
      rw [hMkt.2.1] at sz
      exact absurd sz (by decide)
    · have keep (i : Fin 7) (hi : i = src ∨ i = dst) (e : k = b.key i) :
          ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        have own : (b.acct i).owner ≠ splToken2022ProgId := by
          rw [acct i e, hMkt.1]
          exact hNe22
        exact e ▸ (pg.tok22Keep t22 i hi own).1 a (e ▸ hOld)
      obtain ⟨a', hc, ho, hd⟩ := hsd.elim (keep src (.inl rfl)) (keep dst (.inr rfl))
      exact ⟨a', hc, ho, congrArg ByteArray.size hd, fun _ _ => by rw [hd]⟩
  · obtain ⟨a', hc, ho, hd⟩ := pg.others k a h0 h1 (fun e => hsd (.inl e)) (fun e => hsd (.inr e)) hOld
    exact ⟨a', hc, ho, congrArg ByteArray.size hd, fun _ _ => by rw [hd]⟩

section Vault
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} {F : List FieldSpan} (hB : AgaveTxBounds c metas sg ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include hB hPol hNe22
open Percolator.Core.VaultOps

/-- `F` survives a state update that only rewrites `insurance` and `rewardAccrued` (ops 8, 9, 21). -/
def InsRewardKeeps (F : List FieldSpan) : Prop := ∀ (d d' : ByteArray) (i r : UInt64),
  Market.readBytes d' = { Market.readBytes d with insurance := i, rewardAccrued := r } →
  ∀ f ∈ F, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat
/-- `F` survives a state update that only rewrites `buffer` (ops 24, 25). -/
def BufferKeeps (F : List FieldSpan) : Prop := ∀ (d d' : ByteArray) (v : UInt64),
  Market.readBytes d' = { Market.readBytes d with buffer := v } →
  ∀ f ∈ F, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat

omit hB hPol in
private theorem pfl_state {b : TxSlotBundle c metas sg ix pid 7} {α : Type} {codec : TypedStructCodec α}
    {du : Dex → Dex} {au : α → α} {src dst mint : Fin 7} {amount : UInt64}
    (pre : PreGen codec b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (pg : PostGen codec b src dst mint amount du au hCpi post) : MarketsKeep pid F c (commitTx c metas sg post) := by
  refine postGen_keeps hNe22 pre pg fun m => ?_
  have := pre.stSize
  rw [m.2.1] at this
  exact absurd this (by decide)

theorem depositCollateral_keeps
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol hNe22 run
  exact pfl_state hNe22 pre pg.1
theorem withdrawCollateral_keeps
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 run
  exact pfl_state hNe22 pre pg.1
theorem depositInsurance_keeps (hF : InsRewardKeeps F)
    (run : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 run
  exact postGen_keeps hNe22 pre pg fun _ _ h => hF _ _ _ _ h
theorem withdrawInsurance_keeps (hF : InsRewardKeeps F)
    (run : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 run
  exact postGen_keeps hNe22 pre pg fun _ _ h => hF _ _ _ _ h
theorem claimReward_keeps (hF : InsRewardKeeps F)
    (run : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol hNe22 run
  exact postGen_keeps hNe22 pre pg.1 fun _ _ h => hF _ _ _ _ h
theorem depositBuffer_keeps (hF : BufferKeeps F)
    (run : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, pre, pg⟩ := handleDepositBuffer_gen hB hPol hNe22 run
  exact postGen_keeps hNe22 pre pg fun _ _ h => hF _ _ _ h
theorem withdrawBuffer_keeps (hF : BufferKeeps F)
    (run : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 run
  exact postGen_keeps hNe22 pre pg fun _ _ h => hF _ _ _ h
end Vault

section Dispatch
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
include hB

/-- A wall-bounded run keeps every `Market` field of `F` when the wall only reaches `written`. -/
theorem wall_keeps {M N : Ptr → Ptr → Prop} {written F : List FieldSpan}
    (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
    (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat) (hN : ∀ m x, N m x → inFieldSpansOff written (x - m).toNat)
    (hMN : ∀ m x, M m x → N m x)
    (frame : SymFrame (InputWall M (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO (txAccSpecs c metas sg))
      (serializeTxWithCpi c metas sg ix pid hCpi) post) : MarketsKeep pid F c (commitTx c metas sg post) := by
  intro k a hOld hMkt
  obtain ⟨a', hc, ho, hs, h⟩ := inputWall_frozen hB hDisj hFit (fun m x hx => hN m x (hMN m x hx)) frame hOld
    hMkt.2.1 hMkt.2.2
  refine ⟨a', hc, ho, hs, fun f hf => h f hf _ (Nat.le_refl _) ?_⟩
  have := hF8 f hf
  omega

/-- A successful `Core.dispatch` on a serialized transaction ran the handler of its first instruction byte. -/
theorem routeOK (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post := by
  obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
  have hByte := ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid hB 0 hFit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hByte
  exact ⟨op, hByte.symm.trans hCode, hH⟩

/-- What each covered opcode needs so that its writes keep the fields `F`: its market wall lies inside `N`
    (wall-bounded handlers), or `F` survives its `Market` update (vault handlers). `False` marks the handlers
    this layer does not cover: ops 0 (`InitDex`), 12 (`Liquidate`), 19 (`CloseAccount`), 23 (`TradeWithMatcher`). -/
def OpKeeps (N : Ptr → Ptr → Prop) (F : List FieldSpan) : LiveOp → Prop
  | .refreshLeg | .trade | .startWindDown => ∀ m x, SolventW m x → N m x
  | .resolveMarket | .claimResolved => ∀ m x, SweepW m x → N m x
  | .clearDeadLeg => ∀ m x, BankruptW m x → N m x
  | .updateOracle => ∀ m x, OracleUpdW m x → N m x
  | .createMarket | .initPortfolio | .setPortfolioMatcher | .depositCollateral | .withdrawCollateral => True
  | .depositInsurance | .withdrawInsurance | .claimReward => InsRewardKeeps F
  | .depositBuffer | .withdrawBuffer => BufferKeeps F
  | .initDex | .liquidate | .closeAccount | .tradeWithMatcher => False

/-- **Core dispatch market frame.** If `Core.dispatch` succeeds on a serialized transaction whose opcode is
    accepted for `(N, F)`, every pre-existing `pid`-owned `Market` keeps owner, size and each `u64` read in `F`. -/
theorem core_dispatch_keeps {N : Ptr → Ptr → Prop} {written F : List FieldSpan}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
    (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat) (hN : ∀ m x, N m x → inFieldSpansOff written (x - m).toNat)
    (hOps : ∀ o : LiveOp, byteArrayRead ix 0 = o.code → OpKeeps N F o)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  obtain ⟨op, hCode, hH⟩ := routeOK hB run
  have ad := hOps op hCode
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have hr : 16384 ≤ (serializeTxWithCpi c metas sg ix pid hCpi).stackSp.toNat :=
    show 16384 ≤ STACK_MEM_HI.toNat by decide
  have wk {M : Ptr → Ptr → Prop} := wall_keeps (M := M) (pid := pid) (hCpi := hCpi) (post := post) hB hDisj hFit hF8 hN
  cases op
  case initDex | liquidate | closeAccount | tradeWithMatcher => exact ad.elim
  case refreshLeg => exact wk ad (refreshLeg_wall hv (by omega) hH)
  case trade => exact wk ad (trade_wall hv hr hH)
  case startWindDown => exact wk ad (startWindDown_wall hv (by omega) hH)
  case resolveMarket => exact wk ad (resolveMarket_wall hv (by omega) hH)
  case claimResolved => exact wk ad (claimResolved_wall hv (by omega) hH)
  case clearDeadLeg => exact wk ad (clearDeadLeg_wall hv (by omega) hH)
  case updateOracle => exact wk ad (updateOracle_wall hv (by omega) hH)
  case createMarket => exact wk (fun _ _ h => h) (createMarket_wall hv (by omega) hH)
  case initPortfolio => exact wk (fun _ _ h => h) (initPortfolio_wall hv hH)
  case setPortfolioMatcher => exact wk (fun _ _ h => h) (setPortfolioMatcher_wall hv hH)
  case depositCollateral => exact depositCollateral_keeps hB hPol hNe22 hH
  case withdrawCollateral => exact withdrawCollateral_keeps hB hPol hNe22 hH
  case depositInsurance => exact depositInsurance_keeps hB hPol hNe22 ad hH
  case withdrawInsurance => exact withdrawInsurance_keeps hB hPol hNe22 ad hH
  case claimReward => exact claimReward_keeps hB hPol hNe22 ad hH
  case depositBuffer => exact depositBuffer_keeps hB hPol hNe22 ad hH
  case withdrawBuffer => exact withdrawBuffer_keeps hB hPol hNe22 ad hH
end Dispatch

/-! ### #139: the oracle-field frame -/
/-- The four frozen oracle fields of a `Market`: `markPrice`, `lastOracleSlot`, `kLong`, `kShort`. -/
def oracleF : List FieldSpan :=
  [⟨Market.markPriceOff, 8⟩, ⟨Market.lastOracleSlotOff, 8⟩, ⟨Market.kLongOff, 8⟩, ⟨Market.kShortOff, 8⟩]
/-- Every `Market` byte outside the four oracle fields. -/
def noOracleSpans : List FieldSpan := [⟨0, 80⟩, ⟨96, 160⟩, ⟨272, 192⟩]

theorem bankruptW_spans (m x : Ptr) (h : BankruptW m x) : inFieldSpansOff noOracleSpans (x - m).toNat := by
  simp only [BankruptW, OracleB, AcctB] at h
  by_cases h1 : (x - m).toNat < 80
  · exact ⟨⟨0, 80⟩, by decide, Nat.zero_le _, h1⟩
  by_cases h2 : (x - m).toNat < 256
  · exact ⟨⟨96, 160⟩, by decide, show 96 ≤ _ by omega, show _ < 96 + 160 by omega⟩
  · exact ⟨⟨272, 192⟩, by decide, show 272 ≤ _ by omega, show _ < 272 + 192 by omega⟩

/-- A `Market` update that agrees on the four oracle fields keeps `oracleF`. -/
theorem oracleF_kept {d d' : ByteArray} {M : Market} (h : Market.readBytes d' = M)
    (e1 : M.markPrice = (Market.readBytes d).markPrice) (e2 : M.lastOracleSlot = (Market.readBytes d).lastOracleSlot)
    (e3 : M.kLong = (Market.readBytes d).kLong) (e4 : M.kShort = (Market.readBytes d).kShort) :
    ∀ f ∈ oracleF, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat := by
  subst h
  intro f hf
  simp only [oracleF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- **#139 oracle-field frame.** If `Core.dispatch` succeeds on a serialized transaction whose opcode is not
    4 (`UpdateOracle`) and not one of the four opcodes this layer does not cover (0, 12, 19, 23), then every
    pre-existing `pid`-owned `Market` account still exists after `commitTx` with the same owner and size and
    with `markPrice`, `lastOracleSlot`, `kLong` and `kShort` unchanged. -/
theorem core_dispatch_oracle_field_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (hop : byteArrayRead ix 0 ∉ ([0, 4, 12, 19, 23] : List UInt8)) {k : Pubkey} {a : ChainAcct}
    (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').markPrice = (mktOf a).markPrice ∧ (mktOf a').lastOracleSlot = (mktOf a).lastOracleSlot ∧
      (mktOf a').kLong = (mktOf a).kLong ∧ (mktOf a').kShort = (mktOf a).kShort := by
  have keep : MarketsKeep pid oracleF c (commitTx c metas sg post) :=
    core_dispatch_keeps (N := BankruptW) (written := noOracleSpans) hB hPol hNe22 (by decide) (by decide) (by decide)
      bankruptW_spans (fun o hc => ?_) run
  · obtain ⟨a', hc, ho, hs, h⟩ := keep k a hOld hMkt
    exact ⟨a', hc, ho, hs, h ⟨Market.markPriceOff, 8⟩ (by decide), h ⟨Market.lastOracleSlotOff, 8⟩ (by decide),
      h ⟨Market.kLongOff, 8⟩ (by decide), h ⟨Market.kShortOff, 8⟩ (by decide)⟩
  · cases o
    all_goals first
      | exact (hop (hc ▸ by decide)).elim
      | exact trivial
      | exact fun _ _ h => h
      | exact fun d d' i r h => oracleF_kept h rfl rfl rfl rfl
      | exact fun d d' v h => oracleF_kept h rfl rfl rfl rfl
      | (intro m x h
         simp only [SolventW, SweepW, BankruptW, OracleB, AcctB] at h ⊢
         omega)



end Percolator.Verify.PromiseCoreOracleFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreOracleFrame."
