/-
  Percolator.Verify.PromiseCoreWaveHandlers
  Shared kit for the #200 G1 premise `WaveHandlers`, plus the foreign-account frame of `Core.dispatch`.
  `WaveHandlers` is NOT built in this file: on top of it `PromiseCoreWaveHandlersSimple` proves the `simple`
  field (8 of the 21 `HandlerPres` obligations), `PromiseCoreWaveHandlersVault` the `vault` field (7) and
  `PromiseCoreWaveHandlersLiq` the `trade` field (6) and `core_wave_handlers : WaveHandlers w`.
  PROVED here:
  * `dirtyOK_market`, `dirtyOK_portfolio_upd`: `DirtyOK` for a rewritten market or portfolio record.
  * `stepFacts_core`: a committed run satisfies `StepFacts` when every account outside a dirty key set keeps
    owner and bytes, each dirty key has a `DirtyOK` certificate, and the DEX and vault post-states are given
    (the vault post-state includes `splCloseAuthOpt = 0`).
  * `commitTx_readonly_kept`: for ANY post-state, so for all 21 opcodes, `ForeignKept` holds outside the keys
    writable in the transaction. This is a fact about `commitTx`, not about a handler. `ForeignKept` covers only
    owner and data bytes of accounts `pid` does not own, and lets an absent key gain an ownerless empty account.
  * `handler_foreign_kept` and `core_dispatch_token_foreign_kept`: for opcodes 6, 7, 8, 9, 21, 24, 25
    (`TokenOp`), a successful run keeps owner and data bytes of every account that `pid` does not own outside
    transaction slots 3 to 5 (token accounts and mint), and every key outside slots 3 to 5 that was absent before
    holds at most an ownerless empty account after.
  * `core_dispatch_foreign_kept`: the two frames above glued over all 21 opcodes. On the 14 opcodes that are
    not token-moving it says no more than `commitTx_readonly_kept`.
  ASSUMED by the handler-level frames: `AgaveTxBounds`, `CpiPolicyAgave pid hCpi`, `pid ≠ splToken2022ProgId`.
  NOT PROVED: that a non-token opcode keeps a WRITABLE account it does not own. `commitTx` reads every writable
  slot back from memory without an owner check, and no theorem in this tree bounds the writes of all 14
  non-token handlers to the accounts `pid` owns.
-/
import Percolator.Verify.AbstractVaultSpecsCollateral

namespace Percolator.Verify.PromiseCoreWaveHandlers

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs LeanSVM.Verify.AgaveAuto

/-! ### `StepFacts` from per-key certificates -/
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)
theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a := fun hp => hne (h ▸ hp.2.1)
theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m)
    (hne : m ≠ MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)
/-- One present data slot rewritten in place. -/
theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount ∧ a'.splCloseAuthOpt = a.splCloseAuthOpt := by
  simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splAmount, ChainAcct.splCloseAuthOpt, hO, hD, and_self]
/-- Everything `StepFacts` needs about one rewritten key (market / portfolio / frozen / retired clauses). -/
structure DirtyOK (w : TypedWorld) (c c' : AccountDb) (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey → PflMmExact a'
  fmkt : ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey → ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : ∀ a, c.accts k = some a → IsRetiredAcct w.progId a → ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'
/-- Specialize the invariant obligations to the accounts identified by their database lookups. -/
theorem DirtyOK.of_lookups {w : TypedWorld} {c postDb : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (old : c.accts k = some pre) (new : postDb.accts k = some post)
    (market : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (portfolio : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey → PflMmExact post)
    (frozen : IsMktAcct w.progId pre → (mktOf pre).dex = w.dexKey → (IsMktAcct w.progId post ∧
      (mktOf post).dex = w.dexKey ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre)) ∨
      IsRetiredAcct w.progId post)
    (retired : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c postDb k where
  mkt _ h := Option.some.inj (new.symm.trans h) ▸ market
  pfl _ h := Option.some.inj (new.symm.trans h) ▸ portfolio
  fmkt _ h hm key := ⟨post, new, (Option.some.inj (old.symm.trans h) ▸ frozen) hm key⟩
  fret _ h hr := ⟨post, new, retired (Option.some.inj (old.symm.trans h) ▸ hr)⟩
/-- A dirty key whose pre/post accounts are not market-sized and whose post account is not portfolio-sized. -/
theorem DirtyOK.sized {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hMktPre : pre.data.size ≠ Market.size.toNat)
    (hMktPost : post.data.size ≠ Market.size.toNat) (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun hm => (hMktPost hm.2.1).elim) (fun hp => (hPflPost hp.2.1).elim)
    (fun hm => (hMktPre hm.2.1).elim) hRet
/-- Dirty-key certificate for an untouched key whose database entry (if present) kept owner and bytes. -/
theorem DirtyOK.unchanged {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hKeep : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hKeepN : c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  cases hk : c.accts k with
  | none =>
    exact ⟨fun a ha hm _ => ((not_mkt (sz := 0) (hKeepN hk a ha).2) hm).elim,
      fun a ha hp _ => ((not_pfl (sz := 0) (hKeepN hk a ha).2) hp).elim, by simp [hk], by simp [hk]⟩
  | some a =>
    obtain ⟨a', ha', owner, data⟩ := hKeep a hk
    have legs j : legOf a' j = legOf a j := congrArg (portfolioLayout.readSlotBytes · j) data
    exact .of_lookups hk ha' (by simpa only [IsMktAcct, mktOf, owner, data] using hMk k a hk)
      (by simpa only [IsPflAcct, PflMmExact, TypedChainComposition.legSum, pflOf, owner, data, legs] using hPf k a hk)
      (fun hm hd => .inl ⟨by simpa only [IsMktAcct, mktOf, owner, data] using hm,
        by simpa only [mktOf, data] using hd, by simp only [mktOf, data]⟩)
      fun hr => by simpa only [IsRetiredAcct, owner, data] using hr
/-- **Core**: a handler rewriting only `DirtyKeys` (with `DirtyOK`) whose DEX + vault post-state matches `hDV`
    satisfies `StepFacts`. -/
theorem stepFacts_core (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isInitSplTokenV1 →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      vA.splCloseAuthOpt = 0 → (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      vA'.splCloseAuthOpt = 0 ∧ (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hCls, hBack, -, -⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hCls', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hCls hBack
  have checked (k : Pubkey) : DirtyOK w c (commitTx c metas signers sPost) k := by
    by_cases hd : DirtyKeys k
    · exact hDirty k hd
    · exact DirtyOK.unchanged hInv (hOth k · hd) (hOthN k hd)
  unfold StepFacts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hCls', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩
/-- What `dirtyOK_market` needs of a rewritten market record `m'` with predecessor `m`. -/
def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')
theorem dirtyOK_market {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size) (hIs : IsMktAcct w.progId pre)
    (hKeep : MktKeep (mktOf post) (mktOf pre))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w c c' k :=
  .of_lookups hPre hPost (fun _ key => hKeep.2.2.2 (hGI (hKeep.1 ▸ key)))
    (absurd · (not_pfl (hsz.trans hIs.2.1)))
    (fun _ key => Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, hKeep.2.2.1.trans hIs.2.2⟩, hKeep.1.trans key,
      hKeep.2.1⟩)
    (absurd · (not_retired hIs.2.2))
/-- Portfolio state slot rewritten by a typed header update `au` keeping DEX link, `totalLockedMm`, and all legs. -/
theorem dirtyOK_portfolio_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) (hPre : c.accts k = some pre)
    (hPost : c'.accts k = some post) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO) {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  refine .of_lookups hPre hPost (absurd · (not_mkt (hsz.trans hSize))) (fun _ hd => ?_)
    (absurd · (not_mkt hSize)) (absurd · (not_retired hMag))
  have hEx := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
  unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
  rw [hpf, hLk, hEx]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    by rw [show legOf post j = legOf pre j from hLeg j (List.mem_range.mp hj)])
end Commit

/-! ### Foreign-account frame -/
/-- `k` is the key of transaction slot 3, 4 or 5: the counterparty token account, the quote mint and the vault
    token account that the token-moving handlers pass to the token program. -/
def CpiSlot (metas : List TxAccMeta) (k : Pubkey) : Prop :=
  ∃ (i : Nat) (h : i < metas.length), 3 ≤ i ∧ i ≤ 5 ∧ (metas[i]'h).key = k

/-- Outside the key set `W`, every account of `c` that `pid` does not own keeps its owner and its data bytes in
    `c'`, and a key absent from `c` holds at most an ownerless empty account in `c'`. -/
def ForeignKept (pid : Pubkey) (W : Pubkey → Prop) (c c' : Chain) : Prop :=
  ∀ k, ¬ W k →
    (∀ a, c.accts k = some a → a.owner ≠ pid →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)

/-- The seven token-moving opcode bytes (deposit/withdraw collateral, insurance and buffer, plus claim reward). -/
def tokenOpCodes : List UInt8 := [6, 7, 8, 9, 21, 24, 25]

/-- The keys whose accounts a `Core.dispatch` transaction with instruction `ix` may change without `pid` owning
    them, as far as this file proves: writable keys, narrowed to slots 3 to 5 on the token-moving opcodes. -/
def CoreWritable (metas : List TxAccMeta) (ix : ByteArray) (k : Pubkey) : Prop :=
  metaIsWritable metas k = true ∧ (byteArrayRead ix 0 ∈ tokenOpCodes → CpiSlot metas k)

/-- The seven handlers that move quote tokens through a token-program CPI (ops 6, 7, 8, 9, 21, 24, 25). -/
def TokenOp (o : LiveOp) : Prop := o.code ∈ tokenOpCodes

section Frame
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- A vault handler's post-state summary gives `ForeignKept` (owner and data bytes on existing foreign accounts,
    ownerless empty at most on absent keys): slots 0 and 1 are `pid`-owned, outside slots 0, 1, `src`, `dst`. -/
theorem postGen_foreign {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas sg ix pid 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (hs : 3 ≤ src.val ∧ src.val ≤ 5) (hd : 3 ≤ dst.val ∧ dst.val ≤ 5) (pre : PreGen codec b sz magic)
    (pg : PostGen codec b src dst mint amount du au hCpi post) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) := by
  intro k hW
  have ne (i : Fin 7) (hi : 3 ≤ i.val ∧ i.val ≤ 5) : k ≠ b.key i := fun e =>
    hW ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, hi.1, hi.2, e.symm⟩
  have own {i : Fin 7} (hp : c.accts (b.key i) = some (b.acct i)) (ho : (b.acct i).owner = pid) (e : k = b.key i) :
      (∀ a, c.accts k = some a → a.owner = pid) ∧ c.accts k ≠ none := by
    subst e
    exact ⟨fun a h => Option.some.inj (hp.symm.trans h) ▸ ho, fun h => nomatch hp.symm.trans h⟩
  exact ⟨fun a hOld hOwn => pg.others k a (fun e => hOwn ((own pre.dexPresent pre.dexOwner e).1 a hOld))
      (fun e => hOwn ((own pre.stPresent pre.stOwner e).1 a hOld)) (ne src hs) (ne dst hd) hOld,
    fun hNone => pg.othersNone k (fun e => (own pre.dexPresent pre.dexOwner e).2 hNone)
      (fun e => (own pre.stPresent pre.stOwner e).2 hNone) (ne src hs) (ne dst hd) hNone⟩

/-- **Commit-level frame, all opcodes.** Weakens `commitTx_not_writable_eq` into `ForeignKept` outside the
    writable keys: owner and data bytes of foreign accounts kept, absent keys at most ownerless and empty. -/
theorem commitTx_readonly_kept (pid : Pubkey) :
    ForeignKept pid (fun k => metaIsWritable metas k = true) c (commitTx c metas sg post) := by
  intro k hW
  have e := commitTx_not_writable_eq c metas sg post ((Bool.not_eq_true _).mp hW)
  exact ⟨fun a h _ => ⟨a, e.trans h, rfl, rfl⟩, fun hn a' h => nomatch hn.symm.trans (e.symm.trans h)⟩

variable (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include hB hPol hNe22

/-- **Token-moving handlers keep foreign accounts.** A successful `TokenOp` run satisfies `ForeignKept` outside
    slots 3 to 5 (owner and data bytes kept on existing foreign accounts, at most ownerless empty on absent). -/
theorem handler_foreign_kept (o : LiveOp) (ho : TokenOp o)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) := by
  cases o
  case depositCollateral =>
    obtain ⟨_, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case withdrawCollateral =>
    obtain ⟨_, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case depositInsurance =>
    obtain ⟨_, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg
  case withdrawInsurance =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg
  case claimReward =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case depositBuffer =>
    obtain ⟨_, -, -, -, -, -, pre, pg⟩ := handleDepositBuffer_gen hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg
  case withdrawBuffer =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 run
    exact postGen_foreign (by decide) (by decide) pre pg
  all_goals exact absurd ho (by decide : ¬ _ ∈ tokenOpCodes)

/-- **Core dispatch foreign-account frame (token-moving opcodes).** On opcodes in `tokenOpCodes`, a successful
    `Core.dispatch` satisfies `ForeignKept` outside slots 3 to 5 (owner and data bytes kept on existing foreign
    accounts, absent keys hold at most an ownerless zero-length account, lamports are not constrained). -/
theorem core_dispatch_token_foreign_kept
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (hop : byteArrayRead ix 0 ∈ tokenOpCodes) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) := by
  obtain ⟨op, hc, hH⟩ := routeOK hB run
  exact handler_foreign_kept hB hPol hNe22 op (show op.code ∈ tokenOpCodes from hc ▸ hop) hH

/-- **Core dispatch foreign-account frame, all 21 opcodes.** Combines `core_dispatch_token_foreign_kept` and
    `commitTx_readonly_kept` into `ForeignKept pid (CoreWritable metas ix)` (owner and data bytes kept on
    existing foreign accounts, absent keys at most ownerless empty, lamports unconstrained). On non-token opcodes
    `CoreWritable` is every writable key, so only read-only keys are covered there. -/
theorem core_dispatch_foreign_kept
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ForeignKept pid (CoreWritable metas ix) c (commitTx c metas sg post) := by
  intro k hW
  by_cases wr : metaIsWritable metas k = true
  · by_cases hop : byteArrayRead ix 0 ∈ tokenOpCodes
    · exact core_dispatch_token_foreign_kept hB hPol hNe22 run hop k fun hk => hW ⟨wr, fun _ => hk⟩
    · exact (hW ⟨wr, fun h => (hop h).elim⟩).elim
  · exact commitTx_readonly_kept pid k wr
end Frame

end Percolator.Verify.PromiseCoreWaveHandlers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlers."
