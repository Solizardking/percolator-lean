import Percolator.Verify.AbstractTradeAndLiqSpecsB
/-! The matcher settlement trace and the Op 23 (`TradeWithMatcher`) authorization specs. -/
namespace Percolator.Verify.AbstractTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto
open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
/-- Each actual iteration validates its quote before entering either trade core.
The trace retains both the quote state and the core entry and exit states. -/
inductive MatcherSettlement (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlement dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 → i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty → (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost)) →
      MatcherSettlement dex taker lp ctx (i + 1) corePost post → MatcherSettlement dex taker lp ctx i s post
theorem settleMatcherOffersLoop_spec {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dex taker lp ctx i s = .ok () post) : MatcherSettlement dex taker lp ctx i s post := by
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi ih =>
    rw [settleMatcherOffersLoop, dite_eq_left hi] at h
    svm_symexec +split h
    · peel h with quote quotePost hQuote
      rcases quote with ⟨price, qty⟩
      obtain ⟨-, -, v1, v2, v3, v4, v5, v6, -⟩ := matcherLeg_valid hQuote
      svm_symexec +split h
      all_goals
        peel h with ⟨⟩ corePost hTrade
        exact MatcherSettlement.leg (UInt64.lt_iff_toNat_lt.mp hi) hc hQuote v1 v2 v3 v4 v5 v6
          (by first | exact Or.inl ⟨hc_1, hTrade⟩ | exact Or.inr ⟨hc_1, hTrade⟩) (ih h)
    · subst hpost
      exact MatcherSettlement.done (Or.inr (UInt64.not_lt.mp hc))
  | case2 i hi =>
    rw [settleMatcherOffersLoop, dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact MatcherSettlement.done (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi)))
/-- Successful matching gives a CPI result at which the returned header is
valid and from which the actual settlement loop is reached. -/
theorem handleTradeWithMatcher_spec {input : Ptr} {s post : SvmState}
    (h : handleTradeWithMatcher input s = .ok () post) : ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
    (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
    ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
    (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨ cpiCallMatcher prog ctx 0 0 request
    (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
    MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
    (AccountView.dataPtr lp) args 0 settlePre post := by
  unfold handleTradeWithMatcher at h
  peel h with ⟨n, first, slice, pid⟩ parsePre hParse
  iterate 2 skipStep h
  obtain ⟨hK, h⟩ := bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  iterate 2 skipStep h
  peel h with ⟨dex, taker, owner, lp, prog, ctx, otherIx, otherProg⟩ parsed hAccounts
  repeat skipStep h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl => iterate 2 skipStep h
  all_goals
    peel h with called afterCpi hCpi
    peel h with validated headerState hHeader
    have hHeaderFields := matcherHeader_valid hHeader
    iterate 13 skipStep h
    exact ⟨_, _, _, _, _, _, _, _, _, _, afterCpi, _, hK.1, hK.2, by first | exact Or.inl ⟨_, hCpi⟩ | exact Or.inr hCpi,
      hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1, settleMatcherOffersLoop_spec h⟩
private theorem tradePkzRule {β : Type} {p : Ptr} {f : Bool → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.pubkeyIsZero p >>= f) s = .ok r s') :
    f (decide (readPubkey s p = Pubkey.zero)) s = .ok r s' :=
  PeelFrameAuto.bind_pubkeyIsZero_ok h
private theorem tb_some {c : Chain} {key : Pubkey} {P : ChainAcct → Prop} (h : P (c.acctOrEmpty key))
    (h0 : c.accts key = none → ¬ P (c.acctOrEmpty key)) : ∃ a, c.accts key = some a ∧ P a :=
  match hc : c.accts key with
  | none => absurd h (h0 hc)
  | some a => ⟨a, rfl, by rwa [Chain.acctOrEmpty, hc] at h⟩
/- The serialized signer, ownership and CPI-target facts shared by both entry points. -/
set_option quotPrecheck false in
set_option hygiene false in
local notation "MatcherAuthorization(" c "," metas "," signers "," txIx "," txProg "," hCpi ")" =>
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat (txIx).size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, (c).accts (b.key 1) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, (c).accts (b.key 3) = some a ∧ a.owner = txProg ∧ (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, (c).accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, (c).accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi =
          .ok () afterCpi)
/-- **Op 23 (`TradeWithMatcher`) serialized-transaction authorization.** A successful compiled
`handleTradeWithMatcher` on the serialized transaction (`ValidSerializedInput`) forces five facts.
The taker authority slot is a transaction signer. The taker portfolio is program-owned with `owner` equal to
that slot's key. The LP portfolio is program-owned with a non-zero `matcherCtx` equal to the context slot's key.
The matcher program slot is an executable account distinct from this program, and the context account is owned
by it. The CPI targets exactly those serialized slots. -/
theorem handleTradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey}
    (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler) {post : SvmState}
    (h : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    MatcherAuthorization(c, metas, signers, txIx, txProg, hCpi) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers txIx txProg hCpi hB
  unfold handleTradeWithMatcher at h
  svm_symexec h using [TradeWithMatcherPrefixAccs.unpack, @LeanSVM.Verify.unpack6, tradePkzRule]
  rcases a with ⟨a0, a1, a2, a3, a4, a5, ixP, pidP⟩
  obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp hmatch_1
  obtain ⟨-, hL, rfl, rfl, rfl, rfl, rfl, rfl, -, -, m0, m1, m2, m3, m4, m5⟩ := hv.parseStrict6_ok hparse_1
  let b : TxSlotBundle c metas signers txIx txProg 6 := mkStrictBundle hB (txAccSpecs_length .. ▸ hL) fun i => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  cases hv.parseIxOnly_valid.symm.trans hparse
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = txProg := (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have hKey (i : Fin 6) : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr (nd i))
  have hPfl (i : Fin 6) (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = PflOff.size)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO) : ∃ a, c.accts (b.key i) = some a ∧
      a.owner = txProg ∧ PortfolioHeader.readBytes a.data = PortfolioHeader.read b.sPre (b.dataPtr i.val) := by
    obtain ⟨a, ha, hao, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i)
      (by decide) (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
    have hAc : b.acct i = a := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd i) (hAc ▸ Nat.le_trans (by decide) (Nat.le_of_eq has.symm))
    rw [hAc] at hPre
    exact ⟨a, ha, hao, hPre⟩
  obtain ⟨tA, htA, htO, htR⟩ := hPfl 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨lA, hlA, hlO, hlR⟩ := hPfl 3 howned_4 howned_1_2 howned_2_2
  have hSz : 0 < (b.acct 5).data.size := Nat.pos_of_ne_zero fun h0 => by
    have h6 : _ ≤ UInt64.ofNat (b.acct 5).data.size :=
      ((b.sPreCpi_readU64 hCpi _).trans (b.slot_info (nd 5)).2.2.2.2.2.2.1) ▸ hreq_6
    rw [h0] at h6
    have : _ ≤ (8 : UInt64) := hreq_1.2
    u64_arith
  iterate 18 skipStep h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl => iterate 2 skipStep h
  all_goals
    peel h with called afterCpi hCall
    exact
      ⟨b, nd, hv, hrequireSigner, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hrequireSigner, ⟨tA, htA, htO, htR ▸
      (b.sPreCpi_readPubkey hCpi _).symm.trans (hkey_2.trans (hKey 2))⟩, ⟨lA, hlA, hlO, hlR ▸ (b.sPreCpi_readPubkey hCpi
      _).symm.trans (hkey_3.trans (hKey 5)), hlR ▸ fun hz => hreq_4 ((b.sPreCpi_readPubkey hCpi _).trans hz)⟩, tb_some
      (b.lift_checkExecutable (nd 4) (err := 0) (require_succeeds _ 0 _ (bne_iff_ne.mpr hreq_5))).1 (fun hc => by simp
      [Chain.acctOrEmpty, hc]), fun hEq => hkeyNe_1 ((hKey 4).trans (hEq.trans hOwnP.symm)), (tb_some (P := fun a => 0 <
      a.data.size ∧ a.owner = b.key 4) ⟨hSz, (b.slot_info (nd 5)).2.2.2.2.1.symm.trans (((b.sPreCpi_readPubkey hCpi
      _).symm.trans hkey_4).trans (hKey 4))⟩ fun hc => by simp [Chain.acctOrEmpty, hc]).imp fun _ h => ⟨h.1, h.2.2⟩, _,
      _, _, afterCpi, hreq_1.1, hreq_1.2, by first | exact Or.inl ⟨_, hCall⟩ | exact Or.inr hCall⟩
/-- **`Core.dispatch` at `op = 23`.** The same authorization facts hold for the serialized-transaction run of
`Core.dispatch` whose instruction-data opcode byte is `IxOp.tradeWithMatcher`. -/
theorem dispatch_tradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey} (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler)
    {post : SvmState} {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) =
      .ok (n, first, ix, pid) (serializeTxWithCpi c metas signers txIx txProg hCpi))
    (hOp : (serializeTxWithCpi c metas signers txIx txProg hCpi).readU8 ix.ptr = IxOp.tradeWithMatcher)
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    MatcherAuthorization(c, metas, signers, txIx, txProg, hCpi) := by
  apply handleTradeWithMatcher_auth_spec hB hCpi (post := post)
  unfold Percolator.Core.dispatch at h
  svm_symexec h
  cases hParse.symm.trans hparse
  simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using h
end Percolator.Verify.AbstractTradeAndLiqSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeAndLiqSpecs."
