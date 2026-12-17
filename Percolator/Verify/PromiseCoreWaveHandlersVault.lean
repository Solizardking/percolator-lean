/-
  Percolator.Verify.PromiseCoreWaveHandlersVault
  The `vault` field of the #200 G1 premise `WaveHandlers`: 7 of its 21 `HandlerPres` obligations.
  PROVED here:
  * `vaultOpsKept`, and from it `vaultOpsPres : VaultOpsPres w`, for every `TypedWorld`. Each of the compiled
    handlers of opcodes 6 (`DepositCollateral`), 7 (`WithdrawCollateral`), 8 (`DepositInsurance`),
    9 (`WithdrawInsurance`), 21 (`ClaimReward`), 24 (`DepositBuffer`) and 25 (`WithdrawBuffer`) satisfies
    `HandlerKept`: from `w.Inv c` a successful run commits to a state with `w.Inv`, `w.Frozen` and the vault ledger
    inequalities of `StepFacts`, and every `Market` keeps its oracle fields and `cumBadDebtPaid`, and also `buffer`
    except on opcodes 24 and 25 (`opKept`).
  ASSUMED: nothing beyond the premises of `HandlerPres` itself.
  NOT PROVED here: the other two fields. `SimpleOpsPres w` is in `PromiseCoreWaveHandlersSimple`, `TradeOpsPres w`
  and `WaveHandlers w` (`core_wave_handlers`) are in `PromiseCoreWaveHandlersLiq`.
-/
import Percolator.Verify.PromiseCoreWaveHandlers

namespace Percolator.Verify.PromiseCoreWaveHandlersVault

open LeanSVM LeanSVM.Verify
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs LeanSVM.Verify.AgaveAuto Percolator.Verify.PromiseCoreWaveHandlers

section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {φ : Type} {F : Market → φ}
theorem dirtyOK_token {canRetire : Bool} {c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hsz : pre.data.size = 165)
    (hsz' : post.data.size = 165) (hO : post.owner = pre.owner)
    (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) : DirtyOK w F canRetire c c' k :=
  DirtyOK.sized hPre hPost (hsz ▸ by decide) (hsz' ▸ by decide) (hsz' ▸ by decide)
    fun hr => ⟨hO.trans hr.1, hsz' ▸ by decide, hM.trans hr.2.2⟩
section Transfer
variable {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
  {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
private theorem slot_eq_of_key {i : Fin 7} {key : Pubkey} {a : ChainAcct}
    (hit : b.key i = key) (old : c.accts key = some a) : b.acct i = a :=
  (congrArg c.acctOrEmpty hit).trans (acctOrEmpty_eq_of_lookup old)
private theorem different_sizes {i : Fin 7} {key : Pubkey} {a : ChainAcct} (old : c.accts key = some a)
    (left : (b.acct i).data.size = n) (right : a.data.size = m) (ne : n ≠ m) : b.key i ≠ key :=
  fun hit => ne (left.symm.trans (slot_eq_of_key hit old ▸ right))
private theorem vault_credit (P : SplPostGen b src dst mint amount sPost)
    (hOth : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    {v : ChainAcct} (lookup : c.accts w.vaultKey = some v) (init : v.isInitSplTokenV1)
    (d0 : b.key 0 ≠ w.vaultKey) (d1 : b.key 1 ≠ w.vaultKey) (dSrc : b.key src ≠ w.vaultKey) :
    ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
      v'.splMint = v.splMint ∧ v'.splOwner = v.splOwner ∧ v'.splDelegateOpt = v.splDelegateOpt ∧
      v'.splCloseAuthOpt = v.splCloseAuthOpt ∧
      v'.splAmount.toNat = v.splAmount.toNat + if b.key dst = w.vaultKey then amount.toNat else 0 := by
  by_cases dest : b.key dst = w.vaultKey
  · obtain rfl : b.acct dst = v := slot_eq_of_key dest lookup
    obtain ⟨v', hv', owner, size, mint, auth, state, delegate, bound, balance, -, close⟩ := P.dstCommit
    exact ⟨v', dest ▸ hv', ⟨owner.trans P.dstOwner, size, state⟩, mint.trans P.dstMintPre.symm,
      auth, delegate, close, by rw [balance, UInt64.toNat_add, Nat.mod_eq_of_lt bound, ite_eq_left dest]⟩
  · obtain ⟨v', hv', owner, data⟩ := hOth _ _ d0.symm d1.symm dSrc.symm (Ne.symm dest) lookup
    obtain ⟨token, mint, auth, delegate, balance, close⟩ := spl_eq_of_data_eq owner data
    exact ⟨v', hv', token.mpr init, mint, auth, delegate, close, by rw [balance, ite_eq_right dest, Nat.add_zero]⟩
private inductive VaultMove {o : LiveOp} (b : TxSlotBundle c metas signers ix w.progId 7) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (authority : b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : VaultMove b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl) (outflow : o.isOutflow = true)
      (scope : w.VaultSeedScope o metas) (seed : b.key sl.vault ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
          pubkeyToBytes (b.key sl.vault))
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      VaultMove b amount du sl.vault sl.counterparty sl.mint
private theorem transferStep {hCpi : VerifyCpiHandler} (hInv : w.Inv c)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (pre : PreGen codec b stSz stMagic) (post : PostGen codec b src dst mint amount du au hCpi sPost)
    (move : VaultMove (o := o) b amount du src dst mint)
    (state : DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint := by
      exact fun _ => ⟨rfl, rfl, rfl⟩) (size : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165 := by decide) :
    StepKept w F o c (commitTx c metas signers sPost) := by
  refine stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
    (fun k a nk ha => post.others k a (by simp_all) (by simp_all) (by simp_all) (by simp_all) ha)
    (fun k nk hn => post.othersNone k (by simp_all) (by simp_all) (by simp_all) (by simp_all) hn) ?_ ?_
  · have slot_ok (i : Fin 7) (hi : i = src ∨ i = dst) :
        DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key i) := by
      rcases post.tokProg with hTok1 | hTok22
      · let spl := post.spl hTok1
        rcases hi with rfl | rfl
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg, -⟩ := spl.srcCommit
          exact dirtyOK_token (token_slot_present spl.srcSize) hsc spl.srcSize hssz hso hsmg
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg, -⟩ := spl.dstCommit
          exact dirtyOK_token (token_slot_present spl.dstSize) hsc spl.dstSize hssz hso hsmg
      · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
        · have ownA (a : ChainAcct) (ha : c.accts (b.key i) = some a) : a.owner = splToken2022ProgId :=
            (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact ⟨fun _ ha hm _ => absurd hm.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ ha hp _ => absurd hp.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ ha hm _ => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022,
            fun _ ha hr => absurd (hr.1.symm.trans (ownA _ ha)) w.hProgNe2022,
            fun _ ha hm => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022⟩
        · exact DirtyOK.unchanged hInv (post.tok22Keep hTok22 i hi hOwn).1 (post.tok22Keep hTok22 i hi hOwn).2
    rintro k (rfl | rfl | rfl | rfl)
    · obtain ⟨_, hdc, -, hdsz, -⟩ := post.dexCommit
      have hdx : (b.acct 0).data.size ≠ Market.size.toNat := pre.dexSize ▸ by decide
      exact DirtyOK.sized pre.dexPresent hdc hdx (hdsz ▸ hdx) (hdsz ▸ pre.dexSize ▸ by decide)
        (absurd · (not_retired pre.dexMagic))
    · exact state
    · exact slot_ok src (Or.inl rfl)
    · exact slot_ok dst (Or.inr rfl)
  intro d v hd hv isDex vault conserved token mintKey owner delegate closed backed
  have d0 := different_sizes hv pre.dexSize token.2.1 (by decide)
  have d1 := different_sizes hv pre.stSize token.2.1 size.2
  have depositor (auth : Authorization b vaultSlots)
      (authority : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) (hit : b.key 3 = w.vaultKey) :
      False := by
    obtain rfl : b.acct 3 = v := slot_eq_of_key hit hv
    exact authority.elim (fun key => w.vaultKey_not_mem_signers sign (owner.symm.trans key ▸ auth.signer))
      (fun del => absurd (delegate.symm.trans del) (by decide))
  have source (hTok1 : b.key 6 = splTokenProgId) (hit : b.key src = w.vaultKey) : b.key 0 = w.dexKey := by
    cases move with
    | deposit auth authority _ => exact (depositor auth (authority hTok1) hit).elim
    | withdraw _ outflow scope seed _ _ =>
      obtain ⟨bump, pda⟩ := seed (hit ▸ w.vaultKey_not_mem_signers sign)
      exact (w.vaultPdaTargetSeedUnique _ bump (scope outflow (Nat.lt_of_lt_of_le (by decide) b.hLen) bump)
        (hit ▸ pda)).1
  by_cases tracked : b.key 0 = w.dexKey
  · obtain rfl : b.acct 0 = d := slot_eq_of_key tracked hd
    obtain ⟨magic, pda, quote⟩ := fields (dexOf (b.acct 0))
    obtain ⟨d', lookup, owner', size', read⟩ := post.dexCommit
    obtain ⟨_, lookup', _, _, buckets⟩ := post.conservationCommit conserved
    cases lookup'.symm.trans lookup
    have good : IsDexAcct w.progId d' := ⟨owner'.trans isDex.1, size'.trans isDex.2.1,
      (congrArg Dex.magic read).trans (magic.trans isDex.2.2)⟩
    have lookup' : (commitTx c metas signers sPost).accts w.dexKey = some d' := tracked ▸ lookup
    change DexBucketsConserved (dexOf d') at buckets
    change dexOf d' = du (dexOf (b.acct 0)) at read
    rw [read] at buckets
    refine ⟨d', ?_⟩
    simp only [lookup', good, buckets, read, pda, quote, vault, true_and]
    cases move with
    | deposit auth authority credit =>
      have dstKey : b.key 5 = w.vaultKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      have hTok1 : b.key 6 = splTokenProgId :=
        (auth.vaultOwner.symm.trans (congrArg (·.owner) (slot_eq_of_key dstKey hv))).trans token.1
      obtain ⟨v', hv', init, mint', owner', del', cls, balance⟩ :=
        vault_credit (post.spl hTok1) post.others hv token d0 d1 (depositor auth (authority hTok1))
      rw [ite_eq_left dstKey] at balance
      refine ⟨v', hv', init, mint'.trans mintKey, owner'.trans owner, del'.trans delegate, cls.trans closed, ?_⟩
      rw [credit]
      svm_u64_arith
    | withdraw auth outflow _ _ funded debit =>
      have srcKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
      obtain rfl : b.acct _ = v := slot_eq_of_key srcKey hv
      have hTok1 : b.key 6 = splTokenProgId := auth.vaultOwner.symm.trans token.1
      let spl := post.spl hTok1
      obtain ⟨v', hv', ho, sz, hm, hw, hs, del, bound, balance, -, cls⟩ := spl.srcCommit
      refine ⟨v', srcKey ▸ hv', ⟨ho.trans spl.srcOwner, sz, hs⟩, hm.trans (spl.srcMintPre.symm.trans mintKey),
        hw.trans owner, del delegate, cls.trans closed, ?_⟩
      simp only [debit, balance, outflow, Bool.true_eq_false, false_implies, and_true]
      rw [MathAuto.toNat_sub_eq funded, MathAuto.toNat_sub_eq bound]
      omega
  · rcases post.tokProg with hTok1 | hTok22
    · let spl := post.spl hTok1
      obtain ⟨d', hdc, ho, bytes⟩ := post.others _ _ (Ne.symm tracked)
        (different_sizes hd pre.stSize isDex.2.1 size.1).symm
        (different_sizes hd spl.srcSize isDex.2.1 (by decide)).symm
        (different_sizes hd spl.dstSize isDex.2.1 (by decide)).symm hd
      have read : dexOf d' = dexOf d := congrArg Dex.readBytes bytes
      obtain ⟨v', hv', init, hm, hw, del, cls, bal⟩ :=
        vault_credit spl post.others hv token d0 d1 (tracked ∘ source hTok1)
      let _ := congrArg (fun x : Dex => x.vaultBalance.toNat) read
      exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vault, read ▸ conserved,
        congrArg Dex.quoteMint read, hv', init, read ▸ hm.trans mintKey, hw.trans owner, del.trans delegate,
        cls.trans closed, by omega, by omega, fun _ => by omega⟩
    · have keep22 {k : Pubkey} {a : ChainAcct} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1)
          (hOwn : a.owner ≠ splToken2022ProgId) (hk : c.accts k = some a) :
          ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        have of22 s (hs : s = src ∨ s = dst) (ek : b.key s = k) := ek ▸ (post.tok22Keep hTok22 s hs fun h =>
          hOwn ((congrArg ChainAcct.owner (ek ▸ acctOrEmpty_eq_of_lookup hk)).symm.trans h)).1 a (ek ▸ hk)
        exact if hs : b.key src = k then of22 src (Or.inl rfl) hs
          else if hd' : b.key dst = k then of22 dst (Or.inr rfl) hd'
          else post.others k a h0 h1 (Ne.symm hs) (Ne.symm hd') hk
      obtain ⟨d', hdc, ho, bytes⟩ := keep22 (Ne.symm tracked)
        (different_sizes hd pre.stSize isDex.2.1 size.1).symm (isDex.1 ▸ w.hProgNe2022) hd
      obtain ⟨v', hv', vo, vd⟩ := keep22 d0.symm d1.symm (token.1 ▸ by decide) hv
      have read : dexOf d' = dexOf d := congrArg Dex.readBytes bytes
      obtain ⟨init, hm, hw, del, balance, cls⟩ := spl_eq_of_data_eq vo vd
      exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vault, read ▸ conserved,
        congrArg Dex.quoteMint read, hv', init.mpr token, read ▸ hm.trans mintKey, hw.trans owner, del.trans delegate,
        cls.trans closed, read ▸ balance ▸ backed, read ▸ balance ▸ Nat.le_refl _,
        fun _ => Nat.le_of_eq (congrArg UInt64.toNat balance.symm)⟩
end Transfer
end Commit
/-- All 7 compiled vault handlers preserve the invariant, frozen fields and ledger inequality, and keep the
    `Market` fields `opKept ix o`: only opcodes 24 and 25 change `buffer`, and none touches the other fields. -/
theorem vaultOpsKept (w : TypedWorld) (o : LiveOp) (ho : o.code ∈ tokenOpCodes) : HandlerKept w o := by
  cases o
  all_goals first
    | exact absurd ho (by decide : ¬ _ ∈ tokenOpCodes)
    | intro c metas signers ix hCpi sPost hB hInv hPol h22 hSig hRun hScope
  case' depositCollateral =>
    obtain ⟨_, Auth, -, -, source, Pre, ⟨Post, _⟩, ⟨_, lookup, legs⟩⟩ :=
      handleDepositCollateral_complete hB hPol w.hProgNe2022 hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital + byteArrayReadU64 ix 1}
    apply transferStep hInv h22 hSig Pre Post (.deposit Auth source fun _ => rfl)
  case' withdrawCollateral =>
    obtain ⟨_, Auth, -, -, seed, funded, Pre, ⟨Post, _⟩, ⟨_, lookup, legs⟩, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
    let update (p : PortfolioHeader) := {p with capital := p.capital - byteArrayReadU64 ix 1}
    apply transferStep hInv h22 hSig Pre Post (.withdraw Auth rfl hScope seed funded fun _ => rfl)
  case depositCollateral | withdrawCollateral =>
    obtain ⟨_, lookup', -, size, read⟩ := Post.stateCommit
    cases lookup.symm.trans lookup'
    exact dirtyOK_portfolio_upd hInv Pre.stPresent lookup size Pre.stOwner Pre.stSize Pre.stMagic (au := update)
      (fun _ => ⟨rfl, rfl⟩) read legs
  case' depositInsurance =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
  case' depositBuffer =>
    obtain ⟨b, Auth, -, -, -, hAuthF, Pre, Post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
  case' depositInsurance | depositBuffer =>
    apply transferStep hInv h22 hSig Pre Post (.deposit Auth hAuthF fun _ => rfl)
  case' claimReward =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, ⟨Post, _⟩⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
  case' withdrawInsurance =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
  case' withdrawBuffer =>
    obtain ⟨b, Auth, -, -, -, -, -, hPda, hLeV, Pre, Post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
  case' claimReward | withdrawInsurance | withdrawBuffer =>
    apply transferStep hInv h22 hSig Pre Post (.withdraw Auth rfl hScope hPda hLeV fun _ => rfl)
  all_goals
    obtain ⟨a, lookup, owner, size, read⟩ := Post.stateCommit
    have old : IsMktAcct w.progId (b.acct 1) := ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, markets, _⟩ := id hInv
    refine dirtyOK_market Pre.stPresent lookup owner size old ?_ (markets _ _ Pre.stPresent old)
    rw [show mktOf a = _ from read]
    exact ⟨rfl, rfl, rfl, id, rfl⟩
/-- The `vault` field of `WaveHandlers`. -/
theorem vaultOpsPres (w : TypedWorld) : VaultOpsPres w :=
  ⟨(vaultOpsKept w _ (by decide)).pres, (vaultOpsKept w _ (by decide)).pres, (vaultOpsKept w _ (by decide)).pres,
    (vaultOpsKept w _ (by decide)).pres, (vaultOpsKept w _ (by decide)).pres, (vaultOpsKept w _ (by decide)).pres,
    (vaultOpsKept w _ (by decide)).pres⟩

end Percolator.Verify.PromiseCoreWaveHandlersVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersVault."
