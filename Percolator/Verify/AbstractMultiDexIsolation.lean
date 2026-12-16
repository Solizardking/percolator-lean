import Percolator.Verify.TypedCoreUnconditionalExit
import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.AbstractMarketSumsTrace
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractMultiDexIsolation
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference TypedChainSums
open TypedCoreUnconditionalExit TypedOutageExit TypedSimpleWire TypedCoreOwnerScopedNi TypedFrozenAndGenesis
def NotWBound (w : TypedWorld) (a : ChainAcct) : Prop :=
  ¬ (IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) ∧ ¬ (IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey)
structure ForeignBound (w : TypedWorld) (metas : List TxAccMeta) (c c' : AccountDb) : Prop where
  disjoint : ∀ m ∈ metas, m.isWritable = true → m.key ≠ w.dexKey ∧ m.key ≠ w.vaultKey
  pre : ∀ m ∈ metas, m.isWritable = true → ∀ a, c.accts m.key = some a → NotWBound w a
  post : ∀ m ∈ metas, m.isWritable = true → ∀ a, c'.accts m.key = some a → NotWBound w a
  retired : ∀ m ∈ metas, m.isWritable = true → ∀ a, c.accts m.key = some a → IsRetiredAcct w.progId a →
    ∃ a', c'.accts m.key = some a' ∧ IsRetiredAcct w.progId a'
inductive ForeignStep (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | mk (c : AccountDb) (otherDex : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState) (hOther : otherDex ≠ w.dexKey)
      (hFirst : ∀ h : 0 < metas.length, (metas[0]'h).key = otherDex)
      (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hB : ForeignBound w metas c (commitTx c metas signers sPost)) : ForeignStep w c (commitTx c metas signers sPost)
theorem foreign_pda_cannot_sign_vault (w : TypedWorld) {otherDex : Pubkey} (hOther : otherDex ≠ w.dexKey)
    (bump : UInt8) (hDom : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT otherDex bump)) :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherDex bump) (pubkeyToBytes w.progId) ≠ pubkeyToBytes w.vaultKey :=
  fun hEq => hOther (w.vaultPdaTargetSeedUnique otherDex bump hDom hEq).1
theorem foreign_vault_seeds_ne {w : TypedWorld} {otherDex : Pubkey} (hOther : otherDex ≠ w.dexKey) (b1 b2 : UInt8) :
    pda3SeedsBytes TAG_DEX_VAULT otherDex b1 ≠ pda3SeedsBytes TAG_DEX_VAULT w.dexKey b2 :=
  fun h => hOther (pda3SeedsBytes_injective h).2.1
theorem commit_frame {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState} {k : Pubkey}
    (h : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) : (commitTx c metas signers sPost).accts k = c.accts k :=
  commitTx_readOnly_eq _ _ _ _ (by
    simp only [metaIsWritable, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun m hm hk hw => absurd hk (h m hm hw))
private theorem split_key (metas : List TxAccMeta) (k : Pubkey) :
    (∀ m ∈ metas, m.isWritable = true → m.key ≠ k) ∨ ∃ m ∈ metas, m.isWritable = true ∧ m.key = k :=
  Classical.byCases (fun h => .inr h) fun h => .inl fun m hm hw e => h ⟨m, hm, hw, e⟩
private theorem acctOrEmpty_congr {c c' : AccountDb} {k : Pubkey} (h : c'.accts k = c.accts k) :
    c'.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]
private theorem credit_zero {w : TypedWorld} {db : AccountDb} {k : Pubkey}
    (h : ∀ a, db.accts k = some a → NotWBound w a) : portfolioCreditAt w.progId w.dexKey db k = 0 := by
  unfold portfolioCreditAt accountCreditAt
  cases ha : db.accts k with | none => rfl | some a => simp [(h a ha).2]
theorem multiDex_other_dex_preserves_world {w : TypedWorld} {c c' : AccountDb}
    (hs : ForeignStep w c c') (h : w.Inv c) :
    w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c' = w.splBal c ∧ w.vaultBal c' = w.vaultBal c ∧
    (PortfolioSums w.progId c w.dexKey → PortfolioSums w.progId c' w.dexKey) ∧
    ∀ (ownerKey pflKey : Pubkey) (n : Nat),
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey n →
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c' pflKey n := by
  cases hs with
  | mk _ metas signers _ _ sPost _ _ _ B =>
  have hfd := commit_frame (c := c) (signers := signers) (sPost := sPost) (k := w.dexKey) (B.disjoint · · · |>.1)
  have hfv := commit_frame (c := c) (signers := signers) (sPost := sPost) (k := w.vaultKey) (B.disjoint · · · |>.2)
  have inPre {k a} (hk : c.accts k = some a) (hb : ¬ NotWBound w a) : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k :=
    fun m hm hw e => hb (B.pre m hm hw _ (e ▸ hk))
  have inPost {k a} (hk : (commitTx c metas signers sPost).accts k = some a) (hb : ¬ NotWBound w a) :
      ∀ m ∈ metas, m.isWritable = true → m.key ≠ k := fun m hm hw e => hb (B.post m hm hw _ (e ▸ hk))
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := h
  refine ⟨⟨dA, vA, hfd.trans hD, hDl, hVk, hBk, hfv.trans hV, hVi, hMint, hOwn, hDel, hBack,
      fun k a h2 hl hd => hMk k a ((commit_frame (inPost h2 fun hn => hn.1 ⟨hl, hd⟩)).symm.trans h2) hl hd,
      fun k a h2 hl hd => hPf k a ((commit_frame (inPost h2 fun hn => hn.2 ⟨hl, hd⟩)).symm.trans h2) hl hd⟩,
    ⟨fun dA2 h1 hl => ⟨dA2, hfd.trans h1, hl, rfl, rfl⟩,
     fun k a h1 hl hd => ⟨a, (commit_frame (inPre h1 fun hn => hn.1 ⟨hl, hd⟩)).trans h1, Or.inl ⟨hl, hd, rfl⟩⟩,
     fun k a h1 hr => ?_⟩,
    congrArg (fun a => a.splAmount.toNat) (acctOrEmpty_congr hfv),
    congrArg (fun a => (dexOf a).vaultBalance.toNat) (acctOrEmpty_congr hfd), ?_, ?_⟩
  · rcases split_key metas k with hk | ⟨m, hm, hw, e⟩
    · exact ⟨a, (commit_frame hk).trans h1, hr⟩
    · subst e
      exact B.retired m hm hw a h1 hr
  · rintro ⟨keys, nd, hp, hsum⟩
    have hcr : portfolioCreditAt w.progId w.dexKey (commitTx c metas signers sPost) =
        portfolioCreditAt w.progId w.dexKey c := by
      funext k
      rcases split_key metas k with hk | ⟨m, hm, hw, rfl⟩
      · simp only [portfolioCreditAt, accountCreditAt, commit_frame hk]
      · rw [credit_zero (B.post m hm hw), credit_zero (B.pre m hm hw)]
    refine ⟨keys, nd, fun k a ⟨h2, hl, hd⟩ =>
      hp k a ⟨(commit_frame (inPost h2 fun hn => hn.2 ⟨hl, hd⟩)).symm.trans h2, hl, hd⟩, ?_⟩
    rw [hcr, acctOrEmpty_congr hfd]
    exact hsum
  · rintro ownerKey pflKey n ⟨a, ha, hl, hd, rest⟩
    exact ⟨a, (commit_frame (inPre ha fun hn => hn.2 ⟨hl, hd⟩)).trans ha, hl, hd, rest⟩
inductive UnscopedCoreStep (w : TypedWorld) (ownerKey : Pubkey) : AccountDb → AccountDb → Prop where
  | inWorld {c c' : AccountDb} {sg : List Pubkey} (h : w.Step c c' sg) (scope : VaultScopedStep w h)
      (absent : ownerKey ∉ sg) : UnscopedCoreStep w ownerKey c c'
  | foreign {c c' : AccountDb} (f : ForeignStep w c c') : UnscopedCoreStep w ownerKey c c'
  | idle (c : AccountDb) : UnscopedCoreStep w ownerKey c c
inductive MultiDexTrace (w : TypedWorld) (ownerKey : Pubkey) : AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : MultiDexTrace w ownerKey c c
  | step {c0 c1 c2 : AccountDb} (tr : MultiDexTrace w ownerKey c0 c1) (s : UnscopedCoreStep w ownerKey c1 c2) :
      MultiDexTrace w ownerKey c0 c2
theorem multiDexTrace_preserves_inv_and_flat_exit {w : TypedWorld} (H : WaveHandlers w) {ownerKey : Pubkey}
    {c0 cN : AccountDb} (tr : MultiDexTrace w ownerKey c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ ∀ (pflKey : Pubkey) (n : Nat),
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey n →
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey n := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, fun _ _ f => f⟩
  | step _ s ih =>
    obtain ⟨hI, hF, hFl⟩ := ih
    cases s with
    | inWorld h scope absent =>
      obtain ⟨_, hk⟩ := scope.typed
      exact ⟨(hk.facts H hI).1, hF.trans (hk.facts H hI).2.1,
        fun p n f => agaveStep_preserves_flat_nondelegated scope absent (hFl p n f)⟩
    | foreign f =>
      obtain ⟨hI', hF', -, -, -, hFl'⟩ := multiDex_other_dex_preserves_world f hI
      exact ⟨hI', hF.trans hF', fun p n fl => hFl' _ _ _ (hFl p n fl)⟩
    | idle => exact ⟨hI, hF, hFl⟩
def MultiDexSeedDomain (w : TypedWorld) (dexSet : List Pubkey) : Prop :=
  w.dexKey ∈ dexSet ∧ ∀ d ∈ dexSet, ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT d bump)
inductive MultiDexStep (w : TypedWorld) (dexSet : List Pubkey) : AccountDb → AccountDb → List Pubkey → Type where
  | tick {c c' : AccountDb} (hs : c.slot.toNat ≤ c'.slot.toNat) (ha : c'.accts = c.accts) :
      MultiDexStep w dexSet c c' []
  | externalTx {c c' : AccountDb} (ext : Pubkey) (ne : ext ≠ w.progId)
      (h : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      MultiDexStep w dexSet c c' []
  | targetTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix) (hS : ∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg
  | inboundCpi {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas sg ix) (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxn c w.progId Core.dispatch metas sg ix)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg
  | matcherTx {c c' : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (cpi : VerifyCpiHandler) (pol : CpiPolicyAgave w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi) (g : True)
      (hB : AgaveTxBounds c metas sg ix) (hS : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hc : c' = executeChainTxnWithCpi c w.progId Core.dispatch metas sg ix cpi)
      (hm : ∀ hi : 0 < metas.length, (metas[0]'hi).key ∈ dexSet) : MultiDexStep w dexSet c c' sg
theorem MultiDexStep.toAgaveStep {w : TypedWorld} {dexSet : List Pubkey} {c c' : AccountDb} {sg : List Pubkey} :
    MultiDexStep w dexSet c c' sg → w.Step c c' sg
  | .tick hs ha => ProgramAgaveStep.tick hs ha
  | .externalTx ext ne h => ProgramAgaveStep.externalTx ext ne h
  | .targetTx metas sg ix hB hS hc _ => hc ▸ ProgramAgaveStep.targetTx _ metas sg ix hB hS
  | .inboundCpi metas sg ix hB hS hc _ => hc ▸ ProgramAgaveStep.inboundCpi _ metas sg ix hB hS
  | .matcherTx metas sg ix cpi pol _ g hB hS hc _ => hc ▸ ProgramAgaveStep.matcherTx _ metas sg ix cpi pol g hB hS
theorem MultiDexStep.toVaultScopedStep {w : TypedWorld} {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c c' : AccountDb} {sg : List Pubkey} : (s : MultiDexStep w dexSet c c' sg) → VaultScopedStep w s.toAgaveStep
  | .tick hs ha => .tick hs ha
  | .externalTx ext ne h => .external ext ne h
  | .targetTx _ _ _ hB hS hc hm => hc ▸ .targetTx hB hS fun _ _ _ _ _ hi b => hD.2 _ (hm hi) b
  | .inboundCpi _ _ _ hB hS hc hm => hc ▸ .inboundCpi hB hS fun _ _ _ _ _ hi b => hD.2 _ (hm hi) b
  | .matcherTx _ _ _ _ pol h22 g hB hS hc hm => hc ▸ .matcherTx pol h22 g hB hS fun _ _ _ _ _ hi b => hD.2 _ (hm hi) b
inductive MultiDexHistory (w : TypedWorld) (dexSet : List Pubkey) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : MultiDexHistory w dexSet c c
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} (pre : MultiDexHistory w dexSet c0 c1)
      (st : MultiDexStep w dexSet c1 c2 sg) : MultiDexHistory w dexSet c0 c2
theorem MultiDexHistory.toAgaveTrace {w : TypedWorld} {dexSet : List Pubkey} {c0 cN : AccountDb} :
    MultiDexHistory w dexSet c0 cN → w.AgaveTrace c0 cN
  | .refl _ => ProgramAgaveTrace.refl _ | .step pre st => ProgramAgaveTrace.step pre.toAgaveTrace st.toAgaveStep
theorem MultiDexHistory.toVaultScopedTrace {w : TypedWorld} {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c0 cN : AccountDb} : (hist : MultiDexHistory w dexSet c0 cN) → VaultScopedTrace w hist.toAgaveTrace
  | .refl _ => .refl _
  | .step pre st => VaultScopedTrace.step (tr := pre.toAgaveTrace) (h := st.toAgaveStep)
      (pre.toVaultScopedTrace hD) (st.toVaultScopedStep hD)
def OwnerScopedStep.UsesDexSet {w : TypedWorld} {ownerKey pflKey : Pubkey} {c c' : AccountDb} {sg : List Pubkey}
    (dexSet : List Pubkey) : OwnerScopedStep w ownerKey pflKey c c' sg → Prop
  | .tick .. | .externalTx .. => True
  | .targetTx ms .. | .inboundCpi ms .. | .matcherTx ms .. => ∀ hi : 0 < ms.length, (ms[0]'hi).key ∈ dexSet
def OwnerScopedHistory.UsesDexSet {w : TypedWorld} {ownerKey pflKey : Pubkey} {c0 cN : AccountDb}
    (dexSet : List Pubkey) : OwnerScopedHistory w ownerKey pflKey c0 cN → Prop
  | .refl _ => True | .step pre st => OwnerScopedHistory.UsesDexSet dexSet pre ∧ OwnerScopedStep.UsesDexSet dexSet st
theorem OwnerScopedStep.toVaultScopedStep_of_usesDexSet {w : TypedWorld} {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {ownerKey pflKey : Pubkey} {c c' : AccountDb} {sg : List Pubkey} :
    (st : OwnerScopedStep w ownerKey pflKey c c' sg) → OwnerScopedStep.UsesDexSet dexSet st →
    VaultScopedStep w st.toAgaveStep
  | .tick hs ha, _ => .tick hs ha
  | .externalTx ext ne h, _ => .external ext ne h
  | .targetTx _ _ _ hB hS hc _, hU => hc ▸ .targetTx hB hS fun _ _ _ _ _ hi b => hD.2 _ (hU hi) b
  | .inboundCpi _ _ _ hB hS hc _, hU => hc ▸ .inboundCpi hB hS fun _ _ _ _ _ hi b => hD.2 _ (hU hi) b
  | .matcherTx _ _ _ _ p h22 g hB hS hc _, hU => hc ▸ .matcherTx p h22 g hB hS fun _ _ _ _ _ i b => hD.2 _ (hU i) b
theorem OwnerScopedHistory.toVaultScopedTrace_of_usesDexSet {w : TypedWorld} {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {ownerKey pflKey : Pubkey} {c0 cN : AccountDb} :
    (history : OwnerScopedHistory w ownerKey pflKey c0 cN) → OwnerScopedHistory.UsesDexSet dexSet history →
    VaultScopedTrace w history.toAgaveTrace
  | .refl _, _ => .refl _
  | .step pre st, hU => VaultScopedTrace.step (tr := pre.toAgaveTrace) (h := st.toAgaveStep)
      (OwnerScopedHistory.toVaultScopedTrace_of_usesDexSet hD pre hU.1)
      (OwnerScopedStep.toVaultScopedStep_of_usesDexSet hD st hU.2)
theorem foreign_dex_in_set_cannot_derive_vault (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {otherDex : Pubkey} (hIn : otherDex ∈ dexSet) (hOther : otherDex ≠ w.dexKey)
    (bump : UInt8) :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherDex bump) (pubkeyToBytes w.progId) ≠ pubkeyToBytes w.vaultKey :=
  fun hEq => hOther (w.vaultPdaTargetSeedUnique otherDex bump (hD.2 _ hIn bump) hEq).1
theorem multiDex_step_preserves_world_and_sums (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c c' : AccountDb} {sg : List Pubkey} (step : MultiDexStep w dexSet c c' sg)
    (hInv : w.Inv c) : w.Inv c' ∧ w.Frozen c c' ∧ RulesFrozen w.progId w.dexKey c c' ∧
      (PortfolioSums w.progId c w.dexKey → PortfolioSums w.progId c' w.dexKey) := by
  obtain ⟨_, t⟩ := (step.toVaultScopedStep hD).typed
  exact ⟨(t.facts (TypedComposition.waveHandlers w) hInv).1, (t.facts (TypedComposition.waveHandlers w) hInv).2.1,
    market_rules_frozen_step t hInv, AbstractPortfolioSumsTrace.typedChainStep_preserves_portfolioSums t hInv⟩
theorem multiDex_agaveTrace_from_genesis_inv_and_sums (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    (hist : MultiDexHistory w dexSet c1 cN) :
    w.Inv cN ∧ w.Frozen c1 cN ∧ RulesFrozen w.progId w.dexKey c1 cN ∧ PortfolioSums w.progId cN w.dexKey := by
  have sc := hist.toVaultScopedTrace hD
  have st := (AbstractGenesisReachable.genesis_initDex_establishes_fullInv w genesis step).1
  have pr := TypedComposition.programAgaveTrace_preserves_globalInv w sc st
  exact ⟨pr.1, pr.2, market_rules_frozen_trace w sc st,
    (AbstractPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis step sc).2⟩
theorem multiDex_portfolio_le_vault_from_genesis (w : TypedWorld) {dexSet : List Pubkey}
    (hD : MultiDexSeedDomain w dexSet) {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1) (hist : MultiDexHistory w dexSet c1 cN)
    {key : Pubkey} {a : ChainAcct} (live : PortfolioAt w.progId w.dexKey cN key a) :
    (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat ≤ (cN.acctOrEmpty w.vaultKey).splAmount.toNat :=
  (AbstractMarketSumsTrace.programAgaveTrace_preserves_fullInv w (hist.toVaultScopedTrace hD)
    (AbstractGenesisReachable.genesis_initDex_establishes_fullInv w genesis step)).portfolio_le_vault live
abbrev FlatWithdrawPost (w : TypedWorld) (cN : AccountDb) (pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (vlt dst : ChainAcct) (t : SvmState) (cOut : AccountDb) : Prop :=
  let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
  Core.dispatch ACC_MEM_LO (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
    [ownerKey] (withdrawIx amount) w.progId) = .ok () t ∧
  cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey) [ownerKey] t ∧
  w.Inv cOut ∧ ∃ (f' vlt' dst' : ChainAcct), cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
    cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
    vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount
section FlatWithdraw
variable (w : TypedWorld) {cN : AccountDb} (pflKey ownerKey destKey mintKey' tokKey : Pubkey)
  (d dst mnt vlt : ChainAcct) (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
  (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
    [ownerKey] (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital))
  (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey', w.vaultKey, tokKey].Nodup)
  (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
  (hmnt : cN.accts mintKey' = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
  (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey')
  (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
  (splSz : mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
  (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals) (destSt : byteArrayRead dst.data 108 = 1)
  (destMint : byteArrayReadPubkey dst.data 0 = mintKey') (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
  (destNN : byteArrayReadU32 dst.data 109 = 0)
  (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
  (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
    (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey)
include d mnt hOwnerSign bounds distinct hd hdst hmnt hvlt tokId dexMint splOwn splSz mintInit mintDec destSt destMint
  vaultNN destNN splNoOv pda
theorem multiDexTrace_flat_exit (H : WaveHandlers w) {c0 : AccountDb} (tr : MultiDexTrace w ownerKey c0 cN)
    (h0 : w.Inv c0) (cap0 : Nat) (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump)) :
    cap0 ≤ (pflOf (cN.acctOrEmpty pflKey)).capital.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      w.Frozen c0 cOut ∧ FlatWithdrawPost w cN pflKey ownerKey destKey mintKey' tokKey vlt dst t cOut := by
  obtain ⟨hI, hF, hFl⟩ := multiDexTrace_preserves_inv_and_flat_exit H tr h0
  obtain ⟨_, rfl, hcap, t, cOut, hrun, hOut, -, hI', hF', -, rest⟩ := core_unconditional_flat_withdraw_exists_ix w
    (tr := ProgramAgaveTrace.refl cN) (VaultScopedTrace.refl cN) hI pflKey ownerKey destKey mintKey' tokKey cap0
    (NoOwnerSignTrace.refl cN) (hFl pflKey cap0 flat) positive sums d dst mnt vlt hOwnerSign hSeedDom bounds distinct
    hd hdst hmnt hvlt tokId dexMint splOwn splSz mintInit mintDec destSt destMint vaultNN destNN splNoOv pda
  exact ⟨hcap, t, cOut, hF.trans hF', hrun, hOut, hI', rest⟩
theorem multiDex_core_flat_withdraw_from_genesis {dexSet : List Pubkey} (hD : MultiDexSeedDomain w dexSet)
    {c0 c1 cMid : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    (hist1 : MultiDexHistory w dexSet c1 cMid) (cap0 : Nat)
    (history : OwnerScopedHistory w ownerKey pflKey cMid cN) (hU2 : OwnerScopedHistory.UsesDexSet dexSet history)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cMid pflKey cap0) (positive : 0 < cap0) :
    cap0 ≤ (pflOf (cN.acctOrEmpty pflKey)).capital.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      w.Frozen c1 cOut ∧ RulesFrozen w.progId w.dexKey c1 cOut ∧
      FlatWithdrawPost w cN pflKey ownerKey destKey mintKey' tokKey vlt dst t cOut := by
  obtain ⟨hcap, t, cOut, hrun, hOut, hI, hF, hR, rest⟩ :=
    TypedGenesisFlatExit.core_unconditional_flat_withdraw_from_genesis w genesis step (hist1.toVaultScopedTrace hD)
      pflKey ownerKey destKey mintKey' tokKey cap0 history
      (OwnerScopedHistory.toVaultScopedTrace_of_usesDexSet hD history hU2) flat positive d dst mnt vlt hOwnerSign
      (hD.2 _ hD.1) bounds distinct hd hdst hmnt hvlt tokId dexMint splOwn splSz mintInit mintDec destSt destMint
      vaultNN destNN splNoOv pda
  exact ⟨hcap, t, cOut, hF, hR, hrun, hOut, hI, rest⟩
end FlatWithdraw
def foreignDex : Pubkey := ⟨1, 2, 3, 4⟩
private def foreignBumpCheck (bump : UInt8) : Bool :=
  LeanSVM.Verify.createProgramAddress (pda3SeedsBytes TAG_DEX_VAULT foreignDex bump)
    concreteTypedWorld.progId != concreteTypedWorld.vaultKey
private theorem foreignBumps_checked :
    (List.range 256).all (fun n => foreignBumpCheck (UInt8.ofNat n)) = true := by decide +kernel
def concreteMultiDexWorld : TypedWorld :=
  { concreteTypedWorld with
    vaultSeedDomain := fun seeds => ∃ d ∈ [concreteTypedWorld.dexKey, foreignDex], ∃ bump : UInt8,
      seeds = pda3SeedsBytes TAG_DEX_VAULT d bump
    hVaultInDomain := ⟨_, List.mem_cons_self .., _, rfl⟩
    hVaultUnique := by
      rintro _ ⟨d, hd, bump, rfl⟩ hDer
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact concreteTypedWorld.hVaultUnique _ ⟨bump, rfl⟩ hDer
      · obtain rfl := List.mem_singleton.mp hd'
        have chk := List.all_eq_true.mp foreignBumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt)
        have hKey : LeanSVM.Verify.createProgramAddress (pda3SeedsBytes TAG_DEX_VAULT foreignDex bump)
            concreteTypedWorld.progId = concreteTypedWorld.vaultKey := by
          rw [LeanSVM.Verify.createProgramAddress, ← pdaDerive_eq_createProgramAddressBytes, hDer]
          exact bytesToPubkey_pubkeyToBytes _
        simp [foreignBumpCheck, hKey] at chk }
theorem concreteMultiDexWorld_satisfies_domain : MultiDexSeedDomain concreteMultiDexWorld
    [concreteTypedWorld.dexKey, foreignDex] ∧ foreignDex ≠ concreteMultiDexWorld.dexKey :=
  ⟨⟨List.mem_cons_self .., fun d hd bump => ⟨d, hd, bump, rfl⟩⟩, by decide⟩
end Percolator.Verify.AbstractMultiDexIsolation
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMultiDexIsolation."
