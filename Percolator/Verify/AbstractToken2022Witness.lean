/- Concrete Non-Vacuity Witness for `AbstractToken2022Chain`: Test-92 genesis, alloc, thaw, executed `initPortfolio`. -/
import Percolator.Verify.AbstractToken2022Chain
import Percolator.Verify.TypedGenesisReachable
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractToken2022Witness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.FrameAuto Percolator TypedGenesisReachable
open TypedChainComposition AbstractWorld AbstractCore21Helpers AbstractToken2022Chain Token2022InitFixture
def replaceAccount (c : Chain) (a : ChainAcct) : Chain :=
  { c with accts := fun k => if k = a.key then some a else c.accts k
           keysConsistent := fun k a' f => by
             by_cases eq : k = a.key
             · exact (eq.trans (congrArg ChainAcct.key (Option.some.inj (by simpa [eq] using f)))).symm
             · exact c.keysConsistent k a' (by simpa [eq] using f) }
@[irreducible] def thawAccount (a : ChainAcct) : ChainAcct :=
  { a with data := ⟨Array.ofFn fun j : Fin 165 => if j.val = 108 then 1 else byteArrayRead a.data j.val⟩ }
private theorem thaw_fields (a : ChainAcct) :
    (thawAccount a).data.size = 165 ∧ (thawAccount a).splState = 1 ∧ (thawAccount a).splMint = a.splMint ∧
    (thawAccount a).splOwner = a.splOwner ∧ (thawAccount a).splDelegateOpt = a.splDelegateOpt ∧
    (thawAccount a).splDelegate = a.splDelegate ∧ (thawAccount a).splAmount = a.splAmount := by
  simp (config := {decide := true}) only [thawAccount, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splDelegate, ChainAcct.splAmount, byteArrayReadPubkey, byteArrayReadU64,
    byteArrayReadU32, byteArrayRead, ByteArray.size, ByteArray.getElem_eq_getElem_data, Array.size_ofFn,
    Array.getElem_ofFn, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, dite_true, and_self]
private theorem replace_runtime {w : TypedWorld} {c : Chain} {ext : Pubkey} (a : ChainAcct)
    (oldOwn : ∀ old, c.accts a.key = some old → old.owner = ext)
    (newOwn : a.owner = ext ∨ ∀ i, i < a.data.size → byteArrayRead a.data i = 0) (notSpl : ext ≠ splTokenProgId) :
    AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c (replaceAccount c a) :=
  ⟨Nat.le_refl _, fun k old found foreign => by
    by_cases eq : k = a.key
    · exact (foreign (oldOwn old (eq ▸ found))).elim
    · exact ⟨old.lamports, Nat.le_refl _, by simp only [replaceAccount, eq, ↓reduceIte, found]⟩,
   fun _ k _ diff initial found owner i bound => by
    by_cases eq : k = a.key
    · simp only [replaceAccount, eq, ↓reduceIte] at found
      obtain rfl := Option.some.inj found
      exact newOwn.elim (fun own => (diff (owner.symm.trans own)).elim) (fun z => z i bound)
    · simp only [replaceAccount, eq, ↓reduceIte] at found
      rcases initial with m | ⟨_, b, n⟩
      · cases m.symm.trans found
      · exact (n (Option.some.inj (b.symm.trans found) ▸ owner)).elim, fun h => (notSpl h).elim⟩
@[irreducible] def resultState (result : SvmStep Unit) (fallback : SvmState) : SvmState :=
  match result with | .ok _ t => t | .err _ _ => fallback
private theorem result_state_run {result : SvmStep Unit} {fallback : SvmState} (s : ∃ t, result = .ok () t) :
    result = .ok () (resultState result fallback) :=
  let ⟨_, r⟩ := s
  r.trans (by unfold resultState
              rw [r])
def genesisPost : SvmState := resultState (Core.SimpleOps.handleInitDex ACC_MEM_LO initial) initial
def genesis : Chain := commitTx chain metas [payerKey] genesisPost
def portfolioKey : Pubkey := ⟨99, 0, 0, 0⟩
def freezeKey : Pubkey := ⟨44, 0, 0, 0⟩
def portfolioAccount : ChainAcct :=
  { key := portfolioKey, owner := concreteTypedWorld.progId, lamports := 0,
    data := ⟨Array.replicate portfolioLayout.totalSize.toNat 0⟩ }
def prepared : Chain := replaceAccount genesis portfolioAccount
def thawed : Chain := replaceAccount prepared
  {thawAccount (prepared.acctOrEmpty concreteTypedWorld.vaultKey) with key := concreteTypedWorld.vaultKey}
def portfolioMetas : List TxAccMeta := [⟨concreteTypedWorld.dexKey, false⟩, ⟨portfolioKey, true⟩, ⟨freezeKey, false⟩]
def portfolioInstruction : ByteArray := ⟨#[5]⟩
private theorem dispatch_op {c metas signers ix p hCpi} (op : UInt8) (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = op) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      route op ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hByte
  rw [dispatch_eq_route (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    ((congrArg (1 ≤ ·) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) bounds.2.2))).mpr nonempty)]
  exact congrArg (route · ACC_MEM_LO _) hByte
theorem genesis_step : Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey genesis :=
  .committed ⟨rfl, rfl, rfl, rfl⟩ Token2022FixtureGenesis.bounds Token2022FixtureGenesis.signerPolicy
    (List.mem_singleton_self _) (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) (by decide) (by decide)
    ((dispatch_op IxOp.initDex test92_bounds (by decide) (by decide)).trans
      (@result_state_run _ initial test92_handleInitDex_exists))
theorem genesis_inv : TypedToken2022GlobalInvAt concreteTypedWorld.progId concreteTypedWorld.vaultKey
    genesis concreteTypedWorld.dexKey := (genesis_initDex_token2022_establishes_globalInv concreteTypedWorld
  Token2022FixtureGenesis.test92_clean_token2022_genesis genesis_step).1
private theorem genesis_fixture : FixturePost genesisPost :=
  let ⟨_, r, p⟩ := test92_handleInitDex_committed_exists
  by unfold genesisPost resultState
     exact r ▸ p
private theorem cpiFree_pre {α} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas sg ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas sg ix p hCpi) = .ok a (serializeTxWithCpi c metas sg ix p hCpi)) :
    m (serializeTx c metas sg ix p) = .ok a (serializeTx c metas sg ix p) := hf defaultCpiHandler _ _ _ h
private theorem initDex_slot1_owner {c metas signers ix pid hCpi post} (hB : AgaveTxBounds c metas signers ix)
    (hPolA : CpiPolicyAgave pid hCpi) (hPolT : CpiPolicyAgaveToken2022 pid hCpi) (hNe : pid ≠ splToken2022ProgId)
    (hRun : Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post)
    {k : Pubkey} {a : ChainAcct} (hLt : 1 < metas.length) (hk : metas[1].key = k)
    (hW : metaIsWritable metas k = true) (ha : (commitTx c metas signers post).accts k = some a) :
    a.owner = (c.acctOrEmpty k).owner := by
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, _, hM4, _, hMt⟩ := TypedSimpleSpecs.initDex_effect hB hPolA
    (Or.inr ⟨hNe, TypedToken2022Guard.token2022NoOwnerEscalation_of_policy hPolT⟩)
    (cpiFree_pre (TypedSimpleWire.cpiFree_unpack_initDex _)) hRun
  have hOwn := commitTx_slot_owner c metas signers post (j := 1) hLt hk (b.tx.hNonDup 1 (b.allNonDup 1)) hW ha
  have hO1 : WithinSlot b.tx 1 (AccountView.ownerPtr (b.tx.slotPtr 1)) 32 :=
    slot_subspan (b.allNonDup 1) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have hV3 : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (b.allNonDup 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have hD0 : WithinSlot b.tx 0 b.dexData Dex.size :=
    slot_subspan (b.allNonDup 0) (by simp [slotSize, ABI.accDataOffset, ABI.maxPermittedDataIncrease, Dex.size])
  have hEq := (hM4.trans hMt).readPubkey_disjoint (slot_spanValid hO1 (b.allNonDup 1)) fun x hx hW' => by
    rcases hW' with (hL | hV) | hD
    · have hS1 := (slot_spanValid (slot_subspan (b.allNonDup 1) (off := 0) (w := 88)
        (by simp [slotSize, ABI.maxPermittedDataIncrease])) (b.allNonDup 1)).2
      simp only [inSpan, AccountView.ownerPtr, ABI.accOwnerOffset, ABI.accLamportsOffset,
        UInt64.add_zero, UInt64.toNat_add, UInt64.reduceToNat] at hx hL hS1
      omega
    · exact not_inSpan_of_spansDisjoint (slots_disjoint hO1 hV3 (by decide) (b.allNonDup 1) (b.allNonDup 3)) hV hx
    · exact not_inSpan_of_spansDisjoint (slots_disjoint hO1 hD0 (by decide) (b.allNonDup 1) (b.allNonDup 0)) hD hx
  have hKey : b.tx.key ⟨1, by decide⟩ = k := by
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta, List.getD_eq_getElem?_getD, hLt] using hk
  exact hOwn.trans (hEq.trans ((ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (b.allNonDup 1)).owner.trans
    (by rw [TxSlotBundle.acct, hKey])))
theorem genesis_tierA_inv : Token2022TierAInv concreteTypedWorld.progId concreteTypedWorld.dexKey
    mintKey concreteTypedWorld.vaultKey genesis := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, _, _⟩ := genesis_inv
  have hQ : (dexOf dA).quoteMint = mintKey :=
    hMint.symm.trans (acctOrEmpty_eq_of_lookup hV ▸ genesis_fixture.2.2.2.2.2.2.2.2.1)
  have r0 := absRel2022_abstractOf2022 concreteTypedWorld.progId genesis
  have hNoOther : ∀ k a, genesis.accts k = some a → a.owner = concreteTypedWorld.progId →
      k = concreteTypedWorld.dexKey := fun k a ha hOwnA => by
    by_cases hk : k = concreteTypedWorld.dexKey
    · exact hk
    · by_cases hv : k = concreteTypedWorld.vaultKey
      · exact absurd ((Option.some.inj (hV.symm.trans (hv ▸ ha)) ▸ hOwnA).symm.trans
          ((isCollateralTokenFor_2022_iff vA).mp hVi).1) (by decide)
      · by_cases hp : k = payerKey
        · exact absurd ((initDex_slot1_owner test92_bounds (token2022CpiHandler_satisfies_cpiPolicyAgave _)
            (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) (by decide)
            (@result_state_run _ initial test92_handleInitDex_exists) (by decide) rfl (by decide)
            (hp ▸ ha)).symm.trans hOwnA) (by decide)
        · rw [genesis, commitTx_readOnly_eq _ _ _ _
            (by simp [metaIsWritable, metas, Ne.symm hk, Ne.symm hv, Ne.symm hp])] at ha
          obtain rfl := Option.some.inj ha
          change (if k == concreteTypedWorld.dexKey then concreteTypedWorld.progId
            else if k == mintKey then splToken2022ProgId else systemProgId) = concreteTypedWorld.progId at hOwnA
          simp only [beq_iff_eq, hk, ↓reduceIte] at hOwnA
          split at hOwnA
          all_goals exact absurd hOwnA (by decide)
  exact ⟨⟨fun k d hd => hNoOther k _ (r0.dexRel k d |>.mp hd).choose_spec.1 (r0.dexRel k d |>.mp hd).choose_spec.2.1.1,
    ⟨dexOf dA, vA.splAmount.toNat, (r0.dexRel _ _).mpr ⟨dA, hD, hDl, rfl⟩, hBk,
      hVk.symm ▸ (r0.t22Rel _ _).mpr ⟨vA, hV, hVi, rfl⟩, hBack, hQ, hVk⟩, fun k m hm => by
      obtain ⟨a, ha, hIs, _⟩ := (r0.mktRel k m).mp hm
      obtain rfl := hNoOther k a ha hIs.1
      exact absurd ((Option.some.inj (ha.symm.trans hD) ▸ hIs.2.1).symm.trans hDl.2.1) (by decide)⟩,
    ⟨vA, hV, hVi, hMint.trans hQ, hOwn, hDel⟩⟩
private theorem replace_other (c : Chain) (a : ChainAcct) (k : Pubkey) (diff : k ≠ a.key) :
    (replaceAccount c a).acctOrEmpty k = c.acctOrEmpty k := by simp [replaceAccount, Chain.acctOrEmpty, diff]
private theorem prepared_vault : prepared.acctOrEmpty concreteTypedWorld.vaultKey =
    genesis.acctOrEmpty concreteTypedWorld.vaultKey := replace_other genesis portfolioAccount _ (by decide)
theorem preparation_runtime : AgaveExternalIxStep systemProgId concreteTypedWorld.isOffCurve
    (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners genesis prepared :=
  replace_runtime _ (fun _ h => (acctOrEmpty_eq_of_lookup h).symm ▸ by decide +kernel) (Or.inr fun i bound => by
    simp only [portfolioAccount, ByteArray.size, Array.size_replicate] at bound
    simp only [portfolioAccount, byteArrayRead, ByteArray.size, Array.size_replicate, bound, dite_true,
      ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]) (by decide)
def thaw_scope : Token2022ExternalScope concreteTypedWorld prepared thawed := by
  obtain ⟨_, _, _, _, _, _, owner, _, mint, _, _, _, _, _⟩ := genesis_fixture
  have vOwn : (prepared.acctOrEmpty concreteTypedWorld.vaultKey).owner = splToken2022ProgId := prepared_vault ▸ owner
  have vMint : (prepared.acctOrEmpty concreteTypedWorld.vaultKey).splMint = mintKey := prepared_vault ▸ mint
  refine ⟨replace_runtime _ (fun _ h => (congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup h)).symm.trans vOwn)
      (Or.inl (by simp [thawAccount, vOwn])) (by decide), [freezeKey], fun key mem proh =>
    (List.mem_singleton.mp mem ▸ proh).elim (fun ⟨_, s⟩ => (by decide : freezeKey ≠ concreteTypedWorld.vaultKey) s)
      (fun ⟨_, n⟩ => n (by decide : freezeKey ≠ concreteTypedWorld.vaultKey)), mintKey,
    fun _ h _ => (congrArg ChainAcct.splMint (acctOrEmpty_eq_of_lookup h)).symm.trans vMint,
    by unfold supportedMint
       decide +kernel, mintPermanentDelegate prepared mintKey, rfl, false, rfl,
    fun _ _ _ _ _ _ => by decide +kernel, fun a found init => ?_, fun a found => by
      simp only [(congrArg ChainAcct.splMint (acctOrEmpty_eq_of_lookup found)).symm.trans vMint, thawed, replaceAccount,
        Chain.acctOrEmpty, (by decide : mintKey ≠ concreteTypedWorld.vaultKey), ↓reduceIte, and_self]⟩
  rw [show thawed.accts concreteTypedWorld.vaultKey = some {thawAccount a with key := concreteTypedWorld.vaultKey} by
    simp only [thawed, replaceAccount, acctOrEmpty_eq_of_lookup found, ↓reduceIte]]
  obtain ⟨sz, st, mt, ow, dl, dg, am⟩ := thaw_fields a
  exact Or.inl ⟨_, rfl, ⟨by simp [thawAccount, init.1], sz, Or.inl st⟩, mt, ow, dl, dg,
    Nat.le_of_eq (congrArg UInt64.toNat am).symm⟩
private theorem thawed_dex : thawed.acctOrEmpty concreteTypedWorld.dexKey =
    genesis.acctOrEmpty concreteTypedWorld.dexKey :=
  (replace_other prepared _ _ (by decide)).trans (replace_other genesis _ _ (by decide))
private theorem thawed_portfolio : thawed.acctOrEmpty portfolioKey = portfolioAccount :=
  (replace_other prepared _ _ (by decide)).trans
    (by simp [prepared, replaceAccount, Chain.acctOrEmpty, portfolioAccount])
private theorem portfolio_bounds : AgaveTxBounds thawed portfolioMetas [freezeKey] portfolioInstruction := by
  have sz0 : (thawed.acctOrEmpty concreteTypedWorld.dexKey).data.size = 136 := by
    obtain ⟨_, _, found, typed, _⟩ := genesis_inv
    exact (congrArg (fun a => a.data.size) (thawed_dex.trans (acctOrEmpty_eq_of_lookup found))).trans typed.2.1
  have sz1 : (thawed.acctOrEmpty portfolioKey).data.size = 976 := by
    simp only [thawed_portfolio, portfolioAccount, ByteArray.size, Array.size_replicate, portfolioLayout_totalSize]
    decide
  have sz2 : (thawed.acctOrEmpty freezeKey).data.size = 0 := by
    rw [thawed, replace_other _ _ _ (by decide), prepared, replace_other _ _ _ (by decide),
      genesis, Chain.acctOrEmpty, commitTx_not_writable_eq _ _ _ _ (by decide)]
    decide
  refine ⟨by decide, fun m hm => ?_, by
    simp only [txAccSpecs, txAccSpecsAux, portfolioMetas, findKeyIdx, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, beq_iff_eq, totalAccsBytes, sz0, sz1, sz2]
    decide⟩
  rcases (by simpa [portfolioMetas] using hm : m = _ ∨ m = _ ∨ m = _) with rfl | rfl | rfl
  all_goals simp only [sz0, sz1, sz2]
  all_goals decide
private theorem initPortfolio_exists {c metas signers ix pid hCpi} (b : TxSlotBundle c metas signers ix pid 3)
    (nd : ∀ i, b.nonDup i = true) (dex : IsDexAcct pid (b.acct 0)) (owner : (b.acct 1).owner = pid)
    (size : (b.acct 1).data.size = PflOff.size.toNat) (magic : byteArrayReadU32 (b.acct 1).data 0 = 0)
    (writable : metaIsWritable metas (b.key 1) = true) (signer : b.key 2 ∈ signers) :
    ∃ t, Core.SimpleOps.handleInitPortfolio ACC_MEM_LO (b.sPreCpi hCpi) = .ok () t := by
  let s := b.sPreCpi hCpi
  have facts (i : Fin 3) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  have parse : Input.parse3 ACC_MEM_LO s =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) s :=
    (b.validInputWithCpi hCpi).parse3_valid (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen)
  have ownRun (i : Fin 3) (len : UInt64) (own : (b.acct i).owner = pid) (sz : (b.acct i).data.size = len.toNat) :
      checkOwned (b.slotPtr i.val) b.progIdPtr len s = .ok () s :=
    (TxForward.fwd_checkOwned _ _ _ s
      (by simp only [s, b.sPreCpi_readPubkey hCpi]
          exact (facts i).owner.trans (own.trans b.lift_progId.symm))
      (by simp only [s, b.sPreCpi_readU64 hCpi, (facts i).dataLen, sz, UInt64.ofNat_toNat])).run
  have magicRun (i : Fin 3) (sz : 4 ≤ (b.acct i).data.size) (val : UInt32)
      (hm : byteArrayReadU32 (b.acct i).data 0 = val) (err : UInt64) :
      checkMagic (b.slotPtr i.val) val err s = .ok () s :=
    (TxForward.fwd_checkMagic _ _ _ s (by
      show s.readU32 (AccountView.dataPtr (b.slotPtr i.val)) = val
      simp only [s, b.sPreCpi_readU32 hCpi]
      exact (by simpa only [UInt64.add_zero, UInt64.toNat_zero, Fin.eta] using (facts i).readU32 0 sz :
        b.sPre.readU32 (AccountView.dataPtr (b.slotPtr i.val)) = byteArrayReadU32 (b.acct i).data 0).trans hm)).run
  obtain ⟨⟨⟩, t0, zero, _⟩ := (ExecAuto.exec_zeroWords (b.dataPtr 1) 0 (PflOff.size >>> 3) s (by
    have fit := (facts 1).fits
    change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at fit
    have ptr : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have count : (PflOff.size >>> 3).toNat * 8 = PflOff.size.toNat := by decide
    simp only [UInt64.toNat_zero]
    omega)).toExecOk
  have unpack : Percolator.TypedAccounts.Lifecycle.InitPortfolioAccs.unpack ACC_MEM_LO s =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
    have dup (j : Nat) (hj : j < 3) := (AccountView.requireNonDup_ok_iff (b.slotPtr j) PErr.aliasedAccounts s s).mpr
      ⟨(facts ⟨j, hj⟩).marker, rfl⟩
    have sgn : checkSigner (b.slotPtr 2) Err.missingRequiredSignature s = .ok () s :=
      (requireSigner_ok_iff ..).mpr ⟨(facts 2).signer.mpr signer, rfl⟩
    simp only [Percolator.TypedAccounts.Lifecycle.InitPortfolioAccs.unpack, unpack3, Input.parseStrict3,
      Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, parse, dup, Nat.reduceLT, sgn]
  exact ⟨_, by
    unfold Core.SimpleOps.handleInitPortfolio
    exact (bind_ok_iff ..).mpr ⟨_, s, unpack, (bind_ok_iff ..).mpr ⟨(), s,
      (bind_ok_iff ..).mpr ⟨(), s, ownRun 0 Dex.size dex.1 dex.2.1,
        magicRun 0 (dex.2.1 ▸ by decide) MAGIC_DEX dex.2.2 PErr.invalidMagic⟩,
      (bind_ok_iff ..).mpr ⟨(), s,
        (bind_ok_iff ..).mpr ⟨(), s, (requireWritable_ok_iff ..).mpr ⟨(facts 1).writable.mpr writable, rfl⟩,
          (bind_ok_iff ..).mpr ⟨(), s, ownRun 1 PflOff.size owner size,
            magicRun 1 (size ▸ by decide) 0 magic Err.accountAlreadyInitialized⟩⟩,
        (bind_ok_iff ..).mpr ⟨(), t0, zero, (bind_ok_iff ..).mpr ⟨(), _, rfl,
          (bind_ok_iff ..).mpr ⟨(), _, rfl, rfl⟩⟩⟩⟩⟩⟩⟩
def portfolioResult : SvmStep Unit := Core.dispatch ACC_MEM_LO (serializeTxWithCpi thawed portfolioMetas [freezeKey]
  portfolioInstruction concreteTypedWorld.progId token2022CpiHandler)
def portfolioPost : SvmState := resultState portfolioResult initial
private theorem portfolio_executes : portfolioResult = .ok () portfolioPost := by
  let b : TxSlotBundle thawed portfolioMetas [freezeKey] portfolioInstruction concreteTypedWorld.progId 3 :=
    { hB := portfolio_bounds, hLen := by decide, hNonDup := fun ⟨i, hi⟩ _ => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        all_goals exact of_decide_eq_true rfl }
  have typed : IsDexAcct concreteTypedWorld.progId (b.acct 0) := by
    change IsDexAcct concreteTypedWorld.progId (thawed.acctOrEmpty concreteTypedWorld.dexKey)
    obtain ⟨_, _, found, typed, _⟩ := genesis_inv
    exact (thawed_dex.trans (acctOrEmpty_eq_of_lookup found)).symm ▸ typed
  have pf : b.acct 1 = portfolioAccount := thawed_portfolio
  obtain ⟨t, run⟩ := initPortfolio_exists (hCpi := token2022CpiHandler) b (fun _ => rfl) typed (pf ▸ rfl)
    (pf ▸ by simp [portfolioAccount, ByteArray.size, Array.size_replicate, portfolioLayout_totalSize])
    (pf ▸ by decide +kernel) (by decide) (by decide)
  exact @result_state_run portfolioResult initial
    ⟨t, (dispatch_op IxOp.initPortfolio portfolio_bounds (by decide) (by decide)).trans run⟩
/-- Concrete non-vacuity: real Test-92 genesis, System allocation, authorized thaw, and executed Core. -/
theorem test92_genesis_thaw_core_witness :
    ∃ cN, cN = commitTx thawed portfolioMetas [freezeKey] portfolioPost ∧
      Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey genesis ∧
      CompiledToken2022Step concreteTypedWorld genesis prepared ∧
      CompiledToken2022Step concreteTypedWorld prepared thawed ∧
      CompiledToken2022Step concreteTypedWorld thawed cN ∧
      AbstractTrace (CompiledToken2022Step concreteTypedWorld) genesis cN ∧
      (prepared.acctOrEmpty concreteTypedWorld.vaultKey).splState = 2 ∧
      (thawed.acctOrEmpty concreteTypedWorld.vaultKey).splState = 1 ∧
      Core.dispatch ACC_MEM_LO (serializeTxWithCpi thawed portfolioMetas [freezeKey] portfolioInstruction
        concreteTypedWorld.progId token2022CpiHandler) = .ok () portfolioPost ∧
      Token2022TierAInv concreteTypedWorld.progId concreteTypedWorld.dexKey mintKey concreteTypedWorld.vaultKey cN := by
  have allocStep : CompiledToken2022Step concreteTypedWorld genesis prepared :=
    .foreign systemProgId (by decide) (by decide) preparation_runtime
  have thawStep : CompiledToken2022Step concreteTypedWorld prepared thawed := .external thaw_scope
  have coreStep : CompiledToken2022Step concreteTypedWorld thawed
      (commitTx thawed portfolioMetas [freezeKey] portfolioPost) :=
    .corePfl .initPortfolio (Or.inl rfl) portfolioMetas [freezeKey] portfolioInstruction token2022CpiHandler
      portfolioPost portfolio_bounds (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) (fun k mis => by
        by_cases same : k = portfolioKey
        · cases (same ▸ mis).symm.trans (by simp [thawed, prepared, replaceAccount, portfolioAccount,
            show portfolioKey ≠ concreteTypedWorld.vaultKey by decide] : thawed.accts _ = some portfolioAccount)
        · simp [metaIsWritable, portfolioMetas, Ne.symm same]) portfolio_executes
      ((dispatch_op IxOp.initPortfolio portfolio_bounds (by decide) (by decide)).symm.trans portfolio_executes)
  have tr := AbstractTrace.step (.step (.step (.refl _) allocStep) thawStep) coreStep
  exact ⟨_, rfl, genesis_step, allocStep, thawStep, coreStep, tr,
    prepared_vault ▸ genesis_fixture.2.2.2.2.2.2.2.2.2.2.2.2.2,
    by simpa only [thawed, replaceAccount, Chain.acctOrEmpty, ↓reduceIte, ChainAcct.splState] using
      (thaw_fields (prepared.acctOrEmpty concreteTypedWorld.vaultKey)).2.1,
    portfolio_executes, compiled_token2022_trace_tierA concreteTypedWorld mintKey genesis_tierA_inv tr⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Witness."
end Percolator.Verify.AbstractToken2022Witness
