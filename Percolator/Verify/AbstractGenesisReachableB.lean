import Percolator.Verify.AbstractGenesisReachableA
namespace Percolator.Verify.AbstractGenesisReachable
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.SplTokenSpecs
/-- Successful canonical initialization exposes the complete base image, including a frozen default. -/
private theorem token2022_initializeAccount3_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (hop : mem inv.dataPtr = 18)
    (hok : token2022CpiHandler mem inv = (0, mem')) : Init22Post mem inv mem' := by
  have hb := (isToken2022InvB_iff ..).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
    hop, beq_self_eq_true, Token2022Cpi.finish] at hok
  repeat' split at hok
  all_goals try cases hok
  rename_i acc mint hi hc _ state hs safe
  exact ⟨acc, mint, state, hi, hc, Token2022Cpi.initialState_valid hs, hs, rfl,
    Token2022Cpi.init_layout safe, fun x hx => Token2022Cpi.applyPatches_frame _ _ _ fun p hp => by
      simp only [Token2022Cpi.initPatches, List.mem_singleton] at hp
      subst p
      exact hx, Token2022Cpi.patches_metadata safe⟩
private theorem readPubkey_eq_of_32bytes {s1 s2 : SvmState} {p q : Ptr}
    (h : ∀ i < 32, s1.mem (p + UInt64.ofNat i) = s2.mem (q + UInt64.ofNat i)) :
    readPubkey s1 p = readPubkey s2 q := by
  have hGo : ∀ (n k : Nat), k + n ≤ 32 →
      memReadBytes s1.mem (p + UInt64.ofNat k) n = memReadBytes s2.mem (q + UInt64.ofNat k) n := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro k hk
      unfold memReadBytes
      rw [h k (by omega), UInt64.add_assoc, UInt64.add_assoc,
        show UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) from (UInt64.ofNat_add k 1).symm]
      exact congrArg _ (ih (k + 1) (by omega))
  have hEq := hGo 32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes] at hEq
  exact pubkeyToBytes_injective hEq
theorem init22_readback {progId hCpi tokProg acc mint s0 s1}
    (hp : CpiPolicyAgaveToken2022 progId hCpi)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint (AccountView.keyPtr acc) s0 = .ok () s1)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat)
    (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splToken2022ProgId) (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hAccNW : acc.toNat + 253 < 2 ^ 64) (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 ≤ 2 ^ 64) :
    accOwner s1 acc = splToken2022ProgId ∧ s1.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    splMint s1 acc = accKey s0 mint ∧ splOwner s1 acc = accKey s0 acc ∧
    splBalance s1 acc = 0 ∧ (splState s1 acc = 1 ∨ splState s1 acc = 2) ∧
    s1.readU32 (AccountView.dataPtr acc + 72) = 0 ∧
    s1.readU32 (AccountView.dataPtr acc + 129) = 0 ∧
    MemStackOr s0 s1 (fun x => inSpanNat (AccountView.dataPtr acc) 165 x) := by
  obtain ⟨b, sD1, sPre, pm, hb, sD1eq, hdrEq, op18, dataCopy, hProg, -, -, hDataP, -, -, hInfos, hCall, postMem⟩ :=
    Kit.init3_prelude hOk hHand hSpLo hSpHi hTokLo hTokNW hAccLo hAccNW hMintLo hMintNW
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges
  obtain ⟨hKey, data, owner⟩ : _ ∧ _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := acc) (by omega),
    dataPtr_toNat_of_lt (a := acc) (by omega), ownerPtr_toNat_of_lt (a := acc) (by omega)⟩
  have c : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (32 : UInt64).toNat = 32 ∧ (4 : UInt64).toNat = 4 ∧
      (165 : UInt64).toNat = 165 ∧ (8 : UInt64).toNat = 8 := ⟨by decide, rfl, rfl, rfl, rfl⟩
  have spl : isToken2022Inv sPre.mem inv :=
    (isProgInv_iff_readPubkey splToken2022ProgId sPre inv).mpr (hProg.trans hTokId)
  obtain ⟨ai, mi, state, infos, checks, validState, _, _, image, outside, _⟩ :=
    token2022_initializeAccount3_effect spl (hDataP ▸ op18) (cpiPolicyAgaveToken2022_agree hp _ _ _ spl hCall)
  cases hInfos.symm.trans infos
  simp only [Token2022Cpi.initChecks, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨-, wr⟩, own⟩, len⟩, -⟩, -⟩ := checks
  have memIn (k : Nat) (hk : k < 165) :
      s1.mem (acc.dataPtr + UInt64.ofNat k) =
        Token2022Cpi.initByte sPre.mem inv (expectedCpiInfo sD1 (b + 72 + 56) mint) state k := by
    have hx : (acc.dataPtr + UInt64.ofNat k) - acc.dataPtr < 165 := by
      rw [UInt64.add_comm acc.dataPtr, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega)]
      exact hk
    rw [postMem _, cpiAddrWritable_mono_mode _ _ _ _ _
      (cpiAddrWritable_of_owned_data sPre.mem pm inv _ _ (hInfos ▸ List.mem_cons_self ..)
        (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 _ wr) own
        (len ▸ (by decide : (165 : UInt64).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64))
        (len ▸ (by decide : (165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN)) (len ▸ hx))]
    exact image k hk
  have memOut (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat)
      (hout : ¬ inSpanNat acc.dataPtr 165 x) : s1.mem x = s0.mem x :=
    (postMem x).trans ((ite_eq_right_iff.mpr fun _ => outside x hout).trans (hdrEq x hx))
  have lenPtr : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := ptr_add 80 80 (by omega)
  have keyBound := keyPtr_toNat_of_lt (a := mint) (by omega)
  change inv.dataPtr = b + 184 at hDataP
  have zero (off width : Nat) (h : 64 ≤ off ∧ off + width ≤ 165 ∧
      (off + width ≤ 108 ∨ 108 < off)) : (acc.dataPtr + UInt64.ofNat off).toNat + width ≤ 2 ^ 64 ∧
      memEqRange s1.mem (fun _ => 0) (acc.dataPtr + UInt64.ofNat off) (UInt64.ofNat width) := by
    have offNat : (acc.dataPtr + UInt64.ofNat off).toNat = acc.dataPtr.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    refine ⟨by omega, fun x hx => ?_⟩
    simp only [inSpan, offNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : width < 2 ^ 64)] at hx
    let k := x.toNat - acc.dataPtr.toNat
    have hk : k < 165 := by omega
    have xEq : x = acc.dataPtr + UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [xEq, memIn k hk]
    simp only [Token2022Cpi.initByte, show ¬ k < 32 by omega, show ¬ k < 64 by omega,
      show k ≠ 108 by omega, ↓reduceIte]
  have stateByte : splState s1 acc = state := (memIn 108 (by decide)).trans (by simp [Token2022Cpi.initByte])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (readPubkey_eq_of_memEqRange (s2 := sPre) (by omega) fun x hx => by
      unfold inSpan at hx
      exact (memOut x (by omega) (by
        unfold inSpanNat
        omega)).trans (hdrEq x (by omega)).symm).trans
      (((memEq32_iff_readPubkey sPre _ _).mp own).trans (hProg.trans hTokId))
  · exact (readU64_eq_of_memEqRange (s2 := sD1) (by omega) fun x hx => by
      unfold inSpan at hx
      exact (memOut x (by omega) (by
        unfold inSpanNat
        omega)).trans (sD1eq x (by omega)).symm).trans len
  · unfold splMint SPL_TOKEN_MINT_OFF
    rw [u64_add_0]
    exact (readPubkey_eq_of_32bytes (s2 := sPre) (q := mint.keyPtr) fun k hk => by
      rw [memIn k (by omega)]
      simp only [Token2022Cpi.initByte, hk, ↓reduceIte, expectedCpiInfo]).trans
      (pk_eq_abv _ (by omega) (by omega) fun x hx => hdrEq x (by omega))
  · unfold splOwner SPL_TOKEN_OWNER_OFF
    exact (readPubkey_eq_of_32bytes (s2 := sPre) (q := b + 184 + 1) fun k hk => by
      rw [u64_add_assoc, show 32 + UInt64.ofNat k = UInt64.ofNat (32 + k) from (UInt64.ofNat_add 32 k).symm,
        memIn (32 + k) (by omega)]
      simp only [Token2022Cpi.initByte, show ¬ 32 + k < 32 by omega,
        show 32 + k < 64 by omega, ↓reduceIte, Nat.add_sub_cancel_left, hDataP]).trans dataCopy
  · exact ((zero 64 8 (by omega)).elim (readU64_eq_of_memEqRange (s2 := { mem := fun _ => 0 }))).trans
      (by simp [SvmState.readU64, SvmState.readU32])
  · exact validState.imp stateByte.trans stateByte.trans
  · exact ((zero 72 4 (by omega)).elim (readU32_eq_of_memEqRange (s2 := { mem := fun _ => 0 }))).trans
      (by simp [SvmState.readU32])
  · exact ((zero 129 4 (by omega)).elim (readU32_eq_of_memEqRange (s2 := { mem := fun _ => 0 }))).trans
      (by simp [SvmState.readU32])
  · intro x hx
    apply memOut x
    · unfold stackOrRegion at hx
      omega
    · exact fun hin => hx (Or.inr hin)
/-- Clean Token-2022 genesis. Successful InitDex checks the full KYC-safe mint layout,
    accepting both base-82 and supported TLV mints. -/
structure CleanToken2022Genesis (w : TypedWorld) (c : Chain) (mintKey payer : Pubkey) : Prop where
  dex : ∃ a, c.accts w.dexKey = some a ∧ a.owner = w.progId ∧ a.data = ByteArray.mk (Array.replicate Dex.size.toNat 0)
  vault : (c.acctOrEmpty w.vaultKey).owner = systemProgId ∧ (c.acctOrEmpty w.vaultKey).data.size = 0
  vaultAddress : tryFindPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes w.dexKey) (pubkeyToBytes w.progId) =
    some (pubkeyToBytes w.vaultKey, w.vaultBump)
  mint : ∃ a, c.accts mintKey = some a ∧ a.owner = splToken2022ProgId ∧ 82 ≤ a.data.size ∧ byteArrayRead a.data 45 = 1
  mintPolicy :
    let metas : List TxAccMeta := [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩]
    let s := serializeTx c metas [] ByteArray.empty Pubkey.zero
    let specs := txAccSpecs c metas []
    (match Token2022.requireCollateralMint (ACC_MEM_LO + 8) (accPtr ACC_MEM_LO specs 1)
        (byteArrayRead (c.acctOrEmpty mintKey).data 44) true 1 1 1 1 s with
      | .ok _ _ => true
      | .err _ _ => false) = true
  payerFunds : (2_039_280 : UInt64) ≤ (c.acctOrEmpty payer).lamports
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a
/-- InitDex executed with the canonical mixed-token CPI policy. -/
inductive Token2022InitDexStep (w : TypedWorld) (c : Chain) (signers : List Pubkey)
    (mintKey payer : Pubkey) : Chain → Prop where
  | committed {metas : List TxAccMeta} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (keys : InitDexKeys w metas mintKey payer) (bounds : AgaveTxBounds c metas signers ix)
      (signerPolicy : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (payerSigned : payer ∈ signers) (cpiPolicy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022InitDexStep w c signers mintKey payer (commitTx c metas signers post)
theorem Token2022InitDexStep.toInitDexStep {w : TypedWorld} {c c' : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (step : Token2022InitDexStep w c signers mintKey payer c') :
    InitDexStep w c signers mintKey payer c' := by
  cases step with
  | committed keys bounds signers payer policy nonempty opcode run =>
    exact .committed keys bounds signers payer policy.toAgave nonempty opcode run
namespace Token2022FixtureGenesis
open Percolator.Verify.Token2022InitFixture
theorem bounds : AgaveTxBounds chain metas [payerKey] instruction :=
  test92_bounds
theorem signerPolicy : ExtendedSignerOk concreteTypedWorld.isOffCurve
    concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas [payerKey] := by
  intro key member
  cases List.mem_singleton.mp member
  refine Or.inl ⟨(by decide +kernel : payerKey ≠ concreteTypedWorld.vaultKey), ?_⟩
  change ¬ ConcreteIsOffCurvePda payerKey
  unfold ConcreteIsOffCurvePda
  decide +kernel
/-- The same constructive 275-byte witness also satisfies the stronger mixed-token genesis relation. -/
theorem test92_token2022_genesis_step_exists :
    ∃ t, Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey
      (commitTx chain metas [payerKey] t) ∧ FixturePost t := by
  obtain ⟨t, run, post⟩ := test92_handleInitDex_committed_exists
  exact ⟨t, .committed ⟨rfl, rfl, rfl, rfl⟩ bounds signerPolicy (List.mem_singleton_self _)
    (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 _) (by decide) (by decide)
    ((dispatch_initDex bounds (by decide) (by decide)).trans run), post⟩
/-- The concrete frozen-default witness enters the actual InitDex genesis step relation. -/
theorem test92_genesis_initDexStep_exists :
    ∃ t, InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey
      (commitTx chain metas [payerKey] t) ∧ FixturePost t := by
  obtain ⟨t, step, post⟩ := test92_token2022_genesis_step_exists
  exact ⟨t, step.toInitDexStep, post⟩
/-- The concrete test-92 mint satisfies every input obligation of mixed-token genesis. -/
theorem test92_clean_token2022_genesis :
    CleanToken2022Genesis concreteTypedWorld chain mintKey payerKey := by
  have size (k : Pubkey) (a : ChainAcct) (lookup : chain.accts k = some a) (n : Nat) (h : a.data.size = n)
      (h1 : Dex.size.toNat ≠ n) (h2 : mintBytes.size ≠ n) (h3 : ByteArray.empty.size ≠ n) : False := by
    cases Option.some.inj lookup
    change (if k == concreteTypedWorld.dexKey then _
      else if k == mintKey then mintBytes else ByteArray.empty).size = n at h
    split at h
    · exact h1 h
    · split at h
      · exact h2 h
      · exact h3 h
  exact ⟨⟨_, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    fun k a lookup market => size k a lookup _ market.2.1 (by decide) (by decide +kernel) (by decide),
    fun k a lookup portfolio => size k a lookup _ portfolio.2.1 (by decide) (by decide +kernel) (by decide)⟩
end Token2022FixtureGenesis
end Percolator.Verify.AbstractGenesisReachable
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGenesisReachable."
