import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedChainSums
import LeanSVM.Verify.HandlerStepAuto
namespace Percolator.Verify.AbstractGenesisReachable
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (zeroDex handleInitDex_spec)
open LeanSVM.Verify.SplTokenSpecs
/- Refer to public verification helpers directly.
   These references remain stable when private declaration numbering changes. -/
theorem Kit.init3_prelude {hCpi : VerifyCpiHandler} {tokProg acc mint : AccountView} {s0 s1 : SvmState}
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint (AccountView.keyPtr acc) s0 = .ok () s1)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 ≤ 2 ^ 64) :
    ∃ (b : Ptr) (sD1 sPre : SvmState) (pm : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
        sD1.callerSlotPrivileges
      b.toNat + 224 = s0.stackSp.toNat ∧ (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD1.mem x = s0.mem x) ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x) ∧ sPre.mem (b + 184) = 18 ∧
      readPubkey sPre (b + 184 + 1) = accKey s0 acc ∧ readPubkey sPre inv.progKeyPtr = accKey s0 tokProg ∧
      inv.metasPtr = b + 40 ∧ inv.metasLen = 2 ∧ inv.dataPtr = b + 184 ∧ inv.dataLen = 33 ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta acc 1 0, expectedCpiMeta mint 0 0] ∧
      inv.infos = [expectedCpiInfo sD1 (b + 72) acc, expectedCpiInfo sD1 (b + 72 + 56) mint] ∧
      hCpi sPre.mem inv = (0, pm) ∧
      ∀ a, s1.mem a = if cpiAddrWritable sPre.mem pm inv a (cpiModeOf sPre inv) then pm a else sPre.mem a := by
  obtain ⟨hKey, hTokK⟩ : _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := acc) (by omega),
    keyPtr_toNat_of_lt (a := tokProg) (by omega)⟩
  have c : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (224 : UInt64).toNat = 224 ∧ (32 : UInt64).toNat = 32 :=
    ⟨by decide, rfl, rfl⟩
  unfold CPI.tokenInitializeAccount3 at hOk
  obtain ⟨b, sA, hAlloc, rest⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD0, hD0, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, sD1, hD1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, hb, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  obtain ⟨h40, h72, h184⟩ : _ ∧ _ ∧ _ := ⟨ptr_add (b := b) 40 40 (by omega), ptr_add (b := b) 72 72 (by omega),
    ptr_add (b := b) 184 184 (by omega)⟩
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD0 := storeU8_ok_elim hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨sPre, pm, -, -, -, -, -, -, preOut, hProg, hMPtr, hMLen, hDataP, hDataL, -, -, hMetas, hInfos, -, hCall,
    -, -, -, -, postMem⟩ := cpi_setup_and_invoke2_require_spec b (b + 40) (b + 72) tokProg.keyPtr (b + 184) 33 0 0
    acc mint 1 0 0 0 (fun r => r) sD1 s1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) ⟨hAccLo, by omega⟩ ⟨hMintLo, hMintNW⟩ (by simpa only [bind_assoc] using rest)
  have pre1 {x : Ptr} (hx : b.toNat + 184 ≤ x.toNat) : sPre.mem x = sD1.mem x := by
    have out (p : UInt64) (n : Nat) (hp : p.toNat + n ≤ b.toNat + 184) (h : inSpanNat p n x) : False := by
      unfold inSpanNat at h
      omega
    exact preOut x (out b 40 (by omega)) (out (b + 40) 32 (by omega)) (out (b + 72) 112 (by omega))
  have d1 {x : Ptr} (hx : STACK_MEM_HI.toNat ≤ x.toNat ∨ x = b + 184) : sD1.mem x = sD0.mem x := by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
      unfold inSpan at hin
      rcases hx with hx | rfl
      all_goals omega]
  have d0 (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sD0.mem x = s0.mem x := by
    rw [hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hdrEq (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPre.mem x = s0.mem x :=
    (pre1 (by omega)).trans ((d1 (Or.inl hx)).trans (d0 x hx))
  rw [show sD1.cpiHandler = hCpi by
    rw [hsD1, hsD0, hsA]
    exact hHand] at hCall
  refine ⟨b, sD1, sPre, pm, by omega, fun x hx => (d1 (Or.inl hx)).trans (d0 x hx), hdrEq,
    by rw [pre1 (by omega), d1 (Or.inr rfl), hsD0, mem_writeU8_same], ?_,
    (congrArg (readPubkey sPre) hProg).trans (pk_eq_abv _ (by omega) (by omega) fun x hx => hdrEq x (by omega)),
    hMPtr, hMLen, hDataP, hDataL, hMetas, hInfos, hCall, postMem⟩
  rw [readPubkey_eq_of_memEqRange (s2 := sD1) (by omega) fun x hx => pre1 (by
    unfold inSpan at hx
    omega), hsD1, readPubkey_writePubkey_same _ _ _ (by omega)]
  exact pk_eq_abv _ (by omega) (by omega) fun x hx => d0 x (by omega)
theorem closeAuth_zero {progId hCpi tokProg acc mint s0 s1} (hPol : CpiPolicyAgave progId hCpi)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint (AccountView.keyPtr acc) s0 = .ok () s1)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId) (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hAccNW : acc.toNat + 253 < 2 ^ 64) (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 ≤ 2 ^ 64) : s1.readU32 (AccountView.dataPtr acc + 129) = 0 := by
  obtain ⟨b, sD1, sPre, pm, hb, -, -, op18, -, hProg, hMPtr, hMLen, hDataP, hDataL, hMetas, hInfos, hCall, postMem⟩ :=
    Kit.init3_prelude hOk hHand hSpLo hSpHi hTokLo hTokNW hAccLo hAccNW hMintLo hMintNW
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges
  have hData := dataPtr_toNat_of_lt (a := acc) (by omega)
  have c : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (4 : UInt64).toNat = 4 ∧ (165 : UInt64).toNat = 165 ∧
      (0 : UInt64).toNat = 0 := ⟨by decide, rfl, rfl, rfl⟩
  have spl : isSplTokenV1Inv sPre.mem inv := (isSplTokenV1Inv_iff_readPubkey sPre inv).mpr (hProg.trans hTokId)
  have hPol0 := (hPol.1 sPre.mem inv (Or.inl spl)).symm.trans hCall
  have hMPtrNe : inv.metasPtr ≠ 0 := fun h0 => by
    have := (congrArg UInt64.toNat (hMPtr.symm.trans h0)).symm.trans (ptr_add (b := b) 40 40 (by omega))
    omega
  have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    rw [hMLen]
    simp [hMPtrNe]
  obtain ⟨m, hResolved⟩ : ∃ m, resolveDefaultCpiInfos sPre.mem inv = some [expectedCpiInfo sD1 (b + 72) acc, m] := by
    unfold resolveDefaultCpiInfos
    rw [hGuard, show inv.metasLen.toNat = 2 from congrArg UInt64.toNat hMLen, hMetas, hInfos]
    cases hEq : memEq32 sPre.mem (AccountView.keyPtr acc) (AccountView.keyPtr mint)
    all_goals simp [expectedCpiMeta, expectedCpiInfo, resolveCpiMetaInfos, memEq32_self, hEq]
  obtain ⟨wr, own, _, sz, _, _, _, _, fields⟩ := defaultCpiHandler_splInitializeAccount3_ok sPre.mem pm inv _ _ []
    spl (hDataL ▸ (by decide : (33 : UInt64) ≥ 33)) (hDataP ▸ op18) hResolved hPol0
  obtain ⟨_, _, _, zero, _, _, _⟩ := fields (by
    dsimp only [expectedCpiInfo]
    omega)
  rw [show (expectedCpiInfo sD1 (b + 72) acc).dataPtr = acc.dataPtr from rfl] at zero
  obtain ⟨h72a, h108a, h129⟩ : _ ∧ _ ∧ _ := ⟨ptr_add (b := acc.dataPtr) 72 72 (by omega),
    ptr_add (b := acc.dataPtr) 108 108 (by omega), ptr_add (b := acc.dataPtr) 129 129 (by omega)⟩
  rw [readU32_eq_of_memEqRange (s2 := { SvmState.empty with mem := fun _ => 0 }) (by omega) fun x hx => by
    unfold inSpan at hx
    have off : x - acc.dataPtr < 165 := by
      rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
      omega
    rw [postMem x, cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPre.mem pm inv _ x
      (hInfos ▸ List.mem_cons_self ..) (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 _ wr) own
      (sz ▸ (by decide : (165 : UInt64).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64))
      (sz ▸ (by decide : (165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN)) (sz ▸ off))]
    simp only [↓reduceIte]
    exact zero x ⟨by omega, by omega⟩ fun he => absurd (congrArg UInt64.toNat he) (by omega)]
  simp [SvmState.readU32]
/-- The account state before InitDex. `tryFindPda` models the canonical vault address and bump. -/
structure CleanGenesis (w : TypedWorld) (c : Chain) (mintKey payer : Pubkey) : Prop where
  dex : ∃ a, c.accts w.dexKey = some a ∧ a.owner = w.progId ∧ a.data = ByteArray.mk (Array.replicate Dex.size.toNat 0)
  vault : (c.acctOrEmpty w.vaultKey).owner = systemProgId ∧ (c.acctOrEmpty w.vaultKey).data.size = 0
  vaultAddress : tryFindPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes w.dexKey) (pubkeyToBytes w.progId) =
    some (pubkeyToBytes w.vaultKey, w.vaultBump)
  mint : ∃ a, c.accts mintKey = some a ∧ a.owner = splTokenProgId ∧ a.data.size = 82 ∧ byteArrayRead a.data 45 = 1
  payerFunds : (2_039_280 : UInt64) ≤ (c.acctOrEmpty payer).lamports
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a
/-- Fields and account exclusions specific to the state immediately after InitDex. -/
structure GenesisFields (w : TypedWorld) (c : Chain) (mintKey : Pubkey) : Prop where
  quoteMint : (dexOf (c.acctOrEmpty w.dexKey)).quoteMint = mintKey
  nextMarketId : (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId = 1
  vaultBalance : (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance = 0
  capital : (dexOf (c.acctOrEmpty w.dexKey)).totalCapital = 0
  insurance : (dexOf (c.acctOrEmpty w.dexKey)).totalInsurance = 0
  residual : (dexOf (c.acctOrEmpty w.dexKey)).totalResidual = 0
  rewards : (dexOf (c.acctOrEmpty w.dexKey)).totalRewards = 0
  buffer : (dexOf (c.acctOrEmpty w.dexKey)).totalBuffer = 0
  vaultMint : (c.acctOrEmpty w.vaultKey).splMint = mintKey
  vaultAmount : (c.acctOrEmpty w.vaultKey).splAmount = 0
  vaultCloseAuthority : (c.acctOrEmpty w.vaultKey).splCloseAuthOpt = 0
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a
/-- Account keys in the deployment-specific positions of InitDex. -/
structure InitDexKeys (w : TypedWorld) (metas : List TxAccMeta) (mintKey payer : Pubkey) : Prop where
  dex : metas[0]?.map TxAccMeta.key = some w.dexKey
  payer : metas[1]?.map TxAccMeta.key = some payer
  mint : metas[2]?.map TxAccMeta.key = some mintKey
  vault : metas[3]?.map TxAccMeta.key = some w.vaultKey
theorem dispatch_initDex {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hByte
  rw [dispatch_eq_route (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    ((congrArg (1 ≤ ·) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) bounds.2.2))).mpr nonempty)]
  exact congrArg (route · ACC_MEM_LO _) hByte
/-- A successful opcode-0 program transaction: an InitDex execution within the Agave step relation. -/
inductive InitDexStep (w : TypedWorld) (c : Chain) (signers : List Pubkey) (mintKey payer : Pubkey) : Chain → Prop where
  | committed {metas : List TxAccMeta} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (keys : InitDexKeys w metas mintKey payer) (bounds : AgaveTxBounds c metas signers ix)
      (signerPolicy : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (payerSigned : payer ∈ signers) (cpiPolicy : CpiPolicyAgave w.progId hCpi)
      (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      InitDexStep w c signers mintKey payer (commitTx c metas signers post)
/-- A successful top-level InitDex under the standard runtime is an InitDex step (payer signed). -/
theorem InitDexStep.ofTargetTx (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {mintKey payer : Pubkey} {post : SvmState} (keys : InitDexKeys w metas mintKey payer)
    (bounds : AgaveTxBounds c metas signers ix)
    (signerPolicy : ∀ k ∈ signers, w.allowedSigners k ∧ ¬ w.isOffCurve k)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    InitDexStep w c signers mintKey payer
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix defaultCpiHandler) := by
  have exec := (serializeTxWithCpi_default c metas signers ix w.progId).symm ▸ run
  obtain ⟨b, signed, _⟩ := handleInitDex_spec bounds
    ((serializeTxWithCpi_default ..) ▸ (dispatch_initDex bounds nonempty opcode).symm.trans exec)
  have payerKey : some b.adminKey = some payer := (congrArg (Option.map TxAccMeta.key)
    (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 1 < 6) b.tx.hLen))).symm.trans keys.payer
  simp only [executeChainTxnWithCpi, exec]
  exact .committed keys bounds (fun k hk => Or.inl (signerPolicy k hk)) (Option.some.inj payerKey ▸ signed)
    (defaultCpiHandler_satisfies_cpiPolicyAgave _) nonempty opcode exec
theorem InitDexStep.toAgaveStep {w : TypedWorld} {c c' : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (h : InitDexStep w c signers mintKey payer c') : w.Step c c' signers := by
  obtain @⟨metas, ix, hCpi, post, -, bounds, signerPolicy, -, cpiPolicy, -, -, run⟩ := h
  have agave : w.Step c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi) signers :=
    ProgramAgaveStep.matcherTx c metas signers ix hCpi cpiPolicy trivial bounds signerPolicy
  simpa only [executeChainTxnWithCpi, run] using agave
/-- The transaction's ABI exits successfully with the same state used by the commit. -/
theorem InitDexStep.entrypoint_ok {w : TypedWorld} {c c' : Chain} {signers : List Pubkey} {mintKey payer : Pubkey}
    (h : InitDexStep w c signers mintKey payer c') : ∃ metas ix hCpi post, InitDexKeys w metas mintKey payer ∧
      byteArrayRead ix 0 = IxOp.initDex ∧
      Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = (0, post) ∧
      c' = commitTx c metas signers post := by
  obtain ⟨keys, -, -, -, -, -, opcode, run⟩ := h
  exact ⟨_, _, _, _, keys, opcode, entrypoint_of_dispatch_ok run, rfl⟩
end Percolator.Verify.AbstractGenesisReachable
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGenesisReachable."
