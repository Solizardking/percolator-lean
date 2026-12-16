import Percolator.Verify.AbstractSimpleSpecsC
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
open TypedChainComposition (IsDexAcct IsMktAcct mktOf dexOf)
private theorem do_if_same {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α} {k : α → SolanaM β}
    {s t : SvmState} {r : β} (hm : PureM act) (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) :
    ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem peelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64} {k : SolanaM α}
    {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ => Core.Kernels.pubkeyIsZero p >>=
      fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) : k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
private theorem mktOptCopy {mData off src : Ptr} {c : Prop} [Decidable c] {s₀ s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (prev : MemStackOr s₀ s (inSpan mData Market.size) ∧ mktFields (Market.read s mData) = (MAGIC_MARKET,
      STATUS_ACTIVE, ADL_ONE, K_ZERO)) (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    MemStackOr s₀ t (inSpan mData Market.size) ∧ mktFields (Market.read t mData) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  split at h
  · have fr := (PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h).weaken fun _ => vm.inSpan_sub fit
    refine ⟨prev.1.trans_same fr, Eq.trans ?_ prev.2⟩
    rcases hb with rfl | rfl | rfl
    all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ prev
theorem createMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧
      m.data.size = Market.size.toNat ∧ byteArrayReadU32 m.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      Dex.read t b.dexData = {dexOf d with nextMarketId := (dexOf d).nextMarketId + 1} ∧
      (Dex.read t b.dexData).nextMarketId.toNat = (dexOf d).nextMarketId.toNat + 1 ∧ SpanValid b.mktData Market.size ∧
      mktFields (Market.read t b.mktData) = (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.CreateMarketAccs.unpack_sound bounds)
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩, run⟩ :=
    via run (freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide))
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := do_if_same (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := do_if_same (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := peelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, hMul, run⟩ :=
    via run (Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩)
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := via run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have dFit := acctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (accountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  rw [show (Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0))).nextMarketId = (Dex.read mid b.dexData).nextMarketId
    from rfl, show UInt64.toNat 1 = 1 from rfl, readStable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with nextMarketId :=
      (Dex.readBytes oldD.data).nextMarketId + 1} := (Dex.set_nextMarketId_read _ _ vd setId).trans
    (congrArg (fun d => {d with nextMarketId := d.nextMarketId + 1}) readStable)
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _⟩, run⟩ := via run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ := via run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have fCHi : MemStackOr sC sC₁₃ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1) + 88) 216) := by svm_frame_close
  have p13 : mktFields (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
    have hMag : (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).magic = MAGIC_MARKET := by
      svm_struct_update
    have hSt : (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).status = STATUS_ACTIVE := by
      svm_struct_update
    have read13 :=
      (show Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1)) = _ from by svm_struct_update)
    simpa [mktFields, hMag, hSt] using congrArg mktFields read13
  have early : MemStackOr s0 s0₇ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) := by
    apply (‹SymFrame _ s0 s0₇›.to_memStackOr (hSp0 ▸ hSp ▸ hMul.2.2.1.2)).weaken
    repeat' apply AccountFrameAuto.WallOf.sub_or
    all_goals exact fun _ => wSpan_inSpan vm1 (by decide)
  have fH := ((fieldWithin vm1 (by decide) w0).trans_same early).trans_same
    (fClk.stack_then (fCHi.weaken fun _ => vm1.inSpan_sub (by decide)))
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := mktOptCopy vm1 (by decide) (Or.inl rfl) ⟨fH, p13⟩ h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := via run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := via run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  have framed := (p1.1.trans_same (fieldWithin vm1 (by decide) wf)).trans_same (fieldWithin vm1 (by decide) wp)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨marketFrame, initOk⟩ := mktOptCopy vm1 (by decide) (Or.inr (Or.inr rfl))
    (mktOptCopy vm1 (by decide) (Or.inr
    (Or.inl rfl)) ⟨framed, (congrArg mktFields rp).trans ((congrArg mktFields rf).trans p1.2)⟩ h3) run
  have dex := (Dex.read_eq_of_memStackOr vd marketFrame fun _ hx hy => not_inSpan_of_spansDisjoint
    (b.tx.lift_disj_data (by decide : (0 : Fin 4) ≠ 1) (nd 0) (nd 1) dFit (acctFit b.tx hM szM)) hy hx).trans updated
  have frame := hMul.2.2.2.1.stack_then (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd setId)
  exact ⟨b, oldD, aM, hD, hM, ⟨owner, szD, magic⟩, szM, uninit, wd, wm,
    frame.trans_union marketFrame, dex, dex ▸ inc, vm, initOk⟩
/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market. -/
theorem handleCreateMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ old, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read t b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read t b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read t b.dexData) ↔ Conserved d) ∧
        (Market.read t b.mktData).magic = MAGIC_MARKET ∧ (Market.read t b.mktData).status = STATUS_ACTIVE ∧
        (Market.read t b.mktData).adlLong = ADL_ONE ∧ (Market.read t b.mktData).kLong = K_ZERO := by
  obtain ⟨b, d, _, hd, _, _, _, _, _, _, _, dex, inc, _, initOk⟩ := createMarket_effect bounds run
  exact ⟨b, d, hd, dex, inc, dex ▸ Iff.rfl, by simpa only [mktFields, Prod.mk.injEq] using initOk⟩
/-- `handleInitDex` rejects any extended mint (`dataLen ≠ 82`) carrying one of the 11
    accounting- or ABI-breaking Token-2022 extensions under both `allowFreeze = 0` and
    `allowFreeze = 1`. -/
theorem handleInitDex_rejects_accounting_extensions
    {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (hBadMint : ∀ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) ≠ Token2022.BASE_MINT_SIZE ∧
      ∃ ty ∈ [Token2022.ExtensionType.TransferFeeConfig, Token2022.ExtensionType.TransferHook,
        Token2022.ExtensionType.Pausable, Token2022.ExtensionType.ScaledUiAmount,
        Token2022.ExtensionType.InterestBearingConfig, Token2022.ExtensionType.NonTransferable,
        Token2022.ExtensionType.ConfidentialTransferMint,
        Token2022.ExtensionType.ConfidentialTransferFeeConfig,
        Token2022.ExtensionType.ConfidentialMintBurn, Token2022.ExtensionType.MintCloseAuthority,
        Token2022.ExtensionType.PermissionedBurn],
      ∃ payload, Token2022Specs.ExtensionAt (b.tx.sPreCpi hCpi) (AccountView.dataPtr (b.tx.slotPtr 2)) ty
        ((b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) - Token2022.TLV_START_OFF)
        Token2022.TLV_START_OFF payload) :
    handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) ≠ .ok () t := by
  intro run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := bind_checkSigner_ok run
  obtain ⟨_, run⟩ := bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  obtain ⟨hLong, ty, hTy, payload, hExt⟩ := hBadMint b
  obtain ⟨_, _, ⟨⟩, _⟩ := via run (Token2022Specs.requireCollateralMint_rejects_accounting_extensions hLong hTy hExt)
/-- With `allowFreeze = 1`, `requireCollateralMint` accepts a Token-2022 mint carrying one KYC/metadata extension,
    and every succeeding `handleInitDex` under `Token2022NoOwnerEscalation` writes `quoteMint`, `vaultPda` and a
    165-byte-bounded vault account. -/
theorem handleInitDex_accepts_kyc_extension
    {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {decimals : UInt8} {ty size : UInt16}
    (hOwner : accOwner (b.tx.sPreCpi hCpi) b.mintPtr = accKey (b.tx.sPreCpi hCpi) b.tokProgPtr)
    (hTok22 : accKey (b.tx.sPreCpi hCpi) b.tokProgPtr = splToken2022ProgId)
    (hLen : (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset) =
      Token2022.TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr b.mintPtr ≤
      AccountView.dataPtr b.mintPtr + (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset))
    (hAcctTy : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + Token2022.ACCOUNT_TYPE_OFF) =
      Token2022.ACCT_TYPE_MINT)
    (hInit : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 45) = 1)
    (hDec : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 44) = decimals)
    (hTy : ty ∈ [Token2022.ExtensionType.DefaultAccountState, Token2022.ExtensionType.PermanentDelegate,
      Token2022.ExtensionType.MetadataPointer, Token2022.ExtensionType.TokenMetadata])
    (hTag : (b.tx.sPreCpi hCpi).readU16 (AccountView.dataPtr b.mintPtr + Token2022.TLV_START_OFF) = ty)
    (hTlvLen : (b.tx.sPreCpi hCpi).readU16
      (AccountView.dataPtr b.mintPtr + (Token2022.TLV_START_OFF + 2)) = size) :
    Token2022.requireCollateralMint b.mintPtr b.tokProgPtr decimals ((1 : UInt8) == 1)
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
      (b.tx.sPreCpi hCpi) = .ok () (b.tx.sPreCpi hCpi) ∧
    (∀ t, CpiPolicyAgave p hCpi → p ≠ splToken2022ProgId → Token2022NoOwnerEscalation p hCpi →
      (∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
        .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
        Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
          .ok v (serializeTx c metas signers ix p)) →
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t →
      ∃ b' : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
        (∃ bump dec' freeze, Dex.read t b'.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := dec', allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey b'.tx.sPre (AccountView.keyPtr b'.mintPtr)
          vaultPda := readPubkey b'.tx.sPre (AccountView.keyPtr b'.vaultPdaPtr) }) ∧
        ∃ s4 : SvmState, s4.readU64 (b'.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165) := by
  refine ⟨Token2022Specs.requireCollateralMint_accepts_kyc_extension
    hOwner hTok22 hLen hNe355 hPtr hAcctTy hInit hDec hTy hTag hTlvLen, fun t pol hNe22 h22 unpackAt run => ?_⟩
  obtain ⟨b', _, _, rec, _, s4, _, _, _, _, _, _, hLen165, _⟩ :=
    initDex_effect bounds pol (Or.inr ⟨hNe22, h22⟩) unpackAt run
  exact ⟨b', rec, s4, hLen165⟩
/-- The serialized test-92 mint: base mint, mint discriminator, and three KYC TLVs. -/
def test92KycMint : ByteArray :=
  ⟨Array.ofFn fun k : Fin 275 => Token2022Cpi.fixtureMintByte false k.val⟩
/-- Check the complete concrete payload, including frozen default and both authority pointers. -/
theorem test92KycMint_layout :
    test92KycMint.size = 275 ∧
    byteArrayRead test92KycMint 45 = 1 ∧
    byteArrayRead test92KycMint 165 = Token2022.ACCT_TYPE_MINT ∧
    byteArrayReadU16 test92KycMint 166 = Token2022.ExtensionType.DefaultAccountState ∧
    byteArrayReadU16 test92KycMint 168 = 1 ∧ byteArrayRead test92KycMint 170 = 2 ∧
    byteArrayReadU16 test92KycMint 171 = Token2022.ExtensionType.PermanentDelegate ∧
    byteArrayReadU16 test92KycMint 173 = 32 ∧
    byteArrayReadU16 test92KycMint 207 = Token2022.ExtensionType.MetadataPointer ∧
    byteArrayReadU16 test92KycMint 209 = 64 := by
  decide +kernel
/-- The three-extension image passes the actual collateral mint guard. -/
theorem test92KycMint_accepted :
    (match Token2022.requireCollateralMint ((Token2022Cpi.fixtureInfo 1).lamportsPtr - 72) (256 - 8)
      6 true 1 1 1 1 { mem := Token2022Cpi.fixtureMem true } with
      | .ok _ _ => true
      | .err _ _ => false) = true := by
  decide +kernel
/-- Real SolInstruction and SolAccountInfo descriptors for the frozen-default KYC fixture. -/
def test92InitMemory : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  if 2048 ≤ x && x < 2088 then
    Token2022Cpi.wordByte ([256, 512, 2, 768, 33].getD ((x - 2048) / 8) 0) ((x - 2048) % 8)
  else if 1024 ≤ x && x < 1136 then
    let n := (x - 1024) / 56
    let k := (x - 1024) % 56
    let info := Token2022Cpi.fixtureInfo n
    if k < 40 then
      Token2022Cpi.wordByte
        ([info.keyPtr, info.lamportsPtr, info.dataLen, info.dataPtr, info.ownerPtr].getD (k / 8) 0) (k % 8)
    else if k = 49 && n = 0 then 1 else 0
  else (Token2022Cpi.fixtureMem true) p
def test92InitState : SvmState :=
  { mem := test92InitMemory, cpiHandler := token2022CpiHandler }
def test92InitInvocation : CpiInvocation :=
  decodeCpiInvocation test92InitState.mem 2048 1024 2 0 0
    test92InitState.callerProgramId test92InitState.txDataAllocated test92InitState.callerSlotPrivileges
    test92InitState.slot test92InitState.epochStartTimestamp test92InitState.epoch test92InitState.leaderScheduleEpoch
    test92InitState.unixTimestamp test92InitState.rent test92InitState.callerSlotOrigDataLens
def test92InitPre : Init22Pre test92InitState.mem test92InitInvocation where
  token2022 := ⟨rfl, rfl, rfl, rfl⟩
  opcode := by decide +kernel
  acc := Token2022Cpi.fixtureInfo 0
  mint := Token2022Cpi.fixtureInfo 1
  state := 2
  infos := rfl
  checks := by decide +kernel
  defaultState := by decide +kernel
  safe := by decide +kernel
/-- Construct the successful syscall on the concrete mint, without an assumed callee execution. -/
theorem test92_initializeAccount3_syscall_exists :
    ∃ t, sysInvokeSignedC 2048 1024 2 0 0 test92InitState = .ok 0 t := by
  apply TypedToken2022Guard.initializeAccount3_token2022_syscall_exists rfl test92InitPre
  rintro propMem ⟨acc, mint, state, infos, _, _, defaultState, rfl, _⟩
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [test92InitPre.infos, List.cons.injEq, and_true] using infos
  cases Option.some.inj (test92InitPre.defaultState.symm.trans defaultState)
  refine ⟨by decide, Or.inr (by decide), by decide, rfl, ?_, ?_, nofun, nofun, ?_, ?_, ?_⟩
  all_goals decide +kernel
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
