import Percolator.Verify.AbstractCoreCpiPool
import Percolator.Verify.AbstractCoreCpiGeom

/-! Part 1 of #101: compiled Core discharges `CalleeOk` for the Insurance/Buffer pool withdraw CPI. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractInsWithdrawPayment

/-- `CoreSplFacts` on the marshalled callee state from caller-side SPL facts (shared by the pool and vault callees). -/
theorem cpi7_spl_facts {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (txAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (dexVault : accKey s vault = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (tokId : accKey s tokProg = splTokenProgId)
    (vaultSz : s.readU64 (vault + ABI.accDataLenOffset) = 165)
    (mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (vaultOwn : accOwner s vault = splTokenProgId)
    (mintOwn : accOwner s mint = splTokenProgId)
    (destOwn : accOwner s destTok = splTokenProgId)
    (mintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (vaultInit : s.mem (AccountView.dataPtr vault + 108) = 1)
    (destInit : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (vaultMint : readPubkey s (AccountView.dataPtr vault) = accKey s mint)
    (destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (vaultNN : s.readU32 (AccountView.dataPtr vault + 109) = 0)
    (destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (vaultAuth : readPubkey s (AccountView.dataPtr vault + 32) = accKey s vault)
    (noDel : s.readU32 (AccountView.dataPtr vault + 72) ≠ 1 ∨
      readPubkey s (AccountView.dataPtr vault + 76) ≠ accKey s vault)
    (debit : amount.toNat ≤ (splBalance s vault).toNat)
    (credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive
      (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      (pubkeyToBytes (accKey s percProg)) = pubkeyToBytes (accKey s vault))
    (offCurve : ConcreteIsOffCurvePda (accKey s vault)) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    CoreSplFacts cs (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) amount := by
  intro specs
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ := cpi7_slot_str_disj hHi hWins nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, _, _, _, _, _, hCW3, hCW5, hSlotCaller⟩ :=
    cpi7_valid_slot_meta wire hHi hWins nodup hPriv hM
  have hFields := marshalCpiCalleeState_fields hM
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl dexLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl vaultSz
  have hS6 : 88 + (0 : UInt64).toNat ≤ _ := hStr88 6 (by decide)
  have hSp3 : inAccMem (accPtr ACC_MEM_LO specs 3) 253 := hSlotSpan 3 (by decide) 165 hS3
  have hSp5 : inAccMem (accPtr ACC_MEM_LO specs 5) 253 := hSlotSpan 5 (by decide) 165 hS5
  have hNodupS := nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodupS
  obtain ⟨dx8, _, _, dxPk⟩ := cpi7_slot_reads hHi mems nodup lens wire hM 0 (by decide) rfl hIAll.1 dexLen
  obtain ⟨dt8, dt32, dt64, dtPk⟩ := cpi7_slot_reads hHi mems nodup lens wire hM 3 (by decide) rfl hIAll.2.2.2.1 destSz
  obtain ⟨mt8, _, _, _⟩ := cpi7_slot_reads hHi mems nodup lens wire hM 4 (by decide) rfl hIAll.2.2.2.2.1 mintSz
  obtain ⟨vl8, vl32, vl64, vlPk⟩ :=
    cpi7_slot_reads hHi mems nodup lens wire hM 5 (by decide) rfl hIAll.2.2.2.2.2.1 vaultSz
  have hVM := vlPk 0 (by decide)
  have hDMt := dtPk 0 (by decide)
  rw [UInt64.add_zero, UInt64.add_zero] at hVM hDMt
  exact
    { handler := hFields.2.2.2.2.2, budget := (hFields.2.2.2.2.1.trans hInvTx).symm ▸ txAlloc
      directMode := by
        unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
        split at hM
        all_goals cases hM
        exact Bool.false_ne_true
      callerLen := by simp [hFields.2.2.2.1, pubkeyToBytes, u64ToLeBytes]
      dexSpan := hSlotSpan 0 (by decide) DexOff.size hS0, tokSpan := hSlotSpan 6 (by decide) 0 hS6
      vaultSpan := hSp5, mintSpan := hSlotSpan 4 (by decide) 82 hS4, destSpan := hSp3
      disjDV := hDisjSlot (by decide) (by decide) (by decide) hS0 hS5
      disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS4
      disjDD := hDisjSlot (by decide) (by decide) (by decide) hS0 hS3
      disjDT := hDisjSlot (by decide) (by decide) (by decide) hS0 hS6
      disjVD := hDisjSlot (by decide) (by decide) (by decide) hS5 hS3
      disjVM := hDisjSlot (by decide) (by decide) (by decide) hS5 hS4
      disjDMt := hDisjSlot (by decide) (by decide) (by decide) hS3 hS4
      disjBal := by
        change spansDisjoint (_ + 88 + 64) 8 (_ + 88 + 64) 8
        rw [UInt64.add_assoc, UInt64.add_assoc]
        exact SeparationFrameTactic.spansDisjoint_of_sub_disjoint
          (hDisjSlot (by decide) (by decide) (by decide) hS5 hS3)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hSp5.2)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hSp3.2) (by decide) (by decide)
      tokNonDup := (hND 6).1, mintNonDup := (hND 4).1, vaultNonDup := (hND 5).1
      tokKey := hKeys.2.2.2.2.2.2.trans tokId
      dexMint := (hKeys.2.2.2.2.1.trans dexMint).trans (dxPk DexOff.quoteMint (by decide)).symm
      dexVault := (hKeys.2.2.2.2.2.1.trans dexVault).trans (dxPk DexOff.vaultPda (by decide)).symm
      destNeVault := fun he => hNodupS.2.2.2.1.2.1 ((hKeys.2.2.2.1.symm.trans he).trans hKeys.2.2.2.2.2.1)
      mintNeDest := fun he => hNodupS.2.2.2.1.1 ((hKeys.2.2.2.2.1.symm.trans he).trans hKeys.2.2.2.1).symm
      vaultNeMint := fun he => hNodupS.2.2.2.2.1.1 ((hKeys.2.2.2.2.2.1.symm.trans he).trans hKeys.2.2.2.2.1).symm
      vaultOwn := hOwns.2.2.2.2.trans vaultOwn, mintOwn := hOwns.2.2.2.1.trans mintOwn
      destOwn := hOwns.2.2.1.trans destOwn, vaultSz := hLens.2.2.2.2.trans vaultSz
      mintSz := hLens.2.2.2.1.trans mintSz, destSz := hLens.2.2.1.trans destSz
      vaultWritable := hCW5, destWritable := hCW3, mintInit := (mt8 45 (by decide)).trans mintInit
      mintDec := (mt8 44 (by decide)).trans (mintDec.trans (dx8 DexOff.decimals (by decide)).symm)
      vaultInit := (vl8 108 (by decide)).trans vaultInit, destInit := (dt8 108 (by decide)).trans destInit
      vaultMint := hVM.trans (vaultMint.trans hKeys.2.2.2.2.1.symm)
      destMint := hDMt.trans (destMint.trans hKeys.2.2.2.2.1.symm)
      vaultNN := (vl32 109 (by decide)).trans vaultNN, destNN := (dt32 109 (by decide)).trans destNN
      vaultAuth := (vlPk 32 (by decide)).trans (vaultAuth.trans hKeys.2.2.2.2.2.1.symm)
      noDel := by
        rw [vl32 72 (by decide), vlPk 76 (by decide), hKeys.2.2.2.2.2.1]
        exact noDel
      debit := Eq.mpr (congrArg (amount.toNat ≤ ·.toNat) (vl64 SPL_TOKEN_AMOUNT_OFF (by decide))) debit
      credit := Eq.mpr (congrArg (·.toNat + amount.toNat < 2 ^ 64) (dt64 SPL_TOKEN_AMOUNT_OFF (by decide))) credit
      slots := fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        all_goals exact hSlotCaller ⟨_, by decide⟩
      pda := by
        rw [hFields.2.2.2.1, hKeys.1, hKeys.2.2.2.2.2.1, dx8 DexOff.vaultBump (by decide)]
        exact pda
      offCurve := hKeys.2.2.2.2.2.1.symm ▸ offCurve }

/-- **Direct Discharge (`CalleeOk`, #82-A)**: compiled `Percolator.Core.dispatch` linked via
    `calleeLinkedProgramCpiHandler` satisfies `AbstractInsWithdrawExists.CalleeOk` constructively! -/
theorem core_discharges_CalleeOk {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount) :
    CalleeOk s percProg dex mkt pool destTok mint vault tokProg (poolWithdrawOp kind) amount :=
  fun u hInvTx wire hBytes hPriv => by
  have hWins : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg, AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hM⟩ := cpi7_marshal_some wire hHi hWins P.nodup (fun a ha => (P.lens a ha).2) rfl (accKey s percProg)
  let call := (WL s dex mkt pool destTok mint vault tokProg).call
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins P.nodup
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ := cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, hW3, hW5, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  rw [wire.dataLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire wire.dataLen hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 := hSlotStr 1 (by decide) mkt MktOff.size rfl P.mktLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hS6 : 88 + (0 : UInt64).toNat ≤ _ := hStr88 6 (by decide)
  obtain ⟨_, dx32, dx64, _⟩ := cpi7_slot_reads hHi P.mems P.nodup P.lens wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨_, mk32, mk64, mkPk⟩ := cpi7_slot_reads hHi P.mems P.nodup P.lens wire hM 1 (by decide) rfl hIAll.2.1 P.mktLen
  have hSpl : CoreSplFacts cs c0 c6 c5 c4 c3 amount := cpi7_spl_facts hHi P.mems P.nodup P.lens hInvTx wire hPriv hM
    P.txAlloc P.dexLen P.dexMint P.dexVault P.tokId P.vaultSz P.mintSz P.destSz P.vaultOwn P.mintOwn P.destOwn
    P.mintInit P.mintDec P.vaultInit P.destInit P.vaultMint P.destMint P.vaultNN P.destNN P.vaultAuth P.noDel
    P.debit P.credit P.pda P.offCurve
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen] at h
  obtain ⟨hAFit, hCFit, hTFit⟩ := pool_off_fits kind
  have hMkHyps : CorePoolWithdrawHyps cs ACC_MEM_LO c0 c1 (accPtr ACC_MEM_LO specs 2) c3 c4 c5 c6
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9) (poolAuthOff kind)
      (poolCashOff kind) (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) amount :=
      { spl := hSpl, unpack := hUnp, mktSpan := hSlotSpan 1 (by decide) MktOff.size hS1
        disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
        disjMV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
        disjMM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
        disjMD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
        disjMT := hDisjSlot (by decide) (by decide) (by decide) hS1 hS6
        ixLen := UInt64.le_refl 9, amtLoad := hAmt, amtPos := P.amtPos
        authSig := hSg2, dexWr := hW0, mktWr := hW1, destWr := hW3, vaultWr := hW5
        dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm, dexLen := hLens.1.trans P.dexLen
        dexMagic := (dx32 DexOff.magic (by decide)).trans P.dexMagic
        mktOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm, mktLen := hLens.2.1.trans P.mktLen
        mktMagic := (mk32 MktOff.magic (by decide)).trans P.mktMagic
        mktDex := (hKeys.1.trans P.mktDex).trans (mkPk MktOff.dex (by decide)).symm
        authNZ := (mkPk (poolAuthOff kind) hAFit).symm ▸ P.authNZ
        authEq := (hKeys.2.2.1.trans P.authEq).trans (mkPk (poolAuthOff kind) hAFit).symm
        tokND := hSpl.tokNonDup, mintND := hSpl.mintNonDup, vaultND := hSpl.vaultNonDup
        tokId := hSpl.tokKey, dexMint := hSpl.dexMint, dexVault := hSpl.dexVault
        destNeVault := hSpl.destNeVault, cashGe := (mk64 (poolCashOff kind) hCFit).symm ▸ P.cashGe
        totGe := (dx64 _ hTFit).symm ▸ P.totGe, vBalGe := (dx64 DexOff.vaultBalance (by decide)).symm ▸ P.vBalGe
        room := ⟨hFields.2.2.1.symm ▸ (by decide : 449 ≤ STACK_MEM_HI.toNat),
          hFields.2.2.1.symm ▸ Nat.le_refl _⟩
        baseOk := cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide) }
  have mkL := cpi7_spec_len_le hv hSLen fun k => (hND k).2
  obtain ⟨cs', hDisp, hBs, hFr⟩ : ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      MemStackOr cs cs' (fun x =>
        inSpan (AccountView.dataPtr c1 + poolCashOff kind) 8 x ∨
        inSpan (AccountView.dataPtr c0 + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer)) 8 x ∨
        inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x ∨ transferBalanceWrites c5 c3 x) := by
    by_cases hk0 : kind = 0
    · subst hk0
      obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ := core_dispatch_withdrawInsurance hPix hOp hMkHyps
      exact ⟨cs', hRun, hBs, hFr⟩
    · have hKB : (kind == 0) = false := beq_false_of_ne hk0
      obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ := core_dispatch_withdrawBuffer hPix
        (by simpa [poolWithdrawOp, hKB] using hOp)
        (by simpa only [poolAuthOff, poolCashOff, hKB, Bool.false_eq_true, ↓reduceIte] using hMkHyps)
      exact ⟨cs', hRun, hBs, by simpa only [poolCashOff, hKB, Bool.false_eq_true, ↓reduceIte] using hFr⟩
  have hUnch := cpi7_pool_hdr_keep hM hSLen (fun k => (hND k).2) hStr88
    (mkL 0 (by decide) DexOff.size (hLens.1.trans P.dexLen))
    (mkL 1 (by decide) MktOff.size (hLens.2.1.trans P.mktLen))
    (mkL 3 (by decide) 165 (hLens.2.2.1.trans P.destSz))
    (mkL 5 (by decide) 165 (hLens.2.2.2.2.trans P.vaultSz)) hCFit hTFit hFr
  have hDiff := cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2)
    (fun _ hMem => by
      obtain ⟨a, ha, hEq⟩ := expectedCpiInfosList_mem_dataLen (hInfos ▸ hMem)
      exact hEq ▸ (P.lens a ha).2)
    hBs fun k hk => (hUnch k hk).2.1
  have hCalOk := cpi7_callee_succeeds hHi hProgMem hHandler wire hPriv hM hDisp hDiff
  obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHi P.mems P.lens P.slotsDisj wire hLenI hInfos
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok
    (views := cpi7V dex mkt pool destTok mint vault tokProg) hM hRes rfl hLenI hNdI hSh hDisjViews hOrigLen
    (cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch)
  refine ⟨commitCpiCalleeWritable u.mem (call.inv u) cs', hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_⟩
  all_goals rw [hZeroInc, UInt64.add_zero]
  · exact UInt64.le_refl _
  · exact P.txAlloc

/-- SPL token identity and geometric premises for `PayContract` (#82-A). -/
structure CorePoolPayGeom (kind : UInt8) (P : SvmState)
    (dex mkt pool destTok mint vault tokProg : AccountView) : Prop where
  tokId : accKey P tokProg = splTokenProgId
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  vFit : 165 ≤ (P.readU64 (vault + ABI.accDataLenOffset)).toNat
  dFit : 165 ≤ (P.readU64 (destTok + ABI.accDataLenOffset)).toNat
  mFit : (poolCashOff kind).toNat + 8 ≤ (P.readU64 (mkt + ABI.accDataLenOffset)).toNat

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
