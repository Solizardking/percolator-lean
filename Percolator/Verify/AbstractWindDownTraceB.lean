import Percolator.Verify.AbstractWindDownTraceA

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
/-- **Constructive SPL Token v1 PDA-Signed `TransferChecked` Liveness (`tokenTransferCheckedSigned_succeeds`)**:
    Directly executes compiled `LeanSVM.CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`
    via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds` (ZERO assumed `SplTokenV1LivenessLaw`!). -/
theorem tokenTransferCheckedSigned_succeeds_agave {tokProg vaultPda mint destTok dex : AccountView} {amount : UInt64}
    {dec bump : UInt8} {tagU32 : UInt32} {s : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a) (hSpLo : 512 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 < 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64) (hVaultW : accCallerWritable s vaultPda = true)
    (hDestW : accCallerWritable s destTok = true) (hTokId : accKey s tokProg = splTokenProgId)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = dec) (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72) = 1 → readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hKeyNe : accKey s vaultPda ≠ accKey s destTok) (hMintNeDest : accKey s mint ≠ accKey s destTok)
    (hMintNeVault : accKey s mint ≠ accKey s vaultPda)
    (hDisjBal : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hVD : spansDisjoint vaultPda 253 destTok 253) (hVM : spansDisjoint vaultPda 253 mint 170)
    (hDM : spansDisjoint destTok 253 mint 170) (hBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec tagU32
        (AccountView.keyPtr dex) bump s = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c104 : (104 : UInt64).toNat = 104 := rfl
  have c253 : (253 : UInt64).toNat = 253 := rfl
  have c170 : (170 : UInt64).toNat = 170 := rfl
  have c344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨st, extend, _, _, _, sp, cpiS, cidS, alS, privS, baseS, _, linkedS, a0, a8, a16, a24, tagS, bumpS, s40,
    s48, s56, s64, s72, s80, s88, s96, frS⟩ :=
    ConstructiveAuto.writePda3Sbuf_spec s vaultPda mint destTok vaultPda tagU32 (AccountView.keyPtr dex) bump (by omega)
  have hSb : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  have hSt : st.stackSp.toNat = s.stackSp.toNat - 104 := by rw [sp, hSb]
  have aS (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : st.mem x = s.mem x :=
    frS x fun h => h.elim (by omega) id
  obtain ⟨sPre, runBuf, _, _, _, _, cpiB, cidB, alB, privB, baseB, _, linkedB, pk, mp, nm, dp, dl, d0, d1, d9,
    metasRaw, infosEq, frB⟩ :=
    ConstructiveAuto.writeTransferCheckedBuf_spec st tokProg vaultPda mint destTok vaultPda amount dec
      (by omega) (by omega) hVaultHi (by omega) hMintHi (by omega) hDestHi (by omega) hVaultHi (by omega)
  have hBuf : (st.stackSp - 344).toNat = s.stackSp.toNat - 448 := (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  have pre (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPre.mem x = s.mem x :=
    (frB x fun h => absurd h.2 (by omega)).trans (aS x hx)
  have hPreW : WritesOnlyRanges s sPre [] := fun x hx _ => pre x hx
  have up {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat) : AccMemUnchanged s sPre a sz :=
    hPreW.accMemUnchanged lo (by simp)
  obtain ⟨kV, kM, kD, kT, _, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, _, _, zV, zM, zD⟩ :=
    acctReads (up hVaultHi) (up hMintHi) (up hDestHi) (up hTokHi) (up hDexHi) hDexNW hTokNW hVaultNW hMintNW hDestNW
  have xK := keyPtr_toNat_of_lt (a := dex) (by omega)
  have vD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have dD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have v64 := offsetNat vaultPda.dataPtr 64 64 rfl (by omega)
  have d64 := offsetNat destTok.dataPtr 64 64 rfl (by omega)
  have meq {p q : UInt64} {k : Pubkey} (hp : readPubkey sPre p = k) (hq : readPubkey sPre q = k) :
      memEq32 sPre.mem p q = true := (memEq32_iff_readPubkey ..).mpr (hp.trans hq.symm)
  have signed := ConstructiveAuto.pda3_signedBySeeds_ok s st sPre (AccountView.keyPtr dex) vaultPda tagU32 bump
    (s.stackSp - 104) hCallerL (cidB.trans cidS) (by omega) (by omega) (by omega) (by omega) hVaultHi (by omega)
    (fun x hx => frB x fun hTc => absurd (And.intro hx.1 hTc.2) (by omega)) pre tagS
    (by simpa [SvmState.readU8] using bumpS) s40 s48 s56 s64 s72 s80 s88 s96 (by simpa [accKey] using hPda) hPdaOffCurve
  generalize hBg : st.stackSp - 344 = B at *
  have nz {p : UInt64} (c : UInt64) (n : Nat) (val : c.toNat = n) (fit : p.toNat + n < 2 ^ 64) (pos : 0 < p.toNat) :
      p + c ≠ 0 := fun h => absurd (congrArg UInt64.toNat h ▸ offsetNat p c n val fit) (by omega)
  have ne (c : UInt64) (hc : c.toNat ≤ 344) : B + c ≠ 0 := nz c _ rfl (by omega) (by omega)
  have sgNe : (s.stackSp - 104 + 88 == 0) = false := beq_false_of_ne (nz 88 88 rfl (by omega) (by omega))
  have infoEq (p : Ptr) (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
      expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := ConstructiveAuto.accountHeaderAbove aS lo hi
    simp only [expectedCpiInfo, len, sig, wr]
  have infos : decodeCpiInfos sPre.mem (B + 104) 4 =
      expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda] := by
    rw [infosEq]
    simp only [expectedCpiInfosList, infoEq (B + 104) vaultPda hVaultHi (by omega),
      infoEq (B + 104 + 56) mint hMintHi (by omega), infoEq (B + 104 + 56 + 56) destTok hDestHi (by omega),
      infoEq (B + 104 + 56 + 56 + 56) vaultPda hVaultHi (by omega)]
  have metasEq : decodeCpiMetas sPre.mem (B + 40) 4 =
      expectedCpiMetasList [(vaultPda, 1, 0), (mint, 0, 0), (destTok, 1, 0), (vaultPda, 0, 1)] := by
    simpa [expectedCpiMetasList, expectedCpiMeta] using metasRaw
  let inv : CpiInvocation := ⟨tokProg.keyPtr, B + 40, 4, B + 328, 10,
    expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda], s.stackSp - 104 + 88, 1,
    sPre.callerProgramId, sPre.txDataAllocated, sPre.callerSlotPrivileges⟩
  have invEq : decodeCpiInvocation sPre.mem B (B + 104) 4 (s.stackSp - 104 + 88) 1 sPre.callerProgramId
      sPre.txDataAllocated sPre.callerSlotPrivileges = inv := by
    simp only [decodeCpiInvocation, inv, pk, mp, nm, dp, dl, show (4 : UInt64).toNat = 4 from rfl, infos]
  have caller (p : Ptr) (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 72 < 2 ^ 64) :
      cpiCallerPrivileges inv.callerSlotPrivileges sPre.mem (expectedCpiInfo s p a) =
        (accCallerSigner s a, accCallerWritable s a) := by
    change cpiCallerPrivileges sPre.callerSlotPrivileges sPre.mem _ = _
    rw [privB, privS]
    exact cpiCallerPrivileges_eq_accCaller_hi rfl rfl lo hi pre
  have callerV (p : Ptr) := caller p vaultPda hVaultHi (by omega)
  have callerD (p : Ptr) := caller p destTok hDestHi (by omega)
  have hW0 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104) (idx := 0)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (by rw [callerV, hVaultW]) (congrArg (·[0]?) metasEq) (by decide)
  have hW2 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104 + 56 + 56) (idx := 2)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (by rw [callerD, hDestW]) (congrArg (·[2]?) metasEq) (by decide)
  have hS3 := cpiCalleeIsSigner_of_expected (inv := inv) (s0 := s) (infoPtr := B + 104) (idx := 3)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (Or.inr signed) (congrArg (·[3]?) metasEq) (by decide)
  have tokK : readPubkey sPre inv.progKeyPtr = splTokenProgId := kT.trans hTokId
  have amt : memReadU64 sPre.mem (inv.dataPtr + 1) = amount := d1
  have nVD : memEq32 sPre.mem vaultPda.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hKeyNe (kV.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have nMD : memEq32 sPre.mem mint.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hMintNeDest (kM.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have nVM : memEq32 sPre.mem vaultPda.keyPtr mint.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h =>
      hMintNeVault (kM.symm.trans (((memEq32_iff_readPubkey ..).mp h).symm.trans kV))
  have hResolved : resolveDefaultCpiInfos sPre.mem inv =
      some [expectedCpiInfo s (B + 104) vaultPda, expectedCpiInfo s (B + 104 + 56) mint,
        expectedCpiInfo s (B + 104 + 56 + 56) destTok, expectedCpiInfo s (B + 104) vaultPda] := by
    have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      simp [inv, beq_false_of_ne (ne 40 (by decide))]
    simp only [resolveDefaultCpiInfos, hGuard, Bool.false_eq_true, ↓reduceIte,
      show inv.metasLen.toNat = 4 from rfl, inv, metasEq, expectedCpiMetasList,
      expectedCpiInfosList, expectedCpiMeta, expectedCpiInfo, resolveCpiMetaInfos,
      List.find?_cons, memEq32_self, nVM, nVD, nMD]
  have hV72 := offsetNat vaultPda.dataPtr 72 72 rfl (by omega)
  have hV76 := offsetNat vaultPda.dataPtr 76 76 rfl (by omega)
  have hDelTag := hPreW.readU32_eq (p := vaultPda.dataPtr + 72) (by omega) (by omega) (by simp)
  have hDelPk := hPreW.readPubkey_eq (p := vaultPda.dataPtr + 76) (by omega) (by omega) (by simp)
  obtain ⟨hHand, hSrcB, hDstB⟩ := defaultCpiHandler_splTransferChecked_succeeds sPre.mem inv _ _ _ _ []
    ((isSplTokenV1Inv_iff_readPubkey ..).mpr tokK) (UInt64.le_refl 10) d0 hResolved hW0.1 hW2.1 hS3.1
    (meq (oV.trans hVaultOwn) tokK) (meq (oM.trans hMintOwn) tokK) (meq (oD.trans hDestOwn) tokK)
    hVaultSz hDestSz hMintSz (mI.trans hMintInit) (mDec.trans (hMintDec.trans d9.symm)) (vS.trans hVaultSt)
    (dS.trans hDestSt) (meq (vM.trans hVaultMint) kM) (meq (vM.trans hVaultMint) (dM.trans hDestMint))
    (vN.trans hVaultNN) (dN.trans hDestNN) (meq (vA.trans hVaultAuth) kV)
    (by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨tag, key⟩ := (Bool.and_eq_true _ _).mp h
      exact hVaultDelegate (hDelTag.symm.trans (beq_iff_eq.mp tag))
        (hDelPk.symm.trans (((memEq32_iff_readPubkey ..).mp key).trans kV)))
    nVD hDisjBal (show (vaultPda.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega)
    (show (destTok.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega)
    (amt ▸ (vB ▸ hBal : amount.toNat ≤ (splBalance sPre vaultPda).toNat))
    (amt ▸ (dB ▸ hNoOv : (splBalance sPre destTok).toNat + amount.toNat < 2 ^ 64))
  have hPriv : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid
    simp only [inv, show (decide ((1 : UInt64) > MAX_CPI_SIGNERS)) = false by decide,
      beq_false_of_ne (ne 40 (by decide)), sgNe,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl]
    rw [metasEq]
    simp only [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, List.all_cons,
      List.all_nil, List.find?_cons, expectedCpiInfo, memEq32_self, nVD, nMD]
    have cv := callerV (B + 104)
    have cd := callerD (B + 104 + 56 + 56)
    simp only [inv, expectedCpiInfo] at cv cd
    cases memEq32 sPre.mem vaultPda.keyPtr mint.keyPtr
    all_goals simp [cv, cd, hVaultW, hDestW, signed]
  generalize hPm : memWriteU64 _ _ _ = pm at hHand hSrcB hDstB
  simp only [expectedCpiInfo] at hPm hSrcB hDstB
  have pmOut (x : UInt64) (hv : ¬ inSpan (vaultPda.dataPtr + 64) 8 x) (hd : ¬ inSpan (destTok.dataPtr + 64) 8 x) :
      pm x = sPre.mem x := by
    rw [← hPm, memWriteU64_outside _ _ x _ (by omega) hd, memWriteU64_outside _ _ x _ (by omega) hv]
  have hPmW : WritesOnlyRanges sPre { sPre with mem := pm } [(vaultPda.dataPtr + 64, 8), (destTok.dataPtr + 64, 8)] :=
    fun x _ hOut => pmOut x (fun h => hOut ⟨_, List.mem_cons_self, h⟩)
      (fun h => hOut ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  have lowB (c : UInt64) (hc : c.toNat + 8 ≤ 344) : memReadU64 pm (B + c) = memReadU64 sPre.mem (B + c) := by
    have := offsetNat B c c.toNat rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := { sPre with mem := pm }) (s2 := sPre) (by omega) fun x hx => pmOut x
      (fun h => absurd (And.intro hx.2 h.1) (by omega)) fun h => absurd (And.intro hx.2 h.1) (by omega)
  have hG : cpiTotalDataIncrease sPre.mem pm inv inv.infos = 0 := by
    refine ConstructiveAuto.cpiNoGrowth _ _ _ _ fun info hi => ?_
    rw [← ConstructiveAuto.decodedDataLen sPre.mem _ 4 ((congrArg CpiInvocation.infos invEq).symm ▸ hi)]
    simp only [inv, expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals simp only [expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd]
    all_goals exact lowB _ (by decide)
  have hCpiPre : sPre.cpiHandler = defaultCpiHandler := cpiB.trans (cpiS.trans hCpi)
  have hPinned : cpiAccountInfosValid inv = true :=
    expectedCpiInfosList_valid s inv (B + 104) [vaultPda, mint, destTok, vaultPda] rfl (privB.trans privS)
      fun a ha => hSlots a (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        all_goals simp)
  have pmLen (a : AccountView) (ha : STACK_MEM_HI.toNat ≤ a.toNat) (nw : a.toNat + 88 ≤ 2 ^ 64)
      (dv : a.toNat + 88 ≤ vaultPda.toNat + 152 ∨ vaultPda.toNat + 160 ≤ a.toNat + 80)
      (dd : a.toNat + 88 ≤ destTok.toNat + 152 ∨ destTok.toNat + 160 ≤ a.toNat + 80) :
      memReadU64 pm (a + 80) = sPre.readU64 (a + 80) := by
    have := offsetNat a 80 80 rfl (by omega)
    exact hPmW.readU64_eq (p := a + 80) (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  simp only [spansDisjoint, c253, c170] at hVD hVM hDM
  have lenV := pmLen vaultPda hVaultHi (by omega) (Or.inl (by omega)) (by omega)
  have lenD := pmLen destTok hDestHi (by omega) (by omega) (Or.inl (by omega))
  have lenM := pmLen mint hMintHi (by omega) (by omega) (by omega)
  have hLens : cpiDataLensValid sPre.mem pm inv inv.infos = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hi
    simp only [inv, expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
    have check (a : AccountView) (p c sz : UInt64) (hc : c.toNat + 8 ≤ 344) (hp : p + 16 = B + c)
        (hiP : expectedCpiInfo s p a ∈ expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda])
        (hs : s.readU64 (a + 80) = sz)
        (same : sPre.readU64 (a + 80) = s.readU64 (a + 80)) (prop : memReadU64 pm (a + 80) = sPre.readU64 (a + 80))
        (fit : sz ≤ MAX_ACCOUNT_DATA_LEN) :
        (if !cpiMetaAllowsWrite sPre.mem inv (expectedCpiInfo s p a) ||
            !memEq32 sPre.mem (expectedCpiInfo s p a).ownerPtr inv.progKeyPtr then true
         else
           ((expectedCpiInfo s p a).dataLen == memReadU64 sPre.mem ((expectedCpiInfo s p a).lamportsPtr + 8)) &&
           ((expectedCpiInfo s p a).dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
           (memReadU64 pm (p + 16) == memReadU64 pm ((expectedCpiInfo s p a).lamportsPtr + 8)) &&
           ((memReadU64 pm (p + 16)).toNat ≤
             (expectedCpiInfo s p a).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
           (memReadU64 pm (p + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
      have buf : memReadU64 pm (p + 16) = sz := by
        have hD := ConstructiveAuto.decodedDataLen sPre.mem (B + 104) 4 (info := expectedCpiInfo s p a) (infos ▸ hiP)
        rw [hp, lowB c hc, ← hp]
        exact hD.trans hs
      split
      · rfl
      · simp only [expectedCpiInfo, ABI.accLamportsOffset, ABI.accDataLenOffset, u64_add_assoc, UInt64.reduceAdd]
        change (s.readU64 (a + 80) == sPre.readU64 (a + 80) && decide (s.readU64 (a + 80) ≤ MAX_ACCOUNT_DATA_LEN) &&
          (memReadU64 pm (p + 16) == memReadU64 pm (a + 80)) &&
          decide ((memReadU64 pm (p + 16)).toNat ≤ (s.readU64 (a + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
          decide (memReadU64 pm (p + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true
        rw [prop, same, hs, buf]
        simp [fit]
    have hA (p c : Ptr) (h : p + 16 = B + c := by simp only [u64_add_assoc, UInt64.reduceAdd]) : p + 16 = B + c := h
    rcases hi with rfl | rfl | rfl | rfl
    · exact check vaultPda (B + 104) 120 165 (by decide) (hA ..) (by simp [expectedCpiInfosList]) hVaultSz zV lenV
        (by decide)
    · exact check mint (B + 104 + 56) 176 82 (by decide) (hA ..) (by simp [expectedCpiInfosList]) hMintSz zM lenM
        (by decide)
    · exact check destTok (B + 104 + 56 + 56) 232 165 (by decide) (hA ..) (by simp [expectedCpiInfosList])
        hDestSz zD lenD (by decide)
    · exact check vaultPda (B + 104 + 56 + 56 + 56) 288 165 (by decide) (hA ..)
        (by simp [expectedCpiInfosList]) hVaultSz zV lenV (by decide)
  obtain ⟨sPost, hSys⟩ := LeanSVM.Verify.AgaveAuto.invoke_ok (s := sPre) (ip := B) (ap := B + 104) (al := 4)
    (by simpa only [u64_add_0] using ne 0 (by decide)) (fun _ => ne 104 (by decide)) (by decide)
    (invEq.symm ▸ hPriv) (invEq.symm ▸ hPinned) (invEq.symm ▸ hLens)
    (by simp [baseB, baseS, hBase]) (by rw [invEq, hCpiPre, hHand])
    (by
      intro h
      rw [cpiModeOf, linkedB, linkedS, hLinked] at h
      cases h)
    (by
      simp only [invEq, hG, u64_add_0, UInt64.le_refl, true_and]
      exact alB.trans alS ▸ hTxAlloc)
  obtain ⟨-, -, -, pm', hCall, -, -, -, -, hMem, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
  simp only [invEq, hCpiPre, hHand, Prod.mk.injEq, true_and] at hCall hMem
  subst hCall
  have post (a : UInt64) : sPost.mem a = pm a := by
    rw [hMem]
    split
    · rfl
    · exact (pmOut a (fun hv => ‹¬ _› (cpiAddrWritable_mono_mode _ _ _ _ _ (ConstructiveAuto.balanceWriteAllowed
        List.mem_cons_self hW0.1 (meq (oV.trans hVaultOwn) tokK) hVaultSz v64 hv)))
        fun hd => ‹¬ _› (cpiAddrWritable_mono_mode _ _ _ _ _ (ConstructiveAuto.balanceWriteAllowed
          (by simp [inv, expectedCpiInfosList]) hW2.1 (meq (oD.trans hDestOwn) tokK) hDestSz d64 hd))).symm
  have rdPost (p : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) : sPost.readU64 p = memReadU64 pm p :=
    readU64_eq_of_memEqRange (s2 := { sPre with mem := pm }) hp fun x _ => post x
  refine ⟨sPost, ?_,
    (rdPost (vaultPda.dataPtr + 64) (by omega)).trans ((amt ▸ hSrcB).trans (congrArg (· - amount) vB)),
    (rdPost (destTok.dataPtr + 64) (by omega)).trans ((amt ▸ hDstB).trans (congrArg (· + amount) dB)),
    fun x hx hv hd => by rw [post, pmOut x hv hd, pre x hx]⟩
  rw [ConstructiveAuto.tokenTransferCheckedSigned_eq_body]
  refine extend _ () sPost (ConstructiveAuto.transferBodyRun a0 a8 a16 a24 (runBuf (fun b infos => do
    let rc ← sysInvokeSignedC b infos 4 (s.stackSp - 104 + 88)
      (if (s.stackSp - 104 + 88) == 0 then 0 else 1)
    SolanaM.require (rc == 0) rc) () sPost ?_))
  rw [sgNe]
  exact bind_step hSys ((require_ok_iff ..).mpr ⟨rfl, rfl⟩)
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
