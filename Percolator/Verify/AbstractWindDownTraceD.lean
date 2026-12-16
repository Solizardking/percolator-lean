import Percolator.Verify.AbstractWindDownTraceC

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
section Op7Steps
/-- State-level Core Op 7 liveness on flat portfolios. -/
theorem op7_core_withdraw_flat {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, 0, ix, progId) s) (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat)
    (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (_hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (_hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hVaultCallerW : accCallerWritable s vaultPda = true) (hDestCallerW : accCallerWritable s destTok = true)
    (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hMintNeV : accKey s mint ≠ accKey s vaultPda)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (hFlat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
    (hCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
      (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl +
      PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72) = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
        amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hDS : (88 + DexOff.size).toNat = 224 := rfl
  have hPS : (88 + PflOff.size).toNat = 1064 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have c253 : (253 : UInt64).toNat = 253 := rfl
  have dp : dex.toNat + 224 ≤ pfl.toNat ∨ pfl.toNat + 1064 ≤ dex.toNat := hDisjDP
  have hDD := dataPtr_toNat_of_lt (a := dex) (by omega)
  have hFD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked, hClkHi⟩ :=
    op7_clock s (by omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by omega), h40]
  obtain ⟨sF, prep, hFSp, hFCpi, hFCid, hFAl, hFPriv, hFBase, hFLinked⟩ : ∃ t, freshContext progId pure sClk = .ok
    (sClk.stackSp - 40) t ∧ t.stackSp = sClk.stackSp - 40 ∧ t.cpiHandler = sClk.cpiHandler ∧
      t.callerProgramId = sClk.callerProgramId ∧ t.txDataAllocated = sClk.txDataAllocated ∧
      t.callerSlotPrivileges = sClk.callerSlotPrivileges ∧ t.cpiBaselineMem = sClk.cpiBaselineMem ∧
      t.linkedCalleeProgs = sClk.linkedCalleeProgs := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFN : sF.stackSp.toNat = s.stackSp.toNat - 80 := by
    rw [hFSp, u64_sub_toNat_noWrap (by omega), h40, hClkN]
    omega
  have hFS : WritesOnlyRanges s sF [] := fun x hx _ =>
    (freshContext_frame (by omega) (by omega) prep x fun h => h.elim (by omega) id).trans (hClkHi x hx)
  have hLoop := op7_flatLoop (ctx := sClk.stackSp - 40) (slot := s.slot) (by omega) (by omega)
    (fun x hx => hFS x hx (by simp)) hFlat 8 0 rfl
  have rdF (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := offsetNat (AccountView.dataPtr pfl) off off.toNat rfl (by omega)
    exact hFS.readU64_eq (by omega) (by omega) (by simp)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tot := AccountView.dataPtr dex + DexOff.totalCapital
  let bal := AccountView.dataPtr dex + DexOff.vaultBalance
  have hcap : cap.toNat = pfl.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  have htot : tot.toNat = dex.toNat + 184 := (offsetNat _ _ 96 rfl (by omega)).trans (by omega)
  have hbal : bal.toNat = dex.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  let sW1 := sF.writeU64 cap (s.readU64 cap - amount)
  let sW2 := sW1.writeU64 tot (sW1.readU64 tot - amount)
  let sW3 := sW2.writeU64 bal (sW2.readU64 bal - amount)
  have hW1 : WritesOnlyRanges s sW1 [(cap, 8)] :=
    (hFS.trans (WritesOnlyRanges.writeU64 sF cap _ (by omega))).weaken (by simp)
  have hW2 : WritesOnlyRanges s sW2 [(cap, 8), (tot, 8)] :=
    (hW1.trans (WritesOnlyRanges.writeU64 sW1 tot _ (by omega))).weaken (by simp)
  have hW : WritesOnlyRanges s sW3 [(cap, 8), (tot, 8), (bal, 8)] :=
    (hW2.trans (WritesOnlyRanges.writeU64 sW2 bal _ (by omega))).weaken (by simp)
  have rdTot : sW1.readU64 tot = s.readU64 tot :=
    hW1.readU64_eq (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, trivial⟩)
  have rdBal : sW2.readU64 bal = s.readU64 bal :=
    hW2.readU64_eq (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  have keep {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (dD : dex.toNat + 224 ≤ a.toNat ∨ a.toNat + sz.toNat ≤ dex.toNat)
      (dP : pfl.toNat + 1064 ≤ a.toNat ∨ a.toNat + sz.toNat ≤ pfl.toNat) : AccMemUnchanged s sW3 a sz :=
    hW.accMemUnchanged lo
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  have keepDex : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged hDexHi
    (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  obtain ⟨kV, kM, kD, kT, kX, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, wV, wD, zV, zM, zD⟩ :=
    acctReads (keep hVaultHi hDisjDV hDisjPV) (keep hMintHi hDisjDM hDisjPM) (keep hDestHi hDisjDD hDisjPD)
      (keep hTokHi hDisjDT hDisjPT) keepDex (by omega) hTokNW hVaultNW hMintNW hDestNW
  have spW : sW3.stackSp.toNat = s.stackSp.toNat - 80 := hFN
  have privW : sW3.callerSlotPrivileges = s.callerSlotPrivileges := hFPriv.trans hClkPriv
  obtain ⟨sCpi, hCpiRun, hCpiV, hCpiD, hCpiFr⟩ := tokenTransferCheckedSigned_succeeds_agave (s := sW3)
    (tagU32 := TAG_DEX_VAULT) (hFCpi.trans (hClkCpi.trans hCpi))
    (hFBase.trans (hClkBase.trans hBase)) (hFLinked.trans (hClkLinked.trans hLinked))
    (fun a ha => ⟨(hSlots a ha).1, (hSlots a ha).2.1, by simpa only [privW] using (hSlots a ha).2.2⟩)
    (by omega) (by omega) (hFAl.trans hClkAl ▸ hTxAlloc) (hFCid.trans hClkCid ▸ hCallerL) hDexHi (by omega)
    hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
    ((op7_callerWritable_eq privW wV).trans hVaultCallerW)
    ((op7_callerWritable_eq privW wD).trans hDestCallerW) (kT.trans hTokId) (oV.trans hVaultOwn) (oM.trans hMintOwn)
    (oD.trans hDestOwn) (zV.trans hVaultSz) (zM.trans hMintSz) (zD.trans hDestSz) (mI.trans hMintInit)
    (mDec.trans hMintDec) (vS.trans hVaultSt) (dS.trans hDestSt) (vM.trans (hVaultMint.trans kM.symm))
    (dM.trans (hDestMint.trans kM.symm)) (vN.trans hVaultNN) (dN.trans hDestNN)
    (op7_delegate_of_unchanged (keep hVaultHi hDisjDV hDisjPV) ⟨hVaultHi, by omega⟩ kV hVaultDelegate)
    (vA.trans (hVaultAuth.trans kV.symm)) (fun h => hDestNeV (kD.symm.trans (h.symm.trans kV)))
    (fun h => hMintNeD (kM.symm.trans (h.trans kD)))
    (fun h => hMintNeV (kM.symm.trans (h.trans kV)))
    hDisjVD hVD hVM hDM (vB.symm ▸ hSplBal) (dB.symm ▸ hSplNoOv)
    (kX.symm ▸ kV.symm ▸ (hFCid.trans hClkCid).symm ▸ hPda) (kV.symm ▸ hPdaOffCurve)
  have hVD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hTD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have hV64 := offsetNat vaultPda.dataPtr 64 64 rfl (by omega)
  have hD64 := offsetNat destTok.dataPtr 64 64 rfl (by omega)
  have dexByte (off : UInt64) (fit : off.toNat < 88) :
      sW3.readU8 (dex.dataPtr + off) = s.mem (dex.dataPtr + off) := by
    have := offsetNat dex.dataPtr off off.toNat rfl (by omega)
    exact hW.readU8_eq (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  have hCpiW : WritesOnlyRanges sW3 sCpi [(vaultPda.dataPtr + 64, 8), (destTok.dataPtr + 64, 8)] :=
    fun x hx hOut => hCpiFr x hx (fun h => hOut ⟨_, List.mem_cons_self, h⟩)
      (fun h => hOut ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  have cpiRd (p a sz : UInt64) (dv : a.toNat + sz.toNat ≤ vaultPda.toNat ∨ vaultPda.toNat + 253 ≤ a.toNat)
      (dd : a.toNat + sz.toNat ≤ destTok.toNat ∨ destTok.toNat + 253 ≤ a.toNat) (lo : a.toNat ≤ p.toNat)
      (hi : p.toNat + 8 ≤ a.toNat + sz.toNat) (hs : STACK_MEM_HI.toNat ≤ a.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) :
      sCpi.readU64 p = sW3.readU64 p :=
    hCpiW.readU64_eq (by omega) nw
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  have skip {u : SvmState} {p q v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
      (d : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) : (u.writeU64 p v).readU64 q = u.readU64 q :=
    readU64_writeU64_disjoint_span u p q v hp hq d
  refine ⟨sCpi, ?_, ?_, ?_, ?_, hCpiV.trans (congrArg (· - amount) vB), hCpiD.trans (congrArg (· + amount) dB),
    fun x hx hc ht hb hv hd => (hCpiFr x hx hv hd).trans (hW x hx (by
      simp only [inAnyRange_cons, inAnyRange_nil, or_false, inSpanNat]
      rintro (h | h | h)
      · exact hc h
      · exact ht h
      · exact hb h))⟩
  · unfold Core.VaultOps.handleWithdrawCollateral
    refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
    refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
    refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩)
      (bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
    refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
    refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩)
      (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
    refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault hMintOwn hVaultOwn) ?_
    refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
    rw [hAmtLoad]
    refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
    refine freshContext_continue prep (bind_step hLoop (op7_ld64 ?_))
    have rCap : sF.readU64 (pfl.dataPtr + PortfolioHeader.capitalOff) = s.readU64 cap := rdF _ (by decide)
    have rLm : sF.readU64 (pfl.dataPtr + PortfolioHeader.totalLockedMmOff) =
        s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := rdF _ (by decide)
    have hRem : (s.readU64 cap - amount).toNat = (s.readU64 cap).toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
    refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap.symm ▸ hCapGe)) ?_
    rw [rCap]
    refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ hRem.symm ▸ hNoOvTot)) (op7_ld64 ?_))
    refine op7_req (by
      rw [rLm, rdF PortfolioHeader.totalImOff (by decide)]
      simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (hRem ▸ hNoOvTot : _ < 2 ^ 64), hRem] using hImOk) ?_
    have spanT : tot.toNat + 8 ≤ 2 ^ 64 := by omega
    have spanB : bal.toNat + 8 ≤ 2 ^ 64 := by omega
    refine op7_st64 (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.totalCapital amount Err.arithmeticOverflow sW1
      (rdTot.symm ▸ hTotCapGe) spanT).run (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.vaultBalance amount
      Err.arithmeticOverflow sW2 (rdBal.symm ▸ hVaultBalGe) spanB).run (op7_ld8 (op7_ld8 ?_))))
    rw [dexByte _ (by decide), dexByte _ (by decide)]
    exact hCpiRun
  · exact (cpiRd cap pfl (88 + PflOff.size) hDisjPV hDisjPD (by omega) (by omega) hPflHi (by omega)).trans
      ((skip (by omega) (by omega) (by omega)).trans ((skip (by omega) (by omega) (by omega)).trans
        (SvmState.readU64_writeU64_same ..)))
  · rw [cpiRd tot dex (88 + DexOff.size) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdTot]
    exact (skip (by omega) (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  · rw [cpiRd bal dex (88 + DexOff.size) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdBal]
    exact SvmState.readU64_writeU64_same ..
end Op7Steps
section Op13
open Percolator.Core.Kernels.Specs
theorem bind_totP {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {P : SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ P u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ P u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
theorem bind_totQ {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {Q : β → SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ Q b u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ Q b u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
set_option hygiene false in
macro "qL " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "qM " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
-- Each generated lemma keeps the public binder order and record-update postcondition.
local macro "ctx_setters " type:ident ptr:ident valid:ident value:ident lift:ident
    "[" fields:ident,* "]" " width " width:ident : command => do
  let mut commands := #[]
  for field in fields.getElems do
    let member := field.getId.toString
    let setter := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("set_" ++ member))
    let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_set_" ++ member))
    let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_set_" ++ type.getId.toString ++ "_" ++ member))
    let (hd, hm, hh, hl) ← match type.getId with
      | `Leg => pure (← `(D), ← `(M), ← `(H), ← `({ L with $field:ident := v }))
      | `Market => pure (← `(D), ← `({ M with $field:ident := v }), ← `(H), ← `(L))
      | _ => pure (← `(D), ← `(M), ← `({ H with $field:ident := v }), ← `(L))
    let position ← if ptr.getId == `lp then `(lp) else if ptr.getId == `m then `(m) else `(p)
    commands := commands.push (← `(command|
      theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
          {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : $width) :
          ∃ s', $setter $position v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
            Ctx s0 s' d m p lp $hd $hm $hh $hl := by
        obtain ⟨updated, writes⟩ := $reader $position v s _ (f.$valid:ident) rfl
        exact ⟨_, rfl, rfl, c.$lift:ident f (by decide) (by decide) (c.$value:ident ▸ updated) writes⟩))
  return ⟨Lean.mkNullNode commands⟩
ctx_setters Leg lp vl rl wL
  [cachedMm, cachedIm, lastRefreshSlot, lockedMm, entryK, rawBasis, posPnl] width UInt64
ctx_setters Leg lp vl rl wL [bankruptMark, postOracle, side] width UInt8
ctx_setters PortfolioHeader p vp rh wH [totalMm, totalIm, capital] width UInt64
ctx_setters Market m vm rm wM [rawBasisLong, rawBasisShort, adlLong, adlShort, oiLong, oiShort] width UInt64
end Op13
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
