import Percolator.Verify.AbstractCoreCpiSplBase

/-! The shared `Dex` debit and SPL `TransferChecked` tail of the compiled Core withdraw handlers. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator
open Percolator.Verify.AbstractInsWithdrawExists

theorem core_dex_spl_tail {s s1 : SvmState} {dex subj tokProg vaultPda mint destTok : AccountView}
    {subjOff subjLen dTotOff amount err1 err2 : UInt64}
    (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hSubjSpan : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hSubjOff : 88 ≤ subjOff.toNat ∧ subjOff.toNat + 8 ≤ 408)
    (hDTotOff : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (hDisjSD : spansDisjoint subj (88 + subjLen) dex 224)
    (hDisjSV : spansDisjoint subj (88 + subjLen) vaultPda 253)
    (hDisjSM : spansDisjoint subj (88 + subjLen) mint 170)
    (hDisjSDt : spansDisjoint subj (88 + subjLen) destTok 253)
    (hDisjST : spansDisjoint subj (88 + subjLen) tokProg 88)
    (hFrame1 : MemStackOr s s1 (inSpan (AccountView.dataPtr subj + subjOff) 8))
    (hCfg1 : CoreCfgEq s s1) (hBaseOk : CoreBaselineOk s dex subj subjLen)
    (hDTotGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat)
    (hVBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hRoom1 : StackRoom s1 449) :
    ∃ s',
      (do
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr subj + subjOff) = s1.readU64 (AccountView.dataPtr subj + subjOff) ∧
      s'.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have ⟨hDx1, hDx2⟩ := spl.dexSpan
  have ⟨hSb1, hSb2⟩ := hSubjSpan
  have := dataPtr_toNat_of_lt (a := dex) (by uomega)
  have := dataPtr_add_toNat (a := subj) (off := subjOff) (by uomega)
  have := dataPtr_add_toNat (a := dex) (off := dTotOff) (by uomega)
  have := dataPtr_add_toNat (a := dex) (off := DexOff.vaultBalance) (by uomega)
  have := dataPtr_add_toNat (a := dex) (off := 88) (by uomega)
  have := dataPtr_add_toNat (a := subj) (off := 88) (by uomega)
  have := u64_add_toNat_noWrap (a := 88) (b := subjLen) (by uomega)
  have hDexRd1 : ∀ {off : UInt64}, off.toNat + 8 ≤ 136 →
      s1.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) := fun {off} _ => by
    have := dataPtr_add_toNat (a := dex) (off := off) (by uomega)
    exact readU64_outside_writes hFrame1 ⟨by uomega, by uomega⟩ fun x hx hw => by
      unfold inSpan at hx hw
      rcases hDisjSD with _ | _
      all_goals uomega
  have hDTot1 := hDexRd1 (off := dTotOff) (by uomega)
  let s2 := s1.writeU64 (AccountView.dataPtr dex + dTotOff) (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount)
  have hStep2 : LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1 s1 =
      .ok (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount) s2 := by
    simpa only [hDTot1] using (fwd_subU64AtErr (AccountView.dataPtr dex) dTotOff amount err1 s1
      (hDTot1.symm ▸ hDTotGe) (by uomega)).run
  have hDisjDTotVb : spansDisjoint (AccountView.dataPtr dex + dTotOff) 8
      (AccountView.dataPtr dex + DexOff.vaultBalance) 8 := Or.inr (by uomega)
  have hDVB2 : s2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    (readU64_writeU64_disjoint_span s1 _ _ _ (by uomega) (by uomega) hDisjDTotVb).trans (hDexRd1 (by decide))
  let s3 := s2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
    (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount)
  have hStep3 : LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2 =
      .ok (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount) s3 := by
    simpa only [hDVB2] using (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2
      (hDVB2.symm ▸ hVBalGe) (by uomega)).run
  have hFr13 : MemStackOr s1 s3 (fun x => inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x) :=
    (memStackOr_writeU64 _ (by uomega)).trans (memStackOr_writeU64 _ (by uomega))
  have hExactPre : MemStackOr s s3 (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x) :=
    (hFrame1.trans hFr13).weaken fun _ hx =>
      hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  have hCorePre : MemStackOr s s3 (coreWriteFoot dex subj) :=
    hExactPre.weaken fun x hx => by
      unfold coreWriteFoot inSpan
      unfold inSpan at hx
      rcases hx with h | h | h
      · exact .inr ⟨by uomega, by uomega⟩
      all_goals exact .inl ⟨by uomega, by uomega⟩
  have hCfg : CoreCfgEq s s3 := hCfg1.of_writeU64.of_writeU64
  have mkKeep : ∀ {a sz : UInt64}, inAccMem a sz.toNat →
      spansDisjoint dex 224 a sz → spansDisjoint subj (88 + subjLen) a sz →
      AccMemUnchanged s3 s a sz := fun {a sz} hSp hD hS x hx =>
    (hCorePre.accMemUnchanged hSp (coreWriteFoot_avoids_sub spl.dexSpan hSubjSpan hSubjGe hD hS) x hx).symm
  have keepV := mkKeep spl.vaultSpan spl.disjDV hDisjSV
  have keepA : AccMemUnchanged s3 s vaultPda 88 := fun x hx =>
    keepV x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
  have keepDex176 : AccMemUnchanged s3 s dex 176 := fun x hx =>
    (hCorePre.accMemUnchanged ⟨hDx1, Nat.lt_of_le_of_lt (by uomega) hDx2⟩
      (coreWriteFoot_avoids_dexPrefix (base := dex) (sz := 176) spl.dexSpan (Nat.le_refl _) (Nat.le_refl _)
        hSubjSpan hSubjGe (spansDisjoint_symm hDisjSD)) x hx).symm
  have hVault88 : inAccMem vaultPda 88 := ⟨spl.vaultSpan.1, Nat.lt_of_le_of_lt (by uomega) spl.vaultSpan.2⟩
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mDec, vS, dS, vM, dM, vA, vP, vN, dN,
      vDel, bV, bD⟩ :=
    SplTransport.acct_reads (mkKeep spl.tokSpan spl.disjDT hDisjST) keepV (mkKeep spl.mintSpan spl.disjDM hDisjSM)
      (mkKeep spl.destSpan spl.disjDD hDisjSDt) keepA spl.tokSpan spl.vaultSpan spl.mintSpan spl.destSpan hVault88
  have hD8 : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := u64_add_toNat_noWrap (by uomega)
  have hKeyDex : readPubkey s3 (AccountView.keyPtr dex) = accKey s dex :=
    readPubkey_eq_of_memEqRange (by uomega) fun x hx =>
      keepDex176 x ⟨Nat.le_trans (by uomega) hx.1, Nat.lt_of_lt_of_le hx.2 (by uomega)⟩
  have hBaseW : s3.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s3.cpiBaselineMem.getD s3.mem) s3.mem s3.callerProgramId s3.cpiBaselineSlots = true ∧
      ∀ sl ∈ s3.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 (s3.cpiBaselineMem.getD s3.mem) (sl.1 + 80)).toNat < 2 ^ 64 := fun hSome => by
    obtain ⟨bmem, hbEq, hValidS, hAllSl⟩ := hBaseOk (hCfg.base ▸ hSome)
    rw [hCfg.base, hbEq, hCfg.cid, hCfg.slots]
    dsimp only [Option.getD]
    refine ⟨?_, fun sl hsl => ⟨(hAllSl sl hsl).1, (hAllSl sl hsl).2.1⟩⟩
    unfold cpiDirectDiffValid at hValidS ⊢
    rw [List.all_eq_true] at hValidS ⊢
    intro sl hsl
    obtain ⟨hSlLo, hSlNW, hCase⟩ := hAllSl sl hsl
    have hsOk := hValidS sl hsl
    dsimp only at hsOk ⊢
    rcases hCase with ⟨hWTrue, hOwnEq, hAv80⟩ | ⟨hDjD, hDjS⟩
    · have := u64_add_toNat_noWrap (a := sl.1) (b := 80) (by uomega)
      have hLenEq : memReadU64 s3.mem (sl.1 + 80) = memReadU64 s.mem (sl.1 + 80) :=
        readU64_outside_writes hCorePre ⟨by uomega, by uomega⟩ hAv80
      simpa only [hWTrue, Bool.not_true, Bool.false_eq_true, hOwnEq, ↓reduceIte, hLenEq] using hsOk
    · have := u64_add_toNat_noWrap (a := 88) (b := memReadU64 bmem (sl.1 + 80)) (by uomega)
      have hKeepSl := mkKeep ⟨hSlLo, by uomega⟩ (spansDisjoint_symm hDjD) (spansDisjoint_symm hDjS)
      have hRng : ∀ (off : UInt64) (len : Nat), off.toNat + len ≤ 88 + (memReadU64 bmem (sl.1 + 80)).toNat →
          memEqRangeBool bmem s3.mem (sl.1 + off) len = memEqRangeBool bmem s.mem (sl.1 + off) len :=
        fun off len _ => by
          have := u64_add_toNat_noWrap (a := sl.1) (b := off) (by uomega)
          exact memEqRangeBool_congr_right len (sl.1 + off) (by uomega) fun x _ _ => hKeepSl x ⟨by uomega, by uomega⟩
      rw [hRng 40 32 (by uomega), hRng 88 _ (by uomega),
        readU64_of_accKeep hKeepSl (off := 72) (by uomega) (by uomega),
        readU64_of_accKeep hKeepSl (off := 80) (by uomega) (by uomega)]
      exact hsOk
  have hInp : TransferInputsGeneral s3 tokProg vaultPda mint destTok vaultPda amount
      (s.mem (AccountView.dataPtr dex + DexOff.decimals)) :=
    { handler := hCfg.cpi.trans spl.handler, budget := hCfg.alloc.symm ▸ spl.budget
      tokenSpan := spl.tokSpan, sourceSpan := spl.vaultSpan, mintSpan := spl.mintSpan
      destSpan := spl.destSpan, authoritySpan := hVault88, tokenKey := kT.trans spl.tokKey
      sourceOwner := oV.trans spl.vaultOwn, mintOwner := oM.trans spl.mintOwn, destOwner := oD.trans spl.destOwn
      sourceSize := zV.trans spl.vaultSz, mintSize := zM.trans spl.mintSz, destSize := zD.trans spl.destSz
      sourceWritable := by simpa [SplTokenSpecs.accCallerWritable, hCfg.priv, wV] using spl.vaultWritable
      destWritable := by simpa [SplTokenSpecs.accCallerWritable, hCfg.priv, wD] using spl.destWritable
      mintInitialized := mI.trans spl.mintInit, mintDecimals := mDec.trans spl.mintDec
      sourceInitialized := vS.trans spl.vaultInit, destInitialized := dS.trans spl.destInit
      sourceMint := vM.trans (spl.vaultMint.trans kM.symm), destMint := dM.trans (spl.destMint.trans kM.symm)
      sourceNonNative := vN.trans spl.vaultNN, destNonNative := dN.trans spl.destNN
      sourceAuthority := vA.trans (spl.vaultAuth.trans kA.symm)
      noMatchingDelegate := by simpa [vDel, vP, kA] using spl.noDel
      distinct := fun he => spl.destNeVault.symm ((kV.symm.trans he).trans kD)
      mintDistinct := fun he => spl.mintNeDest ((kM.symm.trans he).trans kD)
      srcMintDistinct := fun he => spl.vaultNeMint ((kV.symm.trans he).trans kM)
      authCanonical := ⟨fun _ => rfl, fun h => absurd ((kA.symm.trans h).trans kD) spl.destNeVault.symm,
        fun h => absurd ((kA.symm.trans h).trans kM) spl.vaultNeMint⟩
      balanceDisjoint := spl.disjBal, srcDstDisjoint := spl.disjVD, srcMintDisjoint := spl.disjVM
      dstMintDisjoint := spl.disjDMt, debit := bV.symm ▸ spl.debit, credit := bD.symm ▸ spl.credit
      baseline := hBaseW, directMode := hCfg.linked ▸ spl.directMode
      callerSlots := fun a ha => by
        simpa [CallerAccount, hCfg.priv] using spl.slots a (by grind) }
  obtain ⟨s', hSplRun, hPost⟩ := tokenTransferCheckedSigned_exec_ok_general hInp hRoom1
    (tag := TAG_DEX_VAULT) (seed := AccountView.keyPtr dex) (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump))
    ⟨Nat.le_trans hDx1 (by uomega), Nat.lt_of_le_of_lt (by uomega) hDx2⟩
    (hCfg.cid ▸ spl.callerLen) (by simpa only [hCfg.cid, kV, hKeyDex] using spl.pda) (kV.symm ▸ spl.offCurve)
  have hDexPreByte : ∀ (off : UInt64), off.toNat < 88 →
      s3.mem (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := fun off _ => by
    have := dataPtr_add_toNat (a := dex) (off := off) (by uomega)
    exact keepDex176 _ ⟨by uomega, by uomega⟩
  have hTailDex : ∀ (off : UInt64), off.toNat + 8 ≤ 136 →
      s'.readU64 (AccountView.dataPtr dex + off) = s3.readU64 (AccountView.dataPtr dex + off) := fun off _ => by
    have := dataPtr_add_toNat (a := dex) (off := off) (by uomega)
    exact readU64_outside_writes hPost.memory ⟨by uomega, by uomega⟩
      (avoids_transferBalanceWrites spl.vaultSpan spl.destSpan ⟨by uomega, by uomega⟩ spl.disjDV spl.disjDD)
  refine ⟨s', ?_, ?_,
    (hTailDex dTotOff (by uomega)).trans ((readU64_writeU64_disjoint_span s2 _ _ _ (by uomega) (by uomega)
      (spansDisjoint_symm hDisjDTotVb)).trans (SvmState.readU64_writeU64_same s1 _ _)),
    (hTailDex _ (by decide)).trans (SvmState.readU64_writeU64_same s2 _ _),
    hPost.sourceBalance.trans (congrArg (· - amount) bV),
    hPost.destBalance.trans (congrArg (· + amount) bD),
    (hExactPre.trans hPost.memory).weaken fun _ hx =>
      hx.elim (fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
        (Or.inr ∘ Or.inr ∘ Or.inr),
    fun hSome => tokenTransferCheckedSigned_ok_baseline hSplRun (hCfg.base ▸ hSome)⟩
  · refine bind_step hStep2 (bind_step hStep3
      (bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))
    dsimp only [SvmState.readU8]
    rw [hDexPreByte DexOff.decimals (by decide), hDexPreByte DexOff.vaultBump (by decide)]
    exact hSplRun
  · exact (readU64_outside_writes hPost.memory ⟨by uomega, by uomega⟩
      (avoids_transferBalanceWrites spl.vaultSpan spl.destSpan
        (p := AccountView.dataPtr subj + subjOff) (sz := 8) ⟨by uomega, by uomega⟩ hDisjSV hDisjSDt)).trans
      (readU64_outside_writes hFr13 ⟨by uomega, by uomega⟩ <| by
        rintro x hx (hw | hw)
        all_goals unfold inSpan at hx hw
        all_goals rcases hDisjSD with _ | _
        all_goals uomega)

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
