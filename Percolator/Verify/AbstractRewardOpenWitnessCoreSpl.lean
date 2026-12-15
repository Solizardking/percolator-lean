import Percolator.Verify.TypedCoreCpiDischarge

/-!
SPL-tail and footprint helpers for constructive execution of Core `handleClaimReward`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessCoreSpl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Verify.TypedCoreCpiDischarge

theorem dp_add {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hD]

private theorem invoke_base {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

private theorem spl_base {s t : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (h : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s = .ok () t)
    (hB : s.cpiBaselineMem.isSome = true) :
    t.cpiBaselineMem = some t.mem := by
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 auth
        let sb := sbuf + 32
        let sa := sbuf + 40
        storeU32 sb 0 tag
        storeU8 sb 4 bump
        storeU64 sa 0 sb
        storeU64 sa 8 4
        storeU64 sa 16 seed
        storeU64 sa 24 32
        storeU64 sa 32 (sb + 4)
        storeU64 sa 40 1
        storeU64 (sbuf + 88) 0 sa
        storeU64 (sbuf + 88) 8 3
        SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec (sbuf + 88)) s := rfl
  rw [hDef] at h
  unfold SplTokenSpecs.mirrorExecTransferChecked CPI.writeMeta CPI.writeAccountInfo
    CPI.writeInstruction AccountView.dataLen stackAlloc rawStackAlloc storeU64 storeU32 storeU8
    loadU64 rawStoreU64 rawStoreU32 rawStoreU8 rawLoadU64 rawLoadU8 at h
  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at h
  split at h
  · rename_i rc s33 h33
    obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
    have hW64 : ∀ (st : SvmState) p v, (st.writeU64 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    have hW32 : ∀ (st : SvmState) p v, (st.writeU32 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    have hW8 : ∀ (st : SvmState) p v, (st.writeU8 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    rw [invoke_base h33]
    simp only [hW64, hW32, hW8, hB, ↓reduceIte]
  · cases h

private theorem memEqRng_congr (len : Nat) (base : UInt64) {bmem m1 m2 : UInt64 → UInt8}
    (hNW : base.toNat + len ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + len → m1 x = m2 x) :
    memEqRangeBool bmem m1 base len = memEqRangeBool bmem m2 base len := by
  induction len generalizing base with
  | zero => simp [memEqRangeBool]
  | succ n ih =>
    have hCur : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    cases n with
    | zero => simp [memEqRangeBool, hCur]
    | succ m =>
      have h1 : (base + 1).toNat = base.toNat + 1 := u64_add_toNat_noWrap (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
      have hRec := ih (base + 1) (by omega) fun x hx1 hx2 => hEq x (by omega) (by omega)
      change (bmem base == m1 base && memEqRangeBool bmem m1 (base + 1) (m + 1)) =
        (bmem base == m2 base && memEqRangeBool bmem m2 (base + 1) (m + 1))
      rw [hCur, hRec]

private theorem u64_keep {sW s : SvmState} {b sz off : UInt64}
    (hK : AccMemUnchanged sW s b sz) (hNW : b.toNat + sz.toNat < 2 ^ 64)
    (hFit : off.toNat + 8 ≤ sz.toNat) :
    memReadU64 sW.mem (b + off) = memReadU64 s.mem (b + off) :=
  memReadU64_eq_of_8bytes_ptrs fun k hk => by
    have h1 : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h2 : (b + off + UInt64.ofNat k).toNat = b.toNat + off.toNat + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
    exact hK _ ⟨by omega, by omega⟩

theorem foot_avoids_sub {dex mkt a : AccountView} {sz : UInt64}
    (hDx : inAccMem dex 224) (hMk : inAccMem mkt (88 + MktOff.size.toNat))
    (hD : spansDisjoint dex 224 a sz) (hM : spansDisjoint mkt (88 + MktOff.size) a sz) :
    Avoids a sz (coreWriteFoot dex mkt) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hMSz : MktOff.size.toNat = 464 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hDx2 := hDx.2
  have hMk2 := hMk.2
  have hD88 := dp_add (a := dex) (off := 88) (by omega)
  have hM88 := dp_add (a := mkt) (off := 88) (by omega)
  intro x hx hw
  unfold inSpan at hx
  unfold coreWriteFoot inSpan at hw
  unfold spansDisjoint at hD hM
  have : (224 : UInt64).toNat = 224 := rfl
  have : (48 : UInt64).toNat = 48 := rfl
  have : (320 : UInt64).toNat = 320 := rfl
  rcases hw with hw | hw
  · rcases hD with h | h
    all_goals omega
  · rcases hM with h | h
    all_goals omega

theorem foot_avoids_dex176 {dex mkt : AccountView}
    (hDx : inAccMem dex 224) (hMk : inAccMem mkt (88 + MktOff.size.toNat))
    (hDM : spansDisjoint dex 224 mkt (88 + MktOff.size)) :
    Avoids dex 176 (coreWriteFoot dex mkt) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hMSz : MktOff.size.toNat = 464 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hDx2 := hDx.2
  have hMk2 := hMk.2
  have hD88 := dp_add (a := dex) (off := 88) (by omega)
  have hM88 := dp_add (a := mkt) (off := 88) (by omega)
  intro x hx hw
  unfold inSpan at hx
  unfold coreWriteFoot inSpan at hw
  unfold spansDisjoint at hDM
  have : (176 : UInt64).toNat = 176 := rfl
  have : (224 : UInt64).toNat = 224 := rfl
  have : (320 : UInt64).toNat = 320 := rfl
  rcases hw with hw | hw
  · omega
  · rcases hDM with h | h
    all_goals omega

/-- Constructive SPL transfer tail after Core writes `mkt.rewardAccrued` and `dex` buckets. -/
theorem core_spl_tail {s sW : SvmState} {dex mkt tokProg vaultPda mint destTok : AccountView}
    {amount : UInt64} (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hMk : inAccMem mkt (88 + MktOff.size.toNat))
    (hDM : spansDisjoint dex 224 mkt (88 + MktOff.size))
    (hMV : spansDisjoint mkt (88 + MktOff.size) vaultPda 253)
    (hMM : spansDisjoint mkt (88 + MktOff.size) mint 170)
    (hMD : spansDisjoint mkt (88 + MktOff.size) destTok 253)
    (hMT : spansDisjoint mkt (88 + MktOff.size) tokProg 88)
    (hFr : MemStackOr s sW (coreWriteFoot dex mkt))
    (hCpi : sW.cpiHandler = s.cpiHandler) (hAl : sW.txDataAllocated = s.txDataAllocated)
    (hCid : sW.callerProgramId = s.callerProgramId)
    (hPr : sW.callerSlotPrivileges = s.callerSlotPrivileges)
    (hBs : sW.cpiBaselineMem = s.cpiBaselineMem) (hSl : sW.cpiBaselineSlots = s.cpiBaselineSlots)
    (hLk : sW.linkedCalleeProgs = s.linkedCalleeProgs)
    (hBOk : CoreBaselineOk s dex mkt MktOff.size) (hRm : StackRoom sW 449) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount
        (s.mem (AccountView.dataPtr dex + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) sW =
        .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr sW s' (transferBalanceWrites vaultPda destTok) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h176 : (176 : UInt64).toNat = 176 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have mkKeep : ∀ {a sz : UInt64}, inAccMem a sz.toNat →
      spansDisjoint dex 224 a sz → spansDisjoint mkt (88 + MktOff.size) a sz →
      AccMemUnchanged sW s a sz := fun {a sz} hSp hD hM x hx =>
    (hFr.accMemUnchanged hSp (foot_avoids_sub spl.dexSpan hMk hD hM) x hx).symm
  have kV := mkKeep spl.vaultSpan spl.disjDV hMV
  have kM := mkKeep spl.mintSpan spl.disjDM hMM
  have kD := mkKeep spl.destSpan spl.disjDD hMD
  have kT := mkKeep spl.tokSpan spl.disjDT hMT
  have hDx1 := spl.dexSpan.1
  have hDx2 := spl.dexSpan.2
  have hV1 := spl.vaultSpan.1
  have hV2 := spl.vaultSpan.2
  have kA : AccMemUnchanged sW s vaultPda 88 := fun x hx => kV x ⟨hx.1, by
    have := hx.2
    omega⟩
  have kDx : AccMemUnchanged sW s dex 176 := fun x hx =>
    (hFr.accMemUnchanged ⟨hDx1, by omega⟩ (foot_avoids_dex176 spl.dexSpan hMk hDM) x hx).symm
  obtain ⟨kT', kV', kM', kD', kA', oV, oM, oD, zV, zM, zD, wV, wD, mI, mDec, vS, dS, vM, dM, vA,
      vP, vN, dN, vDel, bV, bD⟩ :=
    SplTransport.acct_reads kT kV kM kD kA spl.tokSpan spl.vaultSpan spl.mintSpan spl.destSpan ⟨hV1, by omega⟩
  have hD8 : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := u64_add_toNat_noWrap (by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    omega)
  have hKeyDx : accKey sW dex = accKey s dex :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx => kDx x ⟨by
      have := hx.1
      omega, by
      have := hx.2
      have : (32 : UInt64).toNat = 32 := rfl
      omega⟩
  have hWrEq : ∀ a ∈ [vaultPda, destTok], SplTokenSpecs.accCallerWritable sW a =
      SplTokenSpecs.accCallerWritable s a := fun a ha => by
    unfold SplTokenSpecs.accCallerWritable
    rw [hPr]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [wV]
    · rw [List.mem_singleton.mp ha, wD]
  have hBaseW : sW.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (sW.cpiBaselineMem.getD sW.mem) sW.mem sW.callerProgramId sW.cpiBaselineSlots = true ∧
      ∀ sl ∈ sW.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 (sW.cpiBaselineMem.getD sW.mem) (sl.1 + 80)).toNat < 2 ^ 64 := by
    intro hSome
    obtain ⟨bmem, hbEq, hValS, hAllSl⟩ := hBOk (hBs ▸ hSome)
    rw [hBs, hbEq, hCid, hSl]
    dsimp only [Option.getD]
    refine ⟨?_, fun sl hsl => ⟨(hAllSl sl hsl).1, (hAllSl sl hsl).2.1⟩⟩
    unfold cpiDirectDiffValid at hValS ⊢
    rw [List.all_eq_true] at hValS ⊢
    intro sl hsl
    have hsOk := hValS sl hsl
    obtain ⟨hSlLo, hSlNW, hCase⟩ := hAllSl sl hsl
    dsimp only at hsOk ⊢
    rcases hCase with ⟨hWT, hOwnEq, hAv80⟩ | ⟨hDjD, hDjM⟩
    · have hSl80 : (sl.1 + 80).toNat = sl.1.toNat + 80 := u64_add_toNat_noWrap (by
        have : (80 : UInt64).toNat = 80 := rfl
        omega)
      have hLenEq : memReadU64 sW.mem (sl.1 + 80) = memReadU64 s.mem (sl.1 + 80) :=
        memReadU64_eq_of_8bytes_ptrs fun k hk => by
          have h2 : (sl.1 + 80 + UInt64.ofNat k).toNat = (sl.1 + 80).toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact (hFr.accMemUnchanged ⟨by omega, by omega⟩ hAv80 _ ⟨by omega, by omega⟩).symm
      simpa only [hWT, Bool.not_true, Bool.false_eq_true, hOwnEq, ↓reduceIte, hLenEq] using hsOk
    · have hEqS : (88 + memReadU64 bmem (sl.1 + 80)).toNat = 88 + (memReadU64 bmem (sl.1 + 80)).toNat :=
        u64_add_toNat_noWrap (by omega)
      have hKeepSl : AccMemUnchanged sW s sl.1 (88 + memReadU64 bmem (sl.1 + 80)) :=
        mkKeep ⟨hSlLo, by omega⟩ (spansDisjoint_symm hDjD) (spansDisjoint_symm hDjM)
      have hRng : ∀ (off : UInt64) (len : Nat), off.toNat + len ≤ 88 + (memReadU64 bmem (sl.1 + 80)).toNat →
          memEqRangeBool bmem sW.mem (sl.1 + off) len = memEqRangeBool bmem s.mem (sl.1 + off) len :=
        fun off len hFit => by
          have := u64_add_toNat_noWrap (a := sl.1) (b := off) (by omega)
          exact memEqRng_congr len (sl.1 + off) (by omega) fun x hx1 hx2 => hKeepSl x ⟨by omega, by omega⟩
      have h40 := hRng 40 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
      have h88b := hRng 88 (memReadU64 bmem (sl.1 + 80)).toNat (by omega)
      have h72 := u64_keep hKeepSl (by omega) (off := 72)
        (Nat.le_trans (by decide) (hEqS ▸ Nat.le_add_right 88 _))
      have h80 := u64_keep hKeepSl (by omega) (off := 80)
        (Nat.le_trans (by decide) (hEqS ▸ Nat.le_add_right 88 _))
      rwa [h40, h72, h80, h88b]
  have hInp : TransferInputsGeneral sW tokProg vaultPda mint destTok vaultPda amount
      (s.mem (AccountView.dataPtr dex + DexOff.decimals)) :=
    { handler := hCpi.trans spl.handler, budget := hAl.symm ▸ spl.budget, tokenSpan := spl.tokSpan,
      sourceSpan := spl.vaultSpan, mintSpan := spl.mintSpan, destSpan := spl.destSpan,
      authoritySpan := ⟨hV1, by omega⟩, tokenKey := kT'.trans spl.tokKey, sourceOwner := oV.trans spl.vaultOwn,
      mintOwner := oM.trans spl.mintOwn, destOwner := oD.trans spl.destOwn, sourceSize := zV.trans spl.vaultSz,
      mintSize := zM.trans spl.mintSz, destSize := zD.trans spl.destSz,
      sourceWritable := (hWrEq vaultPda (by simp)).trans spl.vaultWritable,
      destWritable := (hWrEq destTok (by simp)).trans spl.destWritable,
      mintInitialized := mI.trans spl.mintInit, mintDecimals := mDec.trans spl.mintDec,
      sourceInitialized := vS.trans spl.vaultInit, destInitialized := dS.trans spl.destInit,
      sourceMint := vM.trans (spl.vaultMint.trans kM'.symm), destMint := dM.trans (spl.destMint.trans kM'.symm),
      sourceNonNative := vN.trans spl.vaultNN, destNonNative := dN.trans spl.destNN,
      sourceAuthority := vA.trans (spl.vaultAuth.trans kA'.symm),
      noMatchingDelegate := by
        rw [vDel, vP, kA']
        exact spl.noDel,
      distinct := fun he => spl.destNeVault.symm ((kV'.symm.trans he).trans kD'),
      mintDistinct := fun he => spl.mintNeDest ((kM'.symm.trans he).trans kD'),
      srcMintDistinct := fun he => spl.vaultNeMint ((kV'.symm.trans he).trans kM'),
      authCanonical := ⟨fun _ => rfl, fun h => absurd ((kA'.symm.trans h).trans kD') spl.destNeVault.symm,
        fun h => absurd ((kA'.symm.trans h).trans kM') spl.vaultNeMint⟩,
      balanceDisjoint := spl.disjBal, srcDstDisjoint := spl.disjVD,
      srcMintDisjoint := spl.disjVM, dstMintDisjoint := spl.disjDMt,
      debit := bV.symm ▸ spl.debit, credit := bD.symm ▸ spl.credit,
      baseline := hBaseW, directMode := hLk ▸ spl.directMode,
      callerSlots := fun a ha => by
        have hCa := spl.slots a (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
          rcases ha with h | h | h | h
          all_goals simp [h])
        unfold CallerAccount at hCa ⊢
        rwa [hPr] }
  have hPdaW : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sW (AccountView.keyPtr dex))
        (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) sW.callerProgramId =
      pubkeyToBytes (accKey sW vaultPda) := by
    rw [hCid, kV']
    exact (congrArg (fun k => pdaDerive (pda3SeedsBytes TAG_DEX_VAULT k _) s.callerProgramId) hKeyDx).trans spl.pda
  obtain ⟨s', hRun, hPost⟩ := tokenTransferCheckedSigned_exec_ok_general hInp hRm
    ⟨by omega, by omega⟩ (hCid ▸ spl.callerLen) hPdaW (kV'.symm ▸ spl.offCurve)
  exact ⟨s', hRun, hPost.sourceBalance.trans (congrArg (· - amount) bV),
    hPost.destBalance.trans (congrArg (· + amount) bD), hPost.memory,
    fun hSome => spl_base hRun (hBs ▸ hSome)⟩
end Percolator.Verify.AbstractRewardOpenWitnessCoreSpl
#print axioms Percolator.Verify.AbstractRewardOpenWitnessCoreSpl.core_spl_tail
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessCoreSpl."
