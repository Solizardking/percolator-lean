import Percolator.Verify.TypedRewardOpenWitnessSpl

/-!
Constructive forward-execution theorem for compiled Core `VaultOps.handleClaimReward`
(`IxOp.claimReward = 21`) through `Percolator.Core.dispatch`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardOpenWitnessSpl

/-- Premises for constructive execution of `Core.VaultOps.handleClaimReward`. -/
structure CoreClaimRewardHyps (s : SvmState) (input : Ptr)
    (dex mkt rewAuth mint vaultPda destTok tokProg : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  unpack : VaultOps.RewardTransferAccs.unpack input s =
    .ok (dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId) s
  mktSpan : inAccMem mkt (88 + MktOff.size.toNat)
  disjDM : spansDisjoint dex 224 mkt (88 + MktOff.size)
  disjMV : spansDisjoint mkt (88 + MktOff.size) vaultPda 253
  disjMM : spansDisjoint mkt (88 + MktOff.size) mint 170
  disjMD : spansDisjoint mkt (88 + MktOff.size) destTok 253
  disjMT : spansDisjoint mkt (88 + MktOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  authSig : s.mem (rewAuth + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  mktWr : s.mem (mkt + ABI.accIsWritableOffset) ≠ 0
  vaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0
  destWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  mktOwn : accOwner s mkt = readPubkey s progId
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient) ≠ Pubkey.zero
  authEq : accKey s rewAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient)
  rewGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 449
  baseOk : CoreBaselineOk s dex mkt MktOff.size

private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 s2 : SvmState}
    {a : α} {b : β} (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) : (m >>= f) s = .ok b s2 := by
  simp only [Bind.bind, SolanaM.bind, h1, h2]

private theorem av_transfer {vaultPda destTok a sz aSz p : UInt64}
    (hV : inAccMem vaultPda 253) (hD : inAccMem destTok 253)
    (h1 : a.toNat ≤ p.toNat) (h2 : p.toNat + sz.toNat ≤ a.toNat + aSz.toNat)
    (dV : spansDisjoint a aSz vaultPda 253) (dD : spansDisjoint a aSz destTok 253) :
    Avoids p sz (transferBalanceWrites vaultPda destTok) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hV2 := hV.2
  have hD2 := hD.2
  have hV64 := dp_add (a := vaultPda) (off := 64) (by omega)
  have hD64 := dp_add (a := destTok) (off := 64) (by omega)
  intro x hx hw
  unfold inSpan at hx
  unfold transferBalanceWrites inSpan at hw
  unfold spansDisjoint at dV dD
  rcases hw with hw | hw
  · rcases dV with d | d
    all_goals omega
  · rcases dD with d | d
    all_goals omega

/-- Constructive existence and exact accounting for compiled `Core.VaultOps.handleClaimReward`. -/
theorem core_handleClaimReward_exists {s : SvmState} {input : Ptr}
    {dex mkt rewAuth mint vaultPda destTok tokProg : AccountView} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {amount : UInt64}
    (h : CoreClaimRewardHyps s input dex mkt rewAuth mint vaultPda destTok tokProg ix progId amount) :
    ∃ s', VaultOps.handleClaimReward input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hDx1 := h.spl.dexSpan.1
  have hDx2 := h.spl.dexSpan.2
  have hMk1 := h.mktSpan.1
  have hMk2 := h.mktSpan.2
  have hMRewO : MktOff.rewardAccrued.toNat = 304 := rfl
  have hMSz : MktOff.size.toNat = 464 := rfl
  have hDTotO : DexOff.totalRewards.toNat = 120 := rfl
  have hDVBO : DexOff.vaultBalance.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hMRew := dp_add (a := mkt) (off := MktOff.rewardAccrued) (by omega)
  have hDTot := dp_add (a := dex) (off := DexOff.totalRewards) (by omega)
  have hDVB := dp_add (a := dex) (off := DexOff.vaultBalance) (by omega)
  let s1 := s.writeU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)
    (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount)
  have hFr01 := memStackOr_writeU64 (s := s) (a := AccountView.dataPtr mkt + MktOff.rewardAccrued)
    (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount) (by omega)
  have hAvMD : ∀ (p sz : UInt64), dex.toNat ≤ p.toNat → p.toNat + sz.toNat ≤ dex.toNat + 224 →
      Avoids p sz (inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8) := fun p sz hp1 hp2 x hx hw => by
    have hDM := h.disjDM
    unfold spansDisjoint at hDM
    unfold inSpan at hx hw
    rcases hDM with d | d
    all_goals omega
  have hDTot1 : s1.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
      s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) :=
    readU64_outside_writes hFr01 ⟨by omega, by omega⟩ (hAvMD _ 8 (by omega) (by omega))
  have hDVB1 : s1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    readU64_outside_writes hFr01 ⟨by omega, by omega⟩ (hAvMD _ 8 (by omega) (by omega))
  let s2 := s1.writeU64 (AccountView.dataPtr dex + DexOff.totalRewards)
    (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount)
  have hDisjTV : spansDisjoint (AccountView.dataPtr dex + DexOff.totalRewards) 8
      (AccountView.dataPtr dex + DexOff.vaultBalance) 8 := Or.inr (by omega)
  have hDVB2 : s2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    (readU64_writeU64_disjoint_span s1 _ _ _ (by omega) (by omega) hDisjTV).trans hDVB1
  let s3 := s2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
    (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount)
  have hFr12 := memStackOr_writeU64 (s := s1) (a := AccountView.dataPtr dex + DexOff.totalRewards)
    (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount) (by omega)
  have hFr23 := memStackOr_writeU64 (s := s2) (a := AccountView.dataPtr dex + DexOff.vaultBalance)
    (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount) (by omega)
  have hPre := hFr01.trans (hFr12.trans hFr23)
  have hCorePre : MemStackOr s s3 (coreWriteFoot dex mkt) := hPre.weaken fun x hx => by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hD88 := dp_add (a := dex) (off := 88) (by omega)
    have hM88 := dp_add (a := mkt) (off := 88) (by omega)
    unfold coreWriteFoot inSpan
    unfold inSpan at hx
    have : (48 : UInt64).toNat = 48 := rfl
    have : (320 : UInt64).toNat = 320 := rfl
    rcases hx with a | b | c
    · exact .inr ⟨by omega, by omega⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inl ⟨by omega, by omega⟩
  obtain ⟨s', hSplRun, hSpV, hSpD, hTailFr, hBs⟩ :=
    core_spl_tail h.spl h.mktSpan h.disjDM h.disjMV h.disjMM h.disjMD h.disjMT hCorePre
      rfl rfl rfl rfl rfl rfl rfl h.baseOk h.room
  have hDexByte : ∀ (off : UInt64), off.toNat < 88 →
      s3.mem (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := fun off ho => by
    have := dp_add (a := dex) (off := off) (by omega)
    exact readU8_outside_writes hCorePre ⟨by omega, by omega⟩ fun x hx hw =>
      foot_avoids_dex176 h.spl.dexSpan h.mktSpan h.disjDM x (by
        unfold inSpan at hx ⊢
        have : (1 : UInt64).toNat = 1 := rfl
        have : (176 : UInt64).toNat = 176 := rfl
        omega) hw
  have hM' : s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount := by
    have hM3 : s3.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
        s1.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) :=
      readU64_outside_writes (hFr12.trans hFr23) ⟨by omega, by omega⟩ fun x hx hw => by
        have hDM := h.disjDM
        unfold spansDisjoint at hDM
        unfold inSpan at hx
        rcases hw with hw | hw
        all_goals unfold inSpan at hw
        all_goals rcases hDM with d | d
        all_goals omega
    have hMTail : s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
        s3.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) :=
      readU64_outside_writes hTailFr ⟨by omega, by omega⟩
        (av_transfer h.spl.vaultSpan h.spl.destSpan (by omega) (by omega) h.disjMV h.disjMD)
    exact hMTail.trans (hM3.trans (SvmState.readU64_writeU64_same s _ _))
  have hDTail : ∀ (off : UInt64), off.toNat + 8 ≤ 136 →
      s'.readU64 (AccountView.dataPtr dex + off) = s3.readU64 (AccountView.dataPtr dex + off) := fun off ho => by
    have := dp_add (a := dex) (off := off) (by omega)
    exact readU64_outside_writes hTailFr ⟨by omega, by omega⟩
      (av_transfer h.spl.vaultSpan h.spl.destSpan (by omega) (by omega) h.spl.disjDV h.spl.disjDD)
  have hDT' : s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
      s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount := by
    rw [hDTail DexOff.totalRewards (by decide),
      readU64_writeU64_disjoint_span s2 _ _ _ (by omega) (by omega) (spansDisjoint_symm hDisjTV)]
    exact SvmState.readU64_writeU64_same s1 _ _
  have hVB' : s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount :=
    (hDTail DexOff.vaultBalance (by decide)).trans (SvmState.readU64_writeU64_same s2 _ _)
  have hRun : VaultOps.handleClaimReward input s = .ok () s' := by
    unfold VaultOps.handleClaimReward Market.ptr_dex Market.ptr_rewardRecipient Market.get_rewardAccrued
      Market.sub_rewardAccrued Dex.sub_totalRewards Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
    refine step_ok h.unpack ?_
    dsimp only
    have hChkDx : Core.Kernels.checkDexVaultAndMint (AccountView.dataPtr dex) mint vaultPda tokProg s = .ok () s :=
      step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h.spl.tokNonDup, rfl⟩)
        (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h.spl.mintNonDup, rfl⟩)
        (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h.spl.vaultNonDup, rfl⟩)
        (step_ok ((TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl h.spl.tokKey, rfl⟩)
        (step_ok ((requireKeyEq_ok_iff ..).mpr ⟨h.spl.dexMint, rfl⟩)
        (step_ok ((requireKeyEq_ok_iff ..).mpr ⟨h.spl.dexVault, rfl⟩)
        (step_ok ((requireKeyEq_ok_iff ..).mpr ⟨h.spl.mintOwn.trans h.spl.tokKey.symm, rfl⟩)
          ((requireKeyEq_ok_iff ..).mpr ⟨h.spl.vaultOwn.trans h.spl.tokKey.symm, rfl⟩)))))))
    have hOmD : LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s :=
      step_ok (fwd_checkOwned dex progId Dex.size s h.dexOwn h.dexLen).run
        (fwd_checkMagic dex MAGIC_DEX PErr.invalidMagic s (by simpa only [u64_add_0] using h.dexMagic)).run
    have hOmM : LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic s = .ok () s :=
      step_ok (fwd_checkOwned mkt progId Market.size s h.mktOwn h.mktLen).run
        (fwd_checkMagic mkt MAGIC_MARKET PErr.invalidMagic s (by simpa only [u64_add_0] using h.mktMagic)).run
    have hDestNe : accKey s destTok ≠ readPubkey s (AccountView.dataPtr dex + Dex.vaultPdaOff) :=
      h.spl.dexVault ▸ h.spl.destNeVault
    have hSubM := (fwd_subU64AtErr (AccountView.dataPtr mkt) MktOff.rewardAccrued amount
      Err.arithmeticOverflow s h.rewGe (by omega)).run
    have hSubT : LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.totalRewards amount
        Err.arithmeticOverflow s1 =
        .ok (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount) s2 := by
      simpa only [hDTot1] using (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.totalRewards amount
        Err.arithmeticOverflow s1 (hDTot1.symm ▸ h.totGe) (by omega)).run
    have hSubV : LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount
        Err.arithmeticOverflow s2 =
        .ok (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount) s3 := by
      simpa only [hDVB2] using (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.vaultBalance amount
        Err.arithmeticOverflow s2 (hDVB2.symm ▸ h.vBalGe) (by omega)).run
    have hAmtNz : (amount == 0) = false := beq_false_of_ne fun hz => by
      have hp : amount.toNat > 0 := h.amtPos
      have h0 : (0 : UInt64).toNat = 0 := rfl
      subst hz
      omega
    have hGuardAmt : (amount > 0 && amount <= s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)) = true :=
      Bool.and_eq_true .. |>.mpr ⟨decide_eq_true h.amtPos, decide_eq_true (UInt64.le_iff_toNat_le.mpr h.rewGe)⟩
    refine step_ok (require_succeeds _ _ s (decide_eq_true h.ixLen))
      (step_ok ((requireSigner_ok_iff ..).mpr ⟨h.authSig, rfl⟩)
      (step_ok ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩)
      (step_ok ((requireWritable_ok_iff ..).mpr ⟨h.mktWr, rfl⟩)
      (step_ok ((requireWritable_ok_iff ..).mpr ⟨h.vaultWr, rfl⟩)
      (step_ok ((requireWritable_ok_iff ..).mpr ⟨h.destWr, rfl⟩)
      (step_ok hOmD (step_ok hOmM (step_ok ((requireKeyEq_ok_iff ..).mpr ⟨h.mktDex, rfl⟩)
      (step_ok hChkDx (step_ok ((requireKeyNe_ok_iff ..).mpr ⟨hDestNe, rfl⟩)
      (step_ok (fwd_pubkeyIsZero_false _ s h.authNZ).run (step_ok (require_succeeds _ _ s rfl)
      (step_ok ((requireKeyEq_ok_iff ..).mpr ⟨h.authEq, rfl⟩)
      (step_ok (fwd_loadU64 ix.ptr 1 s).run ?_))))))))))))))
    rw [h.amtLoad]
    refine step_ok (fwd_loadU64 (AccountView.dataPtr mkt) MktOff.rewardAccrued s).run ?_
    simp only [hAmtNz, Bool.false_eq_true, ↓reduceIte]
    refine step_ok (require_succeeds _ _ s hGuardAmt)
      (step_ok hSubM (step_ok hSubT (step_ok hSubV
        (step_ok ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)
        (step_ok ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))))
    dsimp only [SvmState.readU8]
    rw [hDexByte DexOff.decimals (by decide), hDexByte DexOff.vaultBump (by decide)]
    exact hSplRun
  exact ⟨s', hRun, hM', hDT', hVB', hSpV, hSpD, (hPre.trans hTailFr).weaken fun x hx => by
    rcases hx with (a | b | c) | d
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl c))
    · exact .inr (.inr (.inr d)), hBs⟩

/-- Compiled `Core.dispatch` constructive existence for Op 12 (`ClaimReward`). -/
theorem core_dispatch_claimReward_exists {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex mkt rewAuth mint vaultPda destTok tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParse : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.claimReward)
    (h : CoreClaimRewardHyps s input dex mkt rewAuth mint vaultPda destTok tokProg ix progId amount) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hGe1 : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    have : (9 : UInt64).toNat = 9 := rfl
    omega
  rw [TypedChainComposition.dispatch_eq_route hParse hGe1, hOp, show
      TypedChainComposition.route IxOp.claimReward input = VaultOps.handleClaimReward input from by
    unfold TypedChainComposition.route
    repeat (rw [ite_eq_right (by decide)])
    simp only [beq_self_eq_true, ↓reduceIte]]
  exact core_handleClaimReward_exists h

end Percolator.Verify.TypedRewardOpenWitnessCore

#print axioms Percolator.Verify.TypedRewardOpenWitnessCore.core_dispatch_claimReward_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessCore."
