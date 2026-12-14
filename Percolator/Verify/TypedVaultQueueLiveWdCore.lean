import Percolator.Verify.TypedVaultQueueLiveWdPremises
import LeanSVM.Verify.Hygiene

/-!
Core CPI premises (`wd_safe`, `wd_cpiMemH`, `wd_corePremises`, `wd_coreClear`) for the
positive-payout (`249 > 0`) delayed withdrawal state `wWdS0Flat`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveWdCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedVaultQueueNiFixture Percolator.Verify.TypedVaultQueueLiveCfg
open Percolator.Verify.TypedVaultQueueLiveWitnessFixture Percolator.Verify.TypedVaultQueueLiveWdPremises
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultCpiDischarge

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))
private instance (pk : Pubkey) : Decidable (ConcreteIsOffCurvePda pk) :=
  inferInstanceAs (Decidable (ed25519IsOffCurve pk = true))

theorem wd_safe : WithdrawSafety wdAccs [] 11 wWdS0Flat := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hIm0 : wWdS0Flat.readU64 (AccountView.dataPtr wdAccs.vaultPfl + PflOff.totalIm) = 0 := by
    dsimp only [wdAccs]
    rw [wd_readU64 5 (by decide) hL5 PflOff.totalIm (by decide +kernel)]
    decide +kernel
  have hKey : readPubkey wWdS0Flat (AccountView.keyPtr wdAccs.vaultPfl) =
      readPubkey wWdS0Flat (AccountView.dataPtr wdAccs.vault + PvOff.vaultPortfolio) := by
    dsimp only [wdAccs]
    rw [show readPubkey wWdS0Flat (wdAcc 5).keyPtr = (wWdMetas[5]'(by decide)).key from wd_key 5 (by decide),
      wd_readPk 0 (by decide) hL0 PvOff.vaultPortfolio (by decide +kernel)]
    decide +kernel
  have hLen : wWdS0Flat.readU64 (wdAccs.vaultPfl + ABI.accDataLenOffset) = PflOff.size := by
    dsimp only [wdAccs]
    rw [wd_dataLen 5 (by decide)]
    decide +kernel
  let hPend := AccountView.dataPtr wdAccs.vault + PvOff.totalPendingShares
  have avPend {p n : UInt64} (h : spansDisjoint p n hPend 8) :
      Avoids p n (fun x => inSpan hPend 8 x) := fun x hx hIn => by
    unfold inSpan at hx hIn
    rcases h with h | h
    all_goals omega
  have hImEq {w : SvmState} (f : MemStackOr wWdS0Flat w (fun x => inSpan hPend 8 x)) :
      w.readU64 (AccountView.dataPtr wdAccs.vaultPfl + PflOff.totalIm) = 0 :=
    (readU64_outside_writes f (by decide +kernel) (avPend (by decide +kernel))).trans hIm0
  refine ⟨fun w f => ?_, by decide, by decide, fun w f => by simp [hImEq f], fun w ctx f _ _ _ _ _ _ => ?_⟩
  · have hK1 : readPubkey w (AccountView.keyPtr wdAccs.vaultPfl) =
        readPubkey wWdS0Flat (AccountView.keyPtr wdAccs.vaultPfl) :=
      readPubkey_outside_writes f (by decide +kernel) (avPend (by decide +kernel))
    have hK2 : readPubkey w (AccountView.dataPtr wdAccs.vault + PvOff.vaultPortfolio) =
        readPubkey wWdS0Flat (AccountView.dataPtr wdAccs.vault + PvOff.vaultPortfolio) :=
      readPubkey_outside_writes f (by decide +kernel) (avPend (by decide +kernel))
    have hL : w.readU64 (wdAccs.vaultPfl + ABI.accDataLenOffset) = PflOff.size :=
      (readU64_outside_writes f (by decide +kernel) (avPend (by decide +kernel))).trans hLen
    have hEqPk : readPubkey w (AccountView.keyPtr wdAccs.vaultPfl) =
        readPubkey w (AccountView.dataPtr wdAccs.vault + PvOff.vaultPortfolio) :=
      hK1.trans (hKey.trans hK2.symm)
    have hW := congrArg (fun p : Pubkey => (p.w0, p.w1, p.w2, p.w3)) hEqPk
    simp only [readPubkey, Prod.mk.injEq] at hW
    have hPeq : pubkeyEq (AccountView.keyPtr wdAccs.vaultPfl)
        (AccountView.dataPtr wdAccs.vault + PvOff.vaultPortfolio) w = .ok true w := by
      unfold pubkeyEq rawLoadU64
      simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    unfold pvDepositMktCount SolanaM.require AccountView.dataLen loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, hPeq, ↓reduceIte, Pure.pure, SolanaM.pure, hL,
      hImEq f, beq_self_eq_true]
    rfl
  · refine ⟨w, ?_, LocalStackRun.refl _ _⟩
    unfold pvCheckDepositSpotAligned loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, hImEq f, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, SolanaM.pure]

theorem wd_cpiMemH :
    CpiMemH wdAccs (wWdS0Flat.readU8 (AccountView.dataPtr wdAccs.vault + PvOff.pdaBump)) wWdS0Flat := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hBump : wWdS0Flat.readU8 ((wdAcc 0).dataPtr + PvOff.pdaBump) = 254 := by
    rw [wd_readU8 0 (by decide) hL0 PvOff.pdaBump (by decide +kernel)]
    decide +kernel
  have hK : ∀ j : Nat, (hj : j < 11) → accKey wWdS0Flat (wdAcc j) = (wWdMetas[j]'hj).key := wd_key
  have hL : ∀ j : Nat, (hj : j < 11) → wWdS0Flat.readU64 (wdAcc j + ABI.accDataLenOffset) =
      UInt64.ofNat (wChain2Flat.acctOrEmpty (wWdMetas[j]'hj).key).data.size := wd_dataLen
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, ?_⟩
  · simp only [Seven, wdAccs, List.map_cons, List.map_nil, hK 4 (by decide), hK 5 (by decide),
      hK 6 (by decide), hK 3 (by decide), hK 7 (by decide), hK 8 (by decide), hK 9 (by decide)]
    decide
  · dsimp only [wdAccs]
    rw [show readPubkey wWdS0Flat (wdAcc 0).keyPtr = (wWdMetas[0]'(by decide)).key from wd_key 0 (by decide),
      hK 6 (by decide), hBump]
    decide +kernel
  · dsimp only [wdAccs]
    rw [hK 6 (by decide)]
    exact wVaultAuthPda_valid.2
  · dsimp only [wdAccs]
    rw [hK 10 (by decide)]
    decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [wdAccs, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
        hL 4 (by decide), hL 5 (by decide), hL 6 (by decide), hL 3 (by decide), hL 7 (by decide),
        hL 8 (by decide), hL 9 (by decide)]
      decide +kernel
    · simp only [wdAccs, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
        hL 5 (by decide), hL 3 (by decide), hL 8 (by decide)]
      decide +kernel
    · dsimp only [wdAccs]
      rw [hL 5 (by decide)]
      decide +kernel
    · dsimp only [wdAccs]
      rw [hL 3 (by decide)]
      decide +kernel
    · dsimp only [wdAccs]
      rw [hL 8 (by decide)]
      decide +kernel

theorem wd_corePremises :
    CoreVaultCpiPremises wWdS0Flat wdAccs.percProg wdAccs.dex wdAccs.vaultPfl wdAccs.vaultAuthPda
      wdAccs.destTok wdAccs.mint wdAccs.dexVault wdAccs.tokProg 249 := by
  have hL3 : wChain2Flat.accts (wWdMetas[3]'(by decide)).key =
      some (wAcct wLpATok splTokenProgId (vTokData wLpAOwn 0)) := rfl
  have hL4 : wChain2Flat.accts (wWdMetas[4]'(by decide)).key =
      some (wAcct vDexKey vPercProg wDexData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hL7 : wChain2Flat.accts (wWdMetas[7]'(by decide)).key =
      some (wAcct vMintKey splTokenProgId vMintData) := rfl
  have hL8 : wChain2Flat.accts (wWdMetas[8]'(by decide)).key =
      some (wAcct vPdaVault splTokenProgId (vTokData vPdaVault 1000)) := rfl
  have hK := wd_key
  have hO := wd_owner
  have hL := wd_dataLen
  have hA : wdAcc 3 = 17179900656 ∧ wdAcc 4 = 17179911160 ∧ wdAcc 5 = 17179921632 ∧
      wdAcc 6 = 17179932944 ∧ wdAcc 7 = 17179943280 ∧ wdAcc 8 = 17179953704 ∧
      wdAcc 9 = 17179964208 := by decide +kernel
  have hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT vDexKey 255) (pubkeyToBytes vPercProg) =
      pubkeyToBytes vPdaVault := by decide +kernel
  have hOff : ConcreteIsOffCurvePda vPdaVault := by decide +kernel
  have hLegs : ∀ i : Fin 8, (144 + UInt64.ofNat i.val * 104).toNat < wPflAcct.data.size ∧
      byteArrayRead wPflAcct.data (144 + UInt64.ofNat i.val * 104).toNat = 0 := by decide +kernel
  have hSz3 := (hL 3 (by decide)).trans (show _ = (165 : UInt64) by decide +kernel)
  have hSz4 := (hL 4 (by decide)).trans (show _ = DexOff.size by decide +kernel)
  have hSz5 := (hL 5 (by decide)).trans (show _ = PflOff.size by decide +kernel)
  have hSz6 := (hL 6 (by decide)).trans (show _ = (0 : UInt64) by decide +kernel)
  have hSz7 := (hL 7 (by decide)).trans (show _ = (82 : UInt64) by decide +kernel)
  have hSz8 := (hL 8 (by decide)).trans (show _ = (165 : UInt64) by decide +kernel)
  have hSz9 := (hL 9 (by decide)).trans (show _ = (0 : UInt64) by decide +kernel)
  dsimp only [wdAccs]
  refine ⟨by decide,
    by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
         hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2]
       decide +kernel,
    by simp only [List.map_cons, List.map_nil, hK 4 (by decide), hK 5 (by decide), hK 6 (by decide),
         hK 3 (by decide), hK 7 (by decide), hK 8 (by decide), hK 9 (by decide)]
       decide,
    by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
         hSz3, hSz4, hSz5, hSz6, hSz7, hSz8, hSz9]
       simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2]
       decide +kernel,
    by simp only [List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons, List.mem_nil_iff,
         false_implies, implies_true, and_true, hSz3, hSz4, hSz5, hSz6, hSz7, hSz8, hSz9]
       simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2]
       decide +kernel,
    (hO 4 (by decide)).trans (hK 10 (by decide)).symm,
    hSz4,
    (wd_readU32 4 (by decide) hL4 DexOff.magic (by decide +kernel)).trans (by decide +kernel),
    by rw [hK 7 (by decide), wd_readPk 4 (by decide) hL4 DexOff.quoteMint (by decide +kernel)]
       decide +kernel,
    by rw [hK 8 (by decide), wd_readPk 4 (by decide) hL4 DexOff.vaultPda (by decide +kernel)]
       decide +kernel,
    (hO 5 (by decide)).trans (hK 10 (by decide)).symm,
    hSz5,
    (wd_readU32 5 (by decide) hL5 PflOff.magic (by decide +kernel)).trans (by decide +kernel),
    by rw [hK 4 (by decide), wd_readPk 5 (by decide) hL5 PflOff.dex (by decide +kernel)]
       decide +kernel,
    by rw [hK 6 (by decide), wd_readPk 5 (by decide) hL5 PflOff.owner (by decide +kernel)]
       decide +kernel,
    by decide,
    by rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel)]
       decide +kernel,
    by rw [wd_readU64 4 (by decide) hL4 DexOff.totalCapital (by decide +kernel)]
       decide +kernel,
    fun j => by
      change wWdS0Flat.readU8 _ = 0
      rw [UInt64.add_assoc, wd_readU8 5 (by decide) hL5 _ (hLegs j).1]
      exact (hLegs j).2,
    (wd_readU64 5 (by decide) hL5 PflOff.totalIm (by decide +kernel)).trans (by decide +kernel),
    (wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)).trans (by decide +kernel),
    by rw [wd_readU64 4 (by decide) hL4 DexOff.vaultBalance (by decide +kernel)]
       decide +kernel,
    hK 9 (by decide), hSz8, hSz7, hSz3,
    hO 8 (by decide), hO 7 (by decide), hO 3 (by decide),
    by change wWdS0Flat.readU8 _ = 1
       rw [wd_readU8 7 (by decide) hL7 45 (by decide +kernel)]
       decide +kernel,
    by change wWdS0Flat.readU8 _ = wWdS0Flat.readU8 _
       rw [wd_readU8 7 (by decide) hL7 44 (by decide +kernel),
         wd_readU8 4 (by decide) hL4 DexOff.decimals (by decide +kernel)]
       decide +kernel,
    by change wWdS0Flat.readU8 _ = 1
       rw [wd_readU8 8 (by decide) hL8 108 (by decide +kernel)]
       decide +kernel,
    by change wWdS0Flat.readU8 _ = 1
       rw [wd_readU8 3 (by decide) hL3 108 (by decide +kernel)]
       decide +kernel,
    by have h0 := wd_readPk 8 (by decide) hL8 0 (by decide +kernel)
       rw [u64_add_0] at h0
       rw [hK 7 (by decide), h0]
       decide +kernel,
    by have h0 := wd_readPk 3 (by decide) hL3 0 (by decide +kernel)
       rw [u64_add_0] at h0
       rw [hK 7 (by decide), h0]
       decide +kernel,
    by rw [wd_readU32 8 (by decide) hL8 109 (by decide +kernel)]
       decide +kernel,
    by rw [wd_readU32 3 (by decide) hL3 109 (by decide +kernel)]
       decide +kernel,
    by rw [hK 8 (by decide), wd_readPk 8 (by decide) hL8 32 (by decide +kernel)]
       decide +kernel,
    Or.inl (by rw [wd_readU32 8 (by decide) hL8 72 (by decide +kernel)]
               decide +kernel),
    by rw [wd_splBal 8 (by decide) hL8 (by decide +kernel)]
       decide +kernel,
    by rw [wd_splBal 3 (by decide) hL3 (by decide +kernel)]
       decide +kernel,
    by change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey wWdS0Flat (wdAcc 4))
         (wWdS0Flat.readU8 ((wdAcc 4).dataPtr + DexOff.vaultBump)))
         (pubkeyToBytes (accKey wWdS0Flat (wdAcc 10))) = pubkeyToBytes (accKey wWdS0Flat (wdAcc 8))
       rw [hK 4 (by decide), hK 10 (by decide), hK 8 (by decide),
         wd_readU8 4 (by decide) hL4 DexOff.vaultBump (by decide +kernel)]
       have hB : byteArrayRead (wAcct vDexKey vPercProg wDexData).data DexOff.vaultBump.toNat = 255 := by
         decide +kernel
       rw [hB]
       exact hPda,
    by rw [hK 8 (by decide)]
       exact hOff⟩

theorem wd_coreClear : CoreClear wdAccs := by
  have hA : wdAcc 0 = 17179869192 ∧ wdAcc 1 = 17179879832 ∧ wdAcc 2 = 17179890320 ∧
      wdAcc 3 = 17179900656 ∧ wdAcc 4 = 17179911160 ∧ wdAcc 5 = 17179921632 ∧
      wdAcc 6 = 17179932944 ∧ wdAcc 7 = 17179943280 ∧ wdAcc 8 = 17179953704 ∧
      wdAcc 9 = 17179964208 ∧ wdAcc 10 = 17179974544 := by decide +kernel
  have hWallLt : ∀ y : Ptr, Wall wdAccs y → y.toNat < (wdAcc 3).toNat := by
    intro y hW
    have hB : wdAccs.receipt.toNat + 240 ≤ (wdAcc 3).toNat ∧
        wdAccs.owner.toNat + 88 ≤ (wdAcc 3).toNat ∧
        (AccountView.dataPtr wdAccs.vault + PvOff.totalShares).toNat + 8 ≤ (wdAcc 3).toNat ∧
        (AccountView.dataPtr wdAccs.vault + PvOff.totalPendingShares).toNat + 8 ≤ (wdAcc 3).toNat := by
      simp only [wdAccs, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1]
      decide
    rcases hW with ((h1 | h2) | h3) | h4
    all_goals
      unfold inSpan at *
      have : (240 : UInt64).toNat = 240 := rfl
      have : (88 : UInt64).toNat = 88 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hSeven : ∀ x ∈ Seven wdAccs ++ [wdAccs.percProg],
      inAccMem x 1064 ∧ (wdAcc 3).toNat ≤ x.toNat := by
    simp only [Seven, wdAccs, List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2]
    decide
  intro x hx
  obtain ⟨hMem, hGe⟩ := hSeven x hx
  exact ⟨hMem, fun y hy hW => by
    have hLt := hWallLt y hW
    unfold inSpanNat at hy
    omega⟩

end Percolator.Verify.TypedVaultQueueLiveWdCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveWdCore."
