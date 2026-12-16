import Percolator.Verify.AbstractVaultSovereignWitnessHdr

/-!
Core `FreshHyp`, `BalHyps`, `PayHypsTrail`, and `payoutOfFull = 249` transport to `s3Cap`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitnessCore

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultQueueNiFixture Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultCpiDischarge
open Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractVaultQueueLiveCfg Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultQueueLiveWdCore
open Percolator.Verify.AbstractVaultSovereignWitnessHdr

theorem s3Cap_fresh : FreshHyp wdAccs s3Cap := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have haV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ 144 →
      Avoids (dataPtr wdAccs.vault + off) len WCap := fun {off len} ho =>
    av_of_disj (Or.inl (by
      have hAdd := wd_lay.mV.add_toNat (off := off) (by have h144 : (144 : Nat) ≤ PvOff.size.toNat := by decide
                                                        omega)
      have hV144 : (dataPtr wdAccs.vault).toNat + 144 ≤ (dataPtr wdAccs.vault + PvOff.depositCap).toNat := by
        decide +kernel
      omega))
  have fk1 : readPubkey s3Cap (keyPtr wdAccs.vaultPfl) =
      readPubkey s3Cap (dataPtr wdAccs.vault + PvOff.vaultPortfolio) := by
    rw [s3Cap_pk (by decide +kernel : inAccMem (keyPtr wdAccs.vaultPfl) 32) (s3Cap_av_ge (by decide +kernel)),
      s3Cap_pk (inAccMem_sub wd_lay.mV (off := PvOff.vaultPortfolio) (w := 32) (by decide)) (haV (by decide))]
    dsimp only [wdAccs]
    rw [show readPubkey wWdS0Flat (wdAcc 5).keyPtr = (wWdMetas[5]'(by decide)).key from wd_key 5 (by decide),
      wd_readPk 0 (by decide) hL0 PvOff.vaultPortfolio (by decide +kernel)]
    decide +kernel
  have fk2 : readPubkey s3Cap (ownerPtr wdAccs.vaultPfl) = readPubkey s3Cap (keyPtr wdAccs.percProg) := by
    rw [s3Cap_pk (by decide +kernel : inAccMem (ownerPtr wdAccs.vaultPfl) 32) (s3Cap_av_ge (by decide +kernel)),
      s3Cap_pk (by decide +kernel : inAccMem (keyPtr wdAccs.percProg) 32) (s3Cap_av_ge (by decide +kernel))]
    dsimp only [wdAccs]
    rw [show readPubkey wWdS0Flat (wdAcc 5).ownerPtr =
        (wChain2Flat.acctOrEmpty (wWdMetas[5]'(by decide)).key).owner from wd_owner 5 (by decide),
      show readPubkey wWdS0Flat (wdAcc 10).keyPtr = (wWdMetas[10]'(by decide)).key from wd_key 10 (by decide)]
    decide
  have fk3 : s3Cap.readU64 (wdAccs.vaultPfl + ABI.accDataLenOffset) = PflOff.size := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (wdAccs.vaultPfl + ABI.accDataLenOffset) 8)
      (s3Cap_av_ge (by decide +kernel))]
    exact (wd_dataLen 5 (by decide)).trans (by decide +kernel)
  have fk4 : s3Cap.readU32 (dataPtr wdAccs.vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO := by
    rw [s3Cap_r32 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.magic) 4)
      (s3Cap_av_ge (by decide +kernel))]
    exact (wd_readU32 5 (by decide) hL5 PflOff.magic (by decide +kernel)).trans (by decide +kernel)
  have fflat : s3Cap.readU64 (dataPtr wdAccs.vaultPfl + PflOff.totalIm) = 0 := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.totalIm) 8)
      (s3Cap_av_ge (by decide +kernel))]
    exact (wd_readU64 5 (by decide) hL5 PflOff.totalIm (by decide +kernel)).trans (by decide +kernel)
  have hFin : ∀ k : Fin 8,
      (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤
        (dataPtr wdAccs.vaultPfl +
          (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride + LegOff.active)).toNat ∧
      (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride + LegOff.active).toNat < wPflAcct.data.size ∧
      byteArrayRead wPflAcct.data
        (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride + LegOff.active).toNat = 0 := by
    decide +kernel
  have finact : ∀ j : UInt64, j.toNat < 8 →
      s3Cap.readU8 (dataPtr wdAccs.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0 := by
    intro j hj
    have hLegM := leg_mem wd_lay.mP hj
    let jf : Fin 8 := ⟨j.toNat, hj⟩
    have hjEq : UInt64.ofNat jf.val = j := UInt64.ofNat_toNat
    have hPtr : dataPtr wdAccs.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active =
        dataPtr wdAccs.vaultPfl +
          (PflOff.headerSize + UInt64.ofNat jf.val * PflOff.legStride + LegOff.active) := by
      rw [u64_add_assoc, u64_add_assoc, ← u64_add_assoc PflOff.headerSize, hjEq]
    have hLegGe := (hFin jf).1
    rw [← hPtr] at hLegGe
    rw [s3Cap_r8 hLegM (s3Cap_av_ge hLegGe), hPtr]
    dsimp only [wdAccs]
    rw [wd_readU8 5 (by decide) hL5 _ (hFin jf).2.1]
    exact (hFin jf).2.2
  exact ⟨fk1, fk2, fk3, fk4, fflat, finact⟩

private theorem wall_lt_destTok {y : Ptr} (hW : Wall wdAccs y) : y.toNat < wdAccs.destTok.toNat := by
  have hB : wdAccs.receipt.toNat + 240 ≤ wdAccs.destTok.toNat ∧ wdAccs.owner.toNat + 88 ≤ wdAccs.destTok.toNat ∧
      (dataPtr wdAccs.vault + PvOff.totalShares).toNat + 8 ≤ wdAccs.destTok.toNat ∧
      (dataPtr wdAccs.vault + PvOff.totalPendingShares).toNat + 8 ≤ wdAccs.destTok.toNat := by
    decide +kernel
  have h240 : (240 : UInt64).toNat = 240 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hW with ((h1 | h2) | h3) | h4
  all_goals
    unfold inSpan at *
    omega

theorem s3Cap_balances : BalHyps wdAccs := by
  have hDest : inAccMem (dataPtr wdAccs.destTok + SPL_TOKEN_AMOUNT_OFF) 8 :=
    inAccMem_sub (by decide +kernel : inAccMem (dataPtr wdAccs.destTok) 165) (off := SPL_TOKEN_AMOUNT_OFF) (by decide)
  have hDexV : inAccMem (dataPtr wdAccs.dexVault + SPL_TOKEN_AMOUNT_OFF) 8 :=
    inAccMem_sub (by decide +kernel : inAccMem (dataPtr wdAccs.dexVault) 165) (off := SPL_TOKEN_AMOUNT_OFF) (by decide)
  have hGe : wdAccs.destTok.toNat ≤ (dataPtr wdAccs.destTok + SPL_TOKEN_AMOUNT_OFF).toNat ∧
      wdAccs.destTok.toNat ≤ (dataPtr wdAccs.dexVault + SPL_TOKEN_AMOUNT_OFF).toNat := by
    decide +kernel
  have hAvB : ∀ {p : Ptr}, wdAccs.destTok.toNat ≤ p.toNat → Avoids p 8 (Wall wdAccs) := fun hP x hx hw => by
    have hLt := wall_lt_destTok hw
    unfold inSpan at hx
    omega
  exact ⟨hDest, hDexV, hAvB hGe.1, hAvB hGe.2⟩

theorem s3Cap_payoutEq : payoutOfFull wdAccs wdIxSlice s3Cap = 249 := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hIx : s3Cap.readU64 (wdIxSlice.ptr + 1) = 500 := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (wdIxSlice.ptr + 1) 8) (s3Cap_av_ge (by decide +kernel))]
    exact wd_ix_readU64_1
  have hCap : capOf wdAccs s3Cap = 1000 := by
    unfold capOf
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.capital) 8)
        (s3Cap_av_ge (by decide +kernel)),
      s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.totalLockedMm) 8)
        (s3Cap_av_ge (by decide +kernel))]
    dsimp only [wdAccs]
    rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
      wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
    decide +kernel
  have rV : ∀ off : UInt64, 152 ≤ off.toNat → off.toNat + 8 ≤ PvOff.size.toNat →
      s3Cap.readU64 (dataPtr wdAccs.vault + off) = wWdS0Flat.readU64 (dataPtr wdAccs.vault + off) := fun off hLo hHi =>
    s3Cap_r64 (inAccMem_sub wd_lay.mV (off := off) (w := 8) hHi) (av_of_disj (Or.inr (by
      have hAdd := wd_lay.mV.add_toNat (off := off) (by omega)
      have hV152 : (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ (dataPtr wdAccs.vault).toNat + 152 := by
        decide +kernel
      omega)))
  have hTot : s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.totalShares) = 2002 := by
    rw [rV PvOff.totalShares (by decide) (by decide)]
    exact (wd_readU64 0 (by decide) hL0 PvOff.totalShares (by decide +kernel)).trans (by decide +kernel)
  have hD : s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.withdrawDelaySlots) = 10 := by
    rw [rV PvOff.withdrawDelaySlots (by decide) (by decide)]
    exact (wd_readU64 0 (by decide) hL0 PvOff.withdrawDelaySlots (by decide +kernel)).trans (by decide +kernel)
  have hE : s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.exitCapPayout) = 249 := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.exitCapPayout) 8)
      (s3Cap_av_ge (by decide +kernel))]
    exact (wd_readU64 1 (by decide) hL1 PvRecOff.exitCapPayout (by decide +kernel)).trans (by decide +kernel)
  have hP : s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.pendingWithdrawShares) = 500 := by
    rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.pendingWithdrawShares) 8)
      (s3Cap_av_ge (by decide +kernel))]
    exact (wd_readU64 1 (by decide) hL1 PvRecOff.pendingWithdrawShares (by decide +kernel)).trans (by decide +kernel)
  unfold payoutOfFull expectedPayoutOf livePayoutOf
  rw [hIx, hCap, hTot, hD, hE, hP]
  decide

theorem wd_acc_ptrs : wdAcc 0 = 17179869192 ∧ wdAcc 1 = 17179879832 ∧
    wdAcc 2 = 17179890320 ∧ wdAcc 3 = 17179900656 ∧ wdAcc 4 = 17179911160 ∧
    wdAcc 5 = 17179921632 ∧ wdAcc 6 = 17179932944 ∧ wdAcc 7 = 17179943280 ∧
    wdAcc 8 = 17179953704 ∧ wdAcc 9 = 17179964208 ∧ wdAcc 10 = 17179974544 := by
  decide +kernel

theorem ge_of_mem_seven {v : AccountView} (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) :
    (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ v.toNat := by
  have hA := wd_acc_ptrs
  have hAll : ∀ y ∈ Seven wdAccs ++ [wdAccs.percProg],
      (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ y.toNat := by
    simp only [Seven, wdAccs, List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true, hA.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2]
    decide
  exact hAll v hv

private theorem avW_cap_hdrs : ∀ x ∈ Hdrs wdAccs, Avoids x 88 WCap := fun x hx => by
  rcases List.mem_append.mp hx with hS | hVP
  · exact s3Cap_av_ge (ge_of_mem_seven (List.mem_append_left _ hS))
  · rcases List.mem_cons.mp hVP with rfl | hP
    · exact s3Cap_av_acc 0 (by decide)
    · rw [List.mem_singleton.mp hP]
      exact s3Cap_av_ge (ge_of_mem_seven (by simp))

theorem mem_hdrs : ∀ x ∈ Hdrs wdAccs, inAccMem x 88 := fun x hx => by
  have hA := wd_acc_ptrs
  have hAll : ∀ y ∈ Hdrs wdAccs, inAccMem y 88 := by
    simp only [Hdrs, Seven, wdAccs, List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true, hA.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2]
    decide
  exact hAll x hx

private theorem s3Cap_slots : ∀ x ∈ WViews wdAccs [], CallerAccount s3Cap x := by
  have hA := wd_acc_ptrs
  have h0 : ∀ x ∈ Seven wdAccs, CallerAccount wWdS0Flat x := by
    simp only [Seven, wdAccs, CallerAccount, List.forall_mem_cons, List.mem_nil_iff, false_implies,
      implies_true, and_true, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1]
    decide +kernel
  obtain ⟨_, _, hEq⟩ := hPlCap
  intro x hx
  have hx' := h0 x hx
  unfold CallerAccount at hx' ⊢
  rw [hEq]
  exact hx'

private theorem s3Cap_mems :
    CpiMemHTrail wdAccs [] (s3Cap.readU8 (dataPtr wdAccs.vault + PvOff.pdaBump)) s3Cap := by
  have hBump : s3Cap.readU8 (dataPtr wdAccs.vault + PvOff.pdaBump) =
      wWdS0Flat.readU8 (dataPtr wdAccs.vault + PvOff.pdaBump) :=
    s3Cap_r8 (inAccMem_sub wd_lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
      (av_of_disj (Or.inl (by decide +kernel)))
  rw [hBump]
  have hM := wd_cpiMemH.frame hFrCap hPlCap mem_hdrs avW_cap_hdrs
  have gm := hM.geom
  exact ⟨hM.nodup, hM.wDex, hM.wPfl, hM.wDest, hM.wDexV, (fun _ h => nomatch h), trivial,
    hM.pdaEq, hM.offCurve, hM.link, ⟨gm.span, gm.lenMax, gm.pFit, gm.dFit, gm.vFit⟩⟩

private theorem destTok_le_seven_perc :
    ∀ y ∈ Seven wdAccs ++ [wdAccs.percProg], wdAccs.destTok.toNat ≤ y.toNat := by
  have hA := wd_acc_ptrs
  simp only [Seven, wdAccs, List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, and_true, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2]
  decide

private theorem s3Cap_avW : ∀ x ∈ WHdrs wdAccs [], Avoids x 88 (Wall wdAccs) := fun x hx => by
  have hAvG : ∀ {p : Ptr}, wdAccs.destTok.toNat ≤ p.toNat → Avoids p 88 (Wall wdAccs) := fun hGe y hy hw => by
    have hLt := wall_lt_destTok hw
    unfold inSpan at hy
    omega
  have hxH : x ∈ Hdrs wdAccs := hx
  rcases List.mem_append.mp hxH with hS | hVP
  · exact hAvG (destTok_le_seven_perc x (List.mem_append_left _ hS))
  · rcases List.mem_cons.mp hVP with rfl | hP
    · intro y hy hW
      have hA := wd_acc_ptrs
      have hV : wdAccs.vault.toNat + 88 ≤ (dataPtr wdAccs.vault + PvOff.totalShares).toNat ∧
          wdAccs.vault.toNat + 88 ≤ (dataPtr wdAccs.vault + PvOff.totalPendingShares).toNat ∧
          wdAccs.vault.toNat + 88 ≤ wdAccs.receipt.toNat ∧ wdAccs.vault.toNat + 88 ≤ wdAccs.owner.toNat := by
        simp only [wdAccs, hA.1, hA.2.1, hA.2.2.1]
        decide
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h240 : (240 : UInt64).toNat = 240 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hW with ((h1 | h2) | h3) | h4
      all_goals
        unfold inSpan at *
        omega
    · rw [List.mem_singleton.mp hP]
      exact hAvG (destTok_le_seven_perc _ (by simp))

private theorem s3Cap_avF : ∀ x, CpiFoot s3Cap (WViews wdAccs []) x →
    ¬ inSpan wdAccs.receipt 240 x ∧ ¬ inSpan wdAccs.owner 88 x ∧ ¬ inSpan (dataPtr wdAccs.vault) PvOff.size x := by
  intro x ⟨a, ha, hLo, hHi⟩
  have hA := wd_acc_ptrs
  have ha7 : a ∈ Seven wdAccs := ha
  have hm := mem_hdrs a (List.mem_append_left _ ha7)
  have hDl : s3Cap.readU64 (a + ABI.accDataLenOffset) = wWdS0Flat.readU64 (a + ABI.accDataLenOffset) :=
    s3Cap_r64 (inAccMem_sub hm (off := ABI.accDataLenOffset) (w := 8) (by decide))
      (avoid_sub hm (avW_cap_hdrs a (List.mem_append_left _ ha7)) (by decide))
  rw [hDl] at hHi
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h240 : (240 : UInt64).toNat = 240 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h304 : PvOff.size.toNat = 304 := rfl
  have hLtAll : ∀ b ∈ Seven wdAccs, wdAccs.receipt.toNat + 240 ≤ b.toNat ∧
      wdAccs.owner.toNat + 88 ≤ b.toNat ∧ (dataPtr wdAccs.vault).toNat + PvOff.size.toNat ≤ b.toNat := by
    simp only [Seven, wdAccs, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
      hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1]
    decide
  have hLtA := hLtAll a ha7
  unfold inSpan
  exact ⟨by omega, by omega, by omega⟩

theorem s3Cap_pay : PayHypsTrail wdAccs [] s3Cap := by
  obtain ⟨_, _, hEq⟩ := hPlCap
  exact ⟨by decide, fun x hx => mem_hdrs x hx, s3Cap_slots, s3Cap_mems,
    (by rw [hEq]
        exact (by decide : wWdS0Flat.callerProgramId.length = 32)),
    (by rw [hEq]
        rfl), s3Cap_avW, s3Cap_avF⟩

end Percolator.Verify.AbstractVaultSovereignWitnessCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignWitnessCore."
