import Percolator.Verify.AbstractVaultSovereignConcTx

/-!
Compiled Op 3 (`WithdrawVault`) on the unified `VaultConcRaw.svm` for the PercolatorVault #191
Sovereign Exit LTS (Issue #195). `wd_core` runs the real `PercolatorVault.dispatch` through the
flat bridge (`vault_wd_flat_dispatch_slot`, `totalIm = 0`) or the open-leg bridge
(`vault_wd_open_dispatch_slot`, `totalIm > 0`) and reads the complete abstract `withdrawPending`
step off the post-state: queue cleared, shares burned, payout debited from the SPL `custody`
balance and credited to the owner's SPL balance.
-/

namespace Percolator.Verify.AbstractVaultSovereignConcWd

open Percolator.OracleAmmMatcher
open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignNav
open Percolator.Verify.AbstractVaultSovereignDispatch Percolator.Verify.AbstractVaultSovereignOpenDispatch
open Percolator.Verify.AbstractVaultSovereignConcState Percolator.Verify.AbstractVaultSovereignConcTx

private theorem wd_rem_shares_eq {c : VaultConcRaw} {v : SvmState} {F : Ptr → Prop}
    (burnEq : c.svm.readU64 (c.wdIx.ptr + 1) =
      c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares))
    (hUs : (absOfConc c).userPending ≤ (absOfConc c).userShares)
    (hW : WithdrawPostFull c.wdAccs c.wdIx c.svm v F)
    (hNe : (absOfConc c).userShares - (absOfConc c).userPending ≠ 0) :
    (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat =
      (absOfConc c).userShares - (absOfConc c).userPending := by
  have hLe : c.svm.readU64 (c.wdIx.ptr + 1) ≤ c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) :=
    UInt64.le_iff_toNat_le.mpr (burnEq ▸ hUs)
  have hNe64 : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) - c.svm.readU64 (c.wdIx.ptr + 1) ≠ 0 :=
    fun hZ => hNe (by
      have hZNat := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_sub_of_le _ _ hLe, burnEq, UInt64.toNat_zero] at hZNat
      exact hZNat)
  rw [hW.2.2.2.1.1.1 hNe64, UInt64.toNat_sub_of_le _ _ hLe, burnEq]
  rfl

/-- A compiled full-burn Op 3 post-state `v` yields the abstract `withdrawPending` step. -/
theorem wd_abs_step {u : Nat} {c : VaultConcRaw} {v : SvmState} {F : Ptr → Prop}
    (hPos : 0 < (absOfConc c).userPending) (hGe : (absOfConc c).unlockSlot ≤ (absOfConc c).slot)
    (hP : (absOfConc c).userPending ≤ (absOfConc c).pendingShares)
    (hUs : (absOfConc c).userPending ≤ (absOfConc c).userShares)
    (hTot : (absOfConc c).userShares ≤ (absOfConc c).totalShares)
    (hReady : (absOfConc c).totalIm = 0 ∨ ConcOp3Open c)
    (burnEq : c.svm.readU64 (c.wdIx.ptr + 1) =
      c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares))
    (hSlot : v.slot = c.svm.slot) (hW : WithdrawPostFull c.wdAccs c.wdIx c.svm v F)
    (hPend0 : v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares) = 0)
    (hUnl0 : v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot) = 0)
    (hDepCap : v.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap) =
      c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap))
    (hNav : (absOfConc c).totalIm = 0 →
      (payoutOfFull c.wdAccs c.wdIx c.svm).toNat ≤ (absOfConc c).vaultNav ∧
      (capOf c.wdAccs v).toNat = (absOfConc c).vaultNav - (payoutOfFull c.wdAccs c.wdIx c.svm).toNat) :
    (absOfConc { c with svm := v }).userPending = 0 ∧
    VaultAbsStep u (absOfConc c) (mkVaultAct u .withdrawPending) (absOfConc { c with svm := v }) := by
  have hPendSub : (v.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat =
      (absOfConc c).pendingShares - (absOfConc c).userPending := by
    rw [hW.2.2.1]
    simp only [show c.svm.readU64 (c.wdIx.ptr + 1) ≥
      c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares) from
      burnEq ▸ UInt64.le_refl _, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hP)]
    rfl
  have hTotSub : (v.readU64 (dataPtr c.wdAccs.vault + PvOff.totalShares)).toNat =
      (absOfConc c).totalShares - (absOfConc c).userPending := by
    rw [hW.2.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (burnEq ▸ Nat.le_trans hUs hTot)), burnEq]
    rfl
  have hDexV := hW.2.2.2.2.2.2.2.1
  have hDest := hW.2.2.2.2.2.2.1
  have hCust : (splBalance v c.wdAccs.dexVault).toNat =
      (absOfConc c).custody - (payoutOfFull c.wdAccs c.wdIx c.svm).toNat := by
    change _ = (splBalance c.svm c.wdAccs.dexVault).toNat - _
    omega
  have hLeC : (payoutOfFull c.wdAccs c.wdIx c.svm).toNat ≤ (absOfConc c).custody := by
    change _ ≤ (splBalance c.svm c.wdAccs.dexVault).toNat
    omega
  have hWealth : c.extWealth + ((splBalance v c.wdAccs.destTok).toNat : Int) =
      (absOfConc c).coalitionWealth + ((payoutOfFull c.wdAccs c.wdIx c.svm).toNat : Int) := by
    change _ = c.extWealth + ((splBalance c.svm c.wdAccs.destTok).toNat : Int) + _
    omega
  have hZero : (absOfConc { c with svm := v }).userPending = 0 := by
    change (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0
    rw [hPend0]
    rfl
  have hUnlZ : (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)).toNat = 0 := by
    rw [hUnl0]
    rfl
  have hAbsEq : absOfConc { c with svm := v } =
      wdNext (payoutOfFull c.wdAccs c.wdIx c.svm).toNat (absOfConc { c with svm := v }).userShares
        (absOfConc { c with svm := v }).vaultNav (absOfConc { c with svm := v }).totalIm
        (absOfConc { c with svm := v }).armed (ConcOp3Open { c with svm := v }) (absOfConc c) := by
    have hSlotN : v.slot.toNat = (absOfConc c).slot := congrArg UInt64.toNat hSlot
    have hDepN : (v.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap)).toNat = (absOfConc c).depositCap :=
      congrArg UInt64.toNat hDepCap
    have hPendN : (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 := hZero
    simp only [absOfConc, wdNext] at hSlotN hTotSub hPendSub hDepN hCust hWealth ⊢
    rw [hSlotN, hTotSub, hPendSub, hPendN, hUnlZ, hDepN, hCust, hWealth]
  refine ⟨hZero, hAbsEq ▸ VaultAbsStep.wd _ _ _ _ _ _ hPos hGe hP hUs hTot hLeC hReady hNav fun hNe => ?_⟩
  exact wd_rem_shares_eq burnEq hUs hW hNe

private theorem span_out {amm p x : Ptr} {n : Nat} {l : UInt64}
    (hD : amm.toNat + 88 + n ≤ p.toNat ∨ p.toNat + l.toNat ≤ amm.toNat) (h1 : amm.toNat ≤ x.toNat)
    (h2 : x.toNat < amm.toNat + 88 + n) (hI : inSpan p l x) : False := by
  obtain ⟨hA, hB⟩ := hI
  omega

/-- A compiled Op 3 leaves every byte of the AMM slot untouched (`AmmOut` keeps it out of the frame). -/
theorem amm_mem_frame {s v : SvmState} {amm : AccountView} {a : Accs} {mkts : List AccountView}
    (hO : AmmOut s amm a mkts) (hF : MemStackOr s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x))
    (x : Ptr) (h1 : amm.toNat ≤ x.toNat) (h2 : x.toNat < amm.toNat + 88 + AmmOff.size.toNat) :
    v.mem x = s.mem x := by
  refine hF x fun hBad => ?_
  obtain ⟨hSt, hWl, hFt⟩ := hO
  rcases hBad with hS | (((hR | hOw) | hT) | hP) | ⟨w, hw, h3, h4⟩
  · omega
  · exact span_out (hWl (a.receipt, 240) (by simp [wallSpans])) h1 h2 hR
  · exact span_out (hWl (a.owner, 88) (by simp [wallSpans])) h1 h2 hOw
  · exact span_out (hWl (dataPtr a.vault + PvOff.totalShares, 8) (by simp [wallSpans])) h1 h2 hT
  · exact span_out (hWl (dataPtr a.vault + PvOff.totalPendingShares, 8) (by simp [wallSpans])) h1 h2 hP
  · have hD := hFt w hw
    omega

/-- `AmmSelf` only reads AMM slot bytes, so it survives any step that leaves the slot untouched. -/
theorem ammSelf_frame {s v : SvmState} {amm : AccountView} (hG : amm.toNat + 88 + AmmOff.size.toNat ≤ 2 ^ 64)
    (hM : ∀ x : Ptr, amm.toNat ≤ x.toNat → x.toNat < amm.toNat + 88 + AmmOff.size.toNat → v.mem x = s.mem x)
    (h : AmmSelf s amm) : AmmSelf v amm := by
  have hs : AmmOff.size.toNat = 1856 := rfl
  have hL : (amm + ABI.accDataLenOffset).toNat = amm.toNat + 80 := by
    rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl]
    omega
  have hE : (dataPtr amm + AmmOff.exitRequestSlot).toNat = amm.toNat + 408 := by
    simp only [dataPtr, UInt64.toNat_add, show ABI.accDataOffset.toNat = 88 from rfl,
      show AmmOff.exitRequestSlot.toNat = 320 from rfl]
    omega
  have hMg : (dataPtr amm + AmmOff.magic).toNat = amm.toNat + 88 := by
    simp only [dataPtr, UInt64.toNat_add, show ABI.accDataOffset.toNat = 88 from rfl,
      show AmmOff.magic.toNat = 0 from rfl]
    omega
  have e1 : v.readU64 (amm + ABI.accDataLenOffset) = s.readU64 (amm + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_agree (by omega) fun x hx =>
      hM x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have e2 : v.readU64 (dataPtr amm + AmmOff.exitRequestSlot) = s.readU64 (dataPtr amm + AmmOff.exitRequestSlot) :=
    readU64_eq_of_mem_agree (by omega) fun x hx =>
      hM x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have e3 : v.readU32 (dataPtr amm + AmmOff.magic) = s.readU32 (dataPtr amm + AmmOff.magic) :=
    readU32_eq_of_mem_agree (by omega) fun x hx =>
      hM x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨e2.trans h1, e1.trans h2⟩
  · exact Or.inr ⟨e1.trans h1, e3.trans h2⟩

private theorem frame_mono {s v : SvmState} {a : Accs} (mkts : List AccountView)
    (h : MemStackOr s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x)) :
    MemStackOr s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  refine fun x hx => h x fun hb => hx (hb.imp id (Or.imp id fun ⟨w, hw, h3⟩ => ⟨w, ?_, h3⟩))
  simp only [vtViewsTrail, List.append_nil, List.mem_append] at hw ⊢
  exact Or.inl hw

/-- Compiled Op 3 on the unified state: flat bridge when `totalIm = 0`, open-leg bridge otherwise.
    The last component is the memory frame of the compiled run. -/
theorem wd_core {K : Nat} (u : Nat) {c : VaultConcRaw} (hBase : VaultConcBase K c)
    (hPos : 0 < (absOfConc c).userPending) (hGe : (absOfConc c).unlockSlot ≤ (absOfConc c).slot)
    (hReady : (absOfConc c).totalIm = 0 ∨ ConcOp3Open c) :
    ∃ v, PercolatorVault.dispatch c.wdInput c.svm = .ok () v ∧
      (absOfConc { c with svm := v }).userPending = 0 ∧
      VaultAbsStep u (absOfConc c) (mkVaultAct u .withdrawPending) (absOfConc { c with svm := v }) ∧
      MemStackOr c.svm v (fun x => Wall c.wdAccs x ∨ CpiFoot c.svm (WViews c.wdAccs c.wdMkts) x) := by
  obtain ⟨hP, hUs, hTot⟩ := hBase.1.2.2.2 hPos
  by_cases hIm : (absOfConc c).totalIm = 0
  · have hB := hBase.2.1 hPos hIm
    obtain ⟨v, hDisp, hSlot, hPost, hDepCap, hPayLe, hNavDec⟩ := vault_wd_flat_dispatch_slot
      (delayedHypsOfBase hB hGe) hB.opcode (fun _ => hB.handlerDefault) (fun _ => hB.slotsDisj10240)
    have hDrain := hPost.2.2 hB.burnEq
    obtain ⟨hZ, hSt⟩ := wd_abs_step (u := u) hPos hGe hP hUs hTot hReady hB.burnEq hSlot hPost.1 hDrain.2.1
      hDrain.2.2.2.1 hDepCap fun _ => ⟨hPayLe, hNavDec⟩
    exact ⟨v, hDisp, hZ, hSt, frame_mono c.wdMkts hPost.1.1⟩
  · have hO : ConcOp3Open c := hReady.resolve_left hIm
    obtain ⟨v, hDisp, hSlot, hPost, hPend0, hUnl0, hDepCap⟩ := vault_wd_open_dispatch_slot hO
      (UInt64.lt_iff_toNat_lt.mpr hPos) (UInt64.le_iff_toNat_le.mpr hGe)
    obtain ⟨hZ, hSt⟩ := wd_abs_step (u := u) hPos hGe hP hUs hTot hReady hO.burnEq hSlot hPost hPend0 hUnl0
      hDepCap fun h => absurd h hIm
    exact ⟨v, hDisp, hZ, hSt, hPost.1⟩

/-- The post-state of a compiled withdrawal is again an invariant state (the user has exited).
    `AmmSelf` is carried across the compiled run by the memory frame. -/
theorem wd_post_inv {K u : Nat} {c : VaultConcRaw} {v : SvmState} (hBase : VaultConcBase K c)
    (hPos : 0 < (absOfConc c).userPending)
    (hFr : MemStackOr c.svm v (fun x => Wall c.wdAccs x ∨ CpiFoot c.svm (WViews c.wdAccs c.wdMkts) x))
    (hZero : (absOfConc { c with svm := v }).userPending = 0)
    (hStep : VaultAbsStep u (absOfConc c) (mkVaultAct u .withdrawPending) (absOfConc { c with svm := v })) :
    VaultConcInv K { c with svm := v } :=
  inv_of_base ⟨vaultAbsInv_pres (u := u) _ _ _ hBase.1 hStep, fun hP' => absurd hP' (by
      rw [hZero]
      exact Nat.lt_irrefl 0), hBase.2.2.1,
    ammSelf_frame hBase.2.2.1.fit (amm_mem_frame (hBase.2.2.2.2 hPos).2 hFr) hBase.2.2.2.1,
    fun hP' => absurd hP' (by
      rw [hZero]
      exact Nat.lt_irrefl 0)⟩
    (fun hN => absurd hN.1 (by
      rw [hZero]
      exact Nat.lt_irrefl 0)) fun hC => absurd hC.1 (by
      rw [hZero]
      exact Nat.lt_irrefl 0)

end Percolator.Verify.AbstractVaultSovereignConcWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignConcWd."
