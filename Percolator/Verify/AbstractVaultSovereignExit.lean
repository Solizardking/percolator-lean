import Percolator.Verify.AbstractVaultSovereignDispatch
import Percolator.Verify.AbstractVaultCancelPendingGuard
/-!
Concrete `PercolatorVault` instantiation of the #191 framework:
- Zero ghost booleans (`absOfConc` reads all vault/receipt state directly from `SvmState` memory)
- Backs BOTH Op 8 (`CancelVaultAmmExit`) and Op 3 (`WithdrawVault`) by real `PercolatorVault.dispatch`
- Non-vacuous `RefinesRS`/`RefinesRSAt` + bounded sovereign exit reflected to `SvmState` + `decide +kernel`
-/
namespace Percolator.Verify.AbstractVaultSovereignExit
open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.AbstractInsAndVaultDelayedExit Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignDispatch
structure VaultConcRaw where
  svm : SvmState
  coalitionWealth : Int
  op8Input : Ptr
  op8N : UInt64
  op8Ix : LeanSVM.ByteSlice
  op8ProgId : Ptr
  op8Vault : AccountView
  op8VaultPfl : AccountView
  op8VaultAuthPda : AccountView
  op8MatcherProg : AccountView
  op8AmmCtx : AccountView
  wdInput : Ptr
  wdAccs : Accs
  wdIx : LeanSVM.ByteSlice
  wdProgId : Ptr
def ConcOp8Valid (c : VaultConcRaw) : Prop :=
  Input.parseIxOnly c.op8Input c.svm = .ok (c.op8N, c.op8Vault, c.op8Ix, c.op8ProgId) c.svm ∧
  1 ≤ c.op8Ix.len.toNat ∧ c.svm.readU8 c.op8Ix.ptr = 8 ∧
  AccountView.nextCursor c.op8Vault c.svm = .ok c.op8VaultPfl c.svm ∧
  AccountView.nextCursor c.op8VaultPfl c.svm = .ok c.op8VaultAuthPda c.svm ∧
  AccountView.nextCursor c.op8VaultAuthPda c.svm = .ok c.op8MatcherProg c.svm ∧
  AccountView.nextCursor c.op8MatcherProg c.svm = .ok c.op8AmmCtx c.svm ∧
  Op8ValidAccounts c.op8N c.svm c.op8Vault c.op8VaultPfl c.op8VaultAuthPda c.op8MatcherProg c.op8AmmCtx
    c.op8ProgId ∧ c.op8Vault = c.wdAccs.vault
structure ConcOp3Base (c : VaultConcRaw) : Prop where
  delay : c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.withdrawDelaySlots) > 0
  pending : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnEq : c.svm.readU64 (c.wdIx.ptr + 1) = c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)
  opcode : c.svm.readU8 c.wdIx.ptr = 3
  hdr : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId c.svm
  room : StackRoom c.svm 2000
  align : c.svm.stackSp.toNat % 8 = 0
  lay : Lay c.wdAccs c.wdIx
  fitU : (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot)).toNat +
    (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots)).toNat < 2 ^ 64
  lockAtUnl : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
    c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤
    c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  preAtUnl : c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + PflOff.totalIm) = 0 ∨
    c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) <
      c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  pend : (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
    (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  fresh : FreshHyp c.wdAccs c.svm
  burn : B1HypFull c.wdAccs c.wdIx c.svm
  balances : BalHyps c.wdAccs
  payment : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat → PayHypsTrail c.wdAccs [] c.svm
  core : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
    FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svm) c.svm
def absOfConc (c : VaultConcRaw) : VaultAbsState where
  slot := c.svm.slot.toNat
  totalShares := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalShares)).toNat
  pendingShares := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  userShares := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat
  userPending := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat
  unlockSlot := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)).toNat
  depositCap := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap)).toNat
  vaultEquity := (splBalance c.svm c.wdAccs.dexVault).toNat
  coalitionWealth := c.coalitionWealth
def VaultConcInv (K : Nat) (c : VaultConcRaw) : Prop :=
  VaultAbsInv K (absOfConc c) ∧ (0 < (absOfConc c).userPending → ConcOp8Valid c ∧ ConcOp3Base c)
structure VaultConcState (K : Nat) where
  raw : VaultConcRaw
  inv : VaultConcInv K raw
private theorem op8_withSlot {c : VaultConcRaw} (sl : UInt64) (h : ConcOp8Valid c) :
    ConcOp8Valid { c with svm := { c.svm with slot := sl } } :=
  ⟨parseIxOnly_withSlot sl h.1, h.2.1, h.2.2.1, nextCursor_withSlot _ _ _ sl h.2.2.2.1,
    nextCursor_withSlot _ _ _ sl h.2.2.2.2.1, nextCursor_withSlot _ _ _ sl h.2.2.2.2.2.1,
    nextCursor_withSlot _ _ _ sl h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
private theorem op3_withSlot {c : VaultConcRaw} (sl : UInt64) (h : ConcOp3Base c) :
    ConcOp3Base { c with svm := { c.svm with slot := sl } } :=
  let hd := h.hdr
  let hdr' : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId { c.svm with slot := sl } :=
    ⟨parseIxOnly_withSlot sl hd.hp, nextCursor_withSlot _ _ _ sl hd.c1, nextCursor_withSlot _ _ _ sl hd.c2,
      nextCursor_withSlot _ _ _ sl hd.c3, nextCursor_withSlot _ _ _ sl hd.c4, nextCursor_withSlot _ _ _ sl hd.c5,
      nextCursor_withSlot _ _ _ sl hd.c6, nextCursor_withSlot _ _ _ sl hd.c7, nextCursor_withSlot _ _ _ sl hd.c8,
      nextCursor_withSlot _ _ _ sl hd.c9, nextCursor_withSlot _ _ _ sl hd.c10, hd.g0, hd.g1, hd.g2, hd.g3, hd.g4,
      hd.g5, hd.g6, hd.g7, hd.g8, hd.g9, hd.g10, hd.g11, hd.g12, hd.g13, hd.g14, hd.g15, hd.g16, hd.g17, hd.g18,
      hd.g19, hd.g20, hd.g21, hd.g22, hd.g23, hd.g24, hd.g25, hd.g26, hd.g27⟩
  let pay' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
      PayHypsTrail c.wdAccs [] { c.svm with slot := sl } := fun hP =>
    let p := h.payment hP
    ⟨p.hlen, p.mem, fun x hx => p.slots x hx, ⟨p.mems.nodup, p.mems.wDex, p.mems.wPfl, p.mems.wDest, p.mems.wDexV,
      p.mems.hnd, p.mems.hc, p.mems.pdaEq, p.mems.offCurve, p.mems.link, ⟨p.mems.geom.span, p.mems.geom.lenMax,
      p.mems.geom.pFit, p.mems.geom.dFit, p.mems.geom.vFit⟩⟩, p.callerLen, p.noBase, p.avW, p.avF⟩
  let core' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
      FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svm) { c.svm with slot := sl } := fun hP =>
    let fp := h.core hP
    let cp := fp.core
    ⟨fp.clear, fp.percMem, fp.room, fp.handler, ⟨cp.txAlloc, cp.mems, cp.nodup, cp.lens, cp.slotsDisj,
      cp.dexOwn, cp.dexLen, cp.dexMagic, cp.dexMint, cp.dexVault, cp.mktOwn, cp.mktLen, cp.mktMagic, cp.mktDex,
      cp.authEq, cp.amtPos, cp.capGe, cp.totGe, cp.flat, cp.imZero, cp.lockedZero, cp.vBalGe, cp.tokId, cp.vaultSz,
      cp.mintSz, cp.destSz, cp.vaultOwn, cp.mintOwn, cp.destOwn, cp.mintInit, cp.mintDec, cp.vaultInit, cp.destInit,
      cp.vaultMint, cp.destMint, cp.vaultNN, cp.destNN, cp.vaultAuth, cp.noDel, cp.debit, cp.credit, cp.pda,
      cp.offCurve⟩⟩
  ⟨h.delay, h.pending, h.burnEq, h.opcode, hdr', h.room, h.align, h.lay, h.fitU, h.lockAtUnl, h.preAtUnl, h.pend,
    ⟨h.fresh.k1, h.fresh.k2, h.fresh.k3, h.fresh.k4, h.fresh.flat, h.fresh.inact⟩,
    ⟨h.burn.hb, h.burn.fitL, h.burn.fit⟩, h.balances, pay', core'⟩
private def advRaw (c : VaultConcRaw) : VaultConcRaw := { c with svm := { c.svm with slot := c.svm.slot + 1 } }
private theorem adv_preserves_inv {K : Nat} {c : VaultConcRaw} (hInv : VaultConcInv K c)
    (hCap : c.svm.slot.toNat + 1 < UInt64.size) : VaultConcInv K (advRaw c) := by
  have hSlot : (c.svm.slot + 1).toNat = c.svm.slot.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hCap]
  have hAbs : absOfConc (advRaw c) = { absOfConc c with slot := (absOfConc c).slot + 1 } :=
    congrArg (fun x => { absOfConc c with slot := x }) hSlot
  refine ⟨hAbs ▸ vaultAbsInv_pres (u := 0) (absOfConc c) (mkVaultAct 0 .advanceSlot) _ hInv.1
    (VaultAbsStep.adv (u := 0) hCap), fun hPos =>
      ⟨op8_withSlot _ (hInv.2 (by simpa [hAbs] using hPos)).1,
        op3_withSlot _ (hInv.2 (by simpa [hAbs] using hPos)).2⟩⟩
private theorem delayedHypsOfBase {c : VaultConcRaw} (h : ConcOp3Base c)
    (hMat : (absOfConc c).unlockSlot ≤ (absOfConc c).slot) :
    DelayedFlatHyps c.wdInput c.wdAccs c.wdIx c.wdProgId c.svm :=
  have hM : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot) ≤ c.svm.slot :=
    UInt64.le_iff_toNat_le.mpr hMat
  have hL : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
      c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤ c.svm.slot := UInt64.le_trans h.lockAtUnl hM
  have hNav : NavHyp c.wdAccs c.wdIx c.svm.slot c.svm :=
    ⟨h.fitU, decide_eq_true hL, h.preAtUnl.elim (fun hZ => by simp [hZ]) (fun hLt => by
      simp [UInt64.lt_of_lt_of_le hLt hM]), by simp [h.burnEq, h.pend]⟩
  ⟨h.delay, h.pending, h.burnEq ▸ UInt64.le_refl _, hM, h.hdr, h.room, h.align, h.lay, hNav,
    h.fresh, h.burn, h.balances, h.payment, h.core⟩
inductive VaultConcStep (K u : Nat) :
    VaultConcState K → SealevelAction Nat Nat VaultIx → VaultConcState K → Prop where
  | adv {c : VaultConcState K} {actor : Nat} (hCap : c.raw.svm.slot.toNat + 1 < UInt64.size) :
      VaultConcStep K u c (mkVaultAct actor .advanceSlot) ⟨advRaw c.raw, adv_preserves_inv c.inv hCap⟩
  | wd {c c' : VaultConcState K} :
      0 < (absOfConc c.raw).userPending → (absOfConc c.raw).unlockSlot ≤ (absOfConc c.raw).slot →
      PercolatorVault.dispatch c.raw.wdInput c.raw.svm = .ok () c'.raw.svm →
      c'.raw.svm.slot = c.raw.svm.slot → c'.raw.coalitionWealth = c.raw.coalitionWealth →
      c'.raw.wdAccs = c.raw.wdAccs →
      absOfConc c'.raw = wdNext (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svm).toNat
        (absOfConc c'.raw).userShares (absOfConc c.raw) →
      VaultConcStep K u c (mkVaultAct u .withdrawPending) c'
  | dep {c c' : VaultConcState K} {actor amt : Nat} :
      actor ≠ u → 0 < amt → (absOfConc c.raw).vaultEquity + amt ≤ (absOfConc c.raw).depositCap →
      c'.raw.svm.slot = c.raw.svm.slot → c'.raw.coalitionWealth = c.raw.coalitionWealth - (amt : Int) →
      absOfConc c'.raw = depNext amt (absOfConc c.raw) → VaultConcStep K u c (mkVaultAct actor (.deposit amt)) c'
  | cancel {c c' : VaultConcState K} {actor : Nat} :
      actor ≠ u → ConcOp8Valid c.raw → PercolatorVault.dispatch c.raw.op8Input c.raw.svm = .ok () c'.raw.svm →
      c.raw.svm.slot.toNat + 1 < UInt64.size →
      absOfConc c'.raw = { absOfConc c.raw with unlockSlot := c.raw.svm.slot.toNat + 1 } →
      VaultConcStep K u c (mkVaultAct actor .cancelAmmExit) c'
def VaultConcLts (K u : Nat) : SealevelLts (VaultConcState K) Nat Nat VaultIx := ⟨VaultConcStep K u⟩
private theorem op8_ok_implies_zero_pending {c : VaultConcRaw} {s' : SvmState}
    (hVal : ConcOp8Valid c) (hDisp : PercolatorVault.dispatch c.op8Input c.svm = .ok () s') :
    (absOfConc c).pendingShares = 0 := by
  by_cases hZ : (absOfConc c).pendingShares = 0
  · exact hZ
  · obtain ⟨hp, hLen, hOp, hc1, hc2, hc3, hc4, hAcc, hEqV⟩ := hVal
    have hPos : 0 < (c.svm.readU64 (dataPtr c.op8Vault + PvOff.totalPendingShares)).toNat := by
      simpa [absOfConc, hEqV] using Nat.pos_of_ne_zero hZ
    rw [compiled_cancelVaultAmmExit_rejects_while_pending hp hLen hOp ⟨hc1, hc2, hc3, hc4⟩ hAcc hPos] at hDisp
    cases hDisp
/-- Whenever `totalPendingShares > 0`, concrete Op 8 dispatch rejects with `515` and cannot step. -/
theorem vault_conc_op8_blocked {K u : Nat} {c c' : VaultConcState K} {actor : Nat}
    (hValid : ConcOp8Valid c.raw) (hPend : 0 < (absOfConc c.raw).pendingShares) :
    ¬ (VaultConcLts K u).step c (mkVaultAct actor .cancelAmmExit) c' := by
  intro hStep
  cases hStep with | cancel _ _ hDisp _ _ => exact absurd (op8_ok_implies_zero_pending hValid hDisp) (by omega)
private theorem wd_rem_shares_eq {c : VaultConcRaw} {v : SvmState} (hBase : ConcOp3Base c)
    (hUs : (absOfConc c).userPending ≤ (absOfConc c).userShares)
    (hPost : DelayedFlatPost c.wdAccs c.wdIx c.svm v)
    (hNe : (absOfConc c).userShares - (absOfConc c).userPending ≠ 0) :
    (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat =
      (absOfConc c).userShares - (absOfConc c).userPending := by
  have hLe : c.svm.readU64 (c.wdIx.ptr + 1) ≤ c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) :=
    UInt64.le_iff_toNat_le.mpr (hBase.burnEq ▸ hUs)
  have hNe64 : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) - c.svm.readU64 (c.wdIx.ptr + 1) ≠ 0 :=
    fun hZ => hNe (by
      have hZNat := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_sub_of_le _ _ hLe, hBase.burnEq, UInt64.toNat_zero] at hZNat
      exact hZNat)
  rw [hPost.1.2.2.2.1.1.1 hNe64, UInt64.toNat_sub_of_le _ _ hLe, hBase.burnEq]
  rfl

theorem vault_readySim (K u : Nat) :
    ReadySim (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun c s => s = absOfConc c.raw) where
  fwd := fun c _ _ a hEq hStep => by
    subst hEq
    cases hStep with
    | adv hCap =>
      have hSlot : (c.raw.svm.slot + 1).toNat = c.raw.svm.slot.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hCap]
      refine ⟨_, .mk (VaultAbsStep.adv hCap), ?_⟩
      dsimp only [absOfConc, advRaw]
      congr 1
      exact hSlot.symm
    | wd hPos hGe hDisp _ _ hAccsEq hAbsEq =>
      obtain ⟨hP, hUs, hTot⟩ := c.inv.1.2.2.2 hPos
      have hBase := (c.inv.2 hPos).2
      obtain ⟨v, hDispV, _, hPost, _⟩ := vault_wd_flat_dispatch_slot (delayedHypsOfBase hBase hGe) hBase.opcode
      rw [hDisp] at hDispV
      cases hDispV
      have hBal := hPost.1.2.2.2.2.2.2.2.1
      have hPayLe : (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svm).toNat ≤ (absOfConc c.raw).vaultEquity := by
        dsimp only [absOfConc]
        omega
      refine ⟨_, .mk (VaultAbsStep.wd _ _ hPos hGe hP hUs hTot hPayLe fun hNe => ?_), hAbsEq.symm⟩
      dsimp only [absOfConc]
      rw [hAccsEq]
      exact wd_rem_shares_eq hBase hUs hPost hNe
    | dep hNe hAmt hCapLe _ _ hAbsEq => exact ⟨_, .mk (VaultAbsStep.dep _ _ hNe hAmt hCapLe), hAbsEq.symm⟩
    | cancel hNe hVal hDisp hCap hAbsEq =>
      exact ⟨_, .mk (VaultAbsStep.cancel hNe (op8_ok_implies_zero_pending hVal hDisp) hCap), hAbsEq.symm⟩
  bwd_enabled := fun c _ _ hEq hAct ⟨_, hStep⟩ => by
    subst hEq
    cases hStep with
    | adv hCap => exact ⟨_, VaultConcStep.adv hCap⟩
    | wd _ _ hPos hGe hP hUs hTot _ _ =>
      have hBase := (c.inv.2 hPos).2
      obtain ⟨v, hDisp, hSlot, hPost, hDepCap⟩ := vault_wd_flat_dispatch_slot (delayedHypsOfBase hBase hGe) hBase.opcode
      have hDrain := hPost.2.2 hBase.burnEq
      have hPendSub : (v.readU64 (dataPtr c.raw.wdAccs.vault + PvOff.totalPendingShares)).toNat =
          (absOfConc c.raw).pendingShares - (absOfConc c.raw).userPending := by
        rw [hPost.1.2.2.1]
        simp only [show c.raw.svm.readU64 (c.raw.wdIx.ptr + 1) ≥
          c.raw.svm.readU64 (dataPtr c.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares) from
          hBase.burnEq ▸ UInt64.le_refl _, ↓reduceIte]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBase.pend)]
        rfl
      have hTotSub : (v.readU64 (dataPtr c.raw.wdAccs.vault + PvOff.totalShares)).toNat =
          (absOfConc c.raw).totalShares - (absOfConc c.raw).userPending := by
        rw [hPost.1.2.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hBase.burnEq ▸ Nat.le_trans hUs hTot)),
          hBase.burnEq]
        rfl
      have hBal := hPost.1.2.2.2.2.2.2.2.1
      have hPayLe : (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svm).toNat ≤ (absOfConc c.raw).vaultEquity :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hBal)
      have hEqSub : (splBalance v c.raw.wdAccs.dexVault).toNat =
          (absOfConc c.raw).vaultEquity - (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svm).toNat :=
        Nat.eq_sub_of_add_eq hBal
      have hAbsEq : absOfConc { c.raw with svm := v } = wdNext (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svm).toNat
          (absOfConc { c.raw with svm := v }).userShares (absOfConc c.raw) := by
        simp [absOfConc, wdNext, hSlot, hTotSub, hPendSub, hDrain.2.1, hDrain.2.2.2.1, hDepCap, hEqSub]
      have hInv' : VaultConcInv K { c.raw with svm := v } :=
        ⟨hAbsEq ▸ vaultAbsInv_pres (absOfConc c.raw) (mkVaultAct u .withdrawPending) _ c.inv.1
          (VaultAbsStep.wd _ _ hPos hGe hP hUs hTot hPayLe fun hNe => wd_rem_shares_eq hBase hUs hPost hNe),
         fun hP' => absurd (Eq.mp (congrArg (fun x => 0 < x.userPending) hAbsEq) hP') (Nat.lt_irrefl 0)⟩
      exact ⟨⟨{ c.raw with svm := v }, hInv'⟩, VaultConcStep.wd hPos hGe hDisp hSlot rfl rfl hAbsEq⟩
    | dep _ _ hNe => exact absurd hAct hNe
    | cancel hNe => exact absurd hAct hNe
theorem vault_refinesRS (K u : Nat) :
    RefinesRS (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun _ => True) (VaultAbsInv K) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun c _ => ⟨absOfConc c.raw, c.inv.1, rfl⟩⟩
theorem vault_refinesRSAt {K u : Nat} (c₀ : VaultConcState K) :
    RefinesRSAt (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) c₀ (absOfConc c₀.raw) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun _ hc => ⟨absOfConc c₀.raw, rfl, hc ▸ rfl⟩⟩
theorem vault_concrete_mustExit (K u : Nat) (c : VaultConcState K) :
    MustExit (VaultConcLts K u) u (fun st => vaultMu (absOfConc st.raw))
      (fun st => vaultKappa (absOfConc st.raw)) (fun st => vaultHonestAct u (absOfConc st.raw))
      (fun st => (st.raw.svm.readU64 (dataPtr st.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0) c :=
  readySim_reflects_mustExit (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (vault_pending_mustExit u K (absOfConc c.raw) c.inv.1)
theorem vault_concrete_bounded_exit {K u J : Nat} (tr : Nat → VaultConcState K)
    (act : Nat → SealevelAction Nat Nat VaultIx) (hJust : VanGlabbeekJust (VaultConcLts K u) u
      (fun st => vaultMu (absOfConc st.raw))
      (fun st => (st.raw.svm.readU64 (dataPtr st.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0)
      J tr act) :
    ∃ k, k ≤ exitBound J K (vaultMu (absOfConc (tr 0).raw)) (vaultKappa (absOfConc (tr 0).raw)) ∧
      ((tr k).raw.svm.readU64 (dataPtr (tr k).raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 :=
  readySim_reflects_just_liveness (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (fun _ _ _ hI hS => vaultAbsInv_pres _ _ _ hI hS) (fun s hI => hI.1 ▸ Nat.sub_le s.depositCap s.vaultEquity)
    (vault_pending_mustExit u K) tr act hJust (tr 0).inv.1
theorem vault_sovereign_exit_witness :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000 9) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true ∧
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000 9) with
     | .ok () p => p.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) == 0 | .err _ _ => false) = true ∧
    Interferes (mkVaultAct 2 (.deposit 100)) (mkVaultAct 1 .withdrawPending) ∧
    Interferes (mkVaultAct 2 .cancelAmmExit) (mkVaultAct 1 .withdrawPending) ∧
    ¬ Interferes (mkVaultAct 2 .advanceSlot) (mkVaultAct 1 .withdrawPending) ∧
    exitBound 1 1000 3 500 = 7006 := by decide +kernel
end Percolator.Verify.AbstractVaultSovereignExit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignExit."
