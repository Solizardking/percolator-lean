import Percolator.Verify.TypedVaultQueueNiWdPre
import LeanSVM.Verify.Hygiene

/-! # Concrete Non-Vacuous Compiled Op 3 (`WithdrawVault`) Execution Witness -/

namespace Percolator.Verify.TypedVaultQueueNiWdBody

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiWdPre

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem req_ok (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, hc, ↓reduceIte, SolanaM.pure]

private theorem ld64 {s : SvmState} {p o v : Ptr} (h : s.readU64 (p + o) = v) :
    loadU64 p o s = .ok v s := by
  change SvmStep.ok (s.readU64 (p + o)) s = .ok v s
  rw [h]

private theorem rd_of_stk {s t : SvmState} (fr : MemStackOr s t (fun _ => False))
    {p : Ptr} (hp : inAccMem p 8) : t.readU64 p = s.readU64 p :=
  readU64_outside_writes fr hp (fun _ _ h => h)

private theorem rd_of_pend {s t : SvmState}
    (fr : MemStackOr s t (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x))
    {p : Ptr} (hp : inAccMem p 8)
    (hD : spansDisjoint (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 p 8) :
    t.readU64 p = s.readU64 p :=
  readU64_outside_writes fr hp (fun _ hx => not_inSpan_of_spansDisjoint hD hx)

private theorem wd_inAcc (p : Ptr) (h : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64) :
    inAccMem p 8 := h

private theorem stk_of_out {s t : SvmState}
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    MemStackOr s t (fun _ => False) :=
  fun x hx => h x (fun hlt => hx (Or.inl hlt))

private theorem wd_disj (p q l1 l2 : Ptr)
    (h : p.toNat + l1.toNat ≤ q.toNat ∨ q.toNat + l2.toNat ≤ p.toNat) : spansDisjoint p l1 q l2 := h

private theorem wd_body_ok {w : SvmState} (hFr0 : MemStackOr vWdS0 w (fun _ => False))
    (hSp0 : w.stackSp = STACK_MEM_HI - 40) :
    ∃ postWd, hwNav wdAccs 11 wdIxSlice 10 w = .ok () postWd ∧
      MemStackOr vWdS0 postWd (Wall wdAccs) ∧
      postWd.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) = 1501 ∧
      postWd.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 501 := by
  have r0_last : w.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.lastDepositSlot) = 0 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 80 (by decide +kernel)).trans (by decide +kernel))
  have r0_lock : w.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.lockupSlots) = 0 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans
      ((wdU64 ⟨0, by decide⟩ 136 (by decide +kernel)).trans (by decide +kernel))
  have r0_im : w.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.totalIm) = 0 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans
      ((wdU64 ⟨5, by decide⟩ 104 (by decide +kernel)).trans (by decide +kernel))
  have r0_burn : w.readU64 (wdIxSlice.ptr + 1) = 1 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans wdIxBurn
  have r0_rpend : w.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.pendingWithdrawShares) = 1 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel))
  have r0_vpend : w.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 502 :=
    (rd_of_stk hFr0 (wd_inAcc _ (by decide +kernel))).trans
      ((wdU64 ⟨0, by decide⟩ 296 (by decide +kernel)).trans (by decide +kernel))
  have hPendNW : (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by decide +kernel
  obtain ⟨t1, hStPend, hFr1_w, hSp1, hPend1⟩ : ∃ t1,
      storeU64 (AccountView.dataPtr (wdPtr 0)) PvOff.totalPendingShares 501 w = .ok () t1 ∧
      MemStackOr w t1 (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x) ∧
      t1.stackSp = STACK_MEM_HI - 40 ∧
      t1.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 501 :=
    ⟨_, (fwd_storeU64 (AccountView.dataPtr (wdPtr 0)) PvOff.totalPendingShares 501 w hPendNW).run,
      memStackOr_writeU64 (s := w) 501 hPendNW, hSp0, SvmState.readU64_writeU64_same _ _ _⟩
  have hFr1 : MemStackOr vWdS0 t1
      (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x) :=
    (hFr0.trans hFr1_w).weaken (fun _ h => h.elim False.elim id)
  have hFh1 : FreshHyp wdAccs t1 := (wdFresh.stk wdLay hFr0).heap wdLay hFr1_w
  obtain ⟨t1s, hAlloc24, hFr1s, hSp1s⟩ : ∃ t1s, stackAlloc 24 t1 = .ok (STACK_MEM_HI - 64) t1s ∧
      MemStackOr t1 t1s (fun _ => False) ∧ t1s.stackSp = STACK_MEM_HI - 64 := by
    refine ⟨{ t1 with stackSp := STACK_MEM_HI - 64 }, ?_, fun _ _ => rfl, rfl⟩
    unfold stackAlloc rawStackAlloc
    rw [hSp1]
    rfl
  obtain ⟨t2, hS2, hF2, hSp2, _⟩ := stk_store t1s (STACK_MEM_HI - 64) 0 0 (by decide)
  obtain ⟨t3, hS3, hF3, hSp3, _⟩ := stk_store t2 (STACK_MEM_HI - 64) 8 (AccountView.keyPtr (wdPtr 10)) (by decide)
  obtain ⟨t4, hS4, hF4, hSp4, _⟩ := stk_store t3 (STACK_MEM_HI - 64) 16 0 (by decide)
  have hFr14 : MemStackOr t1 t4 (fun _ => False) :=
    (hFr1s.trans_same hF2).trans_same (hF3.trans_same hF4)
  have hFr4 : MemStackOr vWdS0 t4 (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x) :=
    (hFr1.trans hFr14).weaken (fun _ h => h.elim id False.elim)
  have hFh4 : FreshHyp wdAccs t4 := hFh1.stk wdLay hFr14
  have hCap4 : t4.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.capital) = 1000 :=
    (rd_of_pend hFr4 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨5, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel))
  have hLmm4 : t4.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.totalLockedMm) = 0 :=
    (rd_of_pend hFr4 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨5, by decide⟩ 16 (by decide +kernel)).trans (by decide +kernel))
  have hNav4 : loadFreshPvNav (AccountView.dataPtr (wdPtr 0)) (wdPtr 5) (wdPtr 10)
      (STACK_MEM_HI - 64) 10 0 t4 = .ok (1000, 1000) t4 := by
    have h := fresh_flat (AccountView.dataPtr (wdPtr 0)) (STACK_MEM_HI - 64) 10 (wdPtr 5) (wdPtr 10)
      0 t4 hFh4.k1 hFh4.k2 hFh4.k3 hFh4.k4 hFh4.inact (by rw [hCap4, hLmm4]
                                                          decide)
    rw [hCap4, hLmm4] at h
    exact h
  have hSpot4 : pvCheckDepositSpotAligned (AccountView.dataPtr (wdPtr 0)) (wdPtr 5) (wdPtr 10)
      (STACK_MEM_HI - 64) true t4 = .ok () t4 := by
    unfold pvCheckDepositSpotAligned
    have hIm4 : t4.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.totalIm) = 0 := hFh4.flat
    simp only [loadU64, rawLoadU64, hIm4, Bind.bind, SolanaM.bind, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  have hRoom4 : StackRoom t4 200 := by
    unfold StackRoom
    rw [hSp4.trans (hSp3.trans (hSp2.trans hSp1s))]
    decide
  obtain ⟨rLive, t5, hMulLive, hRLive, _, hStep5, hFr45', _⟩ :=
    mulDiv64_succeeds_full 1 1000 1502 t4 (by decide) (by decide) (hRoom4.mono (by decide))
  have hFr45 := stk_of_out hFr45'
  have hRLive0 : rLive = 0 := UInt64.toNat_inj.mp (hRLive.trans (by decide))
  subst hRLive0
  have hFr5 : MemStackOr vWdS0 t5 (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x) :=
    (hFr4.trans hFr45).weaken (fun _ h => h.elim id False.elim)
  have hRoom5 : StackRoom t5 180 := ⟨by have := hStep5.1
                                        have := hRoom4.1
                                        omega, Nat.le_trans hStep5.2 hRoom4.2⟩
  obtain ⟨rCap, t6, hMulCap, hRCap, _, _, hFr56', _⟩ :=
    mulDiv64_succeeds_full 1 1 1 t5 (by decide) (by decide) (hRoom5.mono (by decide))
  have hFr56 := stk_of_out hFr56'
  have hRCap1 : rCap = 1 := UInt64.toNat_inj.mp (hRCap.trans (by decide))
  subst hRCap1
  have hFr6 : MemStackOr vWdS0 t6 (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x) :=
    (hFr5.trans hFr56).weaken (fun _ h => h.elim id False.elim)
  have hPend6 : t6.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 501 :=
    (rd_of_stk ((hFr14.trans_same hFr45).trans_same hFr56) (wd_inAcc _ (by decide +kernel))).trans hPend1
  obtain ⟨t7, hAcc7, hFr67, _⟩ := accrue_ex (AccountView.dataPtr (wdPtr 1)) 10 t6 wdLay.mR
  have hShNW : (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by decide +kernel
  obtain ⟨t8, hStSh, hFr78, hSh8⟩ : ∃ t8,
      storeU64 (AccountView.dataPtr (wdPtr 0)) PvOff.totalShares 1501 t7 = .ok () t8 ∧
      MemStackOr t7 t8 (fun x => inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) 8 x) ∧
      t8.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) = 1501 :=
    ⟨_, (fwd_storeU64 (AccountView.dataPtr (wdPtr 0)) PvOff.totalShares 1501 t7 hShNW).run,
      memStackOr_writeU64 (s := t7) 1501 hShNW, SvmState.readU64_writeU64_same _ _ _⟩
  have hFr68 : MemStackOr t6 t8 (fun x => inSpan (AccountView.dataPtr (wdPtr 1)) 152 x ∨
      inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) 8 x) := hFr67.trans hFr78
  have hFr8' : MemStackOr vWdS0 t8 (fun x =>
      inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8 x ∨
      inSpan (AccountView.dataPtr (wdPtr 1)) 152 x ∨
      inSpan (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) 8 x) := hFr6.trans hFr68
  have hLamFit8 : (t8.readU64 (wdPtr 2 + ABI.accLamportsOffset)).toNat +
      (t8.readU64 (wdPtr 1 + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
    have hR (k : Fin 11) (h1 : spansDisjoint (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) 8
        (wdPtr k.1 + ABI.accLamportsOffset) 8)
        (h2 : spansDisjoint (AccountView.dataPtr (wdPtr 1)) 152 (wdPtr k.1 + ABI.accLamportsOffset) 8)
        (h3 : spansDisjoint (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) 8
          (wdPtr k.1 + ABI.accLamportsOffset) 8) (hp : inAccMem (wdPtr k.1 + ABI.accLamportsOffset) 8) :
        t8.readU64 (wdPtr k.1 + ABI.accLamportsOffset) = (wdSpec k).lamports :=
      (readU64_outside_writes hFr8' hp (fun _ hx hW => hW.elim (not_inSpan_of_spansDisjoint h1 hx)
        (fun h => h.elim (not_inSpan_of_spansDisjoint h2 hx) (not_inSpan_of_spansDisjoint h3 hx)))).trans
        (wdSlotInfo k).2.2.2.2.2.1
    rw [hR ⟨2, by decide⟩ (wd_disj _ _ _ _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))
          (wd_disj _ _ _ _ (by decide +kernel)) (wd_inAcc _ (by decide +kernel)),
        hR ⟨1, by decide⟩ (wd_disj _ _ _ _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))
          (wd_disj _ _ _ _ (by decide +kernel)) (wd_inAcc _ (by decide +kernel))]
    decide +kernel
  obtain ⟨t9, hApp9, hFr89, _⟩ := apply_full (wdPtr 1) (wdPtr 2) 1 t8 wdLay.mR wdLay.mHr
    wdLay.mHo wdLay.d1 hLamFit8
  have hFr9 : MemStackOr vWdS0 t9 (Wall wdAccs) :=
    (hFr8'.trans hFr89).weaken (fun x h => by
      have hSubR : inSpan (AccountView.dataPtr (wdPtr 1)) 152 x → inSpan (wdPtr 1) 240 x := fun hr => by
        unfold inSpan at hr ⊢
        have hDP : (AccountView.dataPtr (wdPtr 1)).toNat = (wdPtr 1).toNat + 88 := by decide +kernel
        have h152 : (152 : Ptr).toNat = 152 := rfl
        have h240 : (240 : Ptr).toNat = 240 := rfl
        omega
      exact h.elim (fun ha => ha.elim Or.inr (fun hb => hb.elim (fun hr => Or.inl (Or.inl (Or.inl (hSubR hr))))
        (fun hs => Or.inl (Or.inr hs)))) (fun hc => hc.elim (fun hr => Or.inl (Or.inl (Or.inl hr)))
        (fun ho => Or.inl (Or.inl (Or.inr ho)))))
  have hFit9 : (t9.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.capital)).toNat +
      (t9.readU64 (AccountView.dataPtr (wdPtr 5) + PflOff.totalLockedMm)).toNat < 2 ^ 64 :=
    fit_wall wdAccs wdIxSlice wdLay vWdS0 t9 hFr9 (by
      have hC0 : vWdS0.readU64 (AccountView.dataPtr wdAccs.vaultPfl + PflOff.capital) = 1000 :=
        (wdU64 ⟨5, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel)
      have hL0 : vWdS0.readU64 (AccountView.dataPtr wdAccs.vaultPfl + PflOff.totalLockedMm) = 0 :=
        (wdU64 ⟨5, by decide⟩ 16 (by decide +kernel)).trans (by decide +kernel)
      rw [hC0, hL0]
      decide)
  have hOut89 (p : Ptr) (hp : inAccMem p 8) (h1 : spansDisjoint (wdPtr 1) 240 p 8)
      (h2 : spansDisjoint (wdPtr 2) 88 p 8) : t9.readU64 p = t8.readU64 p :=
    readU64_outside_writes hFr89 hp (fun _ hx hW =>
      hW.elim (not_inSpan_of_spansDisjoint h1 hx) (not_inSpan_of_spansDisjoint h2 hx))
  have hSh9 : t9.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) = 1501 :=
    (hOut89 _ (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))
      (wd_disj _ _ _ _ (by decide +kernel))).trans hSh8
  have hPend9 : t9.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 501 :=
    (hOut89 _ (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))
      (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((readU64_outside_writes hFr68 (wd_inAcc _ (by decide +kernel)) (fun _ hx hW => hW.elim
        (not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx)
        (not_inSpan_of_spansDisjoint (wd_disj _ _ _ _ (by decide +kernel)) hx))).trans hPend6)
  refine ⟨t9, ?_, hFr9, hSh9, hPend9⟩
  have r4_burn : t4.readU64 (wdIxSlice.ptr + 1) = 1 :=
    (rd_of_pend hFr4 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans wdIxBurn
  have r4_sh : t4.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.shares) = 1 :=
    (rd_of_pend hFr4 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 72 (by decide +kernel)).trans (by decide +kernel))
  have r4_tot : t4.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) = 1502 :=
    (rd_of_pend hFr4 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨0, by decide⟩ 152 (by decide +kernel)).trans (by decide +kernel))
  have r5_del : t5.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.withdrawDelaySlots) = 10 :=
    (rd_of_pend hFr5 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨0, by decide⟩ 264 (by decide +kernel)).trans (by decide +kernel))
  have r5_pend : t5.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.pendingWithdrawShares) = 1 :=
    (rd_of_pend hFr5 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel))
  have r5_unl : t5.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.withdrawUnlockSlot) = 10 :=
    (rd_of_pend hFr5 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 96 (by decide +kernel)).trans (by decide +kernel))
  have r5_cap : t5.readU64 (AccountView.dataPtr (wdPtr 1) + PvRecOff.exitCapPayout) = 1 :=
    (rd_of_pend hFr5 (wd_inAcc _ (by decide +kernel)) (wd_disj _ _ _ _ (by decide +kernel))).trans
      ((wdU64 ⟨1, by decide⟩ 120 (by decide +kernel)).trans (by decide +kernel))
  unfold hwNav
  dsimp only [wdAccs]
  rw [bind_ok (ld64 r0_last), bind_ok (ld64 r0_lock),
      bind_ok (show checkedAdd64 0 0 w = .ok 0 w from rfl),
      bind_ok (req_ok _ _ _ (by decide)), bind_ok (ld64 r0_im), bind_ok (ld64 r0_last),
      bind_ok (req_ok _ _ _ (by decide)), bind_ok (ld64 r0_burn), bind_ok (ld64 r0_rpend),
      bind_ok (ld64 r0_vpend)]
  simp only [ite_self]
  rw [bind_ok (show checkedSub64 502 1 Err.arithmeticOverflow w = .ok 501 w from rfl),
      bind_ok hStPend]
  have hFc := flat_count wdAccs 11 t1 hFh1
  dsimp only [wdAccs] at hFc
  unfold hwN2
  rw [bind_ok hFc]
  simp only [show ¬ ((11 : UInt64) > 11) from by decide, ↓reduceIte,
    show (11 : UInt64) - 11 = 0 from rfl]
  rw [bind_ok (show (Pure.pure (0 : UInt64) : SolanaM UInt64) t1 = .ok 0 t1 from rfl),
      bind_ok hAlloc24, bind_ok hS2, bind_ok hS3, bind_ok hS4,
      bind_ok (show loadU64 (STACK_MEM_HI - 64) 16 t4 =
        .ok (t4.readU64 (STACK_MEM_HI - 64 + 16)) t4 from rfl)]
  simp only [show ((0 : UInt64) == 0) = true from rfl, Bool.true_or, ↓reduceIte]
  rw [bind_ok (req_ok _ _ _ rfl), bind_ok (req_ok _ _ _ (by decide)),
      bind_ok hNav4, bind_ok hSpot4]
  unfold hwB1
  dsimp only
  rw [bind_ok (ld64 r4_burn), bind_ok (ld64 r4_sh), bind_ok (ld64 r4_tot),
      bind_ok (req_ok _ _ _ (by decide)),
      ite_eq_right (by decide : ¬ ((1000 : UInt64) == 0) = true), bind_ok hMulLive]
  unfold hwB1b pvQueuedPayout pvExitCapLimit
  dsimp only
  rw [bind_ok (ld64 r5_del), ite_eq_left (by decide : (10 : UInt64) > 0)]
  simp only [bind_assoc]
  rw [bind_ok (ld64 r5_pend), bind_ok (ld64 r5_unl),
      bind_ok (req_ok _ _ _ (by decide)), bind_ok (req_ok _ _ _ (by decide)),
      bind_ok (req_ok _ _ _ (by decide)), bind_ok (ld64 r5_cap),
      bind_ok hMulCap, ite_eq_left (by decide : (0 : UInt64) ≤ 1),
      bind_ok (show (Pure.pure (0 : UInt64) : SolanaM UInt64) t6 = .ok 0 t6 from rfl),
      bind_ok hAcc7, show (1502 : UInt64) - 1 = 1501 from rfl, bind_ok hStSh]
  unfold hwB2
  dsimp only
  rw [show (1 : UInt64) - 1 = 0 from rfl, bind_ok hApp9]
  exact cpi_zero wdAccs 0 0 t9 hFit9

theorem vWdDispatch_ok :
    ∃ postWd, PercolatorVault.dispatch ACC_MEM_LO vWdS0 = .ok () postWd ∧
      MemStackOr vWdS0 postWd (Wall wdAccs) ∧
      postWd.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalShares) = 1501 ∧
      postWd.readU64 (AccountView.dataPtr (wdPtr 0) + PvOff.totalPendingShares) = 501 := by
  obtain ⟨w, hPre, hFr0, hSp0⟩ := wdPre_ok
  obtain ⟨postWd, hBody, hFr, hSh, hPend⟩ := wd_body_ok hFr0 hSp0
  refine ⟨postWd, ?_, hFr, hSh, hPend⟩
  unfold PercolatorVault.dispatch
  have hParse : Input.parseIxOnly ACC_MEM_LO vWdS0 = .ok (11, wdPtr 0, wdIxSlice, wdPid) vWdS0 := by
    have hp := wdValid.parseIxOnly_valid
    rw [show UInt64.ofNat wdSpecs.length = 11 from by decide +kernel] at hp
    exact hp
  rw [bind_ok hParse]
  dsimp only
  rw [bind_ok (req_ok _ _ _ (by decide)),
      bind_ok (show loadU8 wdIxSlice.ptr 0 vWdS0 = .ok 3 vWdS0 from by
        change SvmStep.ok (vWdS0.readU8 (wdIxSlice.ptr + 0)) vWdS0 = _
        rw [u64_add_0, wdIxOp])]
  simp only [show ((3 : UInt8) == 0) = false from by decide, show ((3 : UInt8) == 1) = false from by decide,
    show ((3 : UInt8) == 2) = false from by decide, show ((3 : UInt8) == 3) = true from by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [handle_split, hPre]
  exact hBody

end Percolator.Verify.TypedVaultQueueNiWdBody

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWdBody."
