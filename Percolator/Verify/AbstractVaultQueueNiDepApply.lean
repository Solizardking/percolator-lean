import Percolator.Verify.AbstractVaultQueueNiDepPre
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) Receipt-Application Step Witness -/

namespace Percolator.Verify.AbstractVaultQueueNiDepApply

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultQueueNiFixture
open Percolator.Verify.AbstractVaultQueueNiDepPre

def depFoot (x : Ptr) : Prop :=
  inSpan (AccountView.dataPtr (depPtr 1)) PvRecOff.size x ∨
  inSpan (AccountView.dataPtr (depPtr 0)) PvOff.size x

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem fr_mono {s t : SvmState} {A B : Ptr → Prop}
    (h : MemStackOr s t A) (sub : ∀ x, A x → B x) : MemStackOr s t B :=
  fun x hx => h x (fun ha => hx (ha.elim Or.inl (fun a => Or.inr (sub x a))))

private theorem st64_step {base off val : UInt64} {w : SvmState} (hNw : (base + off).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, storeU64 base off val w = .ok () t ∧ MemStackOr w t (fun x => inSpan (base + off) 8 x) ∧ Plain w t ∧
      t.stackSp = w.stackSp ∧ t.readU64 (base + off) = val := by
  have c := fwd_storeU64 base off val w hNw
  exact ⟨w.writeU64 (base + off) val, c.run, c.mem, ⟨_, _, rfl⟩, rfl,
    SvmState.readU64_writeU64_same w (base + off) val⟩

private theorem st64_keep {base off : UInt64} (p : UInt64) {w t : SvmState}
    (hFr : MemStackOr w t (fun x => inSpan (base + off) 8 x))
    (hp : inAccMem p 8) (hDisj : (base + off).toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ (base + off).toNat) :
    t.readU64 p = w.readU64 p :=
  readU64_outside_writes hFr hp (fun _ hx hIn => by
    unfold inSpan at hx hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)

theorem apply_dep_run {sPre : SvmState}
    (hFr : MemStackOr vDepS0 sPre (fun _ => False)) :
    ∃ sPost,
      pvApplyDepositReceipt (AccountView.dataPtr (depPtr 1)) (AccountView.dataPtr (depPtr 0))
        true 10 1000 1502 3004 sPre = .ok () sPost ∧
      MemStackOr sPre sPost depFoot ∧ Plain sPre sPost ∧ sPost.stackSp = sPre.stackSp ∧
      sPost.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.totalShares) = 3004 := by
  let rD := AccountView.dataPtr (depPtr 1)
  let vD := AccountView.dataPtr (depPtr 0)
  have hSubR (off : UInt64) (hFit : off.toNat + 8 ≤ PvRecOff.size.toNat)
      (hAdd : (rD + off).toNat = (AccountView.dataPtr (depPtr 1)).toNat + off.toNat) :
      ∀ x, inSpan (rD + off) 8 x → depFoot x := fun x hx => Or.inl (by
    unfold inSpan at hx ⊢
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)
  have hSubV (off : UInt64) (hFit : off.toNat + 8 ≤ PvOff.size.toNat)
      (hAdd : (vD + off).toNat = (AccountView.dataPtr (depPtr 0)).toNat + off.toNat) :
      ∀ x, inSpan (vD + off) 8 x → depFoot x := fun x hx => Or.inr (by
    unfold inSpan at hx ⊢
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)
  obtain ⟨tA1, hSA1, hFA1, hPA1, hSpA1, _⟩ := st64_step (base := rD) (off := PvRecOff.cumShareSlots)
    (val := PercolatorVault.satAdd64 (sPre.readU64 (rD + PvRecOff.cumShareSlots))
      (PercolatorVault.satMul64
        (if sPre.readU64 (rD + PvRecOff.shares) >= sPre.readU64 (rD + PvRecOff.pendingWithdrawShares)
          then sPre.readU64 (rD + PvRecOff.shares) - sPre.readU64 (rD + PvRecOff.pendingWithdrawShares) else 0)
        (if (10 : UInt64) > sPre.readU64 (rD + PvRecOff.lastAccrualSlot)
          then 10 - sPre.readU64 (rD + PvRecOff.lastAccrualSlot) else 0)))
    (w := sPre) (by decide +kernel)
  obtain ⟨tA2, hSA2, hFA2, hPA2, hSpA2, _⟩ := st64_step (base := rD) (off := PvRecOff.lastAccrualSlot)
    (val := 10) (w := tA1) (by decide +kernel)
  have hAcc : accruePvReceipt rD 10 sPre = .ok () tA2 := by
    unfold accruePvReceipt
    rw [bind_ok (show loadU64 rD PvRecOff.shares sPre = .ok _ sPre from rfl),
        bind_ok (show loadU64 rD PvRecOff.pendingWithdrawShares sPre = .ok _ sPre from rfl),
        bind_ok (show loadU64 rD PvRecOff.lastAccrualSlot sPre = .ok _ sPre from rfl),
        bind_ok (show loadU64 rD PvRecOff.cumShareSlots sPre = .ok _ sPre from rfl),
        bind_ok hSA1]
    exact hSA2
  have hShA : tA2.readU64 (rD + PvRecOff.shares) = 1 := by
    have hT : inAccMem (rD + PvRecOff.shares) 8 := ⟨by decide +kernel, by decide +kernel⟩
    exact (st64_keep _ hFA2 hT (by decide +kernel)).trans ((st64_keep _ hFA1 hT (by decide +kernel)).trans
      ((readU64_outside_writes hFr hT (fun _ _ h => h)).trans
        ((depU64 ⟨1, by decide⟩ 72 (by decide +kernel)).trans (by decide +kernel))))
  let oldMin := tA2.readU64 (rD + PvRecOff.minShares)
  let newMin : UInt64 := if (1 : UInt64) == 0 then 1503 else if oldMin <= 1503 then oldMin else 1503
  obtain ⟨t1, hS1, hF1, hP1, hSp1, hTot1⟩ := st64_step (base := vD) (off := PvOff.totalShares)
    (val := 3004) (w := tA2) (by decide +kernel)
  obtain ⟨t2, hS2, hF2, hP2, hSp2, _⟩ := st64_step (base := rD) (off := PvRecOff.shares)
    (val := 1503) (w := t1) (by decide +kernel)
  obtain ⟨t3, hS3, hF3, hP3, hSp3, _⟩ := st64_step (base := rD) (off := PvRecOff.lastDepositSlot)
    (val := 10) (w := t2) (by decide +kernel)
  obtain ⟨t4, hS4, hF4, hP4, hSp4, _⟩ := st64_step (base := rD) (off := PvRecOff.startSlot)
    (val := 10) (w := t3) (by decide +kernel)
  obtain ⟨t5, hS5, hF5, hP5, hSp5, _⟩ := st64_step (base := rD) (off := PvRecOff.lastAccrualSlot)
    (val := 10) (w := t4) (by decide +kernel)
  obtain ⟨t6, hS6, hF6, hP6, hSp6, _⟩ := st64_step (base := rD) (off := PvRecOff.minShares)
    (val := newMin) (w := t5) (by decide +kernel)
  obtain ⟨t7, hS7, hF7, hP7, hSp7, _⟩ := st64_step (base := vD) (off := PvOff.totalDeposited)
    (val := PercolatorVault.satAdd64 (t6.readU64 (vD + PvOff.totalDeposited)) 1000) (w := t6)
    (by decide +kernel)
  have hRun : pvApplyDepositReceipt rD vD true 10 1000 1502 3004 sPre = .ok () t7 := by
    unfold pvApplyDepositReceipt
    rw [ite_eq_left rfl, bind_ok hAcc]
    dsimp only
    rw [bind_ok (show loadU64 rD PvRecOff.shares tA2 = .ok 1 tA2 from
          congrArg (SvmStep.ok · tA2) hShA),
        bind_ok (show loadU64 rD PvRecOff.minShares tA2 = .ok oldMin tA2 from rfl),
        bind_ok (show checkedAdd64 1 1502 tA2 = .ok 1503 tA2 from rfl),
        bind_ok hS1, bind_ok hS2, bind_ok hS3, bind_ok hS4, bind_ok hS5, bind_ok hS6,
        bind_ok (show loadU64 vD PvOff.totalDeposited t6 = .ok _ t6 from rfl)]
    exact hS7
  have hTot7 : t7.readU64 (vD + PvOff.totalShares) = 3004 := by
    have hT : inAccMem (vD + PvOff.totalShares) 8 := ⟨by decide +kernel, by decide +kernel⟩
    rw [st64_keep _ hF7 hT (by decide +kernel), st64_keep _ hF6 hT (by decide +kernel),
      st64_keep _ hF5 hT (by decide +kernel), st64_keep _ hF4 hT (by decide +kernel),
      st64_keep _ hF3 hT (by decide +kernel), st64_keep _ hF2 hT (by decide +kernel), hTot1]
  have hFrAll : MemStackOr sPre t7 depFoot :=
    ((fr_mono hFA1 (hSubR PvRecOff.cumShareSlots (by decide) (by decide +kernel))).trans_same
      (fr_mono hFA2 (hSubR PvRecOff.lastAccrualSlot (by decide) (by decide +kernel)))).trans_same
      ((fr_mono hF1 (hSubV PvOff.totalShares (by decide) (by decide +kernel))).trans_same
        ((fr_mono hF2 (hSubR PvRecOff.shares (by decide) (by decide +kernel))).trans_same
          ((fr_mono hF3 (hSubR PvRecOff.lastDepositSlot (by decide) (by decide +kernel))).trans_same
            ((fr_mono hF4 (hSubR PvRecOff.startSlot (by decide) (by decide +kernel))).trans_same
              ((fr_mono hF5 (hSubR PvRecOff.lastAccrualSlot (by decide) (by decide +kernel))).trans_same
                ((fr_mono hF6 (hSubR PvRecOff.minShares (by decide) (by decide +kernel))).trans_same
                  (fr_mono hF7 (hSubV PvOff.totalDeposited (by decide) (by decide +kernel)))))))))
  exact ⟨t7, hRun, hFrAll,
    (hPA1.trans hPA2).trans (hP1.trans (hP2.trans (hP3.trans (hP4.trans (hP5.trans (hP6.trans hP7)))))),
    hSp7.trans (hSp6.trans (hSp5.trans (hSp4.trans (hSp3.trans (hSp2.trans (hSp1.trans (hSpA2.trans hSpA1))))))),
    hTot7⟩

end Percolator.Verify.AbstractVaultQueueNiDepApply

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueNiDepApply."
