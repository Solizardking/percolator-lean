import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractWindDownAndLiveness
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
private theorem readbackAbove {s t : SvmState} {lo : UInt64} (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)
theorem op7_readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)
theorem op7_readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)
/-! SPL Token v1 PDA-signed transfer liveness. -/
theorem op7_callerAccount {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) : CallerAccount b.sPre (b.slotPtr i.val) := by
  have info := b.slot_info nd
  refine ⟨info.1, by
    omega, ?_⟩
  rw [b.bundle_callerSlotPrivileges_at nd]
  simp
theorem op7_callerWritable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true) :
    accCallerWritable b.sPre (b.slotPtr i.val) = true :=
  (accCallerWritable_iff_metaIsWritable c metas sg ix pid b.hB rfl
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr wr
theorem op7_callerWritable_eq {s t : SvmState} {a : AccountView}
    (priv : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (wr : t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset)) :
    accCallerWritable t a = accCallerWritable s a := by
  unfold accCallerWritable
  rw [priv, wr]
theorem op7_delegate_of_unchanged {s t : SvmState} {a : AccountView}
    (hu : AccMemUnchanged s t a 253) (span : SpanValid a 253)
    (key : accKey t a = accKey s a)
    (h : s.readU32 (a.dataPtr + 72) = 1 → readPubkey s (a.dataPtr + 76) ≠ accKey s a) :
    t.readU32 (a.dataPtr + 72) = 1 → readPubkey t (a.dataPtr + 76) ≠ accKey t a := by
  have tag := hu.readU32 span (off := 160) (by decide)
  have pk := hu.readPubkey span (off := 164) (by decide)
  simp only [AccountView.dataPtr, u64_add_assoc] at h ⊢
  intro ht hk
  exact h (tag.trans ht) (pk.trans (hk.trans key))
theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]
/-- Account-window reads of `t` agreeing with a reference `s0` on the five transfer accounts. -/
theorem acctReads {t s0 : SvmState} {vaultPda mint destTok tokProg dex : AccountView}
    (aV : AccMemUnchanged s0 t vaultPda 253) (aM : AccMemUnchanged s0 t mint 170)
    (aD : AccMemUnchanged s0 t destTok 253) (aT : AccMemUnchanged s0 t tokProg 88) (aX : AccMemUnchanged s0 t dex 88)
    (hDexNW : dex.toNat + 88 < 2 ^ 64) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64) :
    accKey t vaultPda = accKey s0 vaultPda ∧ accKey t mint = accKey s0 mint ∧ accKey t destTok = accKey s0 destTok ∧
      accKey t tokProg = accKey s0 tokProg ∧ accKey t dex = accKey s0 dex ∧
      accOwner t vaultPda = accOwner s0 vaultPda ∧ accOwner t mint = accOwner s0 mint ∧
      accOwner t destTok = accOwner s0 destTok ∧ t.mem (mint.dataPtr + 45) = s0.mem (mint.dataPtr + 45) ∧
      t.mem (mint.dataPtr + 44) = s0.mem (mint.dataPtr + 44) ∧
      t.mem (vaultPda.dataPtr + 108) = s0.mem (vaultPda.dataPtr + 108) ∧
      t.mem (destTok.dataPtr + 108) = s0.mem (destTok.dataPtr + 108) ∧
      readPubkey t vaultPda.dataPtr = readPubkey s0 vaultPda.dataPtr ∧
      readPubkey t destTok.dataPtr = readPubkey s0 destTok.dataPtr ∧
      readPubkey t (vaultPda.dataPtr + 32) = readPubkey s0 (vaultPda.dataPtr + 32) ∧
      t.readU32 (vaultPda.dataPtr + 109) = s0.readU32 (vaultPda.dataPtr + 109) ∧
      t.readU32 (destTok.dataPtr + 109) = s0.readU32 (destTok.dataPtr + 109) ∧
      splBalance t vaultPda = splBalance s0 vaultPda ∧ splBalance t destTok = splBalance s0 destTok ∧
      t.mem (vaultPda + ABI.accIsWritableOffset) = s0.mem (vaultPda + ABI.accIsWritableOffset) ∧
      t.mem (destTok + ABI.accIsWritableOffset) = s0.mem (destTok + ABI.accIsWritableOffset) ∧
      t.readU64 (vaultPda + ABI.accDataLenOffset) = s0.readU64 (vaultPda + ABI.accDataLenOffset) ∧
      t.readU64 (mint + ABI.accDataLenOffset) = s0.readU64 (mint + ABI.accDataLenOffset) ∧
      t.readU64 (destTok + ABI.accDataLenOffset) = s0.readU64 (destTok + ABI.accDataLenOffset) := by
  have : (253 : UInt64).toNat = 253 := rfl
  have : (170 : UInt64).toNat = 170 := rfl
  have : (88 : UInt64).toNat = 88 := rfl
  have rg {a sz : UInt64} (o w : UInt64) (A : AccMemUnchanged s0 t a sz) (fit : o.toNat + w.toNat ≤ sz.toNat)
      (acc : a.toNat + sz.toNat < 2 ^ 64) :
      (a + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange t.mem s0.mem (a + o) w := by
    have := u64_add_toNat_noWrap (a := a) (b := o) (by omega)
    exact ⟨by omega, memEqRange_symm (memEqRange_sub A (by omega) (by omega))⟩
  unfold accKey accOwner splBalance AccountView.keyPtr AccountView.ownerPtr AccountView.dataPtr
  simp only [SPL_TOKEN_AMOUNT_OFF.eq_1, u64_add_assoc]
  and_intros
  all_goals first
    | exact (rg _ 32 (by assumption) (by decide) (by omega)).elim readPubkey_eq_of_memEqRange
    | exact (rg _ 8 (by assumption) (by decide) (by omega)).elim readU64_eq_of_memEqRange
    | exact (rg _ 4 (by assumption) (by decide) (by omega)).elim readU32_eq_of_memEqRange
    | exact (rg _ 1 (by assumption) (by decide) (by omega)).2 _ ⟨Nat.le_refl _, Nat.lt_add_one _⟩
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
