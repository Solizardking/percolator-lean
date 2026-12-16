import Percolator.Verify.AbstractExactVaultSpecModel
import Percolator.Verify.AbstractExactVaultSpecCpi

/-! # Exact Vault Spec, Admin Group: CPI Bystander Frame (Issue #171)

Thin wrapper over the shared frame `AbstractExactVaultSpecCpi.signed_cpi_keeps`: `Apart` is the
per-account layout premise of the admin handlers, and `cpi_keeps` turns it into a `Kept` fact for
a span that lies apart from every handed view, with no premise on the callee. The admin handlers
(Ops 0, 1, 7, 8) never pass the vault account to their CPI, so the vault record survives it. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open LeanSVM.AccountView (dataPtr)
open Percolator.PercolatorVault (PvOff.size)
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecCpi

/-- The span `[p, p + len)` lies wholly below the serialized account `a` or wholly above its data
    and realloc window, with the account data length read in state `s`. -/
structure Apart (s : SvmState) (p len : Ptr) (a : AccountView) : Prop where
  window : inAccMem a 88
  limit : (dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  side : p.toNat + len.toNat ≤ a.toNat ∨
    (dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat

/-- `Apart` moves along any step that writes only below the entry stack pointer. -/
theorem Apart.of_frame {s u : SvmState} {p len : Ptr} {a : AccountView} (A : Apart s p len a)
    (frame : SymFrame (fun _ => False) s u) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : Apart u p len a :=
  have same := CpiKeeps.len_eq (u := u) (s := s) (fun y yHi => frame.mem y fun h => h.elim
    (fun low => Nat.not_lt_of_ge (Nat.le_trans hi yHi) low) False.elim) A.window
  ⟨A.window, same ▸ A.limit, same ▸ A.side⟩

/-- A span `Apart` from every view meets no CPI footprint: the `out` argument of `CpiKeeps.kept`. -/
theorem Apart.out {s : SvmState} {p len : Ptr} {views : List AccountView}
    (apart : ∀ a ∈ views, Apart s p len a) :
    ∀ x, inSpan p len x → ¬ CpiCommitted.CpiFoot s views x := fun x hx ⟨a, ha, lo, up⟩ => by
  have side := (apart a ha).side
  unfold inSpan at hx
  omega

/-- The shared frame `signed_cpi_keeps` in `Apart` form: a marshalled CPI keeps every byte of a
    valid span that is `Apart` from each handed view. Nothing is assumed about the callee. -/
theorem cpi_keeps {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (valid : SpanValid p len)
    (apart : ∀ a ∈ views, Apart s p len a) : Kept s t p len [] :=
  (signed_cpi_keeps wire ok hi (fun a ha => (apart a ha).window) fun a ha => (apart a ha).limit).kept valid
    (Apart.out apart)

/-- The vault record is unchanged by a stack-only prefix followed by a bystander CPI. -/
theorem record_kept {s u w t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {v : Ptr}
    (frame : SymFrame (fun _ => False) s u) (wire : CpiInvokeSpec u w call program ix entries views)
    (ok : SignedCpiCallSpec call w t) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (valid : SpanValid v PvOff.size) (apart : ∀ a ∈ views, Apart s v PvOff.size a) :
    Kept s t v PvOff.size [] ∧ VaultRec.read t v = VaultRec.read s v := by
  have pre : Kept s u v PvOff.size [] :=
    Kept.of_frame frame valid (Nat.le_trans hi valid.1) fun _ _ h => h.elim
  have post := cpi_keeps wire ok (Nat.le_trans frame.spLe hi) valid
    fun a ha => (apart a ha).of_frame frame hi
  have all : Kept s t v PvOff.size [] := (pre.trans post).mono fun _ h => nomatch h
  exact ⟨all, VaultRec.read_same all⟩

end Percolator.Verify.AbstractExactVaultSpecAdminCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminCpi."
