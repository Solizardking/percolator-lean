import Percolator.Verify.AbstractExactVaultSpecModel
import LeanSVM.Verify.CpiCommitted

/-! # Exact Vault Spec Keystone: Reusable CPI Frame (Issue #171)

`CpiKeeps s t views` says a step leaves every byte above the stack untouched outside the footprints of
the forwarded accounts. `signed_cpi_keeps` proves it ONCE for any staged CPI (`CpiInvokeSpec` wire plus
`SignedCpiCallSpec` call), whatever the callee program, opcode, signer seeds or trailing accounts are.
`CpiKeeps.vaultRec` and `CpiKeeps.receiptRec` turn it into exact record equations, so a vault handler
that ends in a Core CPI keeps its pre-CPI vault and receipt records with no byte-level argument. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto Percolator
open Percolator.PercolatorVault Percolator.Verify.AbstractExactVaultSpecModel
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Every byte above the stack and outside the forwarded accounts' footprints survives the step. -/
def CpiKeeps (s t : SvmState) (views : List AccountView) : Prop :=
  ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ CpiCommitted.CpiFoot s views x → t.mem x = s.mem x

namespace CpiKeeps
variable {s t u : SvmState} {views : List AccountView}

/-- A valid span that no forwarded account footprint meets is kept whole. -/
theorem kept (K : CpiKeeps s t views) {base len : Ptr} (valid : SpanValid base len)
    (out : ∀ x, inSpan base len x → ¬ CpiCommitted.CpiFoot s views x) : Kept s t base len [] :=
  ⟨valid, fun x hx _ => K x (Nat.le_trans valid.1 hx.1) (out x hx)⟩

/-- A vault account that is not forwarded to the CPI keeps its exact record. -/
theorem vaultRec (K : CpiKeeps s t views) {v : Ptr} (valid : SpanValid v PvOff.size)
    (out : ∀ x, inSpan v PvOff.size x → ¬ CpiCommitted.CpiFoot s views x) :
    VaultRec.read t v = VaultRec.read s v := VaultRec.read_same (K.kept valid out)

/-- A receipt account that is not forwarded to the CPI keeps its exact record. -/
theorem receiptRec (K : CpiKeeps s t views) {r : Ptr} (valid : SpanValid r PvRecOff.size)
    (out : ∀ x, inSpan r PvRecOff.size x → ¬ CpiCommitted.CpiFoot s views x) :
    ReceiptRec.read t r = ReceiptRec.read s r := ReceiptRec.read_same (K.kept valid out)

/-- The header data-length word of an account is the same in two states that agree above the stack. -/
theorem len_eq (same : ∀ y, STACK_MEM_HI.toNat ≤ y.toNat → u.mem y = s.mem y) {a : AccountView}
    (m : inAccMem a 88) : u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
  have hdr := WireAuto.CpiBufAuto.inAccMem_hdr_dataLen m
  readU64_eq_of_memEqRange (Nat.le_of_lt hdr.2) fun y hy => same y (Nat.le_trans hdr.1 hy.1)

/-- A step that only touches the stack in front of the CPI (the account-table setup) keeps the frame. -/
theorem of_prefix (same : ∀ y, STACK_MEM_HI.toNat ≤ y.toNat → u.mem y = s.mem y)
    (mems : ∀ a ∈ views, inAccMem a 88) (K : CpiKeeps u t views) : CpiKeeps s t views := fun x xHi out =>
  (K x xHi fun ⟨a, ha, lo, up⟩ => out ⟨a, ha, lo, len_eq same (mems a ha) ▸ up⟩).trans (same x xHi)

/-- `of_prefix` for a symbolic stack-only frame. -/
theorem of_stack_prefix (F : SymFrame (fun _ => False) s u) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88) (K : CpiKeeps u t views) : CpiKeeps s t views :=
  of_prefix (fun y yHi => F.mem y fun h => h.elim
    (fun low => Nat.not_lt_of_ge (Nat.le_trans hi yHi) low) False.elim) mems K

end CpiKeeps

/-- **Reusable CPI frame.** Any staged and successfully invoked CPI keeps every byte above the stack
    outside the footprints of the accounts it forwards. No assumption on the callee. -/
theorem signed_cpi_keeps {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (mems : ∀ a ∈ views, inAccMem a 88)
    (nowrap : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) : CpiKeeps s t views := fun x xHi out => by
  have closed : cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = false := by
    refine Bool.eq_false_iff.mpr fun open_ => ?_
    obtain ⟨info, member, allowed⟩ := List.any_eq_true.mp open_
    rw [wire.infos] at member
    obtain ⟨a, ha, same, hip⟩ := CpiCommitted.infoMember call.infosPtr views wire.infosEnd member
    rw [same, cpiAccountWritable_false_of_disjoint hip xHi (AccWindow.of_inAccMem (mems a ha)) _ (Or.inr ?_)]
      at allowed
    · exact Bool.false_ne_true allowed
    · by_cases below : x.toNat < a.toNat
      · exact AccWindow.disjoint_below (mems a ha) below (nowrap a ha) _
      · exact AccWindow.disjoint_above (mems a ha) (nowrap a ha)
          (Nat.le_of_not_lt fun up => out ⟨a, ha, Nat.le_of_not_lt below, up⟩) _
  rw [ok.writeback x, closed]
  exact wire.above x (Nat.le_trans hi xHi)

/-- The same frame read off a forward spec, the shape the deposit tail produces. -/
theorem forward_cpi_keeps {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (mems : ∀ a ∈ views, inAccMem a 88)
    (nowrap : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) : CpiKeeps s t views :=
  signed_cpi_keeps spec.wire spec.ok hi mems nowrap

end Percolator.Verify.AbstractExactVaultSpecCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecCpi."
