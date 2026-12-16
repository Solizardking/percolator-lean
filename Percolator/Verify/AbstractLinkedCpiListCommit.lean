import Percolator.Verify.AbstractLinkedCpiListWriteback
import Percolator.Verify.AbstractOracleLinkedCommit
import LeanSVM.Verify.Hygiene

/-!
List-generic commit equality of a linked CPI (Issue #176).

`list_slot_committed` reads one writable CPI account back from the caller's post-syscall state: the chain
account in the caller's slot is the chain account in the callee slot of any state `t` with the callee's final
memory. `list_untouched` says the syscall leaves every byte above the stack outside the writable CPI
accounts unchanged. `list_commit_eq` puts them together for an outer transaction `(c, metas, sg)` whose CPI
accounts are non-duplicate outer slots: committing the caller's post-syscall state on the outer transaction
gives, key by key, the same accounts as committing `t` on the CPI transaction over the pre-CPI commit
`commitTx c metas sg sP`. It assumes that the callee keeps the data length of every writable CPI account and
that the data-length words of the outer slots at `sP` are those of the serialized entry state. It does not
assume anything about which bytes the caller wrote before the CPI.
-/
namespace Percolator.Verify.AbstractLinkedCpiListCommit

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticLinkedCommitPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedMemEq
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListGo Percolator.Verify.AbstractLinkedCpiListWriteback
open Percolator.Verify.AbstractOracleLinkedCommit

section Slot
variable {sP u cs' t cpiEnd : SvmState} {inv : CpiInvocation} {acs : List CpiAcc} {p0 : Ptr}

theorem list_slot_committed (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hInfosEq : inv.infos = expectedCpiInfosList sP p0 (viewsOf acs))
    (hEnd : p0.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w)
    (hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length), ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false)
    (geo : Geo sP acs) (hMem2 : t.mem = cs'.mem)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
        commitCpiCalleeWritable u.mem inv cs' a
      else u.mem a)
    {k : Nat} (hk : k < acs.length) (hwk : (acs[k]'hk).w = true)
    (hLen : t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
      lenAt sP (acs[k]'hk))
    (hMax : lenAt sP (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN)
    (hCB : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k).toNat + 88 + (lenAt sP (acs[k]'hk)).toNat < 2 ^ 64)
    (key : Pubkey) (ex : Bool) :
    readChainAcctFromSlot cpiEnd key (acs[k]'hk).view ex =
      readChainAcctFromSlot t key (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k) ex := by
  obtain ⟨pI, hStack, hIn, hWk, hProp⟩ :=
    (list_writeback (cs' := cs') hRes hInfosEq hEnd hW hNd geo).1 k hk hwk
  exact readChainAcct_committed_slot hMem2 hLen hMax hIn hWk hEndMem hProp hStack
    (geo.bound _ (List.getElem_mem hk)).2 hCB

theorem list_untouched (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hInfosEq : inv.infos = expectedCpiInfosList sP p0 (viewsOf acs))
    (hEnd : p0.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w)
    (hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length), ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false)
    (geo : Geo sP acs)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
        commitCpiCalleeWritable u.mem inv cs' a
      else u.mem a)
    (x : UInt64) (hxLo : STACK_MEM_HI.toNat ≤ x.toNat)
    (hx : ∀ a ∈ acs, a.w = true →
      x.toNat < a.view.toNat + 40 ∨ a.view.toNat + 88 + (lenAt sP a).toNat ≤ x.toNat) :
    cpiEnd.mem x = u.mem x := by
  rw [hEndMem x]
  split
  · exact (list_writeback (cs' := cs') hRes hInfosEq hEnd hW hNd geo).2 x hxLo hx
  · rfl

end Slot

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListCommit."
end Percolator.Verify.AbstractLinkedCpiListCommit
