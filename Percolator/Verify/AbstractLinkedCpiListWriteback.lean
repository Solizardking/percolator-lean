import Percolator.Verify.AbstractLinkedCpiListGo
import Percolator.Verify.AbstractLinkedCpiListSpec
import Percolator.Verify.AbstractAuthenticLinkedCommitSlot
import LeanSVM.Verify.Hygiene

/-!
List-generic committed writeback of a linked CPI (Issue #176).

For an arbitrary CPI account list whose caller slots lie above the stack and are pairwise apart (`Geo`),
`list_writeback` describes `commitCpiCalleeWritable` slot by slot: on every writable account it gives the
five-field readback from the callee post-state (owner, lamports, both data-length words, data), in the form
`AbstractAuthenticLinkedCommitSlot.readChainAcct_committed_slot` consumes, and at every address above the
stack outside the writable accounts' `[view + 40, view + 88 + len)` ranges the writeback is the identity.
-/
namespace Percolator.Verify.AbstractLinkedCpiListWriteback

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticLinkedCommitPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListGo

/-- Data length of a CPI account as read from its caller slot. -/
abbrev lenAt (sP : SvmState) (a : CpiAcc) : UInt64 := sP.readU64 (a.view + ABI.accDataLenOffset)

/-- The caller slots of the CPI accounts lie above the stack, do not wrap, and are pairwise apart. -/
structure Geo (sP : SvmState) (acs : List CpiAcc) : Prop where
  bound : ∀ a ∈ acs, STACK_MEM_HI.toNat < a.view.toNat ∧ a.view.toNat + 88 + (lenAt sP a).toNat < 2 ^ 64
  apart : ∀ i j (hi : i < acs.length) (hj : j < acs.length), i ≠ j →
    (acs[i]'hi).view.toNat + 88 + (lenAt sP (acs[i]'hi)).toNat ≤ (acs[j]'hj).view.toNat ∨
    (acs[j]'hj).view.toNat + 88 + (lenAt sP (acs[j]'hj)).toNat ≤ (acs[i]'hi).view.toNat

theorem infosList_getElem_ptr (s : SvmState) : ∀ (p : Ptr) (vs : List AccountView) (k : Nat) (hk : k < vs.length),
    p.toNat + 56 * vs.length ≤ STACK_MEM_HI.toNat →
    ∃ pI, pI.toNat = p.toNat + 56 * k ∧
      (expectedCpiInfosList s p vs)[k]'(infosList_length s p vs ▸ hk) = expectedCpiInfo s pI (vs[k]'hk)
  | p, _ :: _, 0, _, _ => ⟨p, rfl, rfl⟩
  | p, _ :: rest, k + 1, hk, hEnd => by
    have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    simp only [List.length_cons] at hEnd
    have hP : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    obtain ⟨pI, hpI, hEl⟩ := infosList_getElem_ptr s (p + 56) rest k (Nat.lt_of_succ_lt_succ hk) (by omega)
    exact ⟨pI, by omega, hEl⟩

private theorem slotPtrs {pI v : Ptr} {len : Nat}
    (hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat) (hHi : v.toNat + 88 + len < 2 ^ 64) :
    (AccountView.ownerPtr v).toNat = v.toNat + 40 ∧ (v + ABI.accLamportsOffset).toNat = v.toNat + 72 ∧
    (v + ABI.accLamportsOffset + 8).toNat = v.toNat + 80 ∧ (AccountView.dataPtr v).toNat = v.toNat + 88 ∧
    (pI + 16).toNat = pI.toNat + 16 := by
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hL : (v + ABI.accLamportsOffset).toNat = v.toNat + 72 := u64_add_toNat_noWrap (by omega)
  exact ⟨u64_add_toNat_noWrap (by omega), hL, by rw [u64_add_toNat_noWrap (by omega), hL]
                                                 rfl,
    u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)⟩

theorem outOf_expected {sP : SvmState} {pJ v : Ptr} {x : UInt64} {len : Nat}
    (hLen : (sP.readU64 (v + ABI.accDataLenOffset)).toNat = len)
    (hStack : pJ.toNat + 56 ≤ STACK_MEM_HI.toNat) (hHi : v.toNat + 88 + len < 2 ^ 64)
    (hx : x.toNat < v.toNat + 40 ∨ v.toNat + 88 + len ≤ x.toNat)
    (hxs : x.toNat < pJ.toNat + 16 ∨ pJ.toNat + 24 ≤ x.toNat) : OutOf (expectedCpiInfo sP pJ v) x := by
  obtain ⟨hO, hL, hLn, hD, hI⟩ := slotPtrs hStack hHi
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold OutOf inSpanNat inSpan
  dsimp only [expectedCpiInfo]
  rw [hO, hL, hLn, hD, hI, h8, hLen]
  omega

theorem list_writeback {sP u cs' : SvmState} {inv : CpiInvocation} {acs : List CpiAcc} {p0 : Ptr}
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hInfosEq : inv.infos = expectedCpiInfosList sP p0 (viewsOf acs))
    (hEnd : p0.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w)
    (hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length), ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false)
    (geo : Geo sP acs) :
    let m := commitCpiCalleeWritable u.mem inv cs'
    (∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      let v := (acs[k]'hk).view
      let sl := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      ∃ pI, pI.toNat + 56 ≤ STACK_MEM_HI.toNat ∧ expectedCpiInfo sP pI v ∈ inv.infos ∧
        cpiMetaAllowsWrite u.mem inv (expectedCpiInfo sP pI v) = true ∧
        (∀ d, d < 32 → m (ownerPtr v + UInt64.ofNat d) = cs'.mem (sl + accOwnerOffset + UInt64.ofNat d)) ∧
        memReadU64 m (v + accLamportsOffset) = cs'.readU64 (sl + accLamportsOffset) ∧
        (∀ d, d < 8 → m (v + accLamportsOffset + 8 + UInt64.ofNat d) =
          cs'.mem (sl + accDataLenOffset + UInt64.ofNat d)) ∧
        (∀ d, d < 8 → m (pI + 16 + UInt64.ofNat d) = cs'.mem (sl + accDataLenOffset + UInt64.ofNat d)) ∧
        (∀ d, d < (lenAt sP (acs[k]'hk)).toNat →
          m (dataPtr v + UInt64.ofNat d) = cs'.mem (dataPtr sl + UInt64.ofNat d))) ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      (∀ a ∈ acs, a.w = true →
        x.toNat < a.view.toNat + 40 ∨ a.view.toNat + 88 + (lenAt sP a).toNat ≤ x.toNat) → m x = u.mem x) := by
  intro m
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hVL : (viewsOf acs).length = acs.length := by simp [viewsOf]
  have hLenI : inv.infos.length = acs.length := by rw [hInfosEq, infosList_length, hVL]
  have hEl (j : Nat) (hj : j < acs.length) : ∃ pJ, pJ.toNat = p0.toNat + 56 * j ∧
      inv.infos[j]'(hLenI ▸ hj) = expectedCpiInfo sP pJ (acs[j]'hj).view := by
    obtain ⟨pJ, hp, h⟩ := infosList_getElem_ptr sP p0 (viewsOf acs) j (hVL ▸ hj) (hVL ▸ hEnd)
    refine ⟨pJ, hp, ?_⟩
    simp only [hInfosEq]
    rw [h]
    simp [viewsOf]
  refine ⟨fun k hk hwk => ?_, fun x hxLo hx => ?_⟩
  · dsimp only
    generalize hLk : (lenAt sP (acs[k]'hk)).toNat = Lk
    obtain ⟨pI, hpI, hE⟩ := hEl k hk
    have hkI : k < inv.infos.length := hLenI ▸ hk
    obtain ⟨hLo, hHi0⟩ := geo.bound _ (List.getElem_mem hk)
    have hHi := hHi0
    rw [hLk] at hHi
    have hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat := by
      have : 56 * k + 56 ≤ 56 * acs.length := by omega
      omega
    have hWk : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo sP pI (acs[k]'hk).view) = true := by
      rw [← hE, hW k hk hkI]
      exact hwk
    have hRead := commitOneCpiAccount_read (curMem := u.mem) (cs' := cs')
      (slotPtr := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k) hWk hStack hLo hHi0
    obtain ⟨hO, hL, hLn, hD, hI⟩ := slotPtrs hStack hHi
    have hEqOn (x : UInt64) (hx : ((acs[k]'hk).view.toNat + 40 ≤ x.toNat ∧ x.toNat < (acs[k]'hk).view.toNat + 88 + Lk) ∨
        (pI.toNat + 16 ≤ x.toNat ∧ x.toNat < pI.toNat + 24)) :
        m x = commitOneCpiAccount u.mem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k)
          (expectedCpiInfo sP pI (acs[k]'hk).view) u.mem x := by
      rw [← hE]
      refine writeback_at hRes hkI (hNd k _) fun j hj hjk hWj => ?_
      have hjA : j < acs.length := hLenI ▸ hj
      obtain ⟨pJ, hpJ, hEJ⟩ := hEl j hjA
      obtain ⟨hLoJ, hHiJ⟩ := geo.bound _ (List.getElem_mem hjA)
      have hAp := geo.apart k j hk hjA (Ne.symm hjk)
      rw [hLk] at hAp
      generalize hLj : (lenAt sP (acs[j]'hjA)).toNat = Lj at hHiJ hAp
      rw [hEJ]
      have hStackJ : pJ.toNat + 56 ≤ STACK_MEM_HI.toNat := by
        have : 56 * j + 56 ≤ 56 * acs.length := by omega
        omega
      refine outOf_expected hLj hStackJ hHiJ ?_ ?_
      · rcases hx with hx | hx
        · omega
        · omega
      · rcases hx with hx | hx
        · omega
        · rcases Nat.lt_or_gt_of_ne hjk with h | h
          · have : 56 * j + 56 ≤ 56 * k := by omega
            omega
          · have : 56 * k + 56 ≤ 56 * j := by omega
            omega
    have hT (b : UInt64) (bN d : Nat) (hb : b.toNat = bN) (hd : bN + d < 2 ^ 64) :
        (b + UInt64.ofNat d).toNat = bN + d := by rw [u64_add_ofNat_toNat_noWrap (by omega), hb]
    obtain ⟨r1, r2, r3, r4, r5⟩ := hRead
    refine ⟨pI, hStack, hE ▸ List.getElem_mem hkI, hWk, fun d hd => ?_, ?_, fun d hd => ?_, fun d hd => ?_,
      fun d hd => ?_⟩
    · exact (hEqOn _ (Or.inl (by rw [hT _ _ d hO (by omega)]
                                 omega))).trans (r1 d hd)
    · have hNW : ((acs[k]'hk).view + accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by omega
      refine (readU64_eq_of_bytes_ptrs hNW hNW fun d hd => ?_).trans r2
      exact hEqOn _ (Or.inl (by rw [hT _ _ d hL (by omega)]
                                omega))
    · exact (hEqOn _ (Or.inl (by rw [hT _ _ d hLn (by omega)]
                                 omega))).trans (r3 d hd)
    · exact (hEqOn _ (Or.inr (by rw [hT _ _ d hI (by omega)]
                                 omega))).trans (r4 d hd)
    · exact (hEqOn _ (Or.inl (by rw [hT _ _ d hD (by omega)]
                                 omega))).trans (r5 d (hLk.symm ▸ hd))
  · have hOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite u.mem inv info = true → OutOf info x := by
      intro info hi hWi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      have hjA : j < acs.length := hLenI ▸ hj
      obtain ⟨pJ, hpJ, hEJ⟩ := hEl j hjA
      obtain ⟨_, hHiJ⟩ := geo.bound _ (List.getElem_mem hjA)
      have hStackJ : pJ.toNat + 56 ≤ STACK_MEM_HI.toNat := by
        have : 56 * j + 56 ≤ 56 * acs.length := by omega
        omega
      rw [hEJ]
      exact outOf_expected rfl hStackJ hHiJ (hx _ (List.getElem_mem hjA) ((hW j hjA hj).symm.trans hWi))
        (Or.inr (by omega))
    exact commitCpiCalleeWritable_preserves_outside u.mem inv cs' x
      (fun i hi hw => (hOut i hi hw).1) (fun i hi hw => (hOut i hi hw).2.1)
      (fun i hi hw => (hOut i hi hw).2.2.1) (fun i hi hw => (hOut i hi hw).2.2.2.1)
      (fun i hi hw => (hOut i hi hw).2.2.2.2)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListWriteback."
end Percolator.Verify.AbstractLinkedCpiListWriteback
