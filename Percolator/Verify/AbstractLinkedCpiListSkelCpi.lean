import Percolator.Verify.AbstractLinkedCpiListSkel
import LeanSVM.Verify.Hygiene

/-!
The serialized skeleton is preserved by a committed linked CPI (Issue #176).

`Skel.above` carries the skeleton across a step that leaves memory above the stack unchanged. `Skel.cpi`
carries it across the syscall of a linked CPI described by the list-generic replay, when the CPI accounts
are non-duplicate outer slots, every writable CPI account is writable in the outer transaction, and the
data-length word of every writable CPI account after the syscall is the one before it.
-/
namespace Percolator.Verify.AbstractLinkedCpiListSkelCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListWriteback
open Percolator.Verify.AbstractLinkedCpiListCommit Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractLinkedCpiListSkel Percolator.Verify.AbstractOracleLinkedCommit

theorem Skel.above {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s0 q q' : SvmState} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (sk : Skel c metas sg s0 q)
    (h : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → q'.mem x = q.mem x) : Skel c metas sg s0 q' := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  refine ⟨fun j hj hnd x hx hx2 => ?_, fun j hj hnd => ?_, fun j hj hnd hro x hx hx2 => ?_⟩
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    exact (h x (by omega)).trans (sk.hdr j hj hnd x hx hx2)
  · obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [← sk.len j hj hnd]
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hOff : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (s1 := q') (s2 := q) (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact h x (by omega)
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    exact (h x (by omega)).trans (sk.ro j hj hnd hro x hx hx2)

theorem Skel.cpi {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s0 sP u cs' cpiEnd : SvmState}
    {ixLen : UInt64} {inv : CpiInvocation} {acs : List CpiAcc} {p0 : Ptr}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (sk : Skel c metas sg s0 sP)
    (hSlots : OuterSlots c metas sg acs)
    (hWrO : ∀ a ∈ acs, a.w = true → metaIsWritable metas a.key = true)
    (hKeys : (acs.map (·.key)).Nodup)
    (hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = sP.mem x)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hInfosEq : inv.infos = expectedCpiInfosList sP p0 (viewsOf acs))
    (hEnd : p0.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w)
    (hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length), ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
        commitCpiCalleeWritable u.mem inv cs' a
      else u.mem a)
    (hLenEnd : ∀ a ∈ acs, a.w = true → cpiEnd.readU64 (a.view + ABI.accDataLenOffset) = lenAt sP a) :
    Skel c metas sg s0 cpiEnd := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have geo := geo_of_outer hv sk.len hSlots hKeys
  have hKeep (x : Ptr) (hxLo : STACK_MEM_HI.toNat ≤ x.toNat)
      (hx : ∀ a ∈ acs, a.w = true →
        x.toNat < a.view.toNat + 40 ∨ a.view.toNat + 88 + (lenAt sP a).toNat ≤ x.toNat) :
      cpiEnd.mem x = sP.mem x :=
    (list_untouched (cs' := cs') hRes hInfosEq hEnd hW hNd geo hEndMem x hxLo hx).trans (hAbove x hxLo)
  have hOut (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas sg)[j]'(hSL ▸ hj)).isDup = false) (a : CpiAcc) (ha : a ∈ acs)
      (hNe : a.view ≠ accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (x : Ptr)
      (hx1 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat)
      (hx2 : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        ((txAccSpecs c metas sg)[j]'(hSL ▸ hj)).dataLen.toNat) :
      x.toNat < a.view.toNat + 40 ∨ a.view.toNat + 88 + (lenAt sP a).toNat ≤ x.toNat := by
    obtain ⟨j', hj', hnd', hV', _⟩ := hSlots a ha
    have hJ : j' ≠ j := fun h => hNe (h ▸ hV')
    have hA := (slots_apart hv (hSL ▸ hj') (hSL ▸ hj) hJ hnd' hnd).2
    have hLa : lenAt sP a = ((txAccSpecs c metas sg)[j']'(hSL ▸ hj')).dataLen := by
      unfold lenAt
      rw [hV']
      exact sk.len j' hj' hnd'
    rw [hLa, hV']
    omega
  refine ⟨fun j hj hnd x hx hx2 => ?_, fun j hj hnd => ?_, fun j hj hnd hro x hx hx2 => ?_⟩
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    refine (hKeep x (by omega) fun a ha _ => ?_).trans (sk.hdr j hj hnd x hx hx2)
    by_cases hEq : a.view = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j
    · exact Or.inl (by rw [hEq]
                       exact hx2)
    · exact hOut j hj hnd a ha hEq x hx (by omega)
  · obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [h3] at h5
    by_cases hIn : ∃ a ∈ acs, a.w = true ∧ a.view = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j
    · obtain ⟨a, ha, hwa, hV⟩ := hIn
      have h := hLenEnd a ha hwa
      unfold lenAt at h
      rw [hV] at h
      exact h.trans (sk.len j hj hnd)
    · rw [← sk.len j hj hnd]
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have hOff : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (s1 := cpiEnd) (s2 := sP) (by omega) fun x hx => ?_
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [hOff, h8] at hx
      refine hKeep x (by omega) fun a ha hwa => ?_
      exact hOut j hj hnd a ha (fun hEq => hIn ⟨a, ha, hwa, hEq⟩) x (by omega) (by omega)
  · obtain ⟨h1, h2, _⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    refine (hKeep x (by omega) fun a ha hwa => ?_).trans (sk.ro j hj hnd hro x hx hx2)
    refine hOut j hj hnd a ha (fun hEq => ?_) x (by omega) hx2
    obtain ⟨j', hj', hnd', hV', hK'⟩ := hSlots a ha
    have hJ : j' = j := by
      by_cases h : j' = j
      · exact h
      · have hA := (slots_apart hv (hSL ▸ hj') (hSL ▸ hj) h hnd' hnd).1
        rw [← hV', hEq] at hA
        have hB := (slots_apart hv (hSL ▸ hj') (hSL ▸ hj) h hnd' hnd).2
        rw [← hV', hEq] at hB
        omega
    subst hJ
    have hT := hWrO a ha hwa
    rw [hK', hro] at hT
    exact absurd hT (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListSkelCpi."
end Percolator.Verify.AbstractLinkedCpiListSkelCpi
