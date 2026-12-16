import Percolator.Verify.AbstractLinkedCpiListOuter
import LeanSVM.Verify.Hygiene

/-!
List-generic commit equality of a linked CPI, key by key (Issue #176).

`list_commit_eq` is the statement described in `AbstractLinkedCpiListOuter`: with `cM` the pre-CPI commit
`commitTx c metas sg sP`, for every key
`(commitTx c metas sg cpiEnd).accts key = (commitTx cM (metasOf acs) (signersOf acs) t).accts key`.
-/
namespace Percolator.Verify.AbstractLinkedCpiListCommitEq

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open AccountView Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommitSlot Percolator.Verify.AbstractAuthenticLinkedMemEq
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListGo Percolator.Verify.AbstractLinkedCpiListWriteback
open Percolator.Verify.AbstractLinkedCpiListCommit Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractOracleLinkedCommit

theorem list_commit_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s0 sP u cs' t cpiEnd : SvmState}
    {ixLen : UInt64} {inv : CpiInvocation} {acs : List CpiAcc} {p0 : Ptr} {cpiIx : ByteArray} {coreId : Pubkey}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen)
    (hLenS : LensKept c metas sg sP) (hSlots : OuterSlots c metas sg acs)
    (hWrO : ∀ a ∈ acs, a.w = true → metaIsWritable metas a.key = true)
    (hKeys : (acs.map (·.key)).Nodup)
    (hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = sP.mem x)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hInfosEq : inv.infos = expectedCpiInfosList sP p0 (viewsOf acs))
    (hEnd : p0.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat)
    (hW : ∀ k (hk : k < acs.length) (hkI : k < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'hkI) = (acs[k]'hk).w)
    (hSpecsEq : cpiCalleeAccSpecs u.mem inv =
      txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs))
    (hAgB : AgaveTxBounds (commitTx c metas sg sP) (metasOf acs) (signersOf acs) cpiIx)
    (hMem2 : t.mem = cs'.mem)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
        commitCpiCalleeWritable u.mem inv cs' a
      else u.mem a)
    (hLens : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset) = lenAt sP (acs[k]'hk) ∧ lenAt sP (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN)
    (key : Pubkey) :
    (commitTx c metas sg cpiEnd).accts key =
      (commitTx (commitTx c metas sg sP) (metasOf acs) (signersOf acs) t).accts key := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hML : (metasOf acs).length = acs.length := by simp [metasOf]
  have hNdM : (([] : List Pubkey).reverse ++ (metasOf acs).map TxAccMeta.key).Nodup := by
    simpa [metasOf, List.map_map, Function.comp_def] using hKeys
  have hTx := txAccSpecs_of_nodup (commitTx c metas sg sP) (metasOf acs) (signersOf acs) [] (metasOf acs) hNdM
  have hCL : (txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs)).length = acs.length :=
    (txAccSpecs_length _ _ _).trans hML
  have hNdC (k : Nat) (hk : k < (txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs)).length) :
      ((txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs))[k]'hk).isDup = false := by
    rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs) = _ from hTx),
      List.getElem_map]
  have hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length),
      ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false := fun k hk => by
    rw [List.getElem_of_eq hSpecsEq]
    exact hNdC k (hSpecsEq ▸ hk)
  have geo := geo_of_outer hv hLenS hSlots hKeys
  by_cases hIn : ∃ k, ∃ hk : k < acs.length, (acs[k]'hk).w = true ∧ (acs[k]'hk).key = key
  · obtain ⟨k, hk, hwk, rfl⟩ := hIn
    have ha : acs[k]'hk ∈ acs := List.getElem_mem hk
    obtain ⟨j, hj, hnd, hV, hK⟩ := hSlots _ ha
    have hMW := hWrO _ ha hwk
    have hcM := commitTx_writable_at_slot c metas sg sP hMW hj hK.symm hnd
    have hAcc : (commitTx c metas sg sP).acctOrEmpty (acs[k]'hk).key = readChainAcctFromSlot sP (acs[k]'hk).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (c.acctOrEmpty (acs[k]'hk).key).executable := by
      have h : (commitTx c metas sg sP).acctOrEmpty (acs[k]'hk).key =
          (match (commitTx c metas sg sP).accts (acs[k]'hk).key with
            | some a => a
            | none => { key := (acs[k]'hk).key, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty,
                        executable := false }) := rfl
      rw [h, hcM]
    have hSz : ((commitTx c metas sg sP).acctOrEmpty (acs[k]'hk).key).data.size =
        (lenAt sP (acs[k]'hk)).toNat := by
      rw [hAcc, readChainAcctFromSlot_size, ← hV]
    have hvC := serializeTx_valid_input_of_bounds (commitTx c metas sg sP) (metasOf acs) (signersOf acs) cpiIx
      coreId hAgB
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC (hCL ▸ hk) (hNdC k (hCL ▸ hk))
    rw [h3] at h5
    have hDl : ((txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs))[k]'(hCL ▸ hk)).dataLen =
        lenAt sP (acs[k]'hk) := by
      rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs) = _ from hTx),
        List.getElem_map]
      simp only [metasOf, List.getElem_map]
      rw [hSz, UInt64.ofNat_toNat]
    rw [hDl] at h5
    have hLn : t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        lenAt sP (acs[k]'hk) := by
      rw [hSpecsEq]
      exact (hLens k hk hwk).1
    have hCB : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k).toNat + 88 + (lenAt sP (acs[k]'hk)).toNat <
        2 ^ 64 := by
      rw [hSpecsEq]
      omega
    have hSC := list_slot_committed (cs' := cs') (t := t) (cpiEnd := cpiEnd) hRes hInfosEq hEnd hW hNd geo hMem2
      hEndMem hk hwk hLn (hLens k hk hwk).2 hCB (acs[k]'hk).key (c.acctOrEmpty (acs[k]'hk).key).executable
    rw [hSpecsEq, hV] at hSC
    rw [commitTx_writable_at_slot c metas sg cpiEnd hMW hj hK.symm hnd,
      commitTx_writable_at_slot (commitTx c metas sg sP) (metasOf acs) (signersOf acs) t
        ((metaIsWritable_metasOf hKeys ha).trans hwk) (hML ▸ hk) (by simp [metasOf]) (hNdC k (hCL ▸ hk)), hSC]
    rw [hAcc]
    rfl
  · have hRO : metaIsWritable (metasOf acs) key = false := by
      apply Bool.eq_false_iff.mpr
      intro hT
      unfold metaIsWritable metasOf at hT
      rw [List.any_map] at hT
      obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp hT
      simp only [Function.comp, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      exact hIn ⟨k, hk, hc.2, hc.1⟩
    rw [commitTx_readOnly_eq _ _ _ t hRO]
    refine commitTx_accts_eq_of_slot_readEq c metas sg cpiEnd sP key fun j hj hKj _ hnd => ?_
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [h3] at h5
    have hL := hLenS j hj hnd
    have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        (sP.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      rw [hL]
      omega
    refine readChainAcct_eq_of_mem_slot hHiJ fun x hx1 hx2 => ?_
    rw [hL] at hx2
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by omega
    rw [list_untouched (cs' := cs') hRes hInfosEq hEnd hW hNd geo hEndMem x hxLo fun a ha hwa => ?_]
    · exact hAbove x hxLo
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j', hj', hnd', hV', hK'⟩ := hSlots _ ha
      have hJ : j' ≠ j := fun h => by
        subst h
        exact hIn ⟨k, hk, hwa, hK'.trans hKj⟩
      have hA := (slots_apart hv (hSL ▸ hj') (hSL ▸ hj) hJ hnd' hnd).2
      have hLa : lenAt sP (acs[k]'hk) = ((txAccSpecs c metas sg)[j']'(hSL ▸ hj')).dataLen := by
        unfold lenAt
        rw [hV']
        exact hLenS j' hj' hnd'
      rw [hLa, hV']
      omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListCommitEq."
end Percolator.Verify.AbstractLinkedCpiListCommitEq
