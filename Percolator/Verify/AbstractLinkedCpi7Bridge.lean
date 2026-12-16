import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractCoreCpiData

/-!
Slot-generic 7-account linked Core CPI: callee spec bridge (Issue #176).

`AbstractAuthenticLinkedCpiBridge.cpi7_specs_bridge` is fixed to the `InsuranceModule` slot order
`(3, 4, j2, 5, 6, 7, 8)`. `gen7_specs_bridge` is the same statement for seven pairwise distinct outer slots
`(j0, .., j6)` of a 10-account transaction whose pre-CPI writes stay in the data of slots 0 and 1 and whose
callee program sits at slot 9. The CPI metas keep the Core 7-account privilege shape: writable at positions
0, 1, 3 and 5, signer at position 2. `PercolatorVault` Op 2 uses the order `(4, 5, 2, 3, 6, 7, 8)`.
-/
namespace Percolator.Verify.AbstractLinkedCpi7Bridge

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticLinkedMarshal
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
open Percolator.Verify.AbstractCoreCpiDischarge

/-- Seven pairwise distinct outer slots. -/
def Distinct7 (j0 j1 j2 j3 j4 j5 j6 : Fin 10) : Prop :=
  [j0.val, j1.val, j2.val, j3.val, j4.val, j5.val, j6.val].Nodup

theorem Distinct7.ne {j0 j1 j2 j3 j4 j5 j6 : Fin 10} (h : Distinct7 j0 j1 j2 j3 j4 j5 j6) :
    (j0.val ≠ j1.val ∧ j0.val ≠ j2.val ∧ j0.val ≠ j3.val ∧ j0.val ≠ j4.val ∧ j0.val ≠ j5.val ∧ j0.val ≠ j6.val) ∧
    (j1.val ≠ j2.val ∧ j1.val ≠ j3.val ∧ j1.val ≠ j4.val ∧ j1.val ≠ j5.val ∧ j1.val ≠ j6.val) ∧
    (j2.val ≠ j3.val ∧ j2.val ≠ j4.val ∧ j2.val ≠ j5.val ∧ j2.val ≠ j6.val) ∧
    (j3.val ≠ j4.val ∧ j3.val ≠ j5.val ∧ j3.val ≠ j6.val) ∧ (j4.val ≠ j5.val ∧ j4.val ≠ j6.val) ∧
    j5.val ≠ j6.val := by
  simpa only [Distinct7, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true, ne_eq] using h

theorem gen7_specs_bridge {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u : SvmState} {call : CpiCallArgs} {dp : Ptr} {j0 j1 j2 j3 j4 j5 j6 : Fin 10}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hD : Distinct7 j0 j1 j2 j3 j4 j5 j6)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨dp, 9⟩
        [(accPtr ACC_MEM_LO specs j0.val, 1, 0), (accPtr ACC_MEM_LO specs j1.val, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs j3.val, 1, 0),
         (accPtr ACC_MEM_LO specs j4.val, 0, 0), (accPtr ACC_MEM_LO specs j5.val, 1, 0),
         (accPtr ACC_MEM_LO specs j6.val, 0, 0)]
        [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
         accPtr ACC_MEM_LO specs j6.val])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    let cMid := commitTx c metas sg cpiStart
    let specs := txAccSpecs c metas sg
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
    let cpiSg : List Pubkey := [k j2]
    let inv := call.inv u
    ([k j0, k j1, k j2, k j3, k j4, k j5, k j6]).Nodup ∧
    resolveCpiInfos u.mem inv = some inv.infos ∧ inv.infos.length = 7 ∧
    inv.infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
       accPtr ACC_MEM_LO specs j6.val] ∧
    cpiCalleeAccSpecs u.mem inv = txAccSpecs cMid cpiMetas cpiSg ∧
    (∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5)) := by
  intro cMid specs k cpiMetas cpiSg inv
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩,
    ⟨h45, h46⟩, h56⟩ := hD.ne
  have hSL : 10 ≤ specs.length := by
    rw [txAccSpecs_length]
    exact hLen
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hAgree (j : Fin 10) := cMid_slot_agree bounds hLen hNd hW0 hW1 hFr j
  have hWin (j : Fin 10) : AccWindow (accPtr ACC_MEM_LO specs j.val) := by
    obtain ⟨h1, _, h3, _, h5, _⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le j.isLt hSL) (hNd j)
    rw [h3] at h5
    exact AccWindow.of_inAccMem88 ⟨by omega, by omega⟩
  have hWins : ∀ a ∈ [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
      accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
      accPtr ACC_MEM_LO specs j6.val], AccWindow a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hWin j0
    · exact hWin j1
    · exact hWin j2
    · exact hWin j3
    · exact hWin j4
    · exact hWin j5
    · exact hWin j6
  have hNe (a b : Fin 10) (h : a.val ≠ b.val) : k a ≠ k b :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) h (hNd a) (hNd b)
  have hNodupK : ([k j0, k j1, k j2, k j3, k j4, k j5, k j6]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hNe j0 j1 h01, hNe j0 j2 h02, hNe j0 j3 h03, hNe j0 j4 h04,
        hNe j0 j5 h05, hNe j0 j6 h06⟩,
      ⟨hNe j1 j2 h12, hNe j1 j3 h13, hNe j1 j4 h14, hNe j1 j5 h15, hNe j1 j6 h16⟩,
      ⟨hNe j2 j3 h23, hNe j2 j4 h24, hNe j2 j5 h25, hNe j2 j6 h26⟩,
      ⟨hNe j3 j4 h34, hNe j3 j5 h35, hNe j3 j6 h36⟩,
      ⟨hNe j4 j5 h45, hNe j4 j6 h46⟩, hNe j5 j6 h56⟩
  have hKey (j : Fin 10) :
      readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = k j :=
    (hAgree j).2.2.2.2.2.2.2.2.1
  have hNodupV : ([accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
      accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
      accPtr ACC_MEM_LO specs j6.val].map (accKey cpiStart)).Nodup := by
    simp only [List.map_cons, List.map_nil, accKey]
    rw [show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j0.val)) = k j0 from hKey j0,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j1.val)) = k j1 from hKey j1,
      hKey j2,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j3.val)) = k j3 from hKey j3,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j4.val)) = k j4 from hKey j4,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j5.val)) = k j5 from hKey j5,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j6.val)) = k j6 from hKey j6]
    exact hNodupK
  obtain ⟨hRes, hLenI, hSpecsMap, _, hInfosEq⟩ := cpi7_resolve_positional hWire hHi hWins hNodupV
  have hLenI' : inv.infos.length = 7 := hLenI
  have hUKey (j : Fin 10) :
      memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = k j := by
    obtain ⟨h1, _, h3, _, h5, _⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le j.isLt hSL) (hNd j)
    rw [h3] at h5
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hA : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)).toNat =
        (accPtr ACC_MEM_LO specs j.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact (readPubkey_eq_of_memEqRange (s1 := u) (s2 := cpiStart) (by omega) fun x hx =>
      hWire.above x (Nat.le_trans hHi (by
        unfold inSpan at hx
        omega))).trans (hKey j)
  have hWrT (idx : Nat) (a : AccountView) (pI : Ptr) (hL : idx < 7)
      (hM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[idx]? = some (expectedCpiMeta a 1 0))
      (hI : inv.infos[idx]? = some (expectedCpiInfo cpiStart pI a)) :
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx]'(by omega)) = true :=
    cpi7_slot_allows_write hWire hHi hWins hNodupV hPriv hL hM hI (by omega)
  have hWr0 := hWrT 0 (accPtr ACC_MEM_LO specs j0.val) call.infosPtr (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr1 := hWrT 1 (accPtr ACC_MEM_LO specs j1.val) (call.infosPtr + 56) (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr3 := hWrT 3 (accPtr ACC_MEM_LO specs j3.val) (call.infosPtr + 56 + 56 + 56) (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr5 := hWrT 5 (accPtr ACC_MEM_LO specs j5.val) (call.infosPtr + 56 + 56 + 56 + 56 + 56) (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hNeU (a b : Fin 10) (h : a.val ≠ b.val) :
      memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs a.val)) ≠
        memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs b.val)) := by
    rw [hUKey a, hUKey b]
    exact hNe a b h
  have hWrF (j : Fin 10) (pI : Ptr) (h3 : j.val ≠ j0.val) (h4 : j.val ≠ j1.val) (h5 : j.val ≠ j3.val)
      (h7 : j.val ≠ j5.val) :
      cpiMetaAllowsWrite u.mem inv (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) = false :=
    cpi7_meta_disallows_write hWire (hNeU j j0 h3) (hNeU j j1 h4) (hNeU j j3 h5) (hNeU j j5 h7)
  have hSg2 : cpiMetaAllowsSign u.mem inv (inv.infos[2]'(by omega)) = true :=
    cpi7_slot_allows_sign2 hWire hHi hWins hNodupV hPriv (by omega)
  have hSgF (j : Fin 10) (pI : Ptr) (hj : j.val ≠ j2.val) :
      cpiMetaAllowsSign u.mem inv (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) = false :=
    cpi7_meta_disallows_sign hWire (hNeU j j2 hj)
  have hEl0 : inv.infos[0]'(by omega) = expectedCpiInfo cpiStart call.infosPtr (accPtr ACC_MEM_LO specs j0.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl1 : inv.infos[1]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56) (accPtr ACC_MEM_LO specs j1.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl2 : inv.infos[2]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56) (accPtr ACC_MEM_LO specs j2.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl3 : inv.infos[3]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56) (accPtr ACC_MEM_LO specs j3.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl4 : inv.infos[4]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs j4.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl5 : inv.infos[5]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs j5.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl6 : inv.infos[6]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs j6.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hF2 := hWrF j2 (call.infosPtr + 56 + 56) (Ne.symm h02) (Ne.symm h12) h23 h25
  have hF4 := hWrF j4 (call.infosPtr + 56 + 56 + 56 + 56) (Ne.symm h04) (Ne.symm h14) (Ne.symm h34) h45
  have hF6 := hWrF j6 (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) (Ne.symm h06) (Ne.symm h16) (Ne.symm h36)
    (Ne.symm h56)
  have hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5) := by
    intro ⟨idx, hi⟩ hIdx
    match idx with
    | 0 => exact hWr0
    | 1 => exact hWr1
    | 2 => exact hEl2 ▸ hF2
    | 3 => exact hWr3
    | 4 => exact hEl4 ▸ hF4
    | 5 => exact hWr5
    | 6 => exact hEl6 ▸ hF6
  have hMW (j : Fin 10) (b : Bool) (hEq : (k j == k j0 || k j == k j1 || k j == k j3 || k j == k j5) = b) :
      metaIsWritable cpiMetas (k j) = b := by
    unfold metaIsWritable
    simp only [cpiMetas, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_false]
    have hC (x : Fin 10) : (k x == k j) = (k j == k x) := by
      by_cases h : k x = k j
      · simp [h]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    simpa [hC, Bool.or_assoc] using hEq
  have hSpecsEq : cpiCalleeAccSpecs u.mem inv = txAccSpecs cMid cpiMetas cpiSg := by
    rw [hSpecsMap, hInfosEq]
    unfold txAccSpecs
    rw [txAccSpecs_of_nodup cMid cpiMetas cpiSg [] cpiMetas hNodupK]
    simp only [expectedCpiInfosList, cpiMetas, List.map_cons, List.map_nil]
    have hBN (a b : Fin 10) (h : a.val ≠ b.val) : (k a == k b) = false := beq_false_of_ne (hNe a b h)
    have hCSg (j : Fin 10) (h : j.val ≠ j2.val) : cpiSg.contains (k j) = false := by
      simp [cpiSg, hNe j j2 h]
    have one := @cpi7_one_spec_eq c metas sg ix modId coreId hCpi cpiStart u call _ _ _ _
      bounds hLen hNd hW0 hW1 hFr hHi hWire cpiMetas cpiSg
    refine List.cons.injEq .. |>.mpr ⟨one j0 _ true false (hEl0 ▸ hWr0) (hSgF j0 _ h02)
        (hMW j0 true (by simp)) (hCSg j0 h02),
      List.cons.injEq .. |>.mpr ⟨one j1 _ true false (hEl1 ▸ hWr1) (hSgF j1 _ h12)
        (hMW j1 true (by simp)) (hCSg j1 h12),
      List.cons.injEq .. |>.mpr ⟨one j2 _ false true hF2
        (hEl2 ▸ hSg2) (hMW j2 false (by
          simp [hBN j2 j0 (Ne.symm h02), hBN j2 j1 (Ne.symm h12), hBN j2 j3 h23, hBN j2 j5 h25]))
        (show cpiSg.contains (k j2) = true by simp [cpiSg]),
      List.cons.injEq .. |>.mpr ⟨one j3 _ true false (hEl3 ▸ hWr3) (hSgF j3 _ (Ne.symm h23))
        (hMW j3 true (by simp)) (hCSg j3 (Ne.symm h23)),
      List.cons.injEq .. |>.mpr ⟨one j4 _ false false hF4
        (hSgF j4 _ (Ne.symm h24)) (hMW j4 false (by
          simp [hBN j4 j0 (Ne.symm h04), hBN j4 j1 (Ne.symm h14), hBN j4 j3 (Ne.symm h34), hBN j4 j5 h45]))
        (hCSg j4 (Ne.symm h24)),
      List.cons.injEq .. |>.mpr ⟨one j5 _ true false (hEl5 ▸ hWr5) (hSgF j5 _ (Ne.symm h25))
        (hMW j5 true (by simp)) (hCSg j5 (Ne.symm h25)),
      List.cons.injEq .. |>.mpr ⟨one j6 _ false false hF6
        (hSgF j6 _ (Ne.symm h26)) (hMW j6 false (by
          simp [hBN j6 j0 (Ne.symm h06), hBN j6 j1 (Ne.symm h16), hBN j6 j3 (Ne.symm h36), hBN j6 j5 (Ne.symm h56)]))
        (hCSg j6 (Ne.symm h26)), rfl⟩⟩⟩⟩⟩⟩⟩
  exact ⟨hNodupK, hRes, hLenI, hInfosEq, hSpecsEq, hWrIdx⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpi7Bridge."
end Percolator.Verify.AbstractLinkedCpi7Bridge
