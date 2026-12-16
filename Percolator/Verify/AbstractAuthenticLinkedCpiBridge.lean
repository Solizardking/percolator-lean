import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import Percolator.Verify.AbstractCoreCpiData

/-!
7-account Core CPI `cpiCalleeAccSpecs` and `cpiMetaAllowsWrite` bridge against
`txAccSpecs cMid cpiMetas [k j2]`.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedCpiBridge

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticLinkedMarshal
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
open Percolator.Verify.AbstractCoreCpiDischarge

theorem cpi7_specs_bridge {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u : SvmState} {call : CpiCallArgs} {buf : Ptr} {j2 : Fin 10}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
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
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    let cMid := commitTx c metas sg cpiStart
    let specs := txAccSpecs c metas sg
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    let cpiSg : List Pubkey := [k j2]
    let inv := call.inv u
    ([k 3, k 4, k j2, k 5, k 6, k 7, k 8]).Nodup ∧
    resolveCpiInfos u.mem inv = some inv.infos ∧ inv.infos.length = 7 ∧
    inv.infos = expectedCpiInfosList cpiStart call.infosPtr
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
       accPtr ACC_MEM_LO specs 8] ∧
    cpiCalleeAccSpecs u.mem inv = txAccSpecs cMid cpiMetas cpiSg ∧
    (∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5)) := by
  intro cMid specs k cpiMetas cpiSg inv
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
  have hWins : ∀ a ∈ [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8], AccWindow a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hWin 3
    · exact hWin 4
    · exact hWin j2
    · exact hWin 5
    · exact hWin 6
    · exact hWin 7
    · exact hWin 8
  have hNe (a b : Fin 10) (h : a.val ≠ b.val) : k a ≠ k b :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) h (hNd a) (hNd b)
  have hNodupK : ([k 3, k 4, k j2, k 5, k 6, k 7, k 8]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hNe 3 4 (by decide), hNe 3 j2 (by omega), hNe 3 5 (by decide), hNe 3 6 (by decide),
        hNe 3 7 (by decide), hNe 3 8 (by decide)⟩,
      ⟨hNe 4 j2 (by omega), hNe 4 5 (by decide), hNe 4 6 (by decide), hNe 4 7 (by decide), hNe 4 8 (by decide)⟩,
      ⟨hNe j2 5 (by omega), hNe j2 6 (by omega), hNe j2 7 (by omega), hNe j2 8 (by omega)⟩,
      ⟨hNe 5 6 (by decide), hNe 5 7 (by decide), hNe 5 8 (by decide)⟩,
      ⟨hNe 6 7 (by decide), hNe 6 8 (by decide)⟩, hNe 7 8 (by decide)⟩
  have hKey (j : Fin 10) :
      readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs j.val)) = k j :=
    (hAgree j).2.2.2.2.2.2.2.2.1
  have hNodupV : ([accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8].map (accKey cpiStart)).Nodup := by
    simp only [List.map_cons, List.map_nil, accKey]
    rw [show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = k 3 from hKey 3,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = k 4 from hKey 4,
      hKey j2,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) = k 5 from hKey 5,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) = k 6 from hKey 6,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 7)) = k 7 from hKey 7,
      show readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO specs 8)) = k 8 from hKey 8]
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
  have hWr0 := hWrT 0 (accPtr ACC_MEM_LO specs 3) call.infosPtr (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr1 := hWrT 1 (accPtr ACC_MEM_LO specs 4) (call.infosPtr + 56) (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr3 := hWrT 3 (accPtr ACC_MEM_LO specs 5) (call.infosPtr + 56 + 56 + 56) (by decide)
    (by
      rw [hWire.metas]
      rfl)
    (by
      rw [hInfosEq]
      rfl)
  have hWr5 := hWrT 5 (accPtr ACC_MEM_LO specs 7) (call.infosPtr + 56 + 56 + 56 + 56 + 56) (by decide)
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
  have hWrF (j : Fin 10) (pI : Ptr) (h3 : j.val ≠ 3) (h4 : j.val ≠ 4) (h5 : j.val ≠ 5) (h7 : j.val ≠ 7) :
      cpiMetaAllowsWrite u.mem inv (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) = false :=
    cpi7_meta_disallows_write hWire (hNeU j 3 h3) (hNeU j 4 h4) (hNeU j 5 h5) (hNeU j 7 h7)
  have hSg2 : cpiMetaAllowsSign u.mem inv (inv.infos[2]'(by omega)) = true :=
    cpi7_slot_allows_sign2 hWire hHi hWins hNodupV hPriv (by omega)
  have hSgF (j : Fin 10) (pI : Ptr) (hj : j.val ≠ j2.val) :
      cpiMetaAllowsSign u.mem inv (expectedCpiInfo cpiStart pI (accPtr ACC_MEM_LO specs j.val)) = false :=
    cpi7_meta_disallows_sign hWire (hNeU j j2 hj)
  have hEl0 : inv.infos[0]'(by omega) = expectedCpiInfo cpiStart call.infosPtr (accPtr ACC_MEM_LO specs 3) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl1 : inv.infos[1]'(by omega) = expectedCpiInfo cpiStart (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl2 : inv.infos[2]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56) (accPtr ACC_MEM_LO specs j2.val) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl3 : inv.infos[3]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56) (accPtr ACC_MEM_LO specs 5) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl4 : inv.infos[4]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs 6) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl5 : inv.infos[5]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs 7) := by
    simp only [inv, hInfosEq]
    rfl
  have hEl6 : inv.infos[6]'(by omega) =
      expectedCpiInfo cpiStart (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) (accPtr ACC_MEM_LO specs 8) := by
    simp only [inv, hInfosEq]
    rfl
  have hWrIdx : ∀ (idx : Fin 7) (hIdx : idx.val < inv.infos.length),
      cpiMetaAllowsWrite u.mem inv (inv.infos[idx.val]'hIdx) =
        (idx.val == 0 || idx.val == 1 || idx.val == 3 || idx.val == 5) := by
    intro ⟨idx, hi⟩ hIdx
    match idx with
    | 0 => exact hWr0
    | 1 => exact hWr1
    | 2 => exact hEl2 ▸ hWrF j2 _ hJ2.1 hJ2.2.1 hJ2.2.2.1 hJ2.2.2.2.2.1
    | 3 => exact hWr3
    | 4 => exact hEl4 ▸ hWrF 6 _ (by decide) (by decide) (by decide) (by decide)
    | 5 => exact hWr5
    | 6 => exact hEl6 ▸ hWrF 8 _ (by decide) (by decide) (by decide) (by decide)
  have hMW (j : Fin 10) (b : Bool) (hEq : (k j == k 3 || k j == k 4 || k j == k 5 || k j == k 7) = b) :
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
    refine List.cons.injEq .. |>.mpr ⟨one 3 _ true false (hEl0 ▸ hWr0) (hSgF 3 _ (by omega))
        (hMW 3 true (by simp)) (hCSg 3 (by omega)),
      List.cons.injEq .. |>.mpr ⟨one 4 _ true false (hEl1 ▸ hWr1) (hSgF 4 _ (by omega))
        (hMW 4 true (by simp)) (hCSg 4 (by omega)),
      List.cons.injEq .. |>.mpr ⟨one j2 _ false true (hWrF j2 _ hJ2.1 hJ2.2.1 hJ2.2.2.1 hJ2.2.2.2.2.1)
        (hEl2 ▸ hSg2) (hMW j2 false (by
          simp [hBN j2 3 hJ2.1, hBN j2 4 hJ2.2.1, hBN j2 5 hJ2.2.2.1, hBN j2 7 hJ2.2.2.2.2.1]))
        (show cpiSg.contains (k j2) = true by simp [cpiSg]),
      List.cons.injEq .. |>.mpr ⟨one 5 _ true false (hEl3 ▸ hWr3) (hSgF 5 _ (by omega))
        (hMW 5 true (by simp)) (hCSg 5 (by omega)),
      List.cons.injEq .. |>.mpr ⟨one 6 _ false false (hWrF 6 _ (by decide) (by decide) (by decide) (by decide))
        (hSgF 6 _ (by omega)) (hMW 6 false (by
          simp [hBN 6 3 (by decide), hBN 6 4 (by decide), hBN 6 5 (by decide), hBN 6 7 (by decide)]))
        (hCSg 6 (by omega)),
      List.cons.injEq .. |>.mpr ⟨one 7 _ true false (hEl5 ▸ hWr5) (hSgF 7 _ (by omega))
        (hMW 7 true (by simp)) (hCSg 7 (by omega)),
      List.cons.injEq .. |>.mpr ⟨one 8 _ false false (hWrF 8 _ (by decide) (by decide) (by decide) (by decide))
        (hSgF 8 _ (by omega)) (hMW 8 false (by
          simp [hBN 8 3 (by decide), hBN 8 4 (by decide), hBN 8 5 (by decide), hBN 8 7 (by decide)]))
        (hCSg 8 (by omega)), rfl⟩⟩⟩⟩⟩⟩⟩
  exact ⟨hNodupK, hRes, hLenI, hInfosEq, hSpecsEq, hWrIdx⟩

end Percolator.Verify.AbstractAuthenticLinkedCpiBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedCpiBridge."
