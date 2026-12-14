import Percolator.Verify.TypedVaultQueueNiDepCommitGeom
import LeanSVM.Verify.Hygiene

/-! # Generic 7-Account Linked Core Deposit Portfolio Header Geometry -/

namespace Percolator.Verify.TypedVaultQueueNiDepHdrGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiDepCommitGeom

private theorem header_prefix_outside {u : SvmState} {call : CpiCallArgs}
    {views : List AccountView} {pfl : AccountView}
    (hLenI : (call.inv u).infos.length = 7) (hLenV : views.length = 7)
    (hV1 : views[1]'(by omega) = pfl)
    (hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by omega)))
    (hD : ∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length)
      (h2 : j2 < (call.inv u).infos.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by omega)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j1]'h1).infoPtr.toNat))
    (hPflMem : inAccMem pfl 88) {n : Nat} (h40 : n < 40)
    (info : CpiAccountInfo) (hMem : info ∈ (call.inv u).infos) :
    ¬ inSpanNat info.ownerPtr 32 (pfl + UInt64.ofNat n) ∧
    ¬ inSpanNat (info.infoPtr + 16) 8 (pfl + UInt64.ofNat n) ∧
    ¬ inSpanNat (info.lamportsPtr + 8) 8 (pfl + UInt64.ofNat n) ∧
    ¬ inSpanNat info.dataPtr info.dataLen.toNat (pfl + UInt64.ofNat n) ∧
    ¬ inSpan info.lamportsPtr 8 (pfl + UInt64.ofNat n) := by
  have hX : (pfl + UInt64.ofNat n).toNat = pfl.toNat + n :=
    u64_add_ofNat_toNat_noWrap (by have := hPflMem.2
                                   omega)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hMem
  have hShJ := hSh j hj
  obtain ⟨hOwnJ, hLamJ, hLenJ, hDatJ, hInfJ⟩ := info_span_bounds hShJ
  have hInfHi := hShJ.infoHi
  have hPflLo := hPflMem.1
  have hSep : pfl.toNat + n < (views[j]'(by omega)).toNat + 40 ∨
      (views[j]'(by omega)).toNat + 88 + ((call.inv u).infos[j]'hj).dataLen.toNat ≤
        pfl.toNat + n := by
    by_cases hj1 : j = 1
    · subst hj1
      rw [hV1]
      omega
    · have hDj := (hD 1 j (by omega) hj (Ne.symm hj1)).1
      rw [hV1] at hDj
      omega
  refine ⟨fun h => by unfold inSpanNat at h
                      omega,
    fun h => by unfold inSpanNat at h
                omega,
    fun h => by unfold inSpanNat at h
                omega,
    fun h => by unfold inSpanNat at h
                omega,
    fun h => by unfold inSpan at h
                change _ ≤ _ ∧ _ < _ + 8 at h
                omega⟩

theorem transferWrites_subset {src dst x : Ptr}
    (hS : src.toNat + 253 < 2 ^ 64) (hD : dst.toNat + 253 < 2 ^ 64)
    (h : AgaveAuto.transferWrites src dst x) :
    x.toNat < ACC_MEM_LO.toNat ∨
      (src.toNat ≤ x.toNat ∧ x.toNat < src.toNat + 253) ∨
      (dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + 253) := by
  have hSub (a : Ptr) (ha : a.toNat + 253 < 2 ^ 64) :
      (AccountView.dataPtr a + 64).toNat = a.toNat + 152 ∧
      (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hDP : (AccountView.dataPtr a).toNat = a.toNat + 88 := u64_add_toNat_noWrap (by omega)
    exact ⟨by rw [u64_add_toNat_noWrap (by omega), hDP, h64],
      by rw [u64_add_toNat_noWrap (by omega), h72]⟩
  obtain ⟨hS1, hS2⟩ := hSub src hS
  obtain ⟨hD1, hD2⟩ := hSub dst hD
  unfold AgaveAuto.transferWrites SplTokenSpecs.SplTransferFootprintGen inSpan at h
  rcases h with hLow | h1 | h2 | h3 | h4
  · exact Or.inl hLow
  · change _ ≤ _ ∧ _ < _ + 65 at h1
    exact Or.inr (Or.inl (by omega))
  · change _ ≤ _ ∧ _ < _ + 8 at h2
    exact Or.inr (Or.inr (by omega))
  · change _ ≤ _ ∧ _ < _ + 8 at h3
    exact Or.inr (Or.inl (by omega))
  · change _ ≤ _ ∧ _ < _ + 8 at h4
    exact Or.inr (Or.inr (by omega))

private theorem header_avoids_core {specs : List SerializedAccSpec} (hSLen : specs.length = 7)
    (hC1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat)
    (hSp : ∀ (k : Nat) (hk : k < 7) (len : UInt64),
      88 + len.toNat ≤ (specs[k]'(by rw [hSLen]
                                     exact hk)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO specs k) (88 + len.toNat))
    (hSD : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j → ∀ {lenI lenJ : UInt64},
      88 + lenI.toNat ≤ (specs[i]'(by rw [hSLen]
                                      exact hi)).stride.toNat →
      88 + lenJ.toNat ≤ (specs[j]'(by rw [hSLen]
                                      exact hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO specs i) (88 + lenI)
        (accPtr ACC_MEM_LO specs j) (88 + lenJ))
    (hStr0 : 88 + Dex.size.toNat ≤ (specs[0]'(by rw [hSLen]
                                                 decide)).stride.toNat)
    (hStr1 : 88 + PflOff.size.toNat ≤ (specs[1]'(by rw [hSLen]
                                                    decide)).stride.toNat)
    (hStr3 : 88 + (165 : UInt64).toNat ≤ (specs[3]'(by rw [hSLen]
                                                       decide)).stride.toNat)
    (hStr5 : 88 + (165 : UInt64).toNat ≤ (specs[5]'(by rw [hSLen]
                                                       decide)).stride.toNat) :
    Avoids (accPtr ACC_MEM_LO specs 1) 88 (fun x =>
      AgaveAuto.transferWrites (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5) x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBalanceOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.totalCapitalOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) 8 x) := by
  have hM0 := hSp 0 (by decide) Dex.size hStr0
  have hM1 := hSp 1 (by decide) PflOff.size hStr1
  have hM3 := hSp 3 (by decide) 165 hStr3
  have hM5 := hSp 5 (by decide) 165 hStr5
  have hD10 := hSD (by decide : 1 < 7) (by decide : 0 < 7) (by decide) hStr1 hStr0
  have hD13 := hSD (by decide : 1 < 7) (by decide : 3 < 7) (by decide) hStr1 hStr3
  have hD15 := hSD (by decide : 1 < 7) (by decide : 5 < 7) (by decide) hStr1 hStr5
  have h224 : (88 + Dex.size).toNat = 224 := rfl
  have h1064 : (88 + PflOff.size).toNat = 1064 := rfl
  have h253 : (88 + (165 : UInt64)).toNat = 253 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hDexS : Dex.size.toNat = 136 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  unfold spansDisjoint at hD10 hD13 hD15
  rw [h1064, h224] at hD10
  rw [h1064, h253] at hD13 hD15
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDP0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hM0.2
                             omega)
  have hDP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hM1.2
                             omega)
  have hOffAdd (k : Nat) (sz : UInt64) (hm : inAccMem (accPtr ACC_MEM_LO specs k) (88 + sz.toNat))
      (hdp : (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 88) (o : UInt64) (ho : o.toNat ≤ sz.toNat) :
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + o).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hdp]
                                 have := hm.2
                                 omega), hdp]
  intro x hx hDirty
  unfold inSpan at hx
  change _ ≤ _ ∧ _ < _ + 88 at hx
  rcases hDirty with hTw | hVb | hTc | hCap
  · rcases transferWrites_subset (by have := hM3.2
                                     omega) (by have := hM5.2
                                                omega) hTw with hLow | h3 | h5
    · omega
    · omega
    · omega
  · unfold inSpan at hVb
    have h88' := hOffAdd 0 Dex.size hM0 hDP0 Dex.vaultBalanceOff (by decide)
    have hO : Dex.vaultBalanceOff.toNat = 88 := rfl
    change _ ≤ _ ∧ _ < _ + 8 at hVb
    omega
  · unfold inSpan at hTc
    have h96' := hOffAdd 0 Dex.size hM0 hDP0 Dex.totalCapitalOff (by decide)
    have hO : Dex.totalCapitalOff.toNat = 96 := rfl
    change _ ≤ _ ∧ _ < _ + 8 at hTc
    omega
  · unfold inSpan at hCap
    have h88' := hOffAdd 1 PflOff.size hM1 hDP1 PflOff.capital (by decide)
    have hO : PflOff.capital.toNat = 88 := rfl
    change _ ≤ _ ∧ _ < _ + 8 at hCap
    omega

theorem deposit_portfolio_header_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {perc dex pfl dep tok mint dv tp : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hMems : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDisj : ([dex, pfl, dep, tok, mint, dv, tp]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey s)).Nodup)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hTokLen : s.readU64 (tok + ABI.accDataLenOffset) = 165)
    (hDvLen : s.readU64 (dv + ABI.accDataLenOffset) = 165)
    (wire : CpiInvokeSpec s u call perc ix
      [(dex, 1, 0), (pfl, 1, 0), (dep, 0, 1), (tok, 1, 0), (mint, 0, 0), (dv, 1, 0), (tp, 0, 0)]
      [dex, pfl, dep, tok, mint, dv, tp])
    (hIx9 : ix.len = 9) (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    PortfolioHeaderGeometry u.mem (call.inv u) pfl (accKey s perc) := by
  obtain ⟨hRes, hLenI, _, hResNodup, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨cs0, hM0⟩ := cpi7_marshal_some wire hHi hWins hNodup (fun a ha => (hLens a ha).2) hIx9 (accKey s perc)
  obtain ⟨hSh, hD, _⟩ := cpi7_views_geom hHi hMems hLens hDisj wire hLenI hInfos
  obtain ⟨hSLen0, hIAt0, hSp0, _, _, hStr88⟩ := cpi7_slot_str_disj hHi hWins hNodup hM0 wire
  have hWr1 : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[1]'(by omega)) = true :=
    cpi7_slot_allows_write wire hHi hWins hNodup hPriv (k := 1) (by decide)
      (by rw [wire.metas]
          rfl) hIAt0.2.1 (by omega)
  have hInfo1 : (call.inv u).infos[1]'(by omega) = expectedCpiInfo s (call.infosPtr + 56) pfl :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hIAt0.2.1)
  have hPflMem := hMems pfl (by simp)
  have hC1_88 : inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) 88 :=
    hSp0 1 (by decide) 0 (by simpa using hStr88 1 (by decide))
  refine ⟨⟨hC1_88.1, hC1_88.2⟩, ?_, ?_, ?_⟩
  · intro cs hM n hLo hHiN
    have hv := marshalCpiCalleeState_valid_input hM
    have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
    have hSl1 := hv.slotsValid 1 (by rw [hSLen0]
                                     decide)
    rw [ValidAccSlot, (hMeta.1 ⟨1, by decide⟩).2] at hSl1
    have hSpec1 : (cpiCalleeAccSpecs u.mem (call.inv u))[1]'(by rw [hSLen0]
                                                                decide) =
        cpiCalleeAccSpec u.mem (call.inv u) (expectedCpiInfo s (call.infosPtr + 56) pfl) := by
      have h2 : cpiCalleeAccSpecs u.mem (call.inv u) =
          (call.inv u).infos.map (cpiCalleeAccSpec u.mem (call.inv u)) := by
        simp [cpiCalleeAccSpecs, hRes, cpiCalleeAccSpecsOf_eq_map_of_nodup _ _ _ hResNodup]
      have h3 : (cpiCalleeAccSpecs u.mem (call.inv u))[1]'(by rw [hSLen0]
                                                              decide) =
          ((call.inv u).infos.map (cpiCalleeAccSpec u.mem (call.inv u)))[1]'(by simp [hLenI]) := by
        congr 1
      rw [h3, List.getElem_map, hInfo1]
    rw [hSpec1] at hSl1
    by_cases h72 : n < 72
    · rw [off_split _ 40 n hLo, off_split _ 40 n hLo]
      exact byte_of_readPubkey_eq hSl1.2.2.2.2.2.1 (n - 40) (by omega)
    · by_cases h80 : n < 80
      · rw [off_split _ 72 n (by omega), off_split _ 72 n (by omega)]
        exact byte_of_readU64_eq hSl1.2.2.2.2.2.2.1 (n - 72) (by omega)
      · rw [off_split _ 80 n (by omega), off_split _ 80 n (by omega)]
        have h80p : (pfl + ABI.accDataLenOffset).toNat = pfl.toNat + 80 :=
          u64_add_toNat_noWrap (by have := hPflMem.2
                                   change pfl.toNat + 80 < 2 ^ 64
                                   omega)
        have hEqU : s.readU64 (pfl + ABI.accDataLenOffset) = memReadU64 u.mem (pfl + 80) :=
          readU64_eq_of_memEqRange (by have := hPflMem.2
                                       omega)
            (fun x hx => (wire.above x (by unfold inSpan at hx
                                           have := hPflMem.1
                                           omega)).symm)
        exact byte_of_readU64_eq (hSl1.2.2.2.2.2.2.2.1.trans hEqU) (n - 80) (by omega)
  · intro ct n hN
    by_cases h40 : n < 40
    · simp only [h40, ↓reduceIte]
      have hO := fun info hm => header_prefix_outside hLenI rfl rfl hSh hD hPflMem h40 info hm
      exact commitCpiCalleeWritable_preserves_outside u.mem (call.inv u) ct (pfl + UInt64.ofNat n)
        (fun i h _ => (hO i h).1) (fun i h _ => (hO i h).2.1) (fun i h _ => (hO i h).2.2.1)
        (fun i h _ => (hO i h).2.2.2.1) (fun i h _ => (hO i h).2.2.2.2)
    · simp only [h40, ↓reduceIte]
      have hRb := commitCpiCalleeWritable_slot_readback (cs' := ct) hM0 hRes (by simp [hLenI])
        hResNodup hSh hD (i := 1) (by omega) hWr1
      simp only [hInfo1, expectedCpiInfo] at hRb
      by_cases h72 : n < 72
      · rw [off_split _ 40 n (by omega), off_split _ 40 n (by omega)]
        exact hRb.2.2.2.1 (n - 40) (by omega)
      · by_cases h80 : n < 80
        · rw [off_split _ 72 n (by omega), off_split _ 72 n (by omega)]
          exact byte_of_readU64_eq hRb.1 (n - 72) (by omega)
        · rw [off_split _ 80 n (by omega), off_split _ 80 n (by omega)]
          have hL80 : pfl + ABI.accLamportsOffset + 8 = pfl + UInt64.ofNat 80 := by
            rw [u64_add_assoc]
            rfl
          rw [hL80] at hRb
          exact byte_of_readU64_eq hRb.2.2.1 (n - 80) (by omega)
  · intro cs hM I _
    have hv := marshalCpiCalleeState_valid_input hM
    have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
    obtain ⟨hSLen, _, hSp, hStr, hSD, _⟩ := cpi7_slot_str_disj hHi hWins hNodup hM wire
    have hUnp := (valid7_parse_and_unpack hv hSLen (fun k => (hMeta.1 k).2)).2.1
    have hEq := I.unpack.symm.trans hUnp
    simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at hEq
    obtain ⟨hD0, hF1, _, hT3, _, hV5, _, _, _⟩ := hEq
    rw [hD0, hF1, hT3, hV5]
    have hC1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat := by
      have h1 := hv.accPtr_toNat (k := 1) (by omega)
      omega
    exact header_avoids_core hSLen hC1Lo hSp hSD
      (hStr 0 (by decide) dex Dex.size rfl hDexLen)
      (hStr 1 (by decide) pfl PflOff.size rfl hPflLen)
      (hStr 3 (by decide) tok 165 rfl hTokLen)
      (hStr 5 (by decide) dv 165 rfl hDvLen)

end Percolator.Verify.TypedVaultQueueNiDepHdrGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepHdrGeom."
