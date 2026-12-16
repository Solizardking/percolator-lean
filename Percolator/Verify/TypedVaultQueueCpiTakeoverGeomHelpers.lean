import Percolator.Verify.TypedVaultQueueCpiTakeoverWire
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas for `takeover_liq_cpi_authentic`:
1. `tkBaseViews` / `tkBaseEntries`: public aliases matching `takeover_liquidate_payload_wire`.
2. `sub_not_lt_of_sep`: modular subtraction separation.
3. `takeover_liq_nd7_sz7`: non-dup and size-976 facts for CPI slot 7 (`vaultPfl`).
4. `takeover_liq_v0_out`: every CPI write window is disjoint from outer slot 0 (`vault`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverGeomHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiBind
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
open Percolator.Verify.TypedVaultQueueCpiTakeoverWire
open Percolator.Verify.TypedVaultQueueCpiTransfer Percolator.Verify.TypedVaultQueueCpiSys

def tkBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

def tkBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

theorem sub_not_lt_of_sep {x p w : UInt64} (hp : p.toNat + w.toNat ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + w.toNat ≤ x.toNat) : ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hxlt := x.toNat_lt
  by_cases hle : p.toNat ≤ x.toNat
  · have hsub := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr hle)
    omega
  · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
      omega
    omega

theorem takeover_liq_nd7_sz7 {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {s u : SvmState} {accs : Ptr} {trails : List AccountView} {i9 : ι} {inv : CpiInvocation}
    {mi : CpiAccountInfo}
    (hMetas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (tkBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
    (hMi7 : TypedInsuranceSpecs.cpiMetaInfo u.mem inv 7 = some mi)
    (hMiKey : mi.keyPtr = AccountView.keyPtr (L.slotPtr i9))
    (hMiLen : mi.dataLen = PflOff.size)
    (hNeBase : ∀ k (hk : k < 7),
      readPubkey u (AccountView.keyPtr ((tkBaseViews s accs)[k]'(by simp [tkBaseViews]
                                                                    omega))) ≠
        readPubkey u (AccountView.keyPtr (L.slotPtr i9))) :
    (∀ resolved, resolveCpiInfos u.mem inv = some resolved →
      ∀ h7 : 7 < (cpiCalleeAccSpecs u.mem inv).length,
      ((cpiCalleeAccSpecs u.mem inv)[7]'h7).isDup = false) ∧
    (∀ resolved, resolveCpiInfos u.mem inv = some resolved →
      ∀ h7 : 7 < (cpiCalleeAccSpecs u.mem inv).length,
      ((cpiCalleeAccSpecs u.mem inv)[7]'h7).dataLen = PflOff.size) := by
  have hSpecEq (resolved : List CpiAccountInfo) (hRes : resolveCpiInfos u.mem inv = some resolved)
      (h7 : 7 < (cpiCalleeAccSpecs u.mem inv).length) :
      (cpiCalleeAccSpecs u.mem inv)[7]'h7 = cpiCalleeAccSpec u.mem inv mi := by
    have h7R : 7 < resolved.length := by
      rw [← cpiCalleeAccSpecs_length hRes]
      exact h7
    have hResLen := resolveCpiInfos_length hRes
    have hDecLen := decodeCpiMetas_length u.mem inv.metasPtr inv.metasLen.toNat
    have h7M : 7 < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by omega
    have hG7 := resolveCpiInfos_getElem hRes h7M h7R
    have hM7 : TypedInsuranceSpecs.cpiMetaInfo u.mem inv 7 = some (resolved[7]'h7R) := by
      unfold TypedInsuranceSpecs.cpiMetaInfo
      rw [List.getElem?_eq_getElem h7M]
      exact hG7
    have hR7Eq : resolved[7]'h7R = mi := Option.some.inj (hM7.symm.trans hMi7)
    have hFindNone : findKeyIdx (cpiInfoKey u.mem (resolved[7]'h7R))
        (List.take 7 (resolved.map (cpiInfoKey u.mem))) = none := by
      apply findKeyIdx_eq_none_of_forall_ne
      intro x hx
      obtain ⟨j, hj, hxEq⟩ := List.mem_iff_getElem.mp hx
      have hj7 : j < 7 := by
        simp only [List.length_take, List.length_map] at hj
        omega
      have hjM : j < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by omega
      have hjR : j < resolved.length := by omega
      have hGj := resolveCpiInfos_getElem hRes hjM hjR
      have hKeyJ : cpiInfoKey u.mem (resolved[j]'hjR) =
          memReadPubkey u.mem ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[j]'hjM).pubkeyPtr := by
        unfold resolveCpiInfo resolveKey at hGj
        have hF := List.find?_some hGj
        exact eq_of_beq hF
      have hMetaJ : ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[j]'hjM).pubkeyPtr =
          AccountView.keyPtr ((tkBaseViews s accs)[j]'(by simp [tkBaseViews]
                                                          omega)) := by
        simp only [hMetas]
        match j, hj7 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => rfl
        | 5, _ => rfl
        | 6, _ => rfl
      have hXj : x = readPubkey u (AccountView.keyPtr ((tkBaseViews s accs)[j]'(by simp [tkBaseViews]
                                                                                   omega))) := by
        rw [← hxEq, List.getElem_take, List.getElem_map, hKeyJ, hMetaJ, memReadPubkey_eq_readPubkey]
      have hMiK : cpiInfoKey u.mem (resolved[7]'h7R) = readPubkey u (AccountView.keyPtr (L.slotPtr i9)) := by
        rw [hR7Eq]
        unfold cpiInfoKey
        rw [hMiKey, memReadPubkey_eq_readPubkey]
      rw [hXj, hMiK]
      exact hNeBase j hj7
    have hEqS : (cpiCalleeAccSpecs u.mem inv)[7]'h7 =
        (cpiCalleeAccSpecsOf u.mem inv resolved)[7]'(by rw [cpiCalleeAccSpecsOf_length]
                                                        exact h7R) := by
      simp only [cpiCalleeAccSpecs, hRes]
    rw [hEqS, cpiCalleeAccSpecsOf_getElem u.mem inv resolved h7R, hFindNone, hR7Eq]
  refine ⟨fun resolved hRes h7 => ?_, fun resolved hRes h7 => ?_⟩
  · rw [hSpecEq resolved hRes h7]
    rfl
  · rw [hSpecEq resolved hRes h7]
    exact hMiLen

theorem takeover_liq_v0_out {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {s u : SvmState} {views : List AccountView} {i0 : ι} {inv : CpiInvocation} {q : Ptr}
    (hInfos : inv.infos = expectedCpiInfosList s q views)
    (hMap : ∀ v ∈ views, ∃ i, v = L.slotPtr i)
    (hNot0 : L.slotPtr i0 ∉ views)
    (hBindAll : ∀ info ∈ inv.infos, ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k) :
    ∀ info ∈ inv.infos, cpiMetaAllowsWrite u.mem inv info = true →
      ∀ x : Ptr, inSpanNat (L.slotPtr i0) (88 + L.origLen i0) x →
        ¬ (x - info.lamportsPtr < 8) ∧ ¬ (x - info.ownerPtr < 32) ∧
        ¬ (x - (info.infoPtr + 16) < 8) ∧ ¬ (x - (info.lamportsPtr + 8) < 8) ∧
        ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE) ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  intro info hIn _ x hx
  obtain ⟨k, hb, hdl⟩ := hBindAll info hIn
  have hNeK : k ≠ i0 := by
    intro hEq
    subst hEq
    rw [hInfos] at hIn
    have hMemD : ∀ q', info ∈ expectedCpiInfosList s q' views → ∃ v ∈ views, info.dataPtr = v.dataPtr := by
      clear hBindAll hInfos hMap hNot0 hb hdl x hx hIn
      induction views with
      | nil =>
        intro q' h
        simp [expectedCpiInfosList] at h
      | cons v vs ih =>
        intro q' h
        rcases List.mem_cons.mp h with rfl | ht
        · exact ⟨v, List.mem_cons_self, rfl⟩
        · obtain ⟨w, hw, he⟩ := ih (q' + 56) ht
          exact ⟨w, List.mem_cons_of_mem v hw, he⟩
    obtain ⟨v, hv, hvd⟩ := hMemD q hIn
    obtain ⟨iv, rfl⟩ := hMap v hv
    have hEqI : iv = k := by
      by_cases h : iv = k
      · exact h
      · have hd := L.disjoint iv k h
        have h1 := L.dataPtr_toNat iv
        have h2 := L.dataPtr_toNat k
        have hEqN : (L.dataPtr iv).toNat = (L.dataPtr k).toNat := congrArg UInt64.toNat (hvd.symm.trans hb.2.2.2.1)
        have hFi := L.fits iv
        omega
    exact hNot0 (hEqI ▸ hv)
  have hDisj := L.disjoint k i0 hNeK
  have hFk := L.fits k
  have hF0 := L.fits i0
  have hAb0 := L.above i0
  have hLk := L.lamportsPtr_toNat k
  have hOk := L.ownerPtr_toNat k
  have hDk := L.dataPtr_toNat k
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hIn0 : (L.slotPtr i0).toNat ≤ x.toNat ∧ x.toNat < (L.slotPtr i0).toNat + (88 + L.origLen i0) := hx
  have hSep (lo w : Nat) (hLo : (L.slotPtr k).toNat ≤ lo)
      (hHi : lo + w ≤ (L.slotPtr k).toNat + 88 + L.origLen k + 10240) :
      x.toNat < lo ∨ lo + w ≤ x.toNat := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [hb.2.2.1]
    exact sub_not_lt_of_sep (by omega) (hSep _ 8 (by omega) (by omega))
  · rw [hb.2.1]
    exact sub_not_lt_of_sep (by omega) (hSep _ 32 (by omega) (by omega))
  · have hIE := hb.2.2.2.2
    exact sub_not_lt_of_sep (by omega) (Or.inr (by omega))
  · rw [hb.2.2.1]
    have hL8 : (L.lamportsPtr k + 8).toNat = (L.lamportsPtr k).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact sub_not_lt_of_sep (by rw [hL8]
                                omega) (by rw [hL8]
                                           exact hSep _ 8 (by omega) (by omega))
  · rw [hb.2.2.2.1]
    have hAdd : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = info.dataLen.toNat + 10240 :=
      u64_add_toNat_noWrap (by omega)
    exact sub_not_lt_of_sep (by rw [hAdd]
                                omega) (by rw [hAdd]
                                           exact hSep _ _ (by omega) (by omega))

theorem takeover_liq_noWrite_pres {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {cArgs : CpiCallArgs} {u t : SvmState} {iTarget : ι}
    (call : SignedCpiCallSpec cArgs u t)
    (hBindAll : ∀ info ∈ (cArgs.inv u).infos, ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k)
    (hNoAllow : ∀ info ∈ (cArgs.inv u).infos, L.Binds info iTarget →
      cpiMetaAllowsWrite u.mem (cArgs.inv u) info = false) :
    ∀ x : Ptr, inSpanNat (L.slotPtr iTarget) (88 + L.origLen iTarget) x → t.mem x = u.mem x := by
  intro x hx
  rw [call.writeback x]
  have hFalse : cpiAddrWritable u.mem (proposal cArgs u) (cArgs.inv u) x (cpiModeOf u (cArgs.inv u)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hTrue
    obtain ⟨info, hIn, hAcc⟩ := List.any_eq_true.mp hTrue
    unfold cpiAccountWritable cpiWriteWindowOf at hAcc
    cases hAw : cpiMetaAllowsWrite u.mem (cArgs.inv u) info
    · simp [hAw] at hAcc
    · obtain ⟨k, hb, hdl⟩ := hBindAll info hIn
      have hNeK : k ≠ iTarget := fun hEq => by
        have hF := hNoAllow info hIn (hEq ▸ hb)
        rw [hF] at hAw
        exact Bool.noConfusion hAw
      have hDisj := L.disjoint k iTarget hNeK
      have hFk := L.fits k
      have hFt := L.fits iTarget
      have hAbT := L.above iTarget
      have hLk := L.lamportsPtr_toNat k
      have hOk := L.ownerPtr_toNat k
      have hDk := L.dataPtr_toNat k
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have hInT : (L.slotPtr iTarget).toNat ≤ x.toNat ∧
          x.toNat < (L.slotPtr iTarget).toNat + (88 + L.origLen iTarget) := hx
      have hSep (lo w : Nat) (hLo : (L.slotPtr k).toNat ≤ lo)
          (hHi : lo + w ≤ (L.slotPtr k).toNat + 88 + L.origLen k + 10240) :
          x.toNat < lo ∨ lo + w ≤ x.toNat := by omega
      simp only [hAw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAcc
      rcases hAcc with ⟨_, h1⟩ | ⟨_, ((h2 | h3) | h4) | h5⟩
      · rw [hb.2.2.1] at h1
        exact sub_not_lt_of_sep (by omega) (hSep _ 8 (by omega) (by omega)) h1
      · rw [hb.2.1] at h2
        exact sub_not_lt_of_sep (by omega) (hSep _ 32 (by omega) (by omega)) h2
      · have hIE := hb.2.2.2.2
        exact sub_not_lt_of_sep (by omega) (Or.inr (by omega)) h3
      · rw [hb.2.2.1] at h4
        have hL8 : (L.lamportsPtr k + 8).toNat = (L.lamportsPtr k).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        exact sub_not_lt_of_sep (by omega) (hSep _ 8 (by omega) (by omega)) h4
      · rw [hb.2.2.2.1] at h5
        split at h5
        · have hLe := cpiWritebackDataLen_le_add_max info.dataLen (memReadU64 (proposal cArgs u) (info.infoPtr + 16))
            (by omega)
          have hAdd := u64_add_toNat_noWrap (a := info.dataLen) (b := MAX_PERMITTED_DATA_INCREASE) (by omega)
          exact sub_not_lt_of_sep (p := L.dataPtr k) (w := info.dataLen + MAX_PERMITTED_DATA_INCREASE)
            (by omega) (hSep _ _ (by omega) (by omega))
            (UInt64.lt_iff_toNat_lt.mpr (by
              have := UInt64.lt_iff_toNat_lt.mp h5
              omega))
        · have := UInt64.lt_iff_toNat_lt.mp h5
          have : (0 : UInt64).toNat = 0 := rfl
          omega
  rw [hFalse]
  rfl

end Percolator.Verify.TypedVaultQueueCpiTakeoverGeomHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverGeomHelpers."
