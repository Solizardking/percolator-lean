import Percolator.Verify.TypedVaultQueueNiDepCoreRun
import LeanSVM.Verify.Hygiene

/-! # Generic Core Op 6 Direct-Diff and Callee-Header Preservation Certificate -/

namespace Percolator.Verify.TypedVaultQueueNiDepCoreDiff

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultQueueNiDepCoreRun

theorem core_deposit_diff_and_hdr {s u cs tMid ct : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {perc dex pfl dep tok mint dv tp : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey s)).Nodup)
    (hLenMax : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hTokLen : s.readU64 (tok + ABI.accDataLenOffset) = 165)
    (hDvLen : s.readU64 (dv + ABI.accDataLenOffset) = 165)
    (hDexOwn : accOwner s dex = accKey s perc) (hPflOwn : accOwner s pfl = accKey s perc)
    (wire : CpiInvokeSpec s u call perc ix
      [(dex, 1, 0), (pfl, 1, 0), (dep, 0, 1), (tok, 1, 0), (mint, 0, 0), (dv, 1, 0), (tp, 0, 0)]
      [dex, pfl, dep, tok, mint, dv, tp])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s perc) u.mem (call.inv u) = some cs)
    (I : CoreDepositInputs cs)
    (hI0 : I.dex = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
    (hI1 : I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)
    (hI3 : I.token = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3)
    (hI5 : I.vault = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
    (hFrTr : MemStackOr cs tMid (transferBalanceWrites I.token I.vault))
    (hFrCore : MemStackOr tMid ct (coreWrites I.dex I.pfl))
    (hCtBase : ct.cpiBaselineMem = some tMid.mem) :
    cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem
      (pubkeyToBytes (accKey s perc)) cs.cpiBaselineSlots = true ∧
    ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
      ct.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      ct.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → ct.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hv := marshalCpiCalleeState_valid_input hM
  have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  obtain ⟨hSLen, _, _, hStr, hSD, hStr88⟩ := cpi7_slot_str_disj hHi hWins hNodup hM wire
  obtain ⟨_, hSlotG0⟩ := cpi7_slot_geom hHi hWins hNodup hLenMax wire hPriv hM
  have hSlotG (k : Nat) (hk : k < 7) :
      let sp := specs[k]'(by rw [hSLen]
                             exact hk)
      let sl := accPtr ACC_MEM_LO specs k
      ACC_MEM_LO.toNat ≤ sl.toNat ∧ sl.toNat + 88 + sp.dataLen.toNat < 2 ^ 64 ∧
      88 + sp.dataLen.toNat ≤ sp.stride.toNat ∧ sp.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      cs.readU64 (sl + ABI.accDataLenOffset) = sp.dataLen := hSlotG0 k hk
  have hStr0 := hStr 0 (by decide) dex Dex.size rfl hDexLen
  have hStr1 := hStr 1 (by decide) pfl PflOff.size rfl hPflLen
  have hStr3 := hStr 3 (by decide) tok 165 rfl hTokLen
  have hStr5 := hStr 5 (by decide) dv 165 rfl hDvLen
  have hCoreLoc (x : Ptr) (hx : coreWrites I.dex I.pfl x) :
      ((accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO specs 0).toNat + 88 + Dex.size.toNat) ∨
      ((accPtr ACC_MEM_LO specs 1).toNat + 88 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO specs 1).toNat + 88 + PflOff.size.toNat) := by
    have h0 := hSlotG 0 (by decide)
    have h1 := hSlotG 1 (by decide)
    have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
    have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
    have hDx : ∀ {off : UInt64}, off.toNat + 8 ≤ Dex.size.toNat → inSpan (I.dex.dataPtr + off) 8 x →
        (accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO specs 0).toNat + 88 + Dex.size.toNat := by
      intro off hF hS
      have hSub := I.dexValid.inSpan_sub (off := off) (w := 8) hF hS
      rw [show I.dex = accPtr ACC_MEM_LO specs 0 from hI0] at hSub
      exact ⟨by have := hSub.1
                omega, by have := hSub.2
                          omega⟩
    rcases hx with hVb | hTc | hCp
    · exact Or.inl (hDx (by decide) hVb)
    · exact Or.inl (hDx (by decide) hTc)
    · have hS := I.valid.inSpan_sub (off := PflOff.capital) (w := 8) (by decide) hCp
      rw [show I.pfl = accPtr ACC_MEM_LO specs 1 from hI1] at hS
      exact Or.inr ⟨by have := hS.1
                       omega, by have := hS.2
                                 omega⟩
  have hTrLoc (x : Ptr) (hx : transferBalanceWrites I.token I.vault x) :
      ((accPtr ACC_MEM_LO specs 3).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 3).toNat + 88 + 165) ∨
      ((accPtr ACC_MEM_LO specs 5).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + 165) := by
    have h3 := hSlotG 3 (by decide)
    have h5 := hSlotG 5 (by decide)
    have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have hI3' : I.token = accPtr ACC_MEM_LO specs 3 := hI3
    have hI5' : I.vault = accPtr ACC_MEM_LO specs 5 := hI5
    have h3b : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (165 : UInt64).toNat < 2 ^ 64 :=
      (h3.2.2.2.2.symm.trans (hMeta.2.2.2.1.2.2.1.trans hTokLen)) ▸ h3.2.1
    have h5b : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (165 : UInt64).toNat < 2 ^ 64 :=
      (h5.2.2.2.2.symm.trans (hMeta.2.2.2.1.2.2.2.2.trans hDvLen)) ▸ h5.2.1
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hA3 : (I.token.dataPtr + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 88 + 64 := by
      rw [hI3', u64_add_toNat_noWrap (by omega), hD3, h64]
    have hA5 : (I.vault.dataPtr + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 + 64 := by
      rw [hI5', u64_add_toNat_noWrap (by omega), hD5, h64]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact hx.elim (fun hS => Or.inl ⟨by have := hS.1
                                        omega, by have := hS.2
                                                  omega⟩)
      (fun hD => Or.inr ⟨by have := hD.1
                            omega, by have := hD.2
                                      omega⟩)
  have hHdrEq (k : Nat) (hk : k < 7) (x : Ptr) (hxLo : (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat)
      (hxHi : x.toNat < (accPtr ACC_MEM_LO specs k).toNat + 88) :
      tMid.mem x = cs.mem x ∧ ct.mem x = tMid.mem x := by
    have hG := hSlotG k hk
    have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMid : tMid.mem x = cs.mem x := hFrTr x fun hBad => hBad.elim (fun hL => by omega) fun hT => by
      rcases hTrLoc x hT with h3 | h5
      · by_cases hk3 : k = 3
        · subst hk3
          omega
        · have hD := hSD hk (by decide : 3 < 7) hk3 (lenI := 0) (by simpa using hStr88 k hk) hStr3
          unfold spansDisjoint at hD
          change (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
            (accPtr ACC_MEM_LO specs 3).toNat + 253 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
          omega
      · by_cases hk5 : k = 5
        · subst hk5
          omega
        · have hD := hSD hk (by decide : 5 < 7) hk5 (lenI := 0) (by simpa using hStr88 k hk) hStr5
          unfold spansDisjoint at hD
          change (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
            (accPtr ACC_MEM_LO specs 5).toNat + 253 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
          omega
    have hCt : ct.mem x = tMid.mem x := hFrCore x fun hBad => hBad.elim (fun hL => by omega) fun hC => by
      rcases hCoreLoc x hC with h0 | h1
      · by_cases hk0 : k = 0
        · subst hk0
          omega
        · have hD := hSD hk (by decide : 0 < 7) hk0 (lenI := 0) (by simpa using hStr88 k hk) hStr0
          unfold spansDisjoint at hD
          change (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ (accPtr ACC_MEM_LO specs 0).toNat ∨
            (accPtr ACC_MEM_LO specs 0).toNat + 224 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
          have hDS : Dex.size.toNat = 136 := rfl
          omega
      · by_cases hk1 : k = 1
        · subst hk1
          omega
        · have hD := hSD hk (by decide : 1 < 7) hk1 (lenI := 0) (by simpa using hStr88 k hk) hStr1
          unfold spansDisjoint at hD
          change (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
            (accPtr ACC_MEM_LO specs 1).toNat + 1064 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
          have hPS : PflOff.size.toNat = 976 := rfl
          omega
    exact ⟨hMid, hCt⟩
  have hDiff : cpiDirectDiffValid (ct.cpiBaselineMem.getD cs.mem) ct.mem
      (pubkeyToBytes (accKey s perc)) cs.cpiBaselineSlots = true := by
    rw [hCtBase, Option.getD_some, hBase.2]
    unfold cpiDirectDiffValid cpiBaselineSlotsOf
    rw [List.all_eq_true]
    intro sl hSl
    rw [List.mem_filterMap] at hSl
    obtain ⟨⟨sp, k⟩, hMemZip, hFilt⟩ := hSl
    have hSpEq : specs[k]? = some sp := List.mem_zipIdx_iff_getElem?.mp hMemZip
    have hkL : k < specs.length := (List.getElem?_eq_some_iff.mp hSpEq).1
    have hk : k < 7 := by rw [← hSLen]
                          omega
    have hSp : sp = specs[k]'(by rw [hSLen]
                                 exact hk) := Option.some.inj ((List.getElem?_eq_getElem hkL).symm.trans hSpEq).symm
    subst hSp
    have hNdK : (specs[k]'(by rw [hSLen]
                              exact hk)).isDup = false := (hMeta.1 ⟨k, hk⟩).2
    simp only [hNdK, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hFilt
    have hSlEq : sl = (accPtr ACC_MEM_LO specs k, (specs[k]'(by rw [hSLen]
                                                                exact hk)).isWritable != 0) := hFilt.symm
    subst hSlEq
    dsimp only
    have hG := hSlotG k hk
    have hRd8 (off : UInt64) (hOff : off.toNat + 8 ≤ 88) :
        memReadU64 ct.mem (accPtr ACC_MEM_LO specs k + off) = memReadU64 tMid.mem (accPtr ACC_MEM_LO specs k + off) ∧
        memReadU64 tMid.mem (accPtr ACC_MEM_LO specs k + off) = cs.readU64 (accPtr ACC_MEM_LO specs k + off) := by
      have hA : (accPtr ACC_MEM_LO specs k + off).toNat = (accPtr ACC_MEM_LO specs k).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [memReadU64_eq_readU64 ct, memReadU64_eq_readU64 tMid]
      exact ⟨readU64_eq_of_memEqRange (by omega) fun x hx => (hHdrEq k hk x (Nat.le_trans (by omega) hx.1)
          (Nat.lt_of_lt_of_le hx.2 (by omega))).2,
        readU64_eq_of_memEqRange (by omega) fun x hx => (hHdrEq k hk x (Nat.le_trans (by omega) hx.1)
          (Nat.lt_of_lt_of_le hx.2 (by omega))).1⟩
    have hLamEq := (hRd8 72 (by decide)).1
    have hLenEq := (hRd8 80 (by decide)).1
    have hOldLen := (hRd8 80 (by decide)).2.trans hG.2.2.2.2
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hOwnSame : memEqRangeBool tMid.mem ct.mem (accPtr ACC_MEM_LO specs k + 40) 32 = true := by
      have hA : (accPtr ACC_MEM_LO specs k + 40).toNat = (accPtr ACC_MEM_LO specs k).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      exact range_same _ _ _ 32 (by omega) fun x lo hi => ((hHdrEq k hk x (by omega) (by omega)).2).symm
    have hIncLe : decide ((specs[k]'(by rw [hSLen]
                                        exact hk)).dataLen ≤
        (specs[k]'(by rw [hSLen]
                      exact hk)).dataLen + MAX_PERMITTED_DATA_INCREASE) = true :=
      decide_eq_true (u64_add_inc_le hG.2.2.2.1)
    by_cases hk01 : k = 0 ∨ k = 1
    · have hWr : ((specs[k]'(by rw [hSLen]
                                exact hk)).isWritable != 0) = true := by
        have hSv := hv.slotsValid k (by rw [hSLen]
                                        exact hk)
        rw [ValidAccSlot, (hMeta.1 ⟨k, hk⟩).2] at hSv
        have hEqW : cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) =
            (specs[k]'(by rw [hSLen]
                          exact hk)).isWritable := hSv.2.2.1
        rcases hk01 with rfl | rfl
        · rw [← hEqW]
          exact bne_iff_ne.mpr hMeta.2.2.2.2.1
        · rw [← hEqW]
          exact bne_iff_ne.mpr hMeta.2.2.2.2.2.1
      have hOwnEq : (memReadBytes tMid.mem (accPtr ACC_MEM_LO specs k + 40) 32 ==
          pubkeyToBytes (accKey s perc)) = true := by
        rw [beq_iff_eq, memReadBytes_32_eq_pubkeyToBytes]
        have hA : (accPtr ACC_MEM_LO specs k + 40).toNat = (accPtr ACC_MEM_LO specs k).toNat + 40 :=
          u64_add_toNat_noWrap (by omega)
        have hP : readPubkey tMid (accPtr ACC_MEM_LO specs k + 40) = readPubkey cs (accPtr ACC_MEM_LO specs k + 40) :=
          readPubkey_eq_of_memEqRange (by omega) fun x hx =>
            (hHdrEq k hk x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by
              have h32 : (32 : UInt64).toNat = 32 := rfl
              omega))).1
        rw [hP]
        rcases hk01 with rfl | rfl
        · exact congrArg pubkeyToBytes (hMeta.2.2.1.1.trans hDexOwn)
        · exact congrArg pubkeyToBytes (hMeta.2.2.1.2.1.trans hPflOwn)
      simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnEq, hLenEq, hOldLen, hIncLe]
    · have hDataSame : memEqRangeBool tMid.mem ct.mem (accPtr ACC_MEM_LO specs k + 88)
          (specs[k]'(by rw [hSLen]
                        exact hk)).dataLen.toNat = true := by
        have hA : (accPtr ACC_MEM_LO specs k + 88).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 :=
          u64_add_toNat_noWrap (by omega)
        have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        refine range_same _ _ _ _ (by omega) fun x lo hi => (hFrCore x fun hBad =>
          hBad.elim (fun hL => by omega) fun hC => by
            rcases hCoreLoc x hC with h0 | h1
            · have hD := hSD hk (by decide : 0 < 7) (fun h => hk01 (Or.inl h)) hG.2.2.1 hStr0
              unfold spansDisjoint at hD
              rw [u64_add_toNat_noWrap (by omega)] at hD
              have hDS : Dex.size.toNat = 136 := rfl
              change (accPtr ACC_MEM_LO specs k).toNat + (88 + (specs[k]'(by rw [hSLen]
                                                                             exact hk)).dataLen.toNat) ≤
                  (accPtr ACC_MEM_LO specs 0).toNat ∨
                (accPtr ACC_MEM_LO specs 0).toNat + 224 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
              omega
            · have hD := hSD hk (by decide : 1 < 7) (fun h => hk01 (Or.inr h)) hG.2.2.1 hStr1
              unfold spansDisjoint at hD
              rw [u64_add_toNat_noWrap (by omega)] at hD
              have hPS : PflOff.size.toNat = 976 := rfl
              change (accPtr ACC_MEM_LO specs k).toNat + (88 + (specs[k]'(by rw [hSLen]
                                                                             exact hk)).dataLen.toNat) ≤
                  (accPtr ACC_MEM_LO specs 1).toNat ∨
                (accPtr ACC_MEM_LO specs 1).toNat + 1064 ≤ (accPtr ACC_MEM_LO specs k).toNat at hD
              omega).symm
      have hLamLe : decide (memReadU64 tMid.mem (accPtr ACC_MEM_LO specs k + 72) ≥
          memReadU64 tMid.mem (accPtr ACC_MEM_LO specs k + 72)) = true := decide_eq_true (UInt64.le_refl _)
      simp only [hLamEq, hLenEq, hOldLen, hOwnSame, hDataSame, beq_self_eq_true, Bool.and_self, hLamLe, hIncLe]
      split
      · rfl
      · split
        · rfl
        · rfl
  refine ⟨hDiff, fun k hk => ?_⟩
  have hG := hSlotG k hk
  have hBound : (accPtr ACC_MEM_LO specs k).toNat + 88 < 2 ^ 64 := by omega
  have hRdHdr (off : UInt64) (hOff : off.toNat + 8 ≤ 88) :
      ct.readU64 (accPtr ACC_MEM_LO specs k + off) = cs.readU64 (accPtr ACC_MEM_LO specs k + off) := by
    have hA : (accPtr ACC_MEM_LO specs k + off).toNat = (accPtr ACC_MEM_LO specs k).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      have hE := hHdrEq k hk x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
      hE.2.trans hE.1
  refine ⟨hRdHdr ABI.accLamportsOffset (by decide), hRdHdr ABI.accDataLenOffset (by decide), fun m hm => ?_⟩
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hA1 : (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset).toNat = (accPtr ACC_MEM_LO specs k).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  have hmN : (UInt64.ofNat m).toNat = m := Nat.mod_eq_of_lt (by omega)
  have hA2 : (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset + UInt64.ofNat m).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 40 + m := by
    rw [u64_add_toNat_noWrap (by omega), hA1, hmN]
  have hE := hHdrEq k hk (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset + UInt64.ofNat m) (by omega) (by omega)
  exact hE.2.trans hE.1

end Percolator.Verify.TypedVaultQueueNiDepCoreDiff

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCoreDiff."
