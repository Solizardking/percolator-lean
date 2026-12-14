import Percolator.Verify.TypedInsDelayedExitDirectReadback
import LeanSVM.Verify.Hygiene

/-!
# Direct-Mode Post-CPI Helpers & `vault` Write-Exclusion (Issue #148)

Provides `u64Byte_memReadU64`, `readU64_kept_of_prop`, `owner_kept_of_prop`, and
`direct_vault_data_not_writable` for `.direct`-mode (`linkedCalleeProgs = []`) post-CPI readback
after `InsuranceModule.handleWithdraw` forwards to compiled `Core.dispatch` Op 9.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectCpi

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectReadback

private theorem sub_not_lt_out {x p w : UInt64} (hp : p.toNat + w.toNat ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + w.toNat ≤ x.toNat) : ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hxlt := x.toNat_lt
  rcases hOut with hlo | hhi
  · have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat :=
        Nat.mod_eq_of_lt (by omega)
      omega
    omega
  · have := UInt64.toNat_sub_of_le x p (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : UInt64) (j : Nat) (hj : j < 8) :
    u64Byte (memReadU64 m p) j = m (p + UInt64.ofNat j) := by
  have hB : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
      let w := ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)).toUInt64 |||
        ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) |||
        (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      u64Byte w 0 = b0 ∧ u64Byte w 1 = b1 ∧ u64Byte w 2 = b2 ∧ u64Byte w 3 = b3 ∧
      u64Byte w 4 = b4 ∧ u64Byte w 5 = b5 ∧ u64Byte w 6 = b6 ∧ u64Byte w 7 = b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    dsimp only [u64Byte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply UInt8.eq_of_toBitVec_eq
      ext i hi
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  have hEq := hB (m p) (m (p + 1)) (m (p + 2)) (m (p + 3))
    (m (p + 4)) (m (p + 4 + 1)) (m (p + 4 + 2)) (m (p + 4 + 3))
  have hA5 : p + 4 + 1 = p + UInt64.ofNat 5 := by
    rw [UInt64.add_assoc]
    rfl
  have hA6 : p + 4 + 2 = p + UInt64.ofNat 6 := by
    rw [UInt64.add_assoc]
    rfl
  have hA7 : p + 4 + 3 = p + UInt64.ofNat 7 := by
    rw [UInt64.add_assoc]
    rfl
  unfold memReadU64 memReadU32
  match j, hj with
  | 0, _ => simpa [UInt64.add_zero] using hEq.1
  | 1, _ => exact hEq.2.1
  | 2, _ => exact hEq.2.2.1
  | 3, _ => exact hEq.2.2.2.1
  | 4, _ => exact hEq.2.2.2.2.1
  | 5, _ =>
    rw [← hA5]
    exact hEq.2.2.2.2.2.1
  | 6, _ =>
    rw [← hA6]
    exact hEq.2.2.2.2.2.2.1
  | 7, _ =>
    rw [← hA7]
    exact hEq.2.2.2.2.2.2.2

theorem readU64_kept_of_prop {P u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    (spec : CpiForwardSpec P u t call program ix entries views reserve) {p : Ptr}
    (hAbove : P.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hProp : memReadU64 (proposal call u) p = memReadU64 u.mem p) :
    t.readU64 p = P.readU64 p := by
  refine readU64_eq_of_memEqRange hNW fun x hx => ?_
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  let j := x.toNat - p.toNat
  have hj : j < 8 := by omega
  have hxj : x = p + UInt64.ofNat j := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega)
  have hPx : proposal call u x = u.mem x := by
    rw [hxj, ← u64Byte_memReadU64 (proposal call u) p j hj,
      ← u64Byte_memReadU64 u.mem p j hj, hProp]
  rw [spec.ok.writeback x, hPx]
  simp only [ite_self]
  exact spec.wire.above x (by omega)

theorem owner_kept_of_prop {P u t : SvmState} {call : CpiCallArgs} {program v : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    (spec : CpiForwardSpec P u t call program ix entries views reserve)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMV : inAccMem v 88)
    (hProp : ∀ k : Nat, k < 32 → proposal call u (AccountView.ownerPtr v + UInt64.ofNat k) =
      u.mem (AccountView.ownerPtr v + UInt64.ofNat k)) :
    accOwner t v = accOwner P v := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hO : (AccountView.ownerPtr v).toNat = v.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by
      have := hMV.2
      omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine readPubkey_eq_of_memEqRange (by
    have := hMV.2
    omega) fun x hx => ?_
  unfold inSpan at hx
  let k := x.toNat - (AccountView.ownerPtr v).toNat
  have hk : k < 32 := by omega
  have hxk : x = AccountView.ownerPtr v + UInt64.ofNat k := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by
      have := hMV.2
      omega)]
    omega)
  rw [spec.ok.writeback x, hxk, hProp k hk]
  simp only [ite_self]
  rw [← hxk]
  exact spec.wire.above x (by
    have := hMV.1
    omega)

theorem direct_vault_data_not_writable {P u : SvmState} {call : CpiCallArgs}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {ix : LeanSVM.ByteSlice}
    {prop : Ptr → UInt8}
    (wire : CpiInvokeSpec P u call percProg ix (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hVaultOwn : accOwner P vault = splTokenProgId) (hCoreNeSpl : accKey P percProg ≠ splTokenProgId)
    (hVaultOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, tokProg],
      vault.dataPtr.toNat + 165 ≤ a.toNat ∨
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ vault.dataPtr.toNat)
    {off : Nat} (hoff : off < 165) :
    cpiAddrWritable u.mem prop (call.inv u) (AccountView.dataPtr vault + UInt64.ofNat off) .direct = false := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hMV := hMems vault (by simp)
  have hMV1 := hMV.1
  have hMV2 := hMV.2
  have hLV := hLens vault (by simp)
  have hVD : (AccountView.dataPtr vault).toNat = vault.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hX : (AccountView.dataPtr vault + UInt64.ofNat off).toNat = vault.toNat + 88 + off :=
    (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
  unfold cpiAddrWritable
  rw [wire.infos, List.any_eq_false]
  intro info hMem
  rw [Bool.not_eq_true]
  obtain ⟨a, ha, hInfoEq, hInfoHi⟩ := infoMember call.infosPtr _ wire.infosEnd hMem
  rw [hInfoEq]
  have hMA := hMems a ha
  have hMA1 := hMA.1
  have hMA2 := hMA.2
  have hLA := hLens a ha
  have hAD : (AccountView.dataPtr a).toNat = a.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hAL : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hAO : (AccountView.ownerPtr a).toNat = a.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hAL8 : (a + ABI.accLamportsOffset + 8).toNat = a.toNat + 80 :=
    (u64_add_ofNat_toNat_noWrap (k := 8) (by omega)).trans (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  by_cases hav : a = vault
  · subst a
    have hOwnNe : memEq32 u.mem (AccountView.ownerPtr vault) (call.inv u).progKeyPtr = false := by
      rw [wire.programPtr]
      cases hEq : memEq32 u.mem (AccountView.ownerPtr vault) percProg.keyPtr with
      | false => rfl
      | true =>
        exfalso
        have hPk := (memEq32_iff_memReadPubkey u.mem _ _).mp hEq
        have hP8 : (percProg.keyPtr).toNat = percProg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by
          have := hProgMem.2
          omega)
        have hOEq : accOwner u vault = accOwner P vault :=
          readPubkey_eq_of_memEqRange (by omega) fun y hy =>
            wire.above y (by
              unfold inSpan at hy
              omega)
        have hKEq : accKey u percProg = accKey P percProg :=
          readPubkey_eq_of_memEqRange (by
            have := hProgMem.2
            omega) fun y hy =>
            wire.above y (by
              unfold inSpan at hy
              have := hProgMem.1
              omega)
        have hU : accOwner u vault = accKey u percProg := by
          simpa [accOwner, accKey, memReadPubkey_eq_readPubkey] using hPk
        rw [hOEq, hKEq, hVaultOwn] at hU
        exact hCoreNeSpl hU.symm
    unfold cpiAccountWritable cpiWriteWindowOf
    cases hMW : cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo P info.infoPtr vault)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, expectedCpiInfo, hOwnNe,
        CpiWriteWindow.contains, Bool.or_false]
      have hNotL : ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - (vault + ABI.accLamportsOffset) < 8) :=
        sub_not_lt_out (by omega) (Or.inr (by omega))
      have hMode : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
      simp [hNotL, hMode]
  · have ha6 : a ∈ [dex, mkt, pool, destTok, mint, tokProg] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact absurd rfl hav
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hOut := hVaultOut a ha6
    unfold cpiAccountWritable cpiWriteWindowOf
    cases hMW : cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo P info.infoPtr a)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, expectedCpiInfo,
        CpiWriteWindow.contains]
      have hNW : P.readU64 (a + ABI.accDataLenOffset) ≤
          P.readU64 (a + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE :=
        UInt64.le_iff_toNat_le.mpr (by
          rw [u64_add_toNat_noWrap (by omega)]
          omega)
      have hCap : (cpiWritebackDataLen (P.readU64 (a + ABI.accDataLenOffset))
          (memReadU64 prop (info.infoPtr + 16))).toNat ≤
          (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
        have hLe := UInt64.le_iff_toNat_le.mp
          (cpiWritebackDataLen_le (newLen := memReadU64 prop (info.infoPtr + 16)) hNW)
        rw [u64_add_toNat_noWrap (by omega)] at hLe
        exact hLe
      have hI16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
        u64_add_ofNat_toNat_noWrap (k := 16) (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)
      have hNot1 : ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - (a + ABI.accLamportsOffset) < 8) :=
        sub_not_lt_out (by omega) (hOut.imp (fun h => by omega) (fun h => by omega))
      have hNot2 : ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - AccountView.ownerPtr a < 32) :=
        sub_not_lt_out (by omega) (hOut.imp (fun h => by omega) (fun h => by omega))
      have hNot3 : ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - (info.infoPtr + 16) < 8) :=
        sub_not_lt_out (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega) (Or.inr (by omega))
      have hNot4 : ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - (a + ABI.accLamportsOffset + 8) < 8) :=
        sub_not_lt_out (by omega) (hOut.imp (fun h => by omega) (fun h => by omega))
      have hNot5 : ∀ m : UInt64, m.toNat ≤ (P.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat →
          ¬ ((AccountView.dataPtr vault + UInt64.ofNat off) - AccountView.dataPtr a < m) := fun m hm =>
        sub_not_lt_out (by omega) (hOut.imp (fun h => by omega) (fun h => by omega))
      simp [hNot1, hNot2, hNot3, hNot4]
      intro _
      split
      · exact UInt64.not_lt.mp (hNot5 _ hCap)
      · exact UInt64.not_lt.mp (hNot5 _ (Nat.zero_le _))

#print axioms u64Byte_memReadU64
#print axioms readU64_kept_of_prop
#print axioms owner_kept_of_prop
#print axioms direct_vault_data_not_writable

end Percolator.Verify.TypedInsDelayedExitDirectCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectCpi."
