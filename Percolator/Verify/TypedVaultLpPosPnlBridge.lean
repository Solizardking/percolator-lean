import Percolator.Verify.TypedVaultLpPosPnlCore
import Percolator.Verify.TypedVaultLpWithdrawPreProof
import Percolator.Verify.AbstractVaultWithdrawFlat
import LeanSVM.Verify.Hygiene

/-!
Symbolic `CpiInvokeSpec` -> `(resolveCpiInfos, cpiCalleeAccSpecs, cpiMetaAllowsWrite)`
helper for `TypedVaultLpPosPnlWitness` (Issue #150).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpPosPnlBridge

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpFlatWdBridge
open Percolator.Verify.TypedVaultLpFlatCpiBridge Percolator.Verify.TypedVaultLpPosPnlFixture
open Percolator.Verify.TypedVaultLpPosPnlCore

abbrev wdrPosPre0 : SvmState :=
  TypedVaultLpDelta.vaultLinkedPre sampleVaultLpConfig sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx
def wdrPosWritable (k : Nat) : Bool := k == 0 || k == 1 || k == 3 || k == 5
theorem fin7_cases {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ i < 7, P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
  | _ + 7, h => absurd h (by omega)
theorem memReadU64_eq_of_ge {m1 m2 : UInt64 → UInt8} {lo p : Ptr}
    (hEq : ∀ x, lo.toNat ≤ x.toNat → m1 x = m2 x) (hLo : lo.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) : memReadU64 m1 p = memReadU64 m2 p :=
  memReadU64_eq_of_8bytes fun k hk => hEq (p + UInt64.ofNat k) (by
    have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    rw [u64_add_toNat_noWrap (by omega), hK]
    omega)
private theorem u64_add_ge_and_nw {lo p off : UInt64} {w : Nat}
    (hLo : lo.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + w < 2 ^ 64) :
    lo.toNat ≤ (p + off).toNat ∧ (p + off).toNat + w ≤ 2 ^ 64 := by
  have h := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  omega
theorem memReadPubkey_eq_of_ge {m1 m2 : UInt64 → UInt8} {lo p : Ptr}
    (hEq : ∀ x, lo.toNat ≤ x.toNat → m1 x = m2 x) (hLo : lo.toNat ≤ p.toNat)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) : memReadPubkey m1 p = memReadPubkey m2 p := by
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → memReadU64 m1 (p + off) = memReadU64 m2 (p + off) :=
    fun off hOff =>
      have h := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
      memReadU64_eq_of_ge hEq (by omega) (by omega)
  unfold memReadPubkey
  rw [memReadU64_eq_of_ge hEq hLo (by omega), hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
theorem wdrPos_seven_ge :
    ∀ v ∈ sampleWdrAccs.percProg :: Seven sampleWdrAccs,
      sampleWdrAccs.destTok.toNat ≤ v.toNat ∧
      v.toNat + 88 + (wdrPosPre0.readU64 (v + ABI.accDataLenOffset)).toNat < 2 ^ 64 ∧
      wdrPosPre0.readU64 (v + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel
private theorem expectedCpiInfosList_congr_ge {s1 s2 : SvmState} {lo p : Ptr} {vs : List AccountView}
    (hEq : ∀ x, lo.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hVs : ∀ v ∈ vs, lo.toNat ≤ v.toNat ∧ v.toNat + 88 < 2 ^ 64) :
    expectedCpiInfosList s1 p vs = expectedCpiInfosList s2 p vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hLo, hNW⟩ := hVs v (List.mem_cons_self ..)
    have h80 : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
    have h1 : (ABI.accIsSignerOffset : UInt64).toNat = 1 := rfl
    have h2 : (ABI.accIsWritableOffset : UInt64).toNat = 2 := rfl
    obtain ⟨hD1, hD2⟩ := u64_add_ge_and_nw (off := ABI.accDataLenOffset) (w := 8) hLo (by omega)
    have hD : s1.readU64 (v + ABI.accDataLenOffset) = s2.readU64 (v + ABI.accDataLenOffset) :=
      memReadU64_eq_of_ge hEq hD1 hD2
    have hS : s1.mem (v + ABI.accIsSignerOffset) = s2.mem (v + ABI.accIsSignerOffset) :=
      hEq _ (u64_add_ge_and_nw (off := ABI.accIsSignerOffset) (w := 0) hLo (by omega)).1
    have hW : s1.mem (v + ABI.accIsWritableOffset) = s2.mem (v + ABI.accIsWritableOffset) :=
      hEq _ (u64_add_ge_and_nw (off := ABI.accIsWritableOffset) (w := 0) hLo (by omega)).1
    simp only [expectedCpiInfosList, expectedCpiInfo, hD, hS, hW,
      ih (fun w hw => hVs w (List.mem_cons_of_mem _ hw))]
abbrev wdrPosVL (P : SvmState) : CpiBufLayout :=
  VL P sampleWdrAccs.dex sampleWdrAccs.vaultPfl sampleWdrAccs.vaultAuthPda sampleWdrAccs.destTok
    sampleWdrAccs.mint sampleWdrAccs.dexVault sampleWdrAccs.tokProg

/-- Resolve, prove `Nodup`, `cpiCalleeAccSpecs`, and `cpiMetaAllowsWrite` for `wdrPosVL P`. -/
theorem wdrPos_resolve_specs {P u : SvmState}
    (hMem : ∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → P.mem x = wdrPosPre0.mem x)
    (hSpHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec P u (wdrPosVL P).call sampleWdrAccs.percProg
      ⟨P.stackSp - 1208 + 1120, 9⟩ (wdrPosVL P).entries (wdrPosVL P).views)
    (hPriv : cpiPrivilegesValid u.mem ((wdrPosVL P).call.inv u) = true) :
    let inv := (wdrPosVL P).call.inv u
    (∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → u.mem x = wdrPosPre0.mem x) ∧
    inv.infos = expectedCpiInfosList wdrPosPre0 (P.stackSp - 1208 + 280) (Seven sampleWdrAccs) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    resolveCpiInfos u.mem inv = some inv.infos ∧
    cpiCalleeAccSpecs u.mem inv = wdrPosSpecs ∧
    (∀ k (hk : k < 7), cpiMetaAllowsWrite u.mem inv (inv.infos[k]'(by
      rw [wire.infos, expectedCpiInfosList_length]
      exact hk)) = wdrPosWritable k) := by
  let inv := (wdrPosVL P).call.inv u
  have hUMem : ∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → u.mem x = wdrPosPre0.mem x := fun x hx => by
    have : STACK_MEM_HI.toNat ≤ sampleWdrAccs.destTok.toNat := by decide
    exact (wire.above x (by omega)).trans (hMem x hx)
  have hInfoEq : inv.infos = expectedCpiInfosList wdrPosPre0 (P.stackSp - 1208 + 280) (Seven sampleWdrAccs) :=
    wire.infos.trans (expectedCpiInfosList_congr_ge hMem fun v hv => by
      obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge v (List.mem_cons_of_mem _ hv)
      exact ⟨hGe, by omega⟩)
  have hMetaEq := wire.metas
  have hKeyEq : ∀ v ∈ Seven sampleWdrAccs, memReadPubkey u.mem (v + 8) = accKey wdrPosPre0 v := by
    intro v hv
    obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2⟩ := u64_add_ge_and_nw (off := 8) (w := 32) hGe (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    exact memReadPubkey_eq_of_ge hUMem h1 h2
  have hEq32 : ∀ v1 ∈ Seven sampleWdrAccs, ∀ v2 ∈ Seven sampleWdrAccs,
      memEq32 u.mem (v1 + 8) (v2 + 8) = (accKey wdrPosPre0 v1 == accKey wdrPosPre0 v2) :=
    fun v1 h1 v2 h2 => Bool.eq_iff_iff.mpr (by
      rw [memEq32_iff_memReadPubkey, beq_iff_eq, hKeyEq v1 h1, hKeyEq v2 h2])
  have hNd : (inv.infos.map (cpiInfoKey u.mem)).Nodup := by
    rw [hInfoEq]
    have hMap : (expectedCpiInfosList wdrPosPre0 (P.stackSp - 1208 + 280) (Seven sampleWdrAccs)).map
        (cpiInfoKey u.mem) = (Seven sampleWdrAccs).map (accKey wdrPosPre0) := by
      simp only [Seven, expectedCpiInfosList, expectedCpiInfo, List.map_cons, List.map_nil, cpiInfoKey,
        AccountView.keyPtr, ABI.accKeyOffset, hKeyEq sampleWdrAccs.dex (by simp [Seven]),
        hKeyEq sampleWdrAccs.vaultPfl (by simp [Seven]), hKeyEq sampleWdrAccs.vaultAuthPda (by simp [Seven]),
        hKeyEq sampleWdrAccs.destTok (by simp [Seven]), hKeyEq sampleWdrAccs.mint (by simp [Seven]),
        hKeyEq sampleWdrAccs.dexVault (by simp [Seven]), hKeyEq sampleWdrAccs.tokProg (by simp [Seven])]
    rw [hMap]
    decide +kernel
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    have hKeysEq : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
        inv.infos.map (cpiInfoKey u.mem) := by
      rw [hMetaEq, hInfoEq]
      rfl
    rw [hKeysEq]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNd
  have hLenI : inv.infos.length = 7 := by
    rw [hInfoEq]
    rfl
  let p0 := P.stackSp - 1208 + 280
  have hMetaAt : ∀ k (hk : k < 7),
      cpiMetaAllowsWrite u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = wdrPosWritable k ∧
      cpiMetaAllowsSign u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = (k == 2) := by
    have hLenM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length = 7 := by
      rw [hMetaEq]
      rfl
    have hPos : ∀ k (hk : k < 7) (m : CpiAccountMeta),
        (expectedCpiMetasList (wdrPosVL P).entries)[k]? = some m →
        (m.isWritable = true → cpiMetaAllowsWrite u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = true) ∧
        (m.isSigner = true → cpiMetaAllowsSign u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = true) := by
      intro k hk m hm
      obtain ⟨info, hLk, hSp⟩ := CpiInvokeAuto.resolveMeta hPriv (hMetaEq.symm ▸ hm)
      have hAt : cpiMetaInfo u.mem inv k = some (inv.infos[k]'(hLenI ▸ hk)) := by
        unfold cpiMetaInfo
        rw [List.getElem?_eq_getElem (hLenM ▸ hk)]
        exact resolveCpiInfos_getElem hRes (hLenM ▸ hk) (hLenI ▸ hk)
      have hEqI : info = inv.infos[k]'(hLenI ▸ hk) := Option.some.inj (hLk.symm.trans hAt)
      subst hEqI
      exact ⟨hSp.writeAllowed, hSp.signAllowed⟩
    have hB0 : ((0 : UInt8) != 0) = false := rfl
    have hB1 : ((1 : UInt8) != 0) = true := rfl
    have hNegW : ∀ v ∈ [sampleWdrAccs.vaultAuthPda, sampleWdrAccs.mint, sampleWdrAccs.tokProg], ∀ p : Ptr,
        cpiMetaAllowsWrite u.mem inv (expectedCpiInfo wdrPosPre0 p v) = false := by
      intro v hv p
      unfold cpiMetaAllowsWrite
      split
      · rfl
      · rw [hMetaEq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        have hV7 : v ∈ Seven sampleWdrAccs := by
          rcases hv with rfl | rfl | rfl
          all_goals simp [Seven]
        simp only [wdrPosVL, VL, vtLayout, expectedCpiMetasList, expectedCpiMeta, vtEntries, expectedCpiInfo,
          List.any_cons, List.any_nil, AccountView.keyPtr, ABI.accKeyOffset, hB0, hB1,
          Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
          hEq32 v hV7 sampleWdrAccs.dex (by simp [Seven]), hEq32 v hV7 sampleWdrAccs.vaultPfl (by simp [Seven]),
          hEq32 v hV7 sampleWdrAccs.destTok (by simp [Seven]), hEq32 v hV7 sampleWdrAccs.dexVault (by simp [Seven])]
        rcases hv with rfl | rfl | rfl
        all_goals decide +kernel
    have hNegS : ∀ v ∈ [sampleWdrAccs.dex, sampleWdrAccs.vaultPfl, sampleWdrAccs.destTok,
        sampleWdrAccs.mint, sampleWdrAccs.dexVault, sampleWdrAccs.tokProg], ∀ p : Ptr,
        cpiMetaAllowsSign u.mem inv (expectedCpiInfo wdrPosPre0 p v) = false := by
      intro v hv p
      unfold cpiMetaAllowsSign
      split
      · rfl
      · rw [hMetaEq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        have hV7 : v ∈ Seven sampleWdrAccs := by
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals simp [Seven]
        have hF : (expectedCpiMetasList (wdrPosVL P).entries).any (fun m => m.isSigner &&
              memEq32 u.mem (expectedCpiInfo wdrPosPre0 p v).keyPtr m.pubkeyPtr) = false := by
          simp only [wdrPosVL, VL, vtLayout, expectedCpiMetasList, expectedCpiMeta, vtEntries, expectedCpiInfo,
            List.any_cons, List.any_nil, AccountView.keyPtr, ABI.accKeyOffset, hB0, hB1,
            Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
            hEq32 v hV7 sampleWdrAccs.vaultAuthPda (by simp [Seven])]
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide +kernel
        rw [hF, Bool.and_false]
    have hNW : ∀ k (hk : k < 7) v p, v ∈ [sampleWdrAccs.vaultAuthPda, sampleWdrAccs.mint, sampleWdrAccs.tokProg] →
        inv.infos[k]'(hLenI ▸ hk) = expectedCpiInfo wdrPosPre0 p v →
        cpiMetaAllowsWrite u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = false :=
      fun _ _ _ _ hv hE => hE ▸ hNegW _ hv _
    have hNS : ∀ k (hk : k < 7) v p, v ∈ [sampleWdrAccs.dex, sampleWdrAccs.vaultPfl, sampleWdrAccs.destTok,
        sampleWdrAccs.mint, sampleWdrAccs.dexVault, sampleWdrAccs.tokProg] →
        inv.infos[k]'(hLenI ▸ hk) = expectedCpiInfo wdrPosPre0 p v →
        cpiMetaAllowsSign u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = false :=
      fun _ _ _ _ hv hE => hE ▸ hNegS _ hv _
    intro k hk
    refine fin7_cases
      (P := fun k => ∀ (hk : k < 7),
        cpiMetaAllowsWrite u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = wdrPosWritable k ∧
        cpiMetaAllowsSign u.mem inv (inv.infos[k]'(hLenI ▸ hk)) = (k == 2))
      (fun _ => ⟨(hPos 0 (by decide) _ rfl).1 rfl,
        hNS 0 (by decide) sampleWdrAccs.dex p0 (by simp) (by simp [hInfoEq, expectedCpiInfosList, p0])⟩)
      (fun _ => ⟨(hPos 1 (by decide) _ rfl).1 rfl,
        hNS 1 (by decide) sampleWdrAccs.vaultPfl (p0 + 56) (by simp) (by simp [hInfoEq, expectedCpiInfosList, p0])⟩)
      (fun _ => ⟨hNW 2 (by decide) sampleWdrAccs.vaultAuthPda (p0 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0]), (hPos 2 (by decide) _ rfl).2 rfl⟩)
      (fun _ => ⟨(hPos 3 (by decide) _ rfl).1 rfl,
        hNS 3 (by decide) sampleWdrAccs.destTok (p0 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0])⟩)
      (fun _ => ⟨hNW 4 (by decide) sampleWdrAccs.mint (p0 + 56 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0]),
        hNS 4 (by decide) sampleWdrAccs.mint (p0 + 56 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0])⟩)
      (fun _ => ⟨(hPos 5 (by decide) _ rfl).1 rfl,
        hNS 5 (by decide) sampleWdrAccs.dexVault (p0 + 56 + 56 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0])⟩)
      (fun _ => ⟨hNW 6 (by decide) sampleWdrAccs.tokProg (p0 + 56 + 56 + 56 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0]),
        hNS 6 (by decide) sampleWdrAccs.tokProg (p0 + 56 + 56 + 56 + 56 + 56 + 56) (by simp)
          (by simp [hInfoEq, expectedCpiInfosList, p0])⟩) k hk hk
  have hSpecs : cpiCalleeAccSpecs u.mem inv = wdrPosSpecs := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    dsimp only
    rw [cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNd]
    have hSpecOne : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (p : Ptr),
        v ∈ Seven sampleWdrAccs → inv.infos[k]'(hLenI ▸ hk) = expectedCpiInfo wdrPosPre0 p v →
        cpiCalleeAccSpec u.mem inv (expectedCpiInfo wdrPosPre0 p v) =
          { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := if (k == 2) then 1 else 0,
            isWritable := if wdrPosWritable k then 1 else 0,
            isExecutable := if (decide (v ≥ ACC_MEM_LO + 8) && wdrPosPre0.mem v == ABI.nonDupMarker &&
              v + ABI.accOwnerOffset == v + ABI.accOwnerOffset &&
              v + ABI.accLamportsOffset == v + ABI.accLamportsOffset && v.dataPtr == v.dataPtr) = true
              then (if (wdrPosPre0.mem (v + 3) == 0) = true then 0 else 1) else 0,
            key := accKey wdrPosPre0 v, owner := accOwner wdrPosPre0 v,
            lamports := wdrPosPre0.readU64 (v + ABI.accLamportsOffset),
            dataLen := wdrPosPre0.readU64 (v + ABI.accDataLenOffset) } := fun k hk v p hv hEqI => by
      obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge v (List.mem_cons_of_mem _ hv)
      have h3 : (3 : UInt64).toNat = 3 := rfl
      have h40 : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
      have h72 : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
      have hSub : v + ABI.accKeyOffset - ABI.accKeyOffset = v := by simp [ABI.accKeyOffset]
      have hM0 : u.mem v = wdrPosPre0.mem v := hUMem v hGe
      have hM3 : u.mem (v + 3) = wdrPosPre0.mem (v + 3) :=
        hUMem _ (u64_add_ge_and_nw (off := 3) (w := 0) hGe (by omega)).1
      have hK : memReadPubkey u.mem (v + ABI.accKeyOffset) = accKey wdrPosPre0 v := by
        simpa only [ABI.accKeyOffset] using hKeyEq v hv
      obtain ⟨hO1, hO2⟩ := u64_add_ge_and_nw (off := ABI.accOwnerOffset) (w := 32) hGe (by omega)
      obtain ⟨hL1, hL2⟩ := u64_add_ge_and_nw (off := ABI.accLamportsOffset) (w := 8) hGe (by omega)
      have hO : memReadPubkey u.mem (v + ABI.accOwnerOffset) = accOwner wdrPosPre0 v :=
        memReadPubkey_eq_of_ge hUMem hO1 hO2
      have hL : memReadU64 u.mem (v + ABI.accLamportsOffset) = wdrPosPre0.readU64 (v + ABI.accLamportsOffset) :=
        memReadU64_eq_of_ge hUMem hL1 hL2
      have hW1 : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo wdrPosPre0 p v) = wdrPosWritable k :=
        hEqI ▸ (hMetaAt k hk).1
      have hS1 : cpiMetaAllowsSign u.mem inv (expectedCpiInfo wdrPosPre0 p v) = (k == 2) :=
        hEqI ▸ (hMetaAt k hk).2
      unfold cpiCalleeAccSpec
      rw [hW1, hS1]
      simp only [expectedCpiInfo, AccountView.keyPtr, AccountView.ownerPtr, hSub, hM0, hM3, hK, hO, hL]
    have hE0 := hSpecOne 0 (by decide) sampleWdrAccs.dex p0 (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE1 := hSpecOne 1 (by decide) sampleWdrAccs.vaultPfl (p0 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE2 := hSpecOne 2 (by decide) sampleWdrAccs.vaultAuthPda (p0 + 56 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE3 := hSpecOne 3 (by decide) sampleWdrAccs.destTok (p0 + 56 + 56 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE4 := hSpecOne 4 (by decide) sampleWdrAccs.mint (p0 + 56 + 56 + 56 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE5 := hSpecOne 5 (by decide) sampleWdrAccs.dexVault (p0 + 56 + 56 + 56 + 56 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    have hE6 := hSpecOne 6 (by decide) sampleWdrAccs.tokProg (p0 + 56 + 56 + 56 + 56 + 56 + 56) (by simp [Seven])
      (by simp [hInfoEq, expectedCpiInfosList, p0])
    rw [hInfoEq]
    simp only [expectedCpiInfosList, List.map_cons, List.map_nil]
    rw [hE0, hE1, hE2, hE3, hE4, hE5, hE6]
    decide +kernel
  exact ⟨hUMem, hInfoEq, hNd, hRes, hSpecs, fun k hk => (hMetaAt k hk).1⟩

end Percolator.Verify.TypedVaultLpPosPnlBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpPosPnlBridge."
