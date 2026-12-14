import Percolator.Verify.TypedAuthenticCorePoolCpi
import LeanSVM.Verify.Hygiene

/-!
Slot-1 portfolio CPI geometry (`WellFormedCorePflCpi`) and header-readback helpers
for `commitCpiCalleeWritable`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolCpi

/-- Non-aliasing and no-wrap geometry around slot-1 (`vaultPfl`) for a Core collateral CPI. -/
def WellFormedCorePflCpi (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  WellFormedCorePoolCpi mem inv ∧
  ∀ mi, cpiMetaInfo mem inv 1 = some mi →
    mi.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
    (mi.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
    spansDisjoint mi.ownerPtr 32 mi.lamportsPtr 8 ∧
    spansDisjoint mi.ownerPtr 32 (mi.lamportsPtr + 8) 8 ∧
    spansDisjoint mi.ownerPtr 32 (mi.infoPtr + 16) 8 ∧
    spansDisjoint mi.ownerPtr 32 mi.dataPtr mi.dataLen ∧
    spansDisjoint (mi.lamportsPtr + 8) 8 mi.lamportsPtr 8 ∧
    spansDisjoint (mi.lamportsPtr + 8) 8 (mi.infoPtr + 16) 8 ∧
    spansDisjoint (mi.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
    ∀ info ∈ inv.infos, info ≠ mi →
      spansDisjoint info.dataPtr info.dataLen mi.ownerPtr 32 ∧
      spansDisjoint info.ownerPtr 32 mi.ownerPtr 32 ∧
      spansDisjoint info.lamportsPtr 8 mi.ownerPtr 32 ∧
      spansDisjoint (info.lamportsPtr + 8) 8 mi.ownerPtr 32 ∧
      spansDisjoint (info.infoPtr + 16) 8 mi.ownerPtr 32 ∧
      spansDisjoint info.dataPtr info.dataLen (mi.lamportsPtr + 8) 8 ∧
      spansDisjoint info.ownerPtr 32 (mi.lamportsPtr + 8) 8 ∧
      spansDisjoint info.lamportsPtr 8 (mi.lamportsPtr + 8) 8 ∧
      spansDisjoint (info.lamportsPtr + 8) 8 (mi.lamportsPtr + 8) 8 ∧
      spansDisjoint (info.infoPtr + 16) 8 (mi.lamportsPtr + 8) 8

theorem span_not_nat {a b la lb : UInt64} {k : Nat}
    (hd : spansDisjoint a la b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpanNat a la.toNat (b + UInt64.ofNat k) := fun hIn => by
  unfold spansDisjoint at hd
  unfold inSpanNat at hIn
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
  omega

theorem span_not_in8 {a b lb : UInt64} {k : Nat}
    (hd : spansDisjoint a 8 b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpan a 8 (b + UInt64.ofNat k) := fun hIn => by
  unfold spansDisjoint at hd
  unfold inSpan at hIn
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
  omega

private theorem findKeyIdx_some_of_mem {k : Pubkey} : ∀ {ks : List Pubkey}, k ∈ ks →
    ∃ j, findKeyIdx k ks = some j
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hxk : x == k
    · exact ⟨0, by simp [findKeyIdx, hxk]⟩
    · have hne : k ≠ x := fun heq => hxk (beq_iff_eq.mpr heq.symm)
      obtain ⟨j, hj⟩ := findKeyIdx_some_of_mem ((List.mem_cons.mp h).resolve_left hne)
      exact ⟨j + 1, by simp [findKeyIdx, hxk, hj]⟩

theorem resolved_ne_of_nonDup_gt {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i j : Nat} (hj : j < resolved.length) (hij : i < j)
    (hNd : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hj)).isDup = false) :
    resolved[j]'hj ≠ resolved[i]'(Nat.lt_trans hij hj) := by
  intro heq
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  simp only [hSpecOf] at hNd
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj] at hNd
  have hMem : cpiInfoKey mem (resolved[j]'hj) ∈ List.take j (resolved.map (cpiInfoKey mem)) := by
    rw [heq]
    have hi : i < (List.take j (resolved.map (cpiInfoKey mem))).length := by
      rw [List.length_take, List.length_map]
      omega
    have hEqI : (List.take j (resolved.map (cpiInfoKey mem)))[i]'hi =
        cpiInfoKey mem (resolved[i]'(Nat.lt_trans hij hj)) := by
      rw [List.getElem_take, List.getElem_map]
    rw [← hEqI]
    exact List.getElem_mem hi
  obtain ⟨idx, hIdx⟩ := findKeyIdx_some_of_mem hMem
  simp [hIdx] at hNd

theorem resolved_at_1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) (h1 : 1 < resolved.length)
    (hMi : cpiMetaInfo mem inv 1 = some mi) : resolved[1]'h1 = mi := by
  have hLen := resolveCpiInfos_length hRes
  have hML := decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat
  have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hGe := resolveCpiInfos_getElem hRes hm h1
  unfold cpiMetaInfo at hMi
  rw [List.getElem?_eq_getElem hm, Option.bind_some] at hMi
  exact Option.some.inj (hGe.symm.trans hMi)

theorem commitOne_outside {mem cur : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr x : Ptr} {info : CpiAccountInfo}
    (h1 : ¬ inSpan info.lamportsPtr 8 x) (h2 : ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (h3 : ¬ inSpanNat (info.infoPtr + 16) 8 x) (h4 : ¬ inSpanNat (info.lamportsPtr + 8) 8 x)
    (h5 : ¬ inSpanNat info.ownerPtr 32 x) :
    commitOneCpiAccount mem inv cs' slotPtr info cur x = cur x := by
  unfold commitOneCpiAccount
  split
  · rfl
  · have hS0 : ∀ f : UInt64 → UInt8,
        (if decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
          memWriteU64 f info.lamportsPtr (cs'.readU64 (slotPtr + ABI.accLamportsOffset)) else f) x = f x := by
      intro f
      split
      · rename_i hNW
        exact memWriteU64_outside f info.lamportsPtr x _ (of_decide_eq_true hNW) h1
      · rfl
    rw [hS0]
    unfold memPatchRange
    simp only [inSpanNat] at h2 h3 h4 h5
    simp only [h2, h3, h4, h5, ↓reduceIte]

private theorem commitGo_after_clean {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs' : SvmState} {x : Ptr} :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec) (cur : UInt64 → UInt8),
      (∀ k (hk : k < infos.length) (hks : k < specs.length), (specs[k]'hks).isDup = false →
        ∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs (idx + k)) (infos[k]'hk) c' x = c' x) →
      commitCpiCalleeWritableGo mem inv allSpecs cs' idx infos specs cur x = cur x
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | idx, info :: rI, spec :: rS, cur, hClean => by
    unfold commitCpiCalleeWritableGo
    have hEq : (if spec.isDup then cur else
        commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO allSpecs idx) info cur) x = cur x := by
      cases hD : spec.isDup
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hClean 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hD cur
      · rfl
    rw [commitGo_after_clean (idx + 1) rI rS _ (fun k hk hks hnd c' => by
      rw [show idx + 1 + k = idx + (k + 1) by omega]
      exact hClean (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hks) hnd c'), hEq]

theorem commit_slot1_hdr_byte {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) (hLen : 2 ≤ resolved.length)
    (hR1 : resolved[1]'(by omega) = mi)
    (hNd1 : ((cpiCalleeAccSpecs mem inv)[1]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                omega)).isDup = false)
    {x : Ptr}
    (hOther : ∀ j (hj : j < resolved.length), j ≠ 1 →
      ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                          exact hj)).isDup = false →
      ∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)
        (resolved[j]'hj) c' x = c' x)
    {v : UInt8}
    (hAt1 : ∀ c', commitOneCpiAccount mem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) mi c' x = v) :
    commitCpiCalleeWritable mem inv cs' x = v := by
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSL : (cpiCalleeAccSpecs mem inv).length = resolved.length := cpiCalleeAccSpecs_length hRes
  cases hR : resolved with
  | nil => simp [hR] at hLen
  | cons r0 rTail =>
    cases hRT : rTail with
    | nil => simp [hR, hRT] at hLen
    | cons r1 rRest =>
      cases hS : cpiCalleeAccSpecs mem inv with
      | nil => simp [hR, hRT, hS] at hSL
      | cons s0 sTail =>
        cases hST : sTail with
        | nil => simp [hR, hRT, hS, hST] at hSL
        | cons s1 sRest =>
          unfold commitCpiCalleeWritable
          rw [hRes]
          dsimp only
          rw [← hSpecOf, hR, hRT, hS, hST]
          unfold commitCpiCalleeWritableGo
          dsimp only
          unfold commitCpiCalleeWritableGo
          have hR1' : r1 = mi := by simpa [hR, hRT] using hR1
          have hNd1' : s1.isDup = false := by simpa [hS, hST] using hNd1
          rw [hR1', hNd1']
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [commitGo_after_clean (mem := mem) (inv := inv) (allSpecs := s0 :: s1 :: sRest) (cs' := cs')
            (x := x) 2 rRest sRest _ (fun k hk hks hnd c' => by
              have hLk : 2 + k < resolved.length := by
                rw [hR, hRT]
                simp only [List.length_cons]
                omega
              have hResEq : resolved[2 + k]'hLk = rRest[k]'hk := by
                simp only [hR, hRT, show 2 + k = k + 1 + 1 by omega, List.getElem_cons_succ]
              have hSpEq : (cpiCalleeAccSpecs mem inv)[2 + k]'(by rw [hSL]
                                                                  exact hLk) = sRest[k]'hks := by
                simp only [hS, hST, show 2 + k = k + 1 + 1 by omega, List.getElem_cons_succ]
              have hO := hOther (2 + k) hLk (by omega) (hSpEq.symm ▸ hnd) c'
              rw [hResEq, hS, hST] at hO
              exact hO)]
          have hAt1' := hAt1
          rw [hS, hST] at hAt1'
          exact hAt1' _

theorem memReadU64_eq_readU64_of_bytes {mem : UInt64 → UInt8} {s : SvmState} {p q : Ptr}
    (hB : ∀ k : Nat, k < 8 → mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    memReadU64 mem p = s.readU64 q := by
  have b0 : mem p = s.mem q := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hB 0 (by decide)
  have b1 : mem (p + 1) = s.mem (q + 1) := hB 1 (by decide)
  have b2 : mem (p + 2) = s.mem (q + 2) := hB 2 (by decide)
  have b3 : mem (p + 3) = s.mem (q + 3) := hB 3 (by decide)
  have b4 : mem (p + 4) = s.mem (q + 4) := hB 4 (by decide)
  have b5 : mem (p + 4 + 1) = s.mem (q + 4 + 1) := by
    rw [u64_add_assoc p 4 1, u64_add_assoc q 4 1]
    exact hB 5 (by decide)
  have b6 : mem (p + 4 + 2) = s.mem (q + 4 + 2) := by
    rw [u64_add_assoc p 4 2, u64_add_assoc q 4 2]
    exact hB 6 (by decide)
  have b7 : mem (p + 4 + 3) = s.mem (q + 4 + 3) := by
    rw [u64_add_assoc p 4 3, u64_add_assoc q 4 3]
    exact hB 7 (by decide)
  unfold memReadU64 memReadU32 SvmState.readU64 SvmState.readU32
  dsimp only
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem memReadPubkey_eq_readPubkey_of_bytes {mem : UInt64 → UInt8} {s : SvmState} {p q : Ptr}
    (hB : ∀ k : Nat, k < 32 → mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    memReadPubkey mem p = readPubkey s q := by
  have hw (j : Nat) (hj : j + 8 ≤ 32) : memReadU64 mem (p + UInt64.ofNat j) = s.readU64 (q + UInt64.ofNat j) :=
    memReadU64_eq_readU64_of_bytes (fun k hk => by
      rw [u64_add_assoc, ← UInt64.ofNat_add, u64_add_assoc, ← UInt64.ofNat_add]
      exact hB (j + k) (by omega))
  unfold memReadPubkey readPubkey
  have h0 : memReadU64 mem p = s.readU64 q := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hw 0 (by decide)
  have h8 : memReadU64 mem (p + 8) = s.readU64 (q + 8) := hw 8 (by decide)
  have h16 : memReadU64 mem (p + 16) = s.readU64 (q + 16) := hw 16 (by decide)
  have h24 : memReadU64 mem (p + 24) = s.readU64 (q + 24) := hw 24 (by decide)
  rw [h0, h8, h16, h24]

#print axioms resolved_ne_of_nonDup_gt
#print axioms resolved_at_1
#print axioms commit_slot1_hdr_byte
#print axioms memReadPubkey_eq_readPubkey_of_bytes

end Percolator.Verify.TypedVaultQueueCpiGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiGeom."
