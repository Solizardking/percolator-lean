import Percolator.Verify.TypedVaultQueueCpiTakeoverAuth
import Percolator.Verify.TypedVaultQueueCpiTakeoverLens
import Percolator.Verify.TypedVaultQueueCpiTransfer
import LeanSVM.Verify.Hygiene

/-!
Slot-binding and geometry lemmas (`expectedCpiInfos_bind`, `expectedCpiInfos_inj_of_nodup`,
`takeover_slot7_geom`) for Op 4 (`handleVaultTakeoverLiquidate`) CPI wire proofs.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverWire

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedVaultQueueCpiBind
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

theorem expectedCpiInfos_bind {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
      · change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
        rw [u64_add_toNat_noWrap (by change p.toNat + 16 < 2 ^ 64
                                     omega)]
        change p.toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
        omega
      · simpa only [expectedCpiInfo, OriginalSlotLayout.lamportsPtr, u64_add_assoc,
          show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using lengths i
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      exact ih (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail

theorem expectedCpiInfos_inj_of_nodup {ι : Type} [DecidableEq ι]
    {L : OriginalSlotLayout ι} {s : SvmState} {p : Ptr} {views : List AccountView}
    (hNd : views.Nodup) (hSlots : ∀ v ∈ views, ∃ i, v = L.slotPtr i) :
    ∀ a ∈ expectedCpiInfosList s p views, ∀ b ∈ expectedCpiInfosList s p views, ∀ i,
      L.Binds a i → L.Binds b i → a = b := by
  induction views generalizing p with
  | nil =>
    intro _ ha
    simp [expectedCpiInfosList] at ha
  | cons v rest ih =>
    intro a ha b hb i hBa hBb
    have ⟨hNotIn, hNdR⟩ := List.nodup_cons.mp hNd
    have hSlotsR : ∀ w ∈ rest, ∃ j, w = L.slotPtr j := fun w hw => hSlots w (List.mem_cons_of_mem v hw)
    have hMemD : ∀ info ∈ expectedCpiInfosList s (p + 56) rest, ∃ w ∈ rest, info.dataPtr = w.dataPtr := by
      clear ih ha hb hBa hBb hNd hSlots hNotIn hNdR hSlotsR
      intro info hIn
      generalize hp : p + 56 = q at hIn
      clear hp
      induction rest generalizing q with
      | nil => simp [expectedCpiInfosList] at hIn
      | cons w ws ihw =>
        rcases List.mem_cons.mp hIn with rfl | ht
        · exact ⟨w, List.mem_cons_self, rfl⟩
        · obtain ⟨u, hu, he⟩ := ihw (q + 56) ht
          exact ⟨u, List.mem_cons_of_mem w hu, he⟩
    have hDInj : ∀ x y : ι, L.dataPtr x = L.dataPtr y → x = y := fun x y hEq => by
      by_cases h : x = y
      · exact h
      · have hd := L.disjoint x y h
        have h1 := L.dataPtr_toNat x
        have h2 := L.dataPtr_toNat y
        have hEqN := congrArg UInt64.toNat hEq
        have hFx := L.fits x
        omega
    rcases List.mem_cons.mp ha with rfl | haR
    · rcases List.mem_cons.mp hb with rfl | hbR
      · rfl
      · exfalso
        obtain ⟨iv, rfl⟩ := hSlots v List.mem_cons_self
        obtain ⟨w, hw, hwd⟩ := hMemD b hbR
        obtain ⟨iw, rfl⟩ := hSlotsR w hw
        have h1 : iv = i := hDInj iv i hBa.2.2.2.1
        have h2 : iw = i := hDInj iw i (hwd.symm.trans hBb.2.2.2.1)
        exact hNotIn (h1.trans h2.symm ▸ hw)
    · rcases List.mem_cons.mp hb with rfl | hbR
      · exfalso
        obtain ⟨iv, rfl⟩ := hSlots v List.mem_cons_self
        obtain ⟨w, hw, hwd⟩ := hMemD a haR
        obtain ⟨iw, rfl⟩ := hSlotsR w hw
        have h1 : iv = i := hDInj iv i hBb.2.2.2.1
        have h2 : iw = i := hDInj iw i (hwd.symm.trans hBa.2.2.2.1)
        exact hNotIn (h1.trans h2.symm ▸ hw)
      · exact ih hNdR hSlotsR a haR b hbR i hBa hBb

theorem takeover_slot7_geom {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {mi : CpiAccountInfo} {i9 : ι}
    (hBindAll : ∀ info ∈ inv.infos, ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k)
    (hInj : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, ∀ k, L.Binds a k → L.Binds b k → a = b)
    (hMiMem : mi ∈ inv.infos) (hMiBind : L.Binds mi i9) (hMiLen : mi.dataLen = PflOff.size) :
    TakeoverSlot7Geom mem inv mi := by
  have hMiBind' := hMiBind
  obtain ⟨_, hOwn, hLam, hData, hInfEnd⟩ := hMiBind
  have hF9 := L.fits i9
  have hL9 := L.lamportsPtr_toNat i9
  have hO9 := L.ownerPtr_toNat i9
  have hD9 := L.dataPtr_toNat i9
  have hA9 := L.above i9
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMiLe : mi.dataLen.toNat ≤ L.origLen i9 := by
    obtain ⟨k, hBk, hLe⟩ := hBindAll mi hMiMem
    have hEq : k = i9 := by
      by_cases h : k = i9
      · exact h
      · have hd := L.disjoint k i9 h
        have hDk := L.dataPtr_toNat k
        have hEqN := congrArg UInt64.toNat (hBk.2.2.2.1.symm.trans hData)
        have hFk := L.fits k
        omega
    exact hEq ▸ hLe
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hL8 : (mi.lamportsPtr + 8).toNat = (L.slotPtr i9).toNat + 80 := by
    rw [hLam, u64_add_toNat_noWrap (by omega), h8]
    omega
  refine ⟨hMiLen, by rw [hData]
                     omega, by rw [hOwn]
                               omega, by omega,
    by rw [hLam, hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn, hLam]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inr (by omega),
    by rw [hOwn, hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hLam]
       unfold spansDisjoint
       rw [hLam] at hL8
       exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    fun info hIn hNe => ?_⟩
  obtain ⟨k, hBk, hLe⟩ := hBindAll info hIn
  have hNeK : k ≠ i9 := fun hEq => hNe (hInj info hIn mi hMiMem i9 (hEq ▸ hBk) hMiBind')
  obtain ⟨_, hKOwn, hKLam, hKData, hKInfEnd⟩ := hBk
  have hDisj := L.disjoint k i9 hNeK
  have hFk := L.fits k
  have hLk := L.lamportsPtr_toNat k
  have hOk := L.ownerPtr_toNat k
  have hDk := L.dataPtr_toNat k
  have hKL8 : (info.lamportsPtr + 8).toNat = (L.slotPtr k).toNat + 80 := by
    rw [hKLam, u64_add_toNat_noWrap (by omega), h8]
    omega
  refine ⟨by rw [hKData, hData]
             unfold spansDisjoint
             rcases hDisj with h | h
             · exact Or.inl (by omega)
             · exact Or.inr (by omega),
    by rw [hKOwn, hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam, hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hKData, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKOwn, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hKData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by unfold spansDisjoint
       exact Or.inl (by omega)⟩

theorem expectedCpiInfos_mem_dataPtr {s : SvmState} {p : Ptr} {views : List AccountView}
    {info : CpiAccountInfo} (h : info ∈ expectedCpiInfosList s p views) :
    ∃ v ∈ views, info.dataPtr = v.dataPtr := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList] at h
  | cons v rest ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨v, List.mem_cons_self, rfl⟩
    · obtain ⟨w, hw, he⟩ := ih ht
      exact ⟨w, List.mem_cons_of_mem v hw, he⟩

theorem layout_dataPtr_inj {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι} {i j : ι}
    (h : L.dataPtr i = L.dataPtr j) : i = j := by
  by_cases hEq : i = j
  · exact hEq
  · have hd := L.disjoint i j hEq
    have h1 := L.dataPtr_toNat i
    have h2 := L.dataPtr_toNat j
    have hEqN := congrArg UInt64.toNat h
    have hFi := L.fits i
    omega

theorem sysInvokeSignedC_meta {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u t : SvmState}
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 t) :
    t.cpiHandler = u.cpiHandler ∧ t.callerSlotPrivileges = u.callerSlotPrivileges := by
  unfold sysInvokeSignedC at hRun
  dsimp only at hRun
  split at hRun
  · cases hRun
  · split at hRun
    · cases hRun
    · split at hRun
      · cases hRun
      · split at hRun
        · cases hRun
        · split at hRun
          · cases hRun
          · split at hRun
            · cases hRun
            · split at hRun
              · cases hRun
              · cases hRun
                exact ⟨rfl, rfl⟩

end Percolator.Verify.TypedVaultQueueCpiTakeoverWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverWire."
