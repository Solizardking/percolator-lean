import Percolator.Verify.TypedOp23SettledTradeCore

/-!
Unconditional preservation of `slot` and 8-byte `stackSp` alignment (`SpMeta s t`) across
base LeanSVM primitives and Percolator loops. Used by `TypedOp23SettledDispatchOffer` to prove
`SpMeta` for reducing-close `tradeCore` / `tradeNettedCore` / `dispatchOfferCore`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledSpMeta

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels

/-- Preservation of clock slot and 8-byte stack alignment across an SVM execution step. -/
def SpMeta (s t : SvmState) : Prop :=
  t.slot = s.slot ∧ t.stackSp.toNat % 8 = s.stackSp.toNat % 8

theorem SpMeta.refl (s : SvmState) : SpMeta s s := ⟨rfl, rfl⟩

theorem SpMeta.trans {s u t : SvmState} (a : SpMeta s u) (b : SpMeta u t) : SpMeta s t :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- Unconditional `SpMeta` preservation for a `SolanaM` computation. -/
structure PresSpMeta {α : Type} (m : SolanaM α) : Prop where
  ok : ∀ s r t, m s = .ok r t → SpMeta s t

theorem PresSpMeta.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PresSpMeta m) (hf : ∀ r, PresSpMeta (f r)) : PresSpMeta (m >>= f) :=
  ⟨fun s r t h => by
    obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    exact (hm.ok s a u h1).trans ((hf a).ok u r t h2)⟩

theorem PresSpMeta.pure {α : Type} (a : α) : PresSpMeta (Pure.pure a) :=
  ⟨fun s r t h => by
    obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp h
    exact hEq ▸ .refl s⟩

theorem PresSpMeta.solPure {α : Type} (a : α) : PresSpMeta (SolanaM.pure a) := PresSpMeta.pure a

theorem PresSpMeta.fail {α : Type} (e : UInt64) : PresSpMeta (SolanaM.fail (α := α) e) :=
  ⟨fun _ _ _ h => by cases h⟩

theorem PresSpMeta.req (c : Bool) (e : UInt64) : PresSpMeta (SolanaM.require c e) :=
  ⟨fun s r t h => by
    obtain ⟨_, hEq⟩ := (require_ok_iff ..).mp h
    exact hEq ▸ .refl s⟩

theorem PresSpMeta.ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : c → PresSpMeta a) (hb : ¬c → PresSpMeta b) : PresSpMeta (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact ha hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact hb hc

theorem u64_sub_mod8 (a k : UInt64) (hk : k.toNat % 8 = 0) :
    (a - k).toNat % 8 = a.toNat % 8 := by
  have h8 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  have ha := a.toNat_lt
  have hkl := k.toNat_lt
  rw [UInt64.toNat_sub, Nat.mod_mod_of_dvd _ h8]
  omega

private theorem aligned_mod8 (x : UInt64) : ((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)).toNat % 8 = 0 := by
  have h : (x &&& 0xFFFFFFFFFFFFFFF8 : UInt64) &&& 7 = 0 := by
    rw [UInt64.and_assoc]
    change x &&& 0 = 0
    exact UInt64.and_zero
  have hMod : ((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)).toNat % 8 =
      (((x &&& 0xFFFFFFFFFFFFFFF8 : UInt64)) &&& 7).toNat := by
    rw [UInt64.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 3).symm
  rw [hMod, h]
  rfl

theorem spMeta_rawStackAlloc (n : UInt64) : PresSpMeta (rawStackAlloc n) :=
  ⟨fun s r t h => by
    unfold rawStackAlloc at h
    cases h
    exact ⟨rfl, u64_sub_mod8 s.stackSp _ (aligned_mod8 (n + 7))⟩⟩

theorem spMeta_stackAlloc (n : UInt64) : PresSpMeta (stackAlloc n) := spMeta_rawStackAlloc n

theorem spMeta_mulDiv64 (a b d : UInt64) : PresSpMeta (Math.mulDiv64 a b d) :=
  ⟨fun s r t h => by
    rcases mulDiv64_state_eq a b d r s t h with hEq | hEq
    · exact hEq ▸ .refl s
    · rw [hEq]
      exact ⟨rfl, u64_sub_mod8 s.stackSp 8 rfl⟩⟩

theorem spMeta_checkedAdd64 (a b : UInt64) : PresSpMeta (checkedAdd64 a b) := by
  unfold checkedAdd64
  exact .bind (.req ..) fun _ => .pure _

theorem spMeta_checkedSub64 (a b : UInt64) (e : UInt64 := Err.arithmeticOverflow) :
    PresSpMeta (checkedSub64 a b e) := by
  unfold checkedSub64
  exact .bind (.req ..) fun _ => .pure _

theorem spMeta_mulDiv64Ceil (a b d : UInt64) : PresSpMeta (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil
  exact .bind (.req ..) fun _ => .ite (fun _ => .pure _) fun _ =>
    .bind (spMeta_mulDiv64 ..) fun _ =>
      .ite (fun _ => .ite (fun _ => .pure _) (fun _ => spMeta_checkedAdd64 ..))
        (fun _ => .ite (fun _ => .pure _) (fun _ => spMeta_checkedAdd64 ..))

theorem spMeta_mulDiv64Sat (a b d : UInt64) : PresSpMeta (mulDiv64Sat a b d) := by
  unfold mulDiv64Sat
  exact .ite (fun _ => .pure _) fun _ => spMeta_mulDiv64 ..

theorem spMeta_mulDiv64CeilSat (a b d : UInt64) : PresSpMeta (mulDiv64CeilSat a b d) := by
  unfold mulDiv64CeilSat
  exact .ite (fun _ => .pure _) fun _ =>
    .bind (spMeta_mulDiv64 ..) fun _ => .ite (fun _ => .pure _) fun _ =>
      .ite (fun _ => .ite (fun _ => .pure _) (fun _ => .pure _))
        (fun _ => .ite (fun _ => .pure _) (fun _ => .pure _))

theorem spMeta_rawLoadU8 (p : Ptr) : PresSpMeta (rawLoadU8 p) :=
  ⟨fun s r t h => by
    cases h
    exact .refl s⟩

theorem spMeta_rawLoadU64 (p : Ptr) : PresSpMeta (rawLoadU64 p) :=
  ⟨fun s r t h => by
    cases h
    exact .refl s⟩

theorem spMeta_loadU8 (p o : UInt64) : PresSpMeta (loadU8 p o) := spMeta_rawLoadU8 _
theorem spMeta_loadU16 (p o : UInt64) : PresSpMeta (loadU16 p o) :=
  ⟨fun s _ _ h => by
    cases h
    exact .refl s⟩
theorem spMeta_loadU32 (p o : UInt64) : PresSpMeta (loadU32 p o) :=
  ⟨fun s _ _ h => by
    cases h
    exact .refl s⟩
theorem spMeta_loadU64 (p o : UInt64) : PresSpMeta (loadU64 p o) := spMeta_rawLoadU64 _

theorem spMeta_storeU8 (p o : UInt64) (v : UInt8) : PresSpMeta (storeU8 p o v) :=
  ⟨fun s r t h => by
    cases h
    exact .refl s⟩

theorem spMeta_storeU64 (p o v : UInt64) : PresSpMeta (storeU64 p o v) :=
  ⟨fun s r t h => by
    cases h
    exact .refl s⟩

theorem spMeta_sysGetClock (p : Ptr) : PresSpMeta (sysGetClock p) :=
  ⟨fun s r t h => by
    unfold sysGetClock at h
    split at h
    · cases h
      exact .refl s
    · split at h
      · cases h
      · cases h
        exact .refl s⟩

theorem spMeta_pubkeyEq (a b : Ptr) : PresSpMeta (pubkeyEq a b) := by
  unfold pubkeyEq
  exact .bind (spMeta_rawLoadU64 ..) fun _ => .bind (spMeta_rawLoadU64 ..) fun _ =>
    .ite (fun _ => .pure _) (fun _ => .bind (spMeta_rawLoadU64 ..) fun _ =>
    .bind (spMeta_rawLoadU64 ..) fun _ => .ite (fun _ => .pure _) (fun _ =>
    .bind (spMeta_rawLoadU64 ..) fun _ => .bind (spMeta_rawLoadU64 ..) fun _ =>
    .ite (fun _ => .pure _) (fun _ => .bind (spMeta_rawLoadU64 ..) fun _ =>
    .bind (spMeta_rawLoadU64 ..) fun _ => .pure _)))

theorem spMeta_nextCursor (cur : AccountView) : PresSpMeta (AccountView.nextCursor cur) := by
  unfold AccountView.nextCursor
  exact .bind (spMeta_rawLoadU8 ..) fun _ =>
    .ite (fun _ => .bind (spMeta_rawLoadU64 ..) fun _ => .pure _) (fun _ => .pure _)

theorem spMeta_zeroWordsLoop (base off nWords : UInt64) :
    PresSpMeta (zeroWordsLoop base off nWords) := by
  induction hn : nWords.toNat generalizing off nWords with
  | zero =>
    unfold zeroWordsLoop
    exact .ite (fun _ => .pure _) (fun h => by
      exfalso
      have h0 : nWords = 0 := UInt64.toNat_inj.mp hn
      exact h (by simp [h0]))
  | succ k ih =>
    unfold zeroWordsLoop
    refine .ite (fun _ => .pure _) (fun _ => .bind (spMeta_storeU64 ..) fun _ => ih (off + 8) (nWords - 1) ?_)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub := UInt64.toNat_sub_of_le nWords 1 (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

theorem spMeta_findLegLoop (p mid idx : UInt64) : PresSpMeta (findLegLoop p mid idx) := by
  induction hn : (MAX_LEGS - idx).toNat generalizing idx with
  | zero =>
    unfold findLegLoop
    exact .ite (fun _ => .pure _) (fun h => by
      exfalso
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
      have hsub := UInt64.toNat_sub_of_le MAX_LEGS idx (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      omega)
  | succ k ih =>
    unfold findLegLoop
    refine .ite (fun _ => .pure _) (fun h => .bind (spMeta_loadU8 ..) fun _ =>
      .ite (fun _ => .bind (spMeta_loadU64 ..) fun _ => .ite (fun _ => .pure _) (fun _ => ih (idx + 1) ?_))
        (fun _ => ih (idx + 1) ?_))
    all_goals
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hs1 := UInt64.toNat_sub_of_le MAX_LEGS idx (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      have hs2 := UInt64.toNat_sub_of_le MAX_LEGS (idx + 1) (UInt64.le_iff_toNat_le.mpr (by omega))
      omega

theorem spMeta_findMktInArrLoop (mktArr lpKey i count : UInt64) :
    PresSpMeta (findMktInArrLoop mktArr lpKey i count) := by
  induction hn : (count.toNat - i.toNat) generalizing i with
  | zero =>
    unfold findMktInArrLoop
    exact .ite (fun h => by
      exfalso
      have := UInt64.lt_iff_toNat_lt.mp h
      omega) (fun _ => .pure _)
  | succ k ih =>
    unfold findMktInArrLoop
    refine .ite (fun h => .bind (spMeta_loadU64 ..) fun _ =>
      .bind (spMeta_pubkeyEq ..) fun _ => .ite (fun _ => .pure _) (fun _ => ih (i + 1) ?_)) (fun _ => .pure _)
    have hlt := UInt64.lt_iff_toNat_lt.mp h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by
      have := count.toNat_lt
      omega)
    omega

theorem spMeta_findMktInTrailLoop (cur lpKey rem : UInt64) :
    PresSpMeta (findMktInTrailLoop cur lpKey rem) := by
  induction hn : rem.toNat generalizing cur rem with
  | zero =>
    unfold findMktInTrailLoop
    exact .ite (fun h => by
      exfalso
      have := UInt64.lt_iff_toNat_lt.mp h
      omega) (fun _ => .pure _)
  | succ k ih =>
    unfold findMktInTrailLoop
    refine .ite (fun h => .bind (spMeta_rawLoadU8 ..) fun _ =>
      .ite (fun _ => .bind (spMeta_pubkeyEq ..) fun _ =>
        .ite (fun _ => .pure _) (fun _ => .bind (spMeta_nextCursor ..) fun nxt => ih nxt (rem - 1) ?_))
        (fun _ => .bind (spMeta_nextCursor ..) fun nxt => ih nxt (rem - 1) ?_)) (fun _ => .pure _)
    all_goals
      have hpos := UInt64.lt_iff_toNat_lt.mp h
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hsub := UInt64.toNat_sub_of_le rem 1 (UInt64.le_iff_toNat_le.mpr (by omega))
      omega

theorem spMeta_getClockSlot : PresSpMeta Core.Kernels.getClockSlot := by
  unfold Core.Kernels.getClockSlot
  exact .bind (spMeta_stackAlloc _) fun _ =>
    .bind (spMeta_sysGetClock _) fun _ => .bind (.req ..) fun _ => spMeta_loadU64 _ _

theorem spMeta_effQtyCeil (a b c : UInt64) : PresSpMeta (effQtyCeil a b c) := by
  unfold effQtyCeil
  exact .ite (fun _ => .pure _) (fun _ => .ite (fun _ => .pure _) (fun _ => spMeta_mulDiv64Ceil ..))

theorem spMeta_computeMarginReq (a b c : UInt64) : PresSpMeta (computeMarginReq a b c) := by
  unfold computeMarginReq
  exact .ite (fun _ => .pure _) (fun _ => .bind (spMeta_mulDiv64Ceil ..) fun _ => spMeta_mulDiv64Ceil ..)

theorem spMeta_computeMarginWithAdlFloor (a b c d e f : UInt64) :
    PresSpMeta (computeMarginWithAdlFloor a b c d e f) := by
  unfold computeMarginWithAdlFloor
  exact .ite (fun _ => .pure _) (fun _ => .bind (spMeta_computeMarginReq ..) fun _ =>
    .bind (spMeta_checkedAdd64 ..) fun _ => .pure _)

theorem spMeta_freeLegIfEmpty (p slot : UInt64) : PresSpMeta (freeLegIfEmpty p slot) := by
  unfold freeLegIfEmpty
  exact .bind (spMeta_loadU8 ..) fun _ => .ite (fun _ =>
    .bind (spMeta_loadU8 ..) fun _ => .bind (spMeta_loadU64 ..) fun _ =>
    .bind (spMeta_loadU64 ..) fun _ => .bind (spMeta_loadU64 ..) fun _ =>
    .ite (fun _ => spMeta_zeroWordsLoop ..) (fun _ => .pure _)) (fun _ => .pure _)

theorem spMeta_addU64At (p o v : UInt64) : PresSpMeta (addU64At p o v) := by
  unfold addU64At
  exact .bind (spMeta_loadU64 ..) fun _ => .bind (spMeta_checkedAdd64 ..) fun _ =>
    .bind (spMeta_storeU64 ..) fun _ => .pure _
theorem spMeta_subU64At (p o v e : UInt64) : PresSpMeta (subU64At p o v e) := by
  unfold subU64At
  exact .bind (spMeta_loadU64 ..) fun _ => .bind (spMeta_checkedSub64 _ _ e) fun _ =>
    .bind (spMeta_storeU64 ..) fun _ => .pure _
theorem spMeta_requireKeyEq (a b err : UInt64) : PresSpMeta (requireKeyEq a b err) := by
  unfold requireKeyEq
  exact .bind (spMeta_pubkeyEq ..) fun _ => .req ..
theorem spMeta_legCloseCap (a b c : UInt64) : PresSpMeta (legCloseCap a b c) := by
  unfold legCloseCap
  exact .ite (fun _ => .pure _) fun _ => .ite (fun _ => .pure _) fun _ => spMeta_mulDiv64 ..

end Percolator.Verify.TypedOp23SettledSpMeta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledSpMeta."
