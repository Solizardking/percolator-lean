import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw

/-! Layout, clock-step, and 7-slot table readback helpers on 10 non-dup `ValidSerializedInput` slots. -/
namespace Percolator.Verify.AbstractAuthenticModuleLayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.InsuranceModule
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractInsuranceSpecs

theorem nonDup_keys_ne {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {i j : Nat}
    (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) :
    ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).key ≠
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).key := by
  rw [(txAccSpecs_nonDup_fields c metas sg hi hNdi).1, (txAccSpecs_nonDup_fields c metas sg hj hNdj).1]
  exact txAccSpecs_nonDup_key_ne c metas sg hi hj hne hNdi hNdj

theorem step_room {s w : SvmState} {k n : Nat} (hR : StackRoom s (n + k)) (hSt : StackStep s w k) :
    StackRoom w n :=
  ⟨Nat.le_trans (Nat.le_sub_of_add_le hR.1) hSt.1, Nat.le_trans hSt.2 hR.2⟩

theorem liquidityLayout_of_ten_slots {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId : Pubkey} {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10,
      ((txAccSpecs c metas sg)[k.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le k.isLt hLen)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 0 < 10) hLen)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 1 < 10) hLen)).dataLen.toNat)
    (hSz4 : MktOff.size.toNat ≤ ((txAccSpecs c metas sg)[4]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen)).dataLen.toNat)
    {pIdx rIdx : List (Fin 10)} (hp : ∀ k ∈ pIdx, k.val ≠ 0) (hr : ∀ k ∈ rIdx, k.val ≠ 1) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    let p (k : Nat) : AccountView := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
    LiquidityLayout s (p 0) (p 1) (p 3) (p 4) (p 9) (pIdx.map fun k => p k.val) (rIdx.map fun k => p k.val) := by
  intro s p
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen
  have hC : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ABI.accDataOffset.toNat = 88 ∧
      InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat ∧ (0 : UInt64).toNat = 0 ∧
      (88 : UInt64).toNat = 88 := by decide
  have hb (k : Nat) (hk : k < 10) : ACC_MEM_LO.toNat ≤ (p k).toNat ∧
      (p k).toNat + 88 + ((txAccSpecs c metas sg)[k]'(by omega)).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat ≤
        (p k).toNat + ((txAccSpecs c metas sg)[k]'(by omega)).stride.toNat ∧
      (p k).toNat + ((txAccSpecs c metas sg)[k]'(by omega)).stride.toNat < 2 ^ 64 ∧
      (AccountView.dataPtr (p k)).toNat = (p k).toNat + 88 ∧
      s.readU64 (p k + ABI.accDataLenOffset) = ((txAccSpecs c metas sg)[k]'(by omega)).dataLen := by
    have hbk := nonDup_slot_bounds hv (by omega) (hNd ⟨k, hk⟩)
    dsimp only [p] at hbk ⊢
    have hDl := hbk.2.2.1
    rw [hDl] at hbk
    exact ⟨hbk.2.1, hbk.2.2.2.2.1, hbk.2.2.2.2.2,
      by rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), hC.2.1], hDl⟩
  have hDisj (i j : Fin 10) (wi wj : UInt64) (hne : i.val ≠ j.val)
      (hwi : wi.toNat ≤ ((txAccSpecs c metas sg)[i.val]'(by omega)).dataLen.toNat)
      (hwj : wj.toNat ≤ ((txAccSpecs c metas sg)[j.val]'(by omega)).dataLen.toNat) :
      spansDisjoint (AccountView.dataPtr (p i.val)) wi (AccountView.dataPtr (p j.val)) wj ∧
      spansDisjoint (p i.val) 88 (AccountView.dataPtr (p j.val)) wj := by
    have hi := hb i.val i.isLt
    have hj := hb j.val j.isLt
    have hd := slot_disj_other hv (Nat.lt_of_lt_of_le i.isLt hSL) (Nat.lt_of_lt_of_le j.isLt hSL) hne
    dsimp only [p] at hi hj hd ⊢
    unfold spansDisjoint
    rw [hi.2.2.2.1, hj.2.2.2.1]
    exact ⟨by omega, by omega⟩
  have hSlotDisj (k m : Nat) (hk : k < 10) (hm : m < 10) (hne : k ≠ m) {off : UInt64} {w : Nat}
      (hFit : off.toNat + w ≤ ((txAccSpecs c metas sg)[m]'(by omega)).dataLen.toNat) :
      accSlotDisjointFrom s (p k) (AccountView.dataPtr (p m) + off) w := by
    have hbk := hb k hk
    have hbm := hb m hm
    have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hk hSL) (Nat.lt_of_lt_of_le hm hSL) hne
    have hMO : (AccountView.dataPtr (p m) + off).toNat = (p m).toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hbm.2.2.2.1]
    unfold accSlotDisjointFrom
    dsimp only [p] at hbk hbm hd hMO ⊢
    rw [show MAX_PERMITTED_DATA_INCREASE = ABI.maxPermittedDataIncrease from rfl, hMO, hbk.2.2.2.2]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hKeyEq (k : Nat) (hk : k < 10) : accKey s (p k) = ((txAccSpecs c metas sg)[k]'(by omega)).key := by
    have hs := hv.slotsValid k (by omega)
    simp only [ValidAccSlot, hNd ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs.2.2.2.2.1
  have hb0 := hb 0 (by decide)
  have hb1 := hb 1 (by decide)
  have hb3 := hb 3 (by decide)
  have hb4 := hb 4 (by decide)
  have hb9 := hb 9 (by decide)
  dsimp only [p] at hb0 hb1 hb3 hb4 hb9 ⊢
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    hb4.2.2.2.2.symm ▸ (nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL) (hNd 4)).2.2.2.1,
    (hDisj 1 0 _ _ (by decide) hSz1 hSz0).1, (hDisj 1 4 _ _ (by decide) hSz1 hSz4).1,
    (hDisj 0 4 _ _ (by decide) hSz0 hSz4).1, (hDisj 9 0 0 _ (by decide) (Nat.zero_le _) hSz0).2,
    (hDisj 9 1 0 _ (by decide) (Nat.zero_le _) hSz1).2, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact hSlotDisj k.val 0 k.isLt (by decide) (hp k hk) (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [← u64_add_0 (AccountView.dataPtr (p 1))]
    exact hSlotDisj k.val 1 k.isLt (by decide) (hr k hk) (by omega)
  · rw [hKeyEq 3 (by decide), hKeyEq 4 (by decide)]
    exact nonDup_keys_ne (by omega) (by omega) (by decide) (hNd 3) (hNd 4)
theorem accs7_table_reads {v0 v1 v2 v3 v4 v5 v6 accs : UInt64} {s t : SvmState}
    (hRoom : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRun : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 v0
      storeU64 accs7 8 v1
      storeU64 accs7 16 v2
      storeU64 accs7 24 v3
      storeU64 accs7 32 v4
      storeU64 accs7 40 v5
      storeU64 accs7 48 v6
      pure accs7) s = .ok accs t) :
    StackStep s t 56 ∧ MemStackOr s t (fun _ => False) ∧ t.readU64 (accs + 0) = v0 ∧ t.readU64 (accs + 8) = v1 ∧
    t.readU64 (accs + 16) = v2 ∧ t.readU64 (accs + 24) = v3 ∧ t.readU64 (accs + 32) = v4 ∧
    t.readU64 (accs + 40) = v5 ∧ t.readU64 (accs + 48) = v6 := by
  have hC : STACK_MEM_HI.toNat < 2 ^ 64 ∧ ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 ∧
      (56 : UInt64).toNat = 56 ∧ (8 : UInt64).toNat = 8 := by decide
  simp only [stackAlloc, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hRun
  cases hRun
  simp only [hC.2.1]
  have hBase : (s.stackSp - 56).toNat = s.stackSp.toNat - 56 :=
    (UInt64.toNat_sub_of_le s.stackSp 56 (UInt64.le_iff_toNat_le.mpr (by omega))).trans (hC.2.2.1 ▸ rfl)
  have hOff (c : UInt64) (hc : c.toNat + 8 ≤ 56) : (s.stackSp - 56 + c).toNat = s.stackSp.toNat - 56 + c.toNat :=
    (u64_add_toNat_noWrap (by omega) : _).trans (hBase ▸ rfl)
  have hRd (st : SvmState) (c d v : UInt64) (hc : c.toNat + 8 ≤ 56) (hd : d.toNat + 8 ≤ 56)
      (hSep : c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) :
      (st.writeU64 (s.stackSp - 56 + d) v).readU64 (s.stackSp - 56 + c) = st.readU64 (s.stackSp - 56 + c) :=
    have _ := hOff c hc
    have _ := hOff d hd
    readU64_eq_of_memEqRange (by omega) fun y ⟨h1, h2⟩ => mem_writeU64_outside_span st _ y v (by omega) (by
      change ¬ ((s.stackSp - 56 + d).toNat ≤ y.toNat ∧ y.toNat < (s.stackSp - 56 + d).toNat + (8 : UInt64).toNat)
      omega)
  have hWOut (st : SvmState) (c v : UInt64) (hc : c.toNat + 8 ≤ 56) (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) :
      (st.writeU64 (s.stackSp - 56 + c) v).mem x = st.mem x :=
    have _ := hOff c hc
    mem_writeU64_outside_span st _ x v (by omega) (by
      change ¬ ((s.stackSp - 56 + c).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 56 + c).toNat + (8 : UInt64).toNat)
      omega)
  refine ⟨⟨Nat.le_of_eq hBase.symm, UInt64.le_iff_toNat_le.mpr (hBase ▸ Nat.sub_le _ _)⟩, fun x hx => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hGe : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl (Nat.lt_of_lt_of_le h hHi))
    repeat rw [hWOut _ _ _ (by decide) x hGe]
  all_goals repeat rw [hRd _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals exact readU64_writeU64_same' _ _ _
theorem symFrame_mem_above {s t : SvmState} (h : SymExec.SymFrame (fun _ => False) s t)
    {x : Ptr} (hx : STACK_MEM_HI.toNat ≤ x.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : t.mem x = s.mem x :=
  h.mem x fun hOr => hOr.elim (fun hLt => by omega) False.elim
theorem writeU64_out_region {s : SvmState} {base off v sz : UInt64} {x : Ptr} (hSp : SpanValid base sz)
    (hFit : off.toNat + 8 ≤ sz.toNat) (hOut : ¬ inSpan base sz x) : (s.writeU64 (base + off) v).mem x = s.mem x :=
  have ⟨h1, hNW, _⟩ := hSp.field_noWrap hFit
  mem_writeU64_outside_span s (base + off) x v hNW fun ⟨ha, hb⟩ =>
    hOut ⟨Nat.le_trans (Nat.le_add_right _ _) (h1 ▸ ha),
      Nat.lt_of_lt_of_le (show x.toNat < (base + off).toNat + 8 from hb) (h1 ▸ Nat.add_le_add_left hFit _)⟩
theorem writeU32_out_region {s : SvmState} {base off sz : UInt64} {v : UInt32} {x : Ptr} (hSp : SpanValid base sz)
    (hFit : off.toNat + 4 ≤ sz.toNat) (hOut : ¬ inSpan base sz x) : (s.writeU32 (base + off) v).mem x = s.mem x :=
  have ⟨h1, hNW, _⟩ := hSp.field_noWrap hFit
  mem_writeU32_outside s (base + off) x v hNW fun ⟨ha, hb⟩ =>
    hOut ⟨Nat.le_trans (Nat.le_add_right _ _) (h1 ▸ ha),
      Nat.lt_of_lt_of_le (show x.toNat < (base + off).toNat + 4 from hb) (h1 ▸ Nat.add_le_add_left hFit _)⟩
theorem memStackOr_readU64_outside {s t : SvmState} {W : Ptr → Prop} (h : MemStackOr s t W) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : ∀ y, inSpan p 8 y → ¬ W y) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNW fun y ⟨h1, h2⟩ =>
    h y fun hOr => hOr.elim (fun hLt => Nat.not_lt_of_le (Nat.le_trans hp h1) hLt) (hOut y ⟨h1, h2⟩)
theorem memStackOr_readPubkey_outside {s t : SvmState} {W : Ptr → Prop} (h : MemStackOr s t W) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) (hOut : ∀ y, inSpan p 32 y → ¬ W y) :
    readPubkey t p = readPubkey s p := by
  have hC : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 := by decide
  have hW (c : UInt64) (hc : c.toNat + 8 ≤ 32) : t.readU64 (p + c) = s.readU64 (p + c) :=
    have _ := u64_add_toNat_noWrap (a := p) (b := c) (by omega)
    memStackOr_readU64_outside h (by omega) (by omega) fun y hy => hOut y (by
      unfold inSpan at hy ⊢
      omega)
  unfold readPubkey
  simp only [show t.readU64 p = s.readU64 p from by simpa only [u64_add_0] using hW 0 (by decide),
    hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
theorem peekPoolKind_ro {input : Ptr} {s u : SvmState} {kind : UInt8} (h : peekPoolKind input s = .ok kind u) :
    u = s := by
  unfold peekPoolKind at h
  svm_symexec +split h
  all_goals exact hpost
theorem insClockStep {β : Type} {f : UInt64 → SolanaM β} {r : β} {s u : SvmState} (hr : 41 ≤ s.stackSp.toNat)
    (h : (InsuranceModule.getClockSlot >>= f) s = .ok r u) :
    ∃ w, StackStep s w 40 ∧ SymExec.SymFrame (fun _ => False) s w ∧ f s.slot w = .ok r u := by
  obtain ⟨v, w, hc, ht⟩ := (bind_ok_iff ..).mp h
  have hc' : LeanSVM.getClockSlot s = .ok v w := by
    unfold InsuranceModule.getClockSlot at hc
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc
  obtain ⟨w', _, fr, st, tail⟩ := AgaveAuto.step_getClockSlot hr ((bind_ok_iff ..).mpr ⟨v, w, hc', ht⟩)
  exact ⟨w', st, fr, tail⟩
theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = (if c then a >>= f else b >>= f) := by
  solve
  | by_cases hc : c
    · simp [hc]
    · simp [hc]
    all_goals solve | assumption | rfl | simp_all | omega | grind
  | assumption
  | rfl
  | trivial
  | simp_all
  | omega
  | apply insClockStep
    all_goals first | assumption | rfl | omega
  | grind

end Percolator.Verify.AbstractAuthenticModuleLayout
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleLayout."
