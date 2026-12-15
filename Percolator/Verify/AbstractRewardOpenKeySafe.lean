import Percolator.Verify.AbstractRewardOpenOpHelpers

/-!
`KeySafe` state invariant tracking that `cpiHandler`, `linkedCalleeProgs`, stack headroom, and
the 32 key bytes of `tokProg` are preserved across pre-CPI checks and state updates in Ops 2/3/4.
-/
namespace Percolator.Verify.AbstractRewardOpenKeySafe

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.SymExec LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.TypedRewardDbFrame Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenCpiEq Percolator.Verify.AbstractRewardOpenOpHelpers

def KeySafe (s0 s : SvmState) (tok : AccountView) (minSp : Nat) : Prop :=
  s.cpiHandler = defaultCpiHandler ∧ s.linkedCalleeProgs = [] ∧
  minSp ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
  ∀ x : UInt64, inSpan tok.keyPtr 32 x → s.mem x = s0.mem x

theorem keySafe_init (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (tok : AccountView) {minSp : Nat} (hMin : minSp ≤ STACK_MEM_HI.toNat) :
    KeySafe (t.serialize L c) (t.serialize L c) tok minSp :=
  ⟨rfl, rfl, hMin, Nat.le_refl _, fun _ _ => rfl⟩

theorem keySafe_mono {s0 s : SvmState} {tok : AccountView} {m1 m2 : Nat}
    (h : KeySafe s0 s tok m1) (hle : m2 ≤ m1) : KeySafe s0 s tok m2 :=
  ⟨h.1, h.2.1, Nat.le_trans hle h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem keySafe_accKey {s0 s : SvmState} {tok : AccountView} {minSp : Nat}
    (hTokNW : tok.toNat + 88 < 2 ^ 64) (h : KeySafe s0 s tok minSp) :
    accKey s tok = accKey s0 tok := by
  have hK := keyPtr_toNat_of_lt (a := tok) (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => h.2.2.2.2 x hx

theorem keySafe_getSlot {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat} {v : UInt64}
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (h : KeySafe s0 s tok (minSp + 41)) (hOk : getSlot s = .ok v s') :
    KeySafe s0 s' tok minSp := by
  obtain ⟨hD0, hN0, hLo, hHi, hMem0⟩ := h
  obtain ⟨_, hSt, hMem⟩ := getSlot_props ⟨by omega, hHi⟩ hOk
  obtain ⟨hD, hN⟩ := swapCpiFree_getSlot.preserves_cfg hOk
  have hK := keyPtr_toNat_of_lt (a := tok) (by omega)
  have hSpLo' : minSp ≤ s'.stackSp.toNat := by
    have := hSt.1
    omega
  refine ⟨hD.trans hD0, hN.trans hN0, hSpLo', Nat.le_trans hSt.2 hHi, fun x hx => ?_⟩
  have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSpan at hx
    omega
  exact (hMem x hLoX).trans (hMem0 x hx)

theorem keySafe_mulDiv64 {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat} {a b d q : UInt64}
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (h : KeySafe s0 s tok (minSp + 8)) (hOk : Math.mulDiv64 a b d s = .ok q s') :
    KeySafe s0 s' tok minSp := by
  obtain ⟨hD0, hN0, hLo, hHi, hMem0⟩ := h
  obtain ⟨hD, hN⟩ := (SwapCpiFree.mulDiv64 a b d).preserves_cfg hOk
  have hK := keyPtr_toNat_of_lt (a := tok) (by omega)
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' hOk with rfl | hEq
  · exact ⟨hD0, hN0, by omega, hHi, hMem0⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by omega))
    have hSp' : s'.stackSp = s.stackSp - 8 := by
      rw [hEq]
      rfl
    refine ⟨hD.trans hD0, hN.trans hN0,
      by
        rw [hSp', hSub]
        omega,
      by
        rw [hSp', hSub]
        omega,
      fun x hx => ?_⟩
    rw [hEq]
    have hOut : ¬ inSpan (s.stackSp - 8) 8 x := fun hin => by
      unfold inSpan at hx hin
      omega
    exact (mem_writeU64_outside_span _ _ x q (by omega) hOut).trans (hMem0 x hx)

theorem keySafe_storeU32 {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat}
    {p o : Ptr} {v : UInt32} (hNW : (p + o).toNat + 4 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan tok.keyPtr 32 x → ¬ inSpan (p + o) 4 x)
    (h : KeySafe s0 s tok minSp) (hOk : storeU32 p o v s = .ok () s') :
    KeySafe s0 s' tok minSp := by
  have hs' := storeU32_ok_elim hOk
  subst hs'
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx =>
    (mem_writeU32_outside s (p + o) x v hNW (hDisj x hx)).trans (h.2.2.2.2 x hx)⟩

theorem keySafe_storeU64 {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat}
    {p o v : UInt64} (hNW : (p + o).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan tok.keyPtr 32 x → ¬ inSpan (p + o) 8 x)
    (h : KeySafe s0 s tok minSp) (hOk : storeU64 p o v s = .ok () s') :
    KeySafe s0 s' tok minSp := by
  have hs' := storeU64_ok_elim hOk
  subst hs'
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx =>
    (mem_writeU64_outside_span s (p + o) x v hNW (hDisj x hx)).trans (h.2.2.2.2 x hx)⟩

theorem keySafe_setLamports {s0 s s' : SvmState} {tok acc : AccountView} {minSp : Nat} {v : UInt64}
    (hNW : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan tok.keyPtr 32 x → ¬ inSpan (acc + ABI.accLamportsOffset) 8 x)
    (h : KeySafe s0 s tok minSp) (hOk : AccountView.setLamports acc v s = .ok () s') :
    KeySafe s0 s' tok minSp := by
  unfold AccountView.setLamports rawStoreU64 at hOk
  cases hOk
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx =>
    (mem_writeU64_outside_span s (acc + ABI.accLamportsOffset) x v hNW (hDisj x hx)).trans (h.2.2.2.2 x hx)⟩

theorem keySafe_pubkeyCopy {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat} {dst src : Ptr}
    (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan tok.keyPtr 32 x → ¬ inSpanNat dst 32 x)
    (h : KeySafe s0 s tok minSp) (hOk : pubkeyCopy dst src s = .ok () s') :
    KeySafe s0 s' tok minSp := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at hOk
  simp only [Bind.bind, SolanaM.bind] at hOk
  cases hOk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub (c : UInt64) (hc : c.toNat ≤ 24) :
      (dst + c).toNat + 8 ≤ 2 ^ 64 ∧ ∀ x, inSpan tok.keyPtr 32 x → ¬ inSpan (dst + c) 8 x := by
    have hA : (dst + c).toNat = dst.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    refine ⟨by omega, fun x hx hin => hDisj x hx ?_⟩
    unfold inSpan at hin
    exact ⟨by omega, by omega⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ?_⟩
  rw [mem_writeU64_outside_span _ _ _ _ (hSub 24 (by decide)).1 ((hSub 24 (by decide)).2 x hx)]
  rw [mem_writeU64_outside_span _ _ _ _ (hSub 16 (by decide)).1 ((hSub 16 (by decide)).2 x hx)]
  rw [mem_writeU64_outside_span _ _ _ _ (hSub 8 (by decide)).1 ((hSub 8 (by decide)).2 x hx)]
  have h0 := hSub 0 (by decide)
  rw [u64_add_0] at h0
  rw [mem_writeU64_outside_span _ _ _ _ h0.1 (h0.2 x hx)]
  exact h.2.2.2.2 x hx

theorem keySafe_zeroWords {s0 s s' : SvmState} {tok : AccountView} {minSp : Nat}
    {p o n : UInt64} (hNW : p.toNat + o.toNat + 8 * n.toNat < 2 ^ 64)
    (hDisj : ∀ x, inSpan tok.keyPtr 32 x →
      ¬ (p.toNat + o.toNat ≤ x.toNat ∧ x.toNat < p.toNat + o.toNat + 8 * n.toNat))
    (h : KeySafe s0 s tok minSp) (hOk : zeroWords p o n s = .ok () s') :
    KeySafe s0 s' tok minSp := by
  have hInd : ∀ (k : Nat) (o0 n0 : UInt64) (st st' : SvmState), n0.toNat = k →
      p.toNat + o0.toNat + 8 * k < 2 ^ 64 →
      (∀ x, inSpan tok.keyPtr 32 x →
        ¬ (p.toNat + o0.toNat ≤ x.toNat ∧ x.toNat < p.toNat + o0.toNat + 8 * k)) →
      KeySafe s0 st tok minSp → zeroWords p o0 n0 st = .ok () st' → KeySafe s0 st' tok minSp := by
    intro k
    induction k with
    | zero =>
      intro o0 n0 st st' hk _ _ hK hZ
      have h0 : n0 = 0 := UInt64.toNat_inj.mp hk
      subst h0
      unfold zeroWords at hZ
      cases hZ
      exact hK
    | succ k' ih =>
      intro o0 n0 st st' hk hB hD hK hZ
      have hNe : (n0 == 0) = false := beq_false_of_ne fun h0 => by
        subst h0
        cases hk
      unfold zeroWords at hZ
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte] at hZ
      rcases (bind_ok_iff _ _ _ _ _).mp hZ with ⟨_, st1, hW, hRest⟩
      have hPO : (p + o0).toNat = p.toNat + o0.toNat := u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hK1 : KeySafe s0 st1 tok minSp := keySafe_storeU64 (by omega) (fun x hx hin => hD x hx (by
        unfold inSpan at hin
        omega)) hK hW
      have hO8 : (o0 + 8).toNat = o0.toNat + 8 := u64_add_toNat_noWrap (by omega)
      have hSub : (n0 - 1).toNat = k' := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact ih (o0 + 8) (n0 - 1) st1 st' hSub (by omega) (fun x hx hin => hD x hx (by omega)) hK1 hRest
  exact hInd n.toNat o n s s' rfl hNW hDisj h hOk

theorem keySafe_dataU64 {s0 s s' : SvmState} {acc tok : AccountView} {sz : Nat}
    {o v : UInt64} (hNW : acc.toNat + 88 + sz < 2 ^ 64) (hFit : o.toNat + 8 ≤ sz)
    (hDisj : acc.toNat + 88 + sz ≤ tok.keyPtr.toNat ∨ tok.keyPtr.toNat + 32 ≤ acc.toNat)
    (h : KeySafe s0 s tok 448) (hOk : storeU64 acc.dataPtr o v s = .ok () s') :
    KeySafe s0 s' tok 448 := by
  have hD : acc.dataPtr.toNat = acc.toNat + 88 := add_nat_of 88 (by omega)
  have hPO : (acc.dataPtr + o).toNat = acc.toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD]
  exact keySafe_storeU64 (by omega) (fun x hx hin => by
    unfold inSpan at hx hin
    simp only [UInt64.reduceToNat] at hx hin
    omega) h hOk

theorem keySafe_lam {s0 s s' : SvmState} {acc tok : AccountView} {sz : Nat} {v : UInt64}
    (hNW : acc.toNat + 88 + sz < 2 ^ 64)
    (hDisj : acc.toNat + 88 + sz ≤ tok.keyPtr.toNat ∨ tok.keyPtr.toNat + 32 ≤ acc.toNat)
    (h : KeySafe s0 s tok 448) (hOk : AccountView.setLamports acc v s = .ok () s') :
    KeySafe s0 s' tok 448 := by
  have hL : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := add_nat_of 72 (by omega)
  exact keySafe_setLamports (by omega) (fun x hx hin => by
    unfold inSpan at hx hin
    simp only [UInt64.reduceToNat] at hx hin
    omega) h hOk

theorem slot_disj_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i k : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hk : k < t.metas.length) (hne : i ≠ k)
    (ndi : RewardModule.requireNonDup (V t c i) (t.serialize L c) = .ok () (t.serialize L c))
    (ndk : RewardModule.requireNonDup (V t c k) (t.serialize L c) = .ok () (t.serialize L c)) :
    (V t c i).toNat + 88 + (dbData c (t.metas[i]'hi).key).size ≤ (V t c k).keyPtr.toNat ∨
    (V t c k).keyPtr.toNat + 32 ≤ (V t c i).toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hndi := nonDup_of_marker_on_validInput hv (k := i) (txAccSpecs_length c t.metas t.signers ▸ hi)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp ndi).1
  have hndk := nonDup_of_marker_on_validInput hv (k := k) (txAccSpecs_length c t.metas t.signers ▸ hk)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp ndk).1
  have hDisj := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds hi hk hne
    hndi hndk
  obtain ⟨_, hiK, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hk hndk
  have hKPtr := keyPtr_toNat_of_lt (a := V t c k) (by
    unfold V
    omega)
  unfold V at hKPtr ⊢
  unfold dbData
  omega

theorem checkRewardCfg_len {cfg : AccountView} {pid : Ptr} {s : SvmState}
    (h : checkRewardCfg cfg pid s = .ok () s) : s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size := by
  unfold checkRewardCfg at h
  svm_symexec h 6
  exact hreq_1

theorem checkEpochAcc_len {ep cfg : AccountView} {pid : Ptr} {s : SvmState}
    (h : checkEpochAcc ep cfg pid s = .ok () s) : s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size := by
  unfold checkEpochAcc at h
  svm_symexec h 8
  exact hreq_1

theorem tp_ne_core_after_getSlot {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} {s1 : SvmState} {k : Nat}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (h0 : 0 < t.metas.length) (hk : k < t.metas.length)
    (hNd0 : RewardModule.requireNonDup (V t c 0) (t.serialize L c) = .ok () (t.serialize L c))
    (hNdk : RewardModule.requireNonDup (V t c k) (t.serialize L c) = .ok () (t.serialize L c))
    (hCfgLen : (t.serialize L c).readU64 (V t c 0 + ABI.accDataLenOffset) = RewOff.size)
    (hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = (t.serialize L c).mem x)
    (hEqTp : pubkeyEq (V t c k).keyPtr ((V t c 0).dataPtr + RewOff.targetTokProg) s1 = .ok true s1) :
    accKey (t.serialize L c) (V t c k) ≠ coreProgId ∧
    ACC_MEM_LO.toNat ≤ (V t c k).toNat ∧ (V t c k).toNat + 88 < 2 ^ 64 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hnd0 := nonDup_of_marker_on_validInput hv (k := 0) (txAccSpecs_length c t.metas t.signers ▸ h0)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hNd0).1
  have hndk := nonDup_of_marker_on_validInput hv (k := k) (txAccSpecs_length c t.metas t.signers ▸ hk)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hNdk).1
  obtain ⟨lo0, hi0, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds h0 hnd0
  obtain ⟨loK, hiK, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hk hndk
  have hSz0 : (dbData c (t.metas[0]'h0).key).size = RewOff.size.toNat := slot_size_eq hb h0 hnd0 hCfgLen
  have hLoK : ACC_MEM_LO.toNat ≤ (V t c k).toNat := loK
  have hNWK : (V t c k).toNat + 88 < 2 ^ 64 := by
    unfold V
    omega
  have hV0Lo : ACC_MEM_LO.toNat ≤ (V t c 0).toNat := lo0
  have hV0Hi : (V t c 0).toNat + 88 + RewOff.size.toNat < 2 ^ 64 := by
    unfold V
    unfold dbData at hSz0
    omega
  have hEq1 : readPubkey s1 (V t c k).keyPtr = readPubkey s1 ((V t c 0).dataPtr + RewOff.targetTokProg) :=
    of_decide_eq_true ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ _ _ _).mp hEqTp).1.symm
  have hL := key_eq_abv (V t c k) hLoK hNWK hAbv
  have hFit : RewOff.targetTokProg.toNat + 32 ≤ RewOff.size.toNat := by decide
  have hD0 : ((V t c 0).dataPtr + RewOff.targetTokProg).toNat =
      (V t c 0).toNat + 88 + RewOff.targetTokProg.toNat := by
    have hA1 : (V t c 0).dataPtr.toNat = (V t c 0).toNat + 88 := add_nat_of 88 (by omega)
    rw [u64_add_toNat_noWrap (by
      rw [hA1]
      omega), hA1]
  have hR := pk_eq_abv ((V t c 0).dataPtr + RewOff.targetTokProg) (by omega) (by omega) hAbv
  exact targetTokProg_ne_core inv hDist hb hk hNd0 hNdk hCfgLen ((hL.symm.trans hEq1).trans hR)

end Percolator.Verify.AbstractRewardOpenKeySafe

#print axioms Percolator.Verify.AbstractRewardOpenKeySafe.keySafe_zeroWords
#print axioms Percolator.Verify.AbstractRewardOpenKeySafe.tp_ne_core_after_getSlot
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenKeySafe."
