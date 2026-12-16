import Percolator.Verify.AbstractRewardOpenWitnessCpi

/-!
Constructive forward execution of `startEpochTail` and `accs7` pointer-table stores for `StartEpoch`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartExec

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessCpi

theorem w64_out (s : SvmState) (p v x : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpan p 8 x) :
    (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW hOut

private theorem maxEpochPot_1e6 (t : SvmState) :
    maxEpochPotU64 1000000 t = .ok 4611686018427387903 t := rfl

private theorem virtBids_510 (t : SvmState) :
    computeVirtBidsU64 510 1000000 t = .ok 510 t := rfl

theorem zeroWords_exists (base : Ptr) :
    ∀ (k : Nat) (off nWords : UInt64) (s : SvmState), nWords.toNat = k →
      ∃ s', zeroWords base off nWords s = .ok () s' := by
  intro k
  induction k with
  | zero =>
    intro off nWords s hk
    have hz : nWords = 0 := UInt64.toNat_inj.mp hk
    subst hz
    exact ⟨s, by unfold zeroWords
                 rfl⟩
  | succ m ih =>
    intro off nWords s hk
    have hNe : (nWords == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      rw [h] at hk
      exact Nat.noConfusion hk
    have hGe : (1 : UInt64) ≤ nWords := UInt64.le_iff_toNat_le.mpr (by
      change 1 ≤ nWords.toNat
      omega)
    have hSub : (nWords - 1).toNat = m := by
      rw [u64_sub_toNat_noWrap hGe]
      change nWords.toNat - 1 = m
      omega
    obtain ⟨s', h'⟩ := ih (off + 8) (nWords - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨s', ?_⟩
    rw [zeroWords]
    simp only [hNe, Bool.false_eq_true, ↓reduceDIte]
    exact (bind_ok_iff ..).mpr ⟨(), s.writeU64 (base + off) 0, rfl, h'⟩

private theorem startEpochStores_exists (cfg ep : AccountView) (slot endSlot newId pot roll virt : UInt64)
    (z : SvmState) :
    ∃ sPost, startEpochStores cfg ep slot endSlot newId pot roll virt z = .ok () sPost := by
  obtain ⟨s1, h1⟩ := zeroWords_exists ep.dataPtr (EpochOff.size >>> 3).toNat 0 (EpochOff.size >>> 3) z rfl
  unfold startEpochStores
  exact ⟨_, (bind_ok_iff ..).mpr ⟨(), s1, h1, rfl⟩⟩

private theorem getSlot_at {t : SvmState} (hSp : t.stackSp = STACK_MEM_HI - 56 - 632) :
    ∃ z, getSlot t = .ok t.slot z ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) := by
  let b : Ptr := STACK_MEM_HI - 56 - 632 - 40
  have hAlloc : stackAlloc 40 t = .ok b { t with stackSp := b } := by
    unfold stackAlloc rawStackAlloc
    rw [hSp]
    rfl
  let z := (((({ t with stackSp := b }.writeU64 b t.slot).writeU64 (b + 8) t.epochStartTimestamp).writeU64
    (b + 16) t.epoch).writeU64 (b + 24) t.leaderScheduleEpoch).writeU64 (b + 32) t.unixTimestamp
  have hClk : sysGetClock b { t with stackSp := b } = .ok 0 z := by
    unfold sysGetClock
    have hNz : (b == 0) = false := by decide
    have hOk : (decide (b.toNat ≥ ACC_MEM_LO.toNat) || b.toNat % 8 != 0) = false := by decide
    simp only [hNz, hOk, Bool.false_eq_true, ↓reduceIte, z]
  have hDisj (k : UInt64) (hk : k ∈ [8, 16, 24, 32]) : spansDisjoint (b + k) 8 b 8 := by
    unfold spansDisjoint
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals decide
  have hNW (k : UInt64) (hk : k ∈ [0, 8, 16, 24, 32]) : (b + k).toNat + 8 ≤ 2 ^ 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hHi (k : UInt64) (hk : k ∈ [0, 8, 16, 24, 32]) : (b + k).toNat + (8 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hRead : z.readU64 (b + 0) = t.slot := by
    rw [u64_add_0]
    dsimp only [z]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW 32 (by simp)) (by decide) (hDisj 32 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 24 (by simp)) (by decide) (hDisj 24 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 16 (by simp)) (by decide) (hDisj 16 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 8 (by simp)) (by decide) (hDisj 8 (by simp)),
      SvmState.readU64_writeU64_same]
  have hOut (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : z.mem x = t.mem x := by
    have hNot (k : UInt64) (hk : k ∈ [0, 8, 16, 24, 32]) : ¬ inSpan (b + k) 8 x := fun hIn => by
      unfold inSpan at hIn
      have := hHi k hk
      omega
    have hNot0 : ¬ inSpan b 8 x := (u64_add_0 b) ▸ hNot 0 (by simp)
    dsimp only [z]
    rw [w64_out _ _ _ _ (hNW 32 (by simp)) (hNot 32 (by simp)),
      w64_out _ _ _ _ (hNW 24 (by simp)) (hNot 24 (by simp)),
      w64_out _ _ _ _ (hNW 16 (by simp)) (hNot 16 (by simp)),
      w64_out _ _ _ _ (hNW 8 (by simp)) (hNot 8 (by simp)),
      w64_out _ _ _ _ (by decide) hNot0]
  refine ⟨z, ?_, hOut⟩
  unfold getSlot
  exact (bind_ok_iff ..).mpr ⟨b, { t with stackSp := b }, hAlloc,
    (bind_ok_iff ..).mpr ⟨0, z, hClk, (bind_ok_iff ..).mpr ⟨(), z, rfl, by
      change SvmStep.ok (z.readU64 (b + 0)) z = .ok t.slot z
      rw [hRead]⟩⟩⟩

theorem startEpochTail_exec {cfg ep : AccountView} {t : SvmState}
    (hSp : t.stackSp = STACK_MEM_HI - 56 - 632) (hSlot : t.slot = 10)
    (hRoll : t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = 10)
    (hMin : t.readU64 (cfg.dataPtr + RewOff.minBatchQuote) = 100)
    (hRate : t.readU64 (cfg.dataPtr + RewOff.reserveRateE6) = 1000000)
    (hEpSl : t.readU64 (cfg.dataPtr + RewOff.epochSlots) = 11)
    (hActId : t.readU64 (cfg.dataPtr + RewOff.activeEpochId) = 0)
    (hCfgV : SpanValid cfg.dataPtr 400) (hEpV : SpanValid ep.dataPtr 112)
    (hDisj : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112) :
    ∃ sPost, startEpochTail cfg ep false 500 t = .ok () sPost ∧
      sPost.readU64 (ep.dataPtr + EpochOff.quotePot) = 510 ∧
      sPost.readU64 (cfg.dataPtr + RewOff.activeQuote) = 510 ∧
      sPost.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = 0 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.epochId) = 1 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.virtBids) = 510 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.endSlot) = 21 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.quotePaid) = 0 ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan cfg.dataPtr 400 x → ¬ inSpan ep.dataPtr 112 x → sPost.mem x = t.mem x) := by
  obtain ⟨z, hClk, hClkOut⟩ := getSlot_at hSp
  rw [hSlot] at hClk
  have hActIdZ : z.readU64 (cfg.dataPtr + RewOff.activeEpochId) = 0 := by
    have hA := hCfgV.field_noWrap (off := RewOff.activeEpochId) (w := 8) (by decide)
    have hLo : STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.activeEpochId).toNat := by
      have h1 := hCfgV.1
      have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    exact (readU64_eq_of_mem_agree hA.2.1 fun x hx => hClkOut x (by
      unfold inSpanNat at hx
      omega)).trans hActId
  obtain ⟨sPost, hSt⟩ := startEpochStores_exists cfg ep 10 21 1 510 0 510 z
  have hAcc := startEpochStores_accounting hCfgV hEpV hDisj hSt
  have hFr := startEpochStores_frame hCfgV hEpV hSt
  have hTail : startEpochTail cfg ep false 500 t = .ok () sPost := by
    unfold startEpochTail
    rw [bind_load64, hRoll, bind_ok_iff]
    refine ⟨510, t, rfl, ?_⟩
    rw [bind_load64, hMin, bind_load64, hRate, bind_ok_iff]
    refine ⟨(), t, rfl, (bind_ok_iff ..).mpr ⟨4611686018427387903, t, maxEpochPot_1e6 t, ?_⟩⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [show (if (false || decide ((510 : UInt64) ≤ 4611686018427387903)) = true then (510 : UInt64)
        else 4611686018427387903) = 510 from by decide, bind_ok_iff]
    refine ⟨510, t, virtBids_510 t, ?_⟩
    rw [bind_load64, hEpSl, bind_ok_iff]
    refine ⟨10, z, hClk, (bind_ok_iff ..).mpr ⟨21, z, rfl, ?_⟩⟩
    rw [bind_load64, hActIdZ, bind_ok_iff]
    exact ⟨1, z, rfl, hSt⟩
  have hPot : sPost.readU64 (ep.dataPtr + EpochOff.quotePot) = 510 :=
    UInt64.toNat_inj.mp (by
      have h := congrArg (fun e : Epoch => e.quotePot) hAcc.1
      unfold readEpoch at h
      exact h)
  have hVirt : sPost.readU64 (ep.dataPtr + EpochOff.virtBids) = 510 :=
    UInt64.toNat_inj.mp (by
      have h := congrArg (fun e : Epoch => e.virtBids) hAcc.1
      unfold readEpoch at h
      exact h)
  have hPaid : sPost.readU64 (ep.dataPtr + EpochOff.quotePaid) = 0 :=
    UInt64.toNat_inj.mp (by
      have h := congrArg (fun e : Epoch => e.quotePaid) hAcc.1
      unfold readEpoch at h
      exact h)
  have hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan cfg.dataPtr 400 x → ¬ inSpan ep.dataPtr 112 x → sPost.mem x = t.mem x := fun x hx hNC hNE => by
    have hA : sPost.mem x = z.mem x := hFr x fun h => by
      rcases h with h | h | h
      · have hGet := (getSlot_frame (by unfold StackRoom
                                        rw [hSp]
                                        decide) hClk).2
        have : (STACK_MEM_HI - 56 - 632).toNat ≤ STACK_MEM_HI.toNat := by decide
        omega
      · exact hNC h
      · exact hNE h
    exact hA.trans (hClkOut x hx)
  unfold startEpochStores at hSt
  svm_symexec hSt
  exact ⟨sPost, hTail, hPot, hAcc.2.2.1, hAcc.2.2.2.1, by svm_pres_close, hVirt, by svm_pres_close, hPaid, hOut⟩

theorem accs7_stores_exec (dex mkt auth mint vault qVault tok : AccountView) (s : SvmState)
    (hSp : s.stackSp = STACK_MEM_HI) :
    let a7 : Ptr := STACK_MEM_HI - 56
    ∃ sMid,
      (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 mkt
        storeU64 accs7 16 auth
        storeU64 accs7 24 mint
        storeU64 accs7 32 vault
        storeU64 accs7 40 qVault
        storeU64 accs7 48 tok
        pure accs7) s = .ok a7 sMid ∧
      sMid.stackSp = a7 ∧ sMid.slot = s.slot ∧ sMid.txDataAllocated = s.txDataAllocated ∧
      sMid.cpiHandler = s.cpiHandler ∧ sMid.callerProgramId = s.callerProgramId ∧
      sMid.cpiBaselineMem = s.cpiBaselineMem ∧ sMid.linkedCalleeProgs = s.linkedCalleeProgs ∧
      sMid.callerSlotPrivileges = s.callerSlotPrivileges ∧
      sMid.readU64 (a7 + 0) = dex ∧ sMid.readU64 (a7 + 8) = mkt ∧ sMid.readU64 (a7 + 16) = auth ∧
      sMid.readU64 (a7 + 24) = mint ∧ sMid.readU64 (a7 + 32) = vault ∧
      sMid.readU64 (a7 + 40) = qVault ∧ sMid.readU64 (a7 + 48) = tok ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sMid.mem x = s.mem x) := by
  intro a7
  let sMid := ((((((({ s with stackSp := a7 }.writeU64 (a7 + 0) dex).writeU64 (a7 + 8) mkt).writeU64
    (a7 + 16) auth).writeU64 (a7 + 24) mint).writeU64 (a7 + 32) vault).writeU64 (a7 + 40) qVault).writeU64
    (a7 + 48) tok)
  have hAlloc : stackAlloc 56 s = .ok a7 { s with stackSp := a7 } := by
    unfold stackAlloc rawStackAlloc
    rw [hSp]
    rfl
  have hRun : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 dex
      storeU64 accs7 8 mkt
      storeU64 accs7 16 auth
      storeU64 accs7 24 mint
      storeU64 accs7 32 vault
      storeU64 accs7 40 qVault
      storeU64 accs7 48 tok
      pure accs7) s = .ok a7 sMid := (bind_ok_iff ..).mpr ⟨a7, { s with stackSp := a7 }, hAlloc, rfl⟩
  have hBnd : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      (a7 + k).toNat + 8 ≤ 2 ^ 64 ∧ (a7 + k).toNat + (8 : UInt64).toNat ≤ STACK_MEM_HI.toNat := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hDj : ∀ k1 ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∀ k2 ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), k1 ≠ k2 →
      spansDisjoint (a7 + k1) 8 (a7 + k2) 8 := fun k1 h1 k2 h2 hne => by
    unfold spansDisjoint
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | decide
  have hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    have hNot (k : UInt64) (hk : k ∈ [0, 8, 16, 24, 32, 40, 48]) : ¬ inSpan (a7 + k) 8 x := fun hIn => by
      unfold inSpan at hIn
      have := (hBnd k hk).2
      omega
    dsimp only [sMid]
    rw [w64_out _ _ _ _ (hBnd 48 (by simp)).1 (hNot 48 (by simp)),
      w64_out _ _ _ _ (hBnd 40 (by simp)).1 (hNot 40 (by simp)),
      w64_out _ _ _ _ (hBnd 32 (by simp)).1 (hNot 32 (by simp)),
      w64_out _ _ _ _ (hBnd 24 (by simp)).1 (hNot 24 (by simp)),
      w64_out _ _ _ _ (hBnd 16 (by simp)).1 (hNot 16 (by simp)),
      w64_out _ _ _ _ (hBnd 8 (by simp)).1 (hNot 8 (by simp)),
      w64_out _ _ _ _ (hBnd 0 (by simp)).1 (hNot 0 (by simp))]
  have hRd {s' : SvmState} {k1 k2 : UInt64} {v : UInt64}
      (h1 : k1 ∈ [0, 8, 16, 24, 32, 40, 48]) (h2 : k2 ∈ [0, 8, 16, 24, 32, 40, 48]) (hne : k1 ≠ k2) :
      (s'.writeU64 (a7 + k1) v).readU64 (a7 + k2) = s'.readU64 (a7 + k2) :=
    readU64_writeU64_disjoint_span s' (a7 + k1) (a7 + k2) v (hBnd k1 h1).1 (hBnd k2 h2).1 (hDj k1 h1 k2 h2 hne)
  refine ⟨sMid, hRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOut⟩
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide),
      hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · dsimp only [sMid]
    rw [hRd (by simp) (by simp) (by decide), SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _

end Percolator.Verify.AbstractRewardOpenWitnessStartExec

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartExec.startEpochTail_exec
#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartExec.accs7_stores_exec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartExec."
