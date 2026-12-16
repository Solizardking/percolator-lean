import Percolator.Verify.TypedVaultQueueCpiDepFrame
import Percolator.Verify.TypedVaultQueueCpiPriv
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import Percolator.Verify.AbstractShareLedgerVaultTraceF
import LeanSVM.Verify.Hygiene

/-!
Trailing-market slot index lower-bound / `Nodup` lemma, positive-payout
pre-CPI staging `callerSlotPrivileges` preservation, and `WritableSlot b 5`
extraction from `cpiMetaAllowsWrite` for Op 3 (`WithdrawVault`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdTrail

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit Percolator.Verify.AbstractShareLedgerVaultTrace
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiPriv
open Percolator.Verify.TypedVaultQueueCpiCommitAux

theorem accPtr_lt_of_lt {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (valid : ValidSerializedInput s input accs ixLen)
    {i j : Nat} (hij : i < j) (hj : j < accs.length) :
    (accPtr input accs i).toNat < (accPtr input accs j).toNat := by
  rw [valid.accPtr_toNat (Nat.le_of_lt (Nat.lt_trans hij hj)),
    valid.accPtr_toNat (Nat.le_of_lt hj)]
  have h1 := accOffsetNat_succ (accs := accs) (Nat.lt_trans hij hj)
  have h2 := accOffsetNat_mono (accs := accs) (i := i + 1) (j := j) (by omega) (Nat.le_of_lt hj)
  have hPos : 0 < (accs[i]'(Nat.lt_trans hij hj)).stride.toNat := by
    have hs := valid.slotsValid i (Nat.lt_trans hij hj)
    unfold ValidAccSlot at hs
    unfold SerializedAccSpec.stride
    cases hD : (accs[i]'(Nat.lt_trans hij hj)).isDup
    · simp only [hD, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have := accStride_bounds (accs[i]'(Nat.lt_trans hij hj)).dataLen hs.2.2.2.2.2.2.2.2
      omega
    · simp only [↓reduceIte]
      decide
  omega

theorem trail_indices_ge {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {u : SvmState}
    (b : TxSlotBundle c metas sg ix progId 11) (hNd : ∀ i, b.nonDup i = true)
    (hFr : MemStackOr b.sPre u (withdrawFootprint b))
    {mk : AccountView} {trails : List AccountView} {start : Nat}
    (hPath : TakeoverTrailPath u mk trails)
    (hGe11 : 11 ≤ start) (hFit : start + trails.length ≤ b.specs.length)
    (hStart : trails ≠ [] → mk = accPtr ACC_MEM_LO b.specs start)
    (hMap : ∀ v ∈ trails, ∃ i : OriginalSlotIndex b.specs,
      v = (txSlotLayout c metas sg ix progId hCpi b.hB).slotPtr i) :
    (∀ v ∈ trails, ∃ i : OriginalSlotIndex b.specs,
      v = (txSlotLayout c metas sg ix progId hCpi b.hB).slotPtr i ∧ start ≤ i.val.val) ∧
    trails.Nodup := by
  let L := txSlotLayout c metas sg ix progId hCpi b.hB
  have hSuf := withdraw_suffix_frame b hNd hFr
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix progId hCpi b.hB
  have hIdxEq {i : OriginalSlotIndex b.specs} {k : Nat} (hk : k < b.specs.length)
      (heq : L.slotPtr i = accPtr ACC_MEM_LO b.specs k) : i.val.val = k := by
    have hEqNat : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i.val.val).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat :=
      congrArg UInt64.toNat heq
    by_cases hlt : i.val.val < k
    · have := accPtr_lt_of_lt hV hlt hk
      omega
    · by_cases hgt : k < i.val.val
      · have := accPtr_lt_of_lt hV hgt i.val.isLt
        omega
      · omega
  induction hPath generalizing start with
  | nil cur =>
      exact ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  | last cur _ =>
      have hEq := hStart (by simp)
      obtain ⟨i, hi⟩ := hMap cur (by simp)
      have hK : i.val.val = start := hIdxEq (by simp at hFit
                                                omega) (hi.symm.trans hEq)
      exact ⟨fun v hv => by
        simp only [List.mem_singleton] at hv
        subst hv
        exact ⟨i, hi, by omega⟩, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  | @step cur next rest _ hCur hTail ih =>
      have hEq := hStart (by simp)
      have hStLt : start < b.specs.length := by
        simp only [List.length_cons] at hFit
        omega
      obtain ⟨i0, hi0⟩ := hMap cur (by simp)
      have hK0 : i0.val.val = start := hIdxEq hStLt (hi0.symm.trans hEq)
      have hNextEq : next = accPtr ACC_MEM_LO b.specs (start + 1) := by
        have hGe3 : (b.slotPtr 3).toNat ≤ (accPtr ACC_MEM_LO b.specs start).toNat :=
          Nat.le_of_lt (accPtr_lt_of_lt hV (i := 3) (j := start) (by omega) hStLt)
        have hF0 := L.fits i0
        have hCurPre : AccountView.nextCursor cur b.sPre = .ok next b.sPre := by
          have h8 : u.readU8 cur = b.sPre.readU8 cur := by
            apply hSuf cur
            rw [hEq]
            exact hGe3
          have h80 : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := by
            rw [hi0]
            exact u64_add_ofNat_toNat_noWrap (by change (L.slotPtr i0).toNat + 80 < 2 ^ 64
                                                 omega)
          have h64 : u.readU64 (cur + ABI.accDataLenOffset) = b.sPre.readU64 (cur + ABI.accDataLenOffset) :=
            readU64_eq_of_memEqRange (by rw [h80, hi0]
                                         change (L.slotPtr i0).toNat + 80 + 8 ≤ 2 ^ 64
                                         omega) (fun x hx => hSuf x (by
              unfold inSpan at hx
              rw [h80, hEq] at hx
              omega))
          unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hCur ⊢
          obtain ⟨d, u1, h1, hCur⟩ := (bind_ok_iff ..).mp hCur
          cases h1
          rw [bind_ok_iff]
          refine ⟨u.readU8 cur, b.sPre, by rw [h8], ?_⟩
          by_cases hD : (u.readU8 cur == ABI.nonDupMarker) = true
          · simp only [hD, ↓reduceIte] at hCur ⊢
            obtain ⟨dl, u2, h2, hCur⟩ := (bind_ok_iff ..).mp hCur
            cases h2
            rw [bind_ok_iff]
            exact ⟨u.readU64 (cur + ABI.accDataLenOffset), b.sPre, by rw [h64], by cases hCur
                                                                                   rfl⟩
          · rw [ite_eq_right hD] at hCur ⊢
            cases hCur
            rfl
        have hNC := b.validInput.nextCursor_at hStLt
        rw [hEq] at hCurPre
        exact (SvmStep.ok.inj (hCurPre.symm.trans hNC)).1
      obtain ⟨hTailGe, hTailNd⟩ := ih (by omega) (by simp only [List.length_cons] at hFit ⊢
                                                     omega)
        (fun _ => hNextEq) (fun v hv => hMap v (List.mem_cons_of_mem _ hv))
      refine ⟨fun v hv => ?_, List.nodup_cons.mpr ⟨?_, hTailNd⟩⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨i0, hi0, by omega⟩
        · obtain ⟨j, hj, hge⟩ := hTailGe v hv'
          exact ⟨j, hj, by omega⟩
      · intro hMem
        obtain ⟨j, hj, hge⟩ := hTailGe cur hMem
        have hKJ : j.val.val = start := hIdxEq hStLt (hj.symm.trans hEq)
        omega

theorem trailPath_of_mem_above {s t : SvmState} {mk : AccountView} {trails : List AccountView}
    (hMem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hPath : TakeoverTrailPath s mk trails) : TakeoverTrailPath t mk trails := by
  induction hPath with
  | nil cur => exact .nil cur
  | last cur hw => exact .last cur hw
  | @step cur next rest hw hCur _ ih =>
      have h8 : t.readU8 cur = s.readU8 cur := hMem cur hw.1
      have h80 : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (by change cur.toNat + 80 < 2 ^ 64
                                       have := hw.2
                                       omega)
      have h64 : t.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by have := hw.2
                                     omega) (fun x hx => hMem x (by
          unfold inSpan at hx
          have := hw.1
          omega))
      have hCurT : AccountView.nextCursor cur t = .ok next t := by
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hCur ⊢
        obtain ⟨d, u1, h1, hCur⟩ := (bind_ok_iff ..).mp hCur
        cases h1
        rw [bind_ok_iff]
        refine ⟨s.readU8 cur, t, by rw [h8], ?_⟩
        by_cases hD : (s.readU8 cur == ABI.nonDupMarker) = true
        · simp only [hD, ↓reduceIte] at hCur ⊢
          obtain ⟨dl, u2, h2, hCur⟩ := (bind_ok_iff ..).mp hCur
          cases h2
          rw [bind_ok_iff]
          exact ⟨s.readU64 (cur + ABI.accDataLenOffset), t, by rw [h64], by cases hCur
                                                                            rfl⟩
        · rw [ite_eq_right hD] at hCur ⊢
          cases hCur
          rfl
      exact .step hw hCurT ih

theorem wd_pos_payout_priv
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {s t : SvmState} (positive : payout > 0)
    (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm s = .ok () t) :
    ∃ (accs : Ptr) (bump : UInt8) (u : SvmState),
      MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] ∧
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout a.vault.keyPtr bump 1 mk nm u =
        .ok () t ∧ PrivCfg s u := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwCpi at run
  simp only [positive, ite_true] at run
  svm_symexec run
  obtain ⟨_, after, transfer, gate⟩ := (bind_ok_iff ..).mp run
  obtain rfl := AbstractShareLedgerVaultWithdraw.vault_withdraw_exit_gate_state gate
  refine ⟨_, _, _, ?_, hstack, ?_, transfer, ?_⟩
  · svm_frame_close
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close
  · simp only [PrivCfg, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp,
      writeU64_cpiHandler, writeU64_priv, AbstractSameSlotPoolVaultDepCfg.dep_write64_linked, and_self]

theorem wd_writable_from_cpiMeta {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {staged uCpi : SvmState} {call : CpiCallArgs} {perc : AccountView} {ixSlice : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (b : TxSlotBundle c metas sg ix progId 11) (hNd : ∀ i, b.nonDup i = true)
    (hStFr : MemStackOr b.sPre staged (withdrawFootprint b))
    (hPrivEq : staged.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hHiSt : staged.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec staged uCpi call perc ixSlice entries views)
    (hAw : cpiMetaAllowsWrite uCpi.mem (call.inv uCpi)
      (expectedCpiInfo staged (call.infosPtr + 56) (b.slotPtr 5)) = true) :
    WritableSlot b 5 := by
  let L := txSlotLayout c metas sg ix progId hCpi b.hB
  let i5 : OriginalSlotIndex b.specs :=
    ⟨⟨5, by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) b.hLen⟩, b.hNonDup 5 (hNd 5)⟩
  have hSuf := withdraw_suffix_frame b hNd hStFr
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat :=
    Nat.le_of_lt (accPtr_lt_of_lt b.validInput (by decide)
      (by rw [TxSlotBundle.specs, txAccSpecs_length]
          exact Nat.lt_of_lt_of_le (by decide) b.hLen))
  have hF : (b.slotPtr 5).toNat + 88 + L.origLen i5 + 10240 < 2 ^ 64 := L.fits i5
  have hAb : STACK_MEM_HI.toNat ≤ (b.slotPtr 5).toNat := L.above i5
  have hEqMem (off : Nat) (hOff : off < 88) :
      uCpi.mem (b.slotPtr 5 + UInt64.ofNat off) = staged.mem (b.slotPtr 5 + UInt64.ofNat off) := by
    have hAdd : (b.slotPtr 5 + UInt64.ofNat off).toNat = (b.slotPtr 5).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact wire.above _ (by omega)
  have h72 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 :=
    L.lamportsPtr_toNat i5
  have hSub (k : Nat) (hk : k ≤ 72) :
      b.slotPtr 5 + ABI.accLamportsOffset - UInt64.ofNat k = b.slotPtr 5 + UInt64.ofNat (72 - k) := by
    have hKn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
      change k < 2 ^ 64
      omega)
    have hLe : UInt64.ofNat k ≤ b.slotPtr 5 + ABI.accLamportsOffset :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [h72, hKn]
        omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hLe, h72, hKn, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hWr5 : (cpiCallerPrivileges b.sPre.callerSlotPrivileges staged.mem
      (expectedCpiInfo staged (call.infosPtr + 56) (b.slotPtr 5))).2 = true := by
    unfold cpiMetaAllowsWrite at hAw
    have hPriv : (call.inv uCpi).callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
      wire.privileges.trans hPrivEq
    have hCP : cpiCallerPrivileges (call.inv uCpi).callerSlotPrivileges uCpi.mem
        (expectedCpiInfo staged (call.infosPtr + 56) (b.slotPtr 5)) =
        cpiCallerPrivileges b.sPre.callerSlotPrivileges staged.mem
        (expectedCpiInfo staged (call.infosPtr + 56) (b.slotPtr 5)) := by
      unfold cpiCallerPrivileges
      rw [hPriv]
      dsimp only [expectedCpiInfo]
      cases b.sPre.callerSlotPrivileges (b.slotPtr 5 + ABI.accLamportsOffset)
      · cases b.sPre.callerSlotPrivileges (AccountView.keyPtr (b.slotPtr 5))
        · have h71 := hSub 71 (by decide)
          have h70 := hSub 70 (by decide)
          change (uCpi.mem (b.slotPtr 5 + ABI.accLamportsOffset - UInt64.ofNat 71) != 0,
              uCpi.mem (b.slotPtr 5 + ABI.accLamportsOffset - UInt64.ofNat 70) != 0) =
            (staged.mem (b.slotPtr 5 + ABI.accLamportsOffset - UInt64.ofNat 71) != 0,
              staged.mem (b.slotPtr 5 + ABI.accLamportsOffset - UInt64.ofNat 70) != 0)
          rw [h71, h70, hEqMem 1 (by decide), hEqMem 2 (by decide)]
        · rfl
      · rfl
    rw [hCP] at hAw
    cases hB : (cpiCallerPrivileges b.sPre.callerSlotPrivileges staged.mem
        (expectedCpiInfo staged (call.infosPtr + 56) (b.slotPtr 5))).2
    · simp [hB] at hAw
    · rfl
  exact writableSlot_of_cpiCallerPriv b 5 (hNd 5)
    (hSuf _ (by
      rw [u64_add_toNat_noWrap (by
        change (b.slotPtr 5).toNat + 2 < 2 ^ 64
        omega)]
      change (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat + 2
      omega)) hWr5

#print axioms accPtr_lt_of_lt
#print axioms trail_indices_ge
#print axioms trailPath_of_mem_above
#print axioms wd_pos_payout_priv
#print axioms wd_writable_from_cpiMeta

end Percolator.Verify.TypedVaultQueueCpiWdTrail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdTrail."
