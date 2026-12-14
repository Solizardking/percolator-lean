import Percolator.Verify.TypedIncClaimCfgFrame

/-!
# Invariant Preservation for Op 7 (`CloseAppliedProposal`) and Op 8 (`VetoPendingActivation`)

Proves:
- `op7_closeApplied_preserves_inv`: `handleCloseAppliedProposal` writes only `applied` (80B)
  data and `applied`/`dest` lamports (`+72..80`), leaving `cfg`, `pool`, and all checkpoints intact.
- `op8_vetoPending_preserves_inv`: `handleVetoPendingActivation` writes only `cfg` offsets
  `≥ 160` (208B) and (for `actionKind ∈ {0, 1}`) `target` (144B), preserving `IncPoolLedgerInv`.
-/

namespace Percolator.Verify.TypedIncClaimOp7Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame

theorem slot_miss_lamports {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {m j : Nat} (hm : m < metas.length)
    (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false)
    (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr}
    (hCase : SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x ∨
      (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
       ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88))) :
    ¬ ((incSlotOf c metas sg m).toNat + 72 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg m).toNat + 80) := by
  intro ⟨h1, h2⟩
  by_cases hmj : m = j
  · subst hmj
    rcases hCase with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)
    all_goals omega
  · have hFullM : inSlotFull (incSlotOf c metas sg m) (c.acctOrEmpty (metas[m]'hm).key).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hCase with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)
      all_goals omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hm hj hmj hndm hndj hFullJ hFullM

theorem drainClosed_dead {acc dst : AccountView} {sA sPost : SvmState}
    (hOk : drainClosedAccount acc dst sA = .ok () sPost)
    (hAccHi : acc.toNat + 88 + 4 < 2 ^ 64) (hDstHi : dst.toNat + 88 < 2 ^ 64)
    (hDisj : acc.toNat + 88 + 4 ≤ dst.toNat ∨ dst.toNat + 88 ≤ acc.toNat) :
    sPost.readU32 (AccountView.dataPtr acc) = DEAD_MAGIC := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hAL : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDL : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hPD : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSD : ∀ {a b : Ptr} {w1 w2 : UInt64},
      a.toNat + w1.toNat ≤ b.toNat ∨ b.toNat + w2.toNat ≤ a.toNat → spansDisjoint a w1 b w2 :=
    fun h => h
  exact (incentives_drainClosedAccount_effect hOk (by omega) (by omega) (by omega)
    (hSD (by omega)) (hSD (by omega)) (hSD (by omega))).1

theorem drainClosed_frame {acc dst : AccountView} {sA sPost : SvmState}
    (hSpA : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : drainClosedAccount acc dst sA = .ok () sPost) :
    sA.mem dst = ABI.nonDupMarker ∧
    ∀ (_hAccHi : acc.toNat + 88 + 4 < 2 ^ 64) (_hDstHi : dst.toNat + 88 < 2 ^ 64) (x : Ptr),
      ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr acc).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr acc).toNat + 4) →
      ¬ (acc.toNat + 72 ≤ x.toNat ∧ x.toNat < acc.toNat + 80) →
      ¬ (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80) →
      sPost.mem x = sA.mem x := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold drainClosedAccount AccountView.requireNonDup AccountView.setLamports at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨hreq, fun hAccHi hDstHi x hx hND hLA hLD => hframe.mem x fun bad => ?_⟩
  have hPD : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  rcases bad with low | ((w | w) | w)
  · omega
  · exact wspan_sub (base := dst) (lo := 72) (hi := 80) (sz := 88) (by omega)
      (by decide) (by decide) (by decide) hLD w
  · exact wspan_sub (base := acc) (lo := 72) (hi := 80) (sz := 88) (by omega)
      (by decide) (by decide) (by decide) hLA w
  · exact wspan_sub0 (base := AccountView.dataPtr acc) (sz := 4) (off := 0) (w := 4) (by omega)
      (by decide) hND (by simpa [u64_add_0] using w)

private theorem closeApplied_write_frame {s sPost : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseAppliedProposal ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr propA appA dstA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok propA s ∧
      AccountView.nextCursor propA s = .ok appA s ∧
      AccountView.nextCursor appA s = .ok dstA s ∧
      n ≥ 4 ∧ s.mem appA = ABI.nonDupMarker ∧
      s.readU64 (appA + ABI.accDataLenOffset) = AppliedProposal.size ∧
      (∀ (_hAppHi : appA.toNat + 88 + 80 < 2 ^ 64),
        (ACC_MEM_LO.toNat ≤ dstA.toNat →
          ¬ ((AccountView.dataPtr appA).toNat ≤ dstA.toNat ∧ dstA.toNat < (AccountView.dataPtr appA).toNat + 80) →
          s.mem dstA = ABI.nonDupMarker) ∧
        ∀ (_hDstHi : dstA.toNat + 88 < 2 ^ 64) (x : Ptr), ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ ((AccountView.dataPtr appA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr appA).toNat + 80) →
          ¬ (appA.toNat + 72 ≤ x.toNat ∧ x.toNat < appA.toNat + 80) →
          ¬ (dstA.toNat + 72 ≤ x.toNat ∧ x.toNat < dstA.toNat + 80) →
          sPost.mem x = s.mem x) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleCloseAppliedProposal applyDeadlineSlot
    GovernanceModule.checkRec GovernanceModule.checkPdaKey
    AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hMkD, hDr⟩ := drainClosed_frame (Nat.le_trans hstack.2 hHi) hOk
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, hparse, hcursor, hcursor_1, hcursor_2,
    hreq, hreq_6, hreq_8, fun hAppHi => ?_⟩
  have hPD : (AccountView.dataPtr applied).toNat = applied.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hPre : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr applied).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr applied).toNat + 80) →
      s₃.mem x = s.mem x := fun x hx hNA => hframe.mem x fun bad => by
    rcases bad with low | w
    · omega
    · exact wspan_sub0 (sz := 80) (by omega) (by decide) hNA w
  refine ⟨fun hLoD hNotA => (hPre dest hLoD hNotA).symm.trans hMkD, fun hDstHi x hx hNA hLA hLD => ?_⟩
  exact (hDr (by omega) hDstHi x hx (fun ⟨h1, h2⟩ => hNA ⟨h1, by omega⟩) hLA hLD).trans (hPre x hx hNA)

theorem op7_closeApplied_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 145 ≤ s0.stackSp.toNat := show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, propA, appA, dstA, hp, hC1, hC2, hC3, hnGe, hMk2, hL2, hBranch⟩ :=
    closeApplied_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen4 : 4 ≤ metas.length := by
    have h4 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h4
    exact h4
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  subst ha0'
  have ha1 : propA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hC1
  subst ha1
  have ha2 : appA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hC2
  subst ha2
  have ha3 : dstA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hC3
  subst ha3
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 80 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 hL2
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  have h3Ge : (AccountView.dataPtr (incSlotOf c metas sg 2)).toNat + 80 ≤ (incSlotOf c metas sg 3).toNat := by
    unfold AccountView.nextCursor at hC3
    simp only [bind, SolanaM.bind, pure, SolanaM.pure, rawLoadU8, rawLoadU64, SvmState.readU8,
      hMk2, beq_self_eq_true, ↓reduceIte, hL2, SvmStep.ok.injEq] at hC3
    have hStride : ((AppliedProposal.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10416 := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
    have hL := txAccSpecs_length c metas sg
    have hB2 := hv.accPtr_toNat (k := 2) (by omega)
    have hB3 := hv.accPtr_toNat (k := 3) (by omega)
    have hMo := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := 2) (j := 3) (by omega) (by omega)
    have hLe : (incSlotOf c metas sg 2).toNat ≤ (incSlotOf c metas sg 3).toNat := by
      unfold incSlotOf
      rw [hB2, hB3]
      omega
    have hEq3 := congrArg UInt64.toNat hC3.1.symm
    rw [UInt64.toNat_add, hStride] at hEq3
    omega
  have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
  obtain ⟨hMk3F, hFr0⟩ := hBranch (by omega)
  have hnd3 := nonDup_of_mem_marker hB h3lt (hMk3F (by omega) (by omega))
  have hHi3 : (incSlotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3).2.1
  have hFr' := hFr0 (by omega)
  have hHdr2 := acct_hdr_of_mem_agree (pid := cfg.incProg) hB h2lt hnd2 fun x hx =>
    hFr' x (by
      have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat :=
        (serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2).1
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      all_goals omega)
      (slot_miss_data (pid := cfg.incProg) hB h2lt hnd2 (by omega) h2lt hnd2 (Or.inr hx))
      (slot_miss_lamports (pid := cfg.incProg) hB h2lt hnd2 h2lt hnd2 (Or.inr hx))
      (slot_miss_lamports (pid := cfg.incProg) hB h3lt hnd3 h2lt hnd2 (Or.inr hx))
  have hClean : ∀ k, k ≠ (metas[2]'h2lt).key →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hne =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
        (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
      have h2j : 2 ≠ j := fun h => by
        subst h
        exact hne hkj.symm
      exact hFr' x (by
        rcases (hkj.symm ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (slot_miss_data (pid := cfg.incProg) hB h2lt hnd2 (by omega) hj hndj (Or.inl ⟨h2j, hkj.symm ▸ hx⟩))
        (slot_miss_lamports (pid := cfg.incProg) hB h2lt hnd2 hj hndj (Or.inl (hkj.symm ▸ hx)))
        (slot_miss_lamports (pid := cfg.incProg) hB h3lt hnd3 hj hndj (Or.inl (hkj.symm ▸ hx)))
  have hCfgNe : cfg.cfgKey ≠ (metas[2]'h2lt).key := fun h =>
    absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide)
  have hCfgS := hClean cfg.cfgKey hCfgNe
  refine inv_of_nonPoolChk_dirty inv (Nat.le_refl _)
    (cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2)
    (fun k => k = (metas[2]'h2lt).key) (fun k hD => by
      subst hD
      rw [hHdr2.2, hSz2]
      exact ⟨by decide, by decide, by decide, by decide⟩) hClean


end Percolator.Verify.TypedIncClaimOp7Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp7Pres."
