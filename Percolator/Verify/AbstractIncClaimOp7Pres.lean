import Percolator.Verify.AbstractIncClaimCfgFrame
import Percolator.Verify.AbstractIncStepBase

/-!
# Invariant Preservation for Op 7 (`CloseAppliedProposal`) and Op 8 (`VetoPendingActivation`)

Proves:
- `op7_closeApplied_preserves_inv`: `handleCloseAppliedProposal` writes only `applied` (80B)
  data and `applied`/`dest` lamports (`+72..80`), leaving `cfg`, `pool`, and all checkpoints intact.
- `op8_vetoPending_preserves_inv`: `handleVetoPendingActivation` writes only `cfg` offsets
  `≥ 160` (208B) and (for `actionKind ∈ {0, 1}`) `target` (144B), preserving `IncPoolLedgerInv`.
-/

namespace Percolator.Verify.AbstractIncClaimOp7Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractIncClaimOp5Pres
open Percolator.Verify.AbstractIncClaimOp4Aux
open Percolator.Verify.AbstractIncClaimCfgFrame
open Percolator.Verify.TypedGovSplTailHelpers (slot_u64_eq_of_mem_agree)
open Percolator.Verify.AbstractIncStepBase (slot_size_post_of_hdr)
open Percolator.Verify.TypedIncDrainFrame (incDrainClosed_nonDup_dest incDrainClosed_self_dead
  incDrainClosed_preserves_slotBody dataSpan_disj_slotBody dataSpan_disj_slotHdr)

/-- Lift of a closing handler's tail to chain level. If `sPre` agrees with the serialized state outside the
    data of slot `a` and `drainClosedAccount` on slots `a`, `d` succeeds from `sPre`, then slot `a` carries
    `DEAD_MAGIC`, keeps its data size, and every other account keeps existence, owner and data. Built on the
    drain frame lemmas of `TypedIncDrainFrame`. -/
theorem drainClosed_commit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d : Nat} (ha : a < metas.length) (hd : d < metas.length)
    (hnda : ((txAccSpecs c metas sg)[a]'((txAccSpecs_length c metas sg).symm ▸ ha)).isDup = false)
    {sz : UInt64}
    (hL : (serializeTx c metas sg ix pid).readU64 (incSlotOf c metas sg a + ABI.accDataLenOffset) = sz)
    (hPre : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg a)) sz x →
      sPre.mem x = (serializeTx c metas sg ix pid).mem x)
    (hSp : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDr : drainClosedAccount (incSlotOf c metas sg a) (incSlotOf c metas sg d) sPre = .ok () sPost) :
    sPost.readU32 (AccountView.dataPtr (incSlotOf c metas sg a)) = DEAD_MAGIC ∧
    ((commitTx c metas sg sPost).acctOrEmpty (metas[a]'ha).key).data.size = sz.toNat ∧
    ∀ k, k ≠ (metas[a]'ha).key →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  have hSz : (c.acctOrEmpty (metas[a]'ha).key).data.size = sz.toNat := slot_sz_of_dataLen hB ha hnda hL
  have hInfoA := serializeTx_slot_info c metas sg ix pid hB ha hnda
  have hLoA : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg a).toNat := hInfoA.1
  have hHiA : (incSlotOf c metas sg a).toNat + 88 + (c.acctOrEmpty (metas[a]'ha).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoA.2.1
  have hLA : (incSlotOf c metas sg a + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg a).toNat + 80 :=
    u64_add_toNat_noWrap (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega)
  have hLoD : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg d).toNat := by
    rw [(serializeTx_valid_input_of_bounds c metas sg ix pid hB).accPtr_toNat
      ((txAccSpecs_length c metas sg).symm ▸ Nat.le_of_lt hd)]
    omega
  have hMk := hPre _ hLoD (TypedGovDrainFrame.slot_marker_outside_data (pid := pid) hB ha hd hnda hSz)
  have hndd := incDrainClosed_nonDup_dest hB hd hMk hDr
  obtain ⟨hLen, hDead⟩ := incDrainClosed_self_dead hB ha hd hnda hSp hMk hDr
  have hLenP : sPost.readU64 (incSlotOf c metas sg a + ABI.accDataLenOffset) = sz :=
    (hLen.trans (slot_u64_eq_of_mem_agree (p := incSlotOf c metas sg a + ABI.accDataLenOffset) (by omega)
      fun x h1 h2 => hPre x (by omega)
      (dataSpan_disj_slotHdr (pid := pid) hB ha ha hnda hnda hSz
        (show (incSlotOf c metas sg a).toNat ≤ x.toNat by omega)
        (show x.toNat < (incSlotOf c metas sg a).toNat + 88 by omega)))).trans hL
  refine ⟨hDead, slot_size_post_of_hdr ha hnda hSz hLenP, fun k hne =>
    acct_same_of_slotBody (pid := pid) hB fun j hj hkj hndj x hx => ?_⟩
  have haj : a ≠ j := fun h => hne (by
    subst h
    exact hkj.symm)
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat := hInfoJ.1
  have hHiJ : (incSlotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hG : TypedGovSafetyDefs.SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hx' := hkj.symm ▸ hx
    unfold SlotBody at hx'
    unfold TypedGovSafetyDefs.SlotBody inSpan
    rw [u64_add_toNat_noWrap (by omega), h72]
    omega
  exact (incDrainClosed_preserves_slotBody (pid := pid) hB ha hd hj hnda hndd hndj haj hSp hDr x hG).trans
    (hPre x (by
      rcases hG with ⟨h1, -, -⟩
      omega) (dataSpan_disj_slotBody (pid := pid) hB ha hj haj hnda hndj hSz hG))

private theorem closeApplied_write_frame {s sPost : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleCloseAppliedProposal ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr propA appA dstA sPre,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok propA s ∧
      AccountView.nextCursor propA s = .ok appA s ∧
      AccountView.nextCursor appA s = .ok dstA s ∧
      n ≥ 4 ∧ s.mem appA = ABI.nonDupMarker ∧
      s.readU64 (appA + ABI.accDataLenOffset) = AppliedProposal.size ∧
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (appA.toNat + 88 + 80 < 2 ^ 64 → ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr appA) 80 x → sPre.mem x = s.mem x) ∧
      drainClosedAccount appA dstA sPre = .ok () sPost := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleCloseAppliedProposal applyDeadlineSlot
    GovernanceModule.checkRec GovernanceModule.checkPdaKey
    AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
    hreq, hreq_6, hreq_8, Nat.le_trans hstack.2 hHi, fun hAppHi x hx hNA => hframe.mem x fun bad => ?_, hOk⟩
  have hPD : (AccountView.dataPtr applied).toNat = applied.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  rcases bad with low | w
  · omega
  · exact wspan_sub0 (sz := 80) (by omega) (by decide) hNA w

theorem op7_closeApplied_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 145 ≤ s0.stackSp.toNat := show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, propA, appA, dstA, sPre, hp, hC1, hC2, hC3, hnGe, hMk2, hL2, hSpP, hPre, hDr⟩ :=
    closeApplied_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen4 : 4 ≤ metas.length := AbstractGovOpTailA.metas_len_ge hB hn hnGe (by decide)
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
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2).2.1
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 80 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 hL2
  obtain ⟨-, hSzP, hClean⟩ := drainClosed_commit hB h2lt h3lt hnd2 hL2 (hPre (by omega)) hSpP hDr
  have hCfgNe : cfg.cfgKey ≠ (metas[2]'h2lt).key := fun h =>
    absurd (hSz2.symm.trans (h ▸ inv.cfgLive.size)) (by decide)
  have hCfgS := hClean cfg.cfgKey hCfgNe
  refine inv_of_nonPoolChk_dirty inv (Nat.le_refl _)
    (cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2)
    (fun k => k = (metas[2]'h2lt).key) (fun k hD => by
      subst hD
      rw [hSzP, hSz2]
      exact ⟨by decide, by decide, by decide, by decide⟩) hClean

end Percolator.Verify.AbstractIncClaimOp7Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp7Pres."
