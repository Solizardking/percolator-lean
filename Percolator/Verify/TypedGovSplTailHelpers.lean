import Percolator.Verify.TypedGovOpTailC

/-!
# Shared Header-Readback and SPL-CPI Footprint Disjointness Helpers

Reusable helpers showing that writes confined to a slot's data span preserve every non-duplicate
slot's 88-byte header (`accKey`, `accOwner`, `dataLen`), and that SPL Token `TransferChecked`
write footprints on slots `k ≠ j` are disjoint from `EscrowTail slotJ`.
-/

namespace Percolator.Verify.TypedGovSplTailHelpers

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovOpTailB Percolator.Verify.TypedGovOpTailC

theorem slot_u64_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => hAg x hx.1 hx.2

theorem slot_pubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  unfold readPubkey
  rw [slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x h1 (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega)),
    slot_u64_eq_of_mem_agree (by omega) (fun x h1 h2 => hAg x (by omega) (by omega))]

theorem slot_header_eq_of_data_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k i : Nat} (hk : k < metas.length) (hi : i < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    {sz : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat)
    {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) mid)
    (hSub : ∀ x, P x → inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz x) :
    ∀ x, (slotOf c metas sg k).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg k).toNat + 88 →
      mid.mem x = (serializeTx c metas sg ix pid).mem x := by
  intro x hx1 hx2
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hLoK : ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat := hInfoK.1
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hPDi := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  refine hFr.mem x fun hBad => hBad.elim (by
    rw [hSp]
    omega) fun hP => ?_
  have hIn := hSub x hP
  unfold inSpan at hIn
  rw [hPDi] at hIn
  by_cases hEq : k = i
  · subst hEq
    omega
  · have hD : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg i).toNat ∨
      (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg k).toNat :=
      serializeTx_nonDup_disj_slots c metas sg ix pid hB hk hi hEq hndk hndi
    rcases hD with h | h
    all_goals omega

theorem header_fields_from_agree {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hHdr : ∀ x, (slotOf c metas sg k).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg k).toNat + 88 →
      mid.mem x = (serializeTx c metas sg ix pid).mem x) :
    accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
    accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
    mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHi : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hK8 : (AccountView.keyPtr (slotOf c metas sg k)).toNat = (slotOf c metas sg k).toNat + 8 := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
  have hO40 : (AccountView.ownerPtr (slotOf c metas sg k)).toNat = (slotOf c metas sg k).toNat + 40 := by
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
  have hL80 : (slotOf c metas sg k + ABI.accDataLenOffset).toNat = (slotOf c metas sg k).toNat + 80 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), h80]
  refine ⟨?_, ?_, ?_⟩
  · exact (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hHdr x (by omega) (by omega)).trans
      hInfo.2.2.2.1
  · exact (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hHdr x (by omega) (by omega)).trans
      hInfo.2.2.2.2.1
  · exact (slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hHdr x (by omega) (by omega)).trans
      hInfo.2.2.2.2.2.2.1

theorem spl_span_disj_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {k j : Nat} (hk : k < metas.length) (hj : j < metas.length) (hne : k ≠ j)
    (hkj : (metas[j]'hj).key = escrowKey)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzK : (c.acctOrEmpty (metas[k]'hk).key).data.size = 165)
    {x : Ptr} (hx : EscrowTail (slotOf c metas sg j) x) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg k) + 64) 65 x ∧
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg k) + 64) 8 x ∧
    ¬ inSpan (slotOf c metas sg k + ABI.accLamportsOffset) 8 x := by
  have hInfoK := serializeTx_slot_info c metas sg ix cfg.govProg hB hk hndk
  have hHiK : (slotOf c metas sg k).toNat + 88 + 165 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzK ▸ hInfoK.2.1
  have hPDk := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hAdd64 : (AccountView.dataPtr (slotOf c metas sg k) + 64).toNat =
      (slotOf c metas sg k).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hPDk, h64]
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have hNotFull : ¬ inSlotFull (slotOf c metas sg k) 165 x :=
    hSzK ▸ nonDup_slot_disj_escrowTail (pid := cfg.govProg) hB hk hj hne hndk hndj hSzJ hx
  unfold inSlotFull inSpanNat at hNotFull
  refine ⟨fun h => hNotFull ?_, fun h => hNotFull ?_,
    nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB hk hj hndk hndj hSzJ (by decide) hx⟩
  · unfold inSpan at h
    rw [hAdd64] at h
    have h65 : (65 : UInt64).toNat = 65 := rfl
    omega
  · unfold inSpan at h
    rw [hAdd64] at h
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

theorem size_165_of_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hEq : UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size = 165) :
    (c.acctOrEmpty (metas[k]'hk).key).data.size = 165 := by
  have hSm := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hN := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
  exact hN

theorem cpiHandlerFree_preserves_cpiHandler {α : Type} {m : SolanaM α}
    (hFree : CpiHandlerFree m) {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    s'.cpiHandler = s.cpiHandler := by
  have h2 := hFree s.cpiHandler s s' a h
  have hEq := (SvmStep.ok.inj (h.symm.trans h2)).2
  simpa using congrArg SvmState.cpiHandler hEq

theorem tokenTransferChecked_preserves_tail {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {mid sPost : SvmState} {amt : UInt64} {dec : UInt8}
    (hWf : cfg.WellFormed) (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen7 : 7 ≤ metas.length)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd6 : ((txAccSpecs c metas sg)[6]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHdr : ∀ k (hk : k < metas.length),
      ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false →
      accKey mid (slotOf c metas sg k) = (metas[k]'hk).key ∧
      accOwner mid (slotOf c metas sg k) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
      mid.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size)
    (hTokKey : accKey mid (slotOf c metas sg 6) = splTokenProgId)
    (hMidHand : mid.cpiHandler = defaultCpiHandler)
    (hSpLo : 376 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : CPI.tokenTransferChecked (slotOf c metas sg 6) (slotOf c metas sg 3)
      (slotOf c metas sg 4) (slotOf c metas sg 5) (slotOf c metas sg 2) amt dec mid = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = mid.mem x := by
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h6lt : 6 < metas.length := by omega
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hInfo3 := serializeTx_slot_info c metas sg ix cfg.govProg hB h3lt hnd3
  have hInfo4 := serializeTx_slot_info c metas sg ix cfg.govProg hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix cfg.govProg hB h5lt hnd5
  have hInfo6 := serializeTx_slot_info c metas sg ix cfg.govProg hB h6lt hnd6
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have hHi4 : (slotOf c metas sg 4).toNat + 88 + (c.acctOrEmpty (metas[4]'h4lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
  have hHi5 : (slotOf c metas sg 5).toNat + 88 + (c.acctOrEmpty (metas[5]'h5lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
  have hHi6 : (slotOf c metas sg 6).toNat + 88 + (c.acctOrEmpty (metas[6]'h6lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo6.2.1
  by_cases hSame : accKey mid (slotOf c metas sg 3) = accKey mid (slotOf c metas sg 5)
  · have hSelf := tokenTransferChecked_self_ok
      (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg) hMidHand hSpLo hSpHi
      hInfo6.1 (by omega) hTokKey hInfo3.1 (by omega) hInfo5.1 (by omega)
      hInfo4.1 (by omega) hInfo2.1 (by omega) hSame hCpi
    intro x hx
    exact hSelf.2.2.2.2.1 x (escrowTail_ge_accLo hInfoJ.1 hx)
  · have hD35 : spansDisjoint (slotOf c metas sg 3) 253 (slotOf c metas sg 5) 253 := by
      have hD : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 5).toNat ∨
        (slotOf c metas sg 5).toNat + 88 + (c.acctOrEmpty (metas[5]'h5lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 3).toNat :=
        serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h3lt h5lt (by decide) hnd3 hnd5
      have h253 : (253 : UInt64).toNat = 253 := rfl
      unfold spansDisjoint
      rcases hD with h | h
      · left
        omega
      · right
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hFr, -, hOwn3, hOwn5, hLen3, hLen5, -, -⟩ := tokenTransferChecked_general_ok
      (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.govProg) hMidHand hSpLo hSpHi
      hInfo6.1 (by omega) hTokKey hInfo3.1 (by
        rw [(hHdr 3 h3lt hnd3).2.2]
        have hSm := hB.2.1 (metas[3]'h3lt) (List.getElem_mem h3lt)
        have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      hInfo5.1 (by
        rw [(hHdr 5 h5lt hnd5).2.2]
        have hSm := hB.2.1 (metas[5]'h5lt) (List.getElem_mem h5lt)
        have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
      hInfo4.1 (by omega) hInfo2.1 (by omega) hSame hD35 hCpi
    have h3ne : 3 ≠ j := by
      intro hEq
      subst hEq
      exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans ((hHdr 3 h3lt hnd3).2.1.symm.trans hOwn3))
    have h5ne : 5 ≠ j := by
      intro hEq
      subst hEq
      exact hWf.govNeSpl ((hkj.symm ▸ hE.ownerProg).symm.trans ((hHdr 5 h5lt hnd5).2.1.symm.trans hOwn5))
    have hSz3 := size_165_of_read hB h3lt ((hHdr 3 h3lt hnd3).2.2.symm.trans hLen3)
    have hSz5 := size_165_of_read hB h5lt ((hHdr 5 h5lt hnd5).2.2.symm.trans hLen5)
    intro x hx
    refine hFr x (escrowTail_ge_accLo hInfoJ.1 hx) fun hFp => ?_
    have hD3 := spl_span_disj_tail hB hE h3lt hj h3ne hkj hnd3 hndj hSz3 hx
    have hD5 := spl_span_disj_tail hB hE h5lt hj h5ne hkj hnd5 hndj hSz5 hx
    unfold SplTransferFootprintGen at hFp
    rcases hFp with h | h | h | h
    · exact hD3.1 h
    · exact hD5.2.1 h
    · exact hD3.2.2 h
    · exact hD5.2.2 h

end Percolator.Verify.TypedGovSplTailHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSplTailHelpers."
