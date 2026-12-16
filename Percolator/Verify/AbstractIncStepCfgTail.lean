import Percolator.Verify.TypedIncCfgPrefix
import Percolator.Verify.AbstractIncStepBase

/-! # Frame Helpers for Incentives Ops `4` (`ApplyGovProposal`) and `8` (`VetoPendingActivation`) -/

namespace Percolator.Verify.AbstractIncStepCfgTail

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.TypedIncCfgPrefix Percolator.Verify.AbstractIncStepBase

theorem finish_cfg_tail_frame {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState} {W : Ptr → Prop}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (hFr : SymExec.SymFrame W (serializeTx c metas sg ix cfg.incProg) sPost)
    (hW : ∀ x, W x →
      (inSpan (AccountView.dataPtr (slotOf c metas sg 0)) 208 x ∧
        (slotOf c metas sg 0).toNat + 248 ≤ x.toNat) ∨
      (∃ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false ∧
        ((c.acctOrEmpty (metas[i]'hi).key).data.size = 80 ∨
          (c.acctOrEmpty (metas[i]'hi).key).data.size = 144) ∧
        inSpan (AccountView.dataPtr (slotOf c metas sg i))
          (UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size) x)) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
  have hDisjHdr : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, (slotOf c metas sg j).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 →
        sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x := fun j hj hndj x hx1 hx2 => by
    have hInfoJ := serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj
    have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
    refine hFr.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) fun hw => ?_
    rcases hW x hw with ⟨hIn0, _⟩ | ⟨i, hi, hndi, hSzI, hInI⟩
    · exact dataSpan_disj_slotHdr (pid := cfg.incProg) (sz := 208) hB h0lt hj hnd0 hndj hSz0 hx1 hx2 hIn0
    · have hSmall := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have hSzN : (c.acctOrEmpty (metas[i]'hi).key).data.size =
          (UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size).toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact dataSpan_disj_slotHdr (pid := cfg.incProg) hB hi hj hndi hndj hSzN hx1 hx2 hInI
  have hPostSz : ∀ k, ((commitTx c metas sg sPost).acctOrEmpty k).data.size =
      (c.acctOrEmpty k).data.size := fun k => by
    rcases commitTx_accts_cases c metas sg sPost k with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp [Chain.acctOrEmpty, hEq]
    · have hInfoJ := serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj
      have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLJ : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hLenJP : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        (readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hDisjHdr j hj hndj x (by omega) (by omega)).trans hInfoJ.2.2.2.2.2.2.1
      have hSmall := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [Chain.acctOrEmpty, hSlot]
      dsimp only
      dsimp only [slotOf] at hLenJP
      rw [readChainAcctFromSlot_size, hLenJP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hkj]
  have hSameOf : ∀ k, ((c.acctOrEmpty k).data.size = 82 ∨ (c.acctOrEmpty k).data.size = 104 ∨
      (c.acctOrEmpty k).data.size = 160 ∨ ((metas[0]'h0lt).key ≠ k ∧ (c.acctOrEmpty k).data.size = 208)) →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hKind =>
    commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hFr fun x hx hw => by
        rcases hW x hw with ⟨hIn0, _⟩ | ⟨i, hi, hndi, hSzI, hInI⟩
        · have h0j : 0 ≠ j := fun e => by
            subst e
            rcases hKind with h | h | h | ⟨hne, _⟩
            · rw [← hkj, hSz0] at h
              cases h
            · rw [← hkj, hSz0] at h
              cases h
            · rw [← hkj, hSz0] at h
              cases h
            · exact hne hkj
          exact dataSpan_disj_slotBody (pid := cfg.incProg) (sz := 208) hB h0lt hj h0j hnd0 hndj hSz0 hx hIn0
        · have hij : i ≠ j := fun e => by
            subst e
            rw [hkj] at hSzI
            rcases hKind with h | h | h | ⟨_, h⟩
            all_goals omega
          have hSmall := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
          have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          have hSzN : (c.acctOrEmpty (metas[i]'hi).key).data.size =
              (UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size).toNat := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact dataSpan_disj_slotBody (pid := cfg.incProg) hB hi hj hij hndi hndj hSzN hx hInI
  have hS0Mem : ∀ x, (slotOf c metas sg 0).toNat + 40 ≤ x.toNat →
      x.toNat < (slotOf c metas sg 0).toNat + 248 →
      x.toNat < (slotOf c metas sg 0).toNat + 72 ∨ (slotOf c metas sg 0).toNat + 80 ≤ x.toNat →
      sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x := fun x hx1 hx2 hxL => by
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    refine hFr.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) fun hw => ?_
    rcases hW x hw with ⟨_, hGe⟩ | ⟨i, hi, hndi, hSzI, hInI⟩
    · omega
    · have hi0 : i ≠ 0 := fun e => by
        subst e
        omega
      have hSmall := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have hSzN : (c.acctOrEmpty (metas[i]'hi).key).data.size =
          (UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size).toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hBody : SlotBody (slotOf c metas sg 0) (c.acctOrEmpty (metas[0]'h0lt).key).data.size x :=
        ⟨by omega, by omega, fun hL => by
          have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          unfold inSpan at hL
          rw [u64_add_toNat_noWrap (by omega), h72] at hL
          omega⟩
      exact dataSpan_disj_slotBody (pid := cfg.incProg) hB hi h0lt hi0 hndi hnd0 hSzN hBody hInI
  exact inc_preserve_from_cfg_tail_writes hC hPS hB h0lt hnd0 hSz0 hPostSz hSameOf hS0Mem

theorem cfg_wspan_tail {p x : Ptr} {off : UInt64} {w : Nat}
    (hHi : p.toNat + 88 + IncentiveConfig.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hOffLo : 160 ≤ off.toNat) (hFit : off.toNat + w ≤ 208)
    (hW : SymExec.WSpan (AccountView.dataPtr p + off) w x) :
    inSpan (AccountView.dataPtr p) 208 x ∧ p.toNat + 248 ≤ x.toNat := by
  have h208 : IncentiveConfig.size.toNat = 208 := rfl
  have hIn := field_wspan_in_data (sz := IncentiveConfig.size) hHi hFit hW
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hAdd : (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPD]
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hW
  have hSub := UInt64.toNat_sub x (AccountView.dataPtr p + off)
  by_cases hGe : p.toNat + 88 + off.toNat ≤ x.toNat
  · exact ⟨hIn, by omega⟩
  · have hLt : x.toNat < (AccountView.dataPtr p + off).toNat := by omega
    have hMod : (2 ^ 64 - (AccountView.dataPtr p + off).toNat + x.toNat) % 2 ^ 64 =
        2 ^ 64 - (AccountView.dataPtr p + off).toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hSub
    omega

theorem target_nonDup_size_after_applied {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sMid : SvmState} {W : Ptr → Prop}
    (hB : AgaveTxBounds c metas sg ix) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 80)
    (hFr : SymExec.SymFrame W (serializeTx c metas sg ix pid) sMid)
    (hW : ∀ x, W x → inSpan (AccountView.dataPtr (slotOf c metas sg 2)) 80 x)
    (hMk : sMid.readU8 (slotOf c metas sg 3) = ABI.nonDupMarker)
    (hLen : sMid.readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) = IncentiveTarget.size) :
    ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false ∧
    (c.acctOrEmpty (metas[3]'h3lt).key).data.size = 144 := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have h3le : 3 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ (by omega)
  have hLo3 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 3).toNat := by
    rw [hv.accPtr_toNat h3le]
    omega
  have hMkEq : sMid.mem (slotOf c metas sg 3) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg 3) :=
    hFr.mem _ fun hBad => hBad.elim (by
      rw [hSp0]
      omega) fun hw =>
      TypedGovDrainFrame.slot_marker_outside_data (pid := pid) (sz := 80) hB h2lt h3lt hnd2 hSz2 (hW _ hw)
  have hnd3 := nonDup_of_mem_marker (pid := pid) hB h3lt (hMkEq.symm.trans hMk)
  have hInfo3 := serializeTx_slot_info c metas sg ix pid hB h3lt hnd3
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hL3 : (slotOf c metas sg 3 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 3).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hLenEq : sMid.readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hFr.mem x fun hBad => hBad.elim (by
      unfold inSpan at hx
      rw [hSp0]
      omega) fun hw => by
      unfold inSpan at hx
      exact dataSpan_disj_slotHdr (pid := pid) (sz := 80) hB h2lt h3lt hnd2 hnd3 hSz2 (by omega) (by omega) (hW x hw)
  exact ⟨hnd3, slot_size_of_read hB h3lt hnd3 (hLenEq.symm.trans hLen)⟩

end Percolator.Verify.AbstractIncStepCfgTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepCfgTail."
