import Percolator.Verify.TypedRewardOpenWitnessDisp

/-!
Full forward execution of `RewardModule.dispatch` Op 1 (`handleStartEpoch`) under the real
linked Core CPI handler (`rewardLinkedCpi`), composing `accs7_stores_exec`,
`claimBody_linked_succeeds` (`pulled = 500 > 0`), `startEpochTail_exec`, and
`startEpoch_disp_of_seq`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessStart

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessMarshal
open Percolator.Verify.TypedRewardOpenWitnessCpi
open Percolator.Verify.TypedRewardOpenWitnessExec
open Percolator.Verify.TypedRewardOpenWitnessPre
open Percolator.Verify.TypedRewardOpenWitnessDisp

private theorem dp_off_bounds {a : AccountView} {off : UInt64} {len w : Nat}
    (hm : inAccMem a 88) (hl : a.dataPtr.toNat + len + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hof : off.toNat + w ≤ len) :
    STACK_MEM_HI.toNat ≤ (a.dataPtr + off).toNat ∧ (a.dataPtr + off).toNat + w ≤ 2 ^ 64 := by
  have h1 := hm.1
  have h2 := hm.2
  have hD0 : a.dataPtr.toNat = a.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDO : (a.dataPtr + off).toNat = a.dataPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  omega

theorem startEpoch_linked_dispatch_full {s : SvmState}
    {cfg ep dex mkt auth mint vault qVault tok prog : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : StartLinkedPre s cfg ep dex mkt auth mint vault qVault tok prog ix progId) :
    ∃ sPost, RewardModule.dispatch ACC_MEM_LO s = .ok () sPost ∧
      sPost.readU64 (qVault.dataPtr + 64) = 510 ∧
      sPost.readU64 (cfg.dataPtr + RewOff.activeQuote) = 510 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.quotePot) = 510 ∧
      sPost.readU64 (vault.dataPtr + 64) = 500 ∧
      sPost.readU64 (mkt.dataPtr + MktOff.rewardAccrued) = 0 ∧
      sPost.readU64 (cfg + ABI.accDataLenOffset) = s.readU64 (cfg + ABI.accDataLenOffset) ∧
      sPost.readU64 (ep + ABI.accDataLenOffset) = s.readU64 (ep + ABI.accDataLenOffset) ∧
      sPost.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) ∧
      sPost.readU64 (vault + ABI.accDataLenOffset) = s.readU64 (vault + ABI.accDataLenOffset) ∧
      sPost.readU64 (qVault + ABI.accDataLenOffset) = s.readU64 (qVault + ABI.accDataLenOffset) ∧
      sPost.readU64 (ep.dataPtr + EpochOff.epochId) = 1 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.virtBids) = 510 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.endSlot) = 21 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.quotePaid) = 0 ∧
      sPost.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = 0 := by
  obtain ⟨sMid, hA7, hSpM, hSlM, hTxM, hHdM, hCpM, hBsM, hLkM, hPrM,
    hR0, hR1, hR2, hR3, hR4, hR5, hR6, hOutM⟩ :=
    accs7_stores_exec dex mkt auth mint vault qVault tok s H.sp
  have hPmid := pre_transport H.progMem hTxM hOutM H.claimPre
  have hKeyM (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, qVault, tok]) :
      accKey sMid a = accKey s a := agree_key (H.claimPre.mems a ha) hOutM
  have hCfgK : readPubkey sMid cfg.keyPtr = accKey s cfg := agree_key H.cfgMem hOutM
  have hProgK : accKey sMid prog = accKey s prog := agree_key H.progMem hOutM
  have hCwM (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, qVault, tok])
      (hw : SplTokenSpecs.accCallerWritable s a = true) :
      SplTokenSpecs.accCallerWritable sMid a = true := by
    have hm := H.claimPre.mems a ha
    have h1 := hm.1
    have h2 := hm.2
    have hW : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 :=
      u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
    unfold SplTokenSpecs.accCallerWritable at hw ⊢
    rw [hPrM, hOutM _ (by omega)]
    exact hw
  have hSlotsM (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, qVault, tok]) :
      CallerAccount sMid a := by
    have hs := H.slots7 a ha
    exact ⟨hs.1, hs.2.1, by
      rw [hPrM]
      exact hs.2.2⟩
  have hCfgLo : STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat := by
    have h1 := H.cfgMem.1
    have h2 := H.cfgMem.2
    have hK : cfg.keyPtr.toNat = cfg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    omega
  have hCfgNW : cfg.keyPtr.toNat + 32 < 2 ^ 64 := by
    have h2 := H.cfgMem.2
    have hK : cfg.keyPtr.toNat = cfg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    omega
  obtain ⟨t, hClaim, hDst', hVlt', hMkt', hDLq, hDLv, hDLm, hSpT, hSlT, _, hOutT⟩ :=
    claimBody_linked_succeeds (s := sMid) (prog := prog) (dex := dex) (mkt := mkt) (auth := auth)
      (mint := mint) (vault := vault) (dest := qVault) (tok := tok) (amount := 500)
      (cfg := cfg.keyPtr) (bump := 0)
      (by
        unfold StackRoom
        rw [hSpM]
        decide)
      (by
        rw [hSpM]
        decide)
      H.progMem hCfgLo hCfgNW (hCpM.symm ▸ H.callerL) (hBsM.trans H.baseNone)
      (by
        rw [hLkM, hProgK]
        exact H.linked)
      (by
        rw [hHdM, hProgK]
        exact H.handler)
      (hCwM dex (by simp) H.cw0) (hCwM mkt (by simp) H.cw1)
      (hCwM vault (by simp) H.cw4) (hCwM qVault (by simp) H.cw5) hSlotsM
      (by
        rw [hCpM, hCfgK, hKeyM auth (by simp)]
        exact H.rewPda)
      (by
        rw [hKeyM auth (by simp)]
        exact H.rewOff)
      hPmid
  have hCpiRun : cpiClaimReward prog (STACK_MEM_HI - 56) 500 cfg.keyPtr 0 sMid = .ok () t := by
    rw [claimBody_eq, hR0, hR1, hR2, hR3, hR4, hR5, hR6]
    exact hClaim
  have hLensM (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, qVault, tok]) :
      sMid.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    agree_len (H.claimPre.mems a ha) hOutM
  have hCfgT (off : UInt64) (hof : off.toNat + 8 ≤ 400) :
      t.readU64 (cfg.dataPtr + off) = s.readU64 (cfg.dataPtr + off) := by
    have hF := H.cfgValid.field_noWrap (off := off) (w := 8) hof
    refine readU64_eq_of_mem_agree hF.2.1 fun x hx => ?_
    have hInC : inSpan cfg.dataPtr 400 x := by
      unfold inSpanNat at hx
      unfold inSpan
      have h400 : (400 : UInt64).toNat = 400 := rfl
      omega
    have hLo : STACK_MEM_HI.toNat ≤ x.toNat := by
      have h1 := H.cfgValid.1
      have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      unfold inSpanNat at hx
      omega
    exact (hOutT x hLo fun a ha => (hLensM a ha).symm ▸ H.cfgDisj7 a ha x hInC).trans (hOutM x hLo)
  have hPreQMid : sMid.readU64 (qVault.dataPtr + 64) = 10 := by
    have hl := (H.claimPre.lens qVault (by simp)).1
    rw [H.claimPre.destSz] at hl
    have hb := dp_off_bounds (H.claimPre.mems qVault (by simp)) hl (off := 64) (w := 8) (by decide)
    exact (agree_u64 hOutM hb.1 hb.2).trans H.preQ
  have hPreVMid : sMid.readU64 (vault.dataPtr + 64) = 1000 := by
    have hl := (H.claimPre.lens vault (by simp)).1
    rw [H.claimPre.vaultSz] at hl
    have hb := dp_off_bounds (H.claimPre.mems vault (by simp)) hl (off := 64) (w := 8) (by decide)
    exact (agree_u64 hOutM hb.1 hb.2).trans H.preV
  have hPreMMid : sMid.readU64 (mkt.dataPtr + MktOff.rewardAccrued) = 500 := by
    have hl := (H.claimPre.lens mkt (by simp)).1
    rw [H.claimPre.mktLen] at hl
    have hb := dp_off_bounds (H.claimPre.mems mkt (by simp)) hl
      (off := MktOff.rewardAccrued) (w := 8) (by decide)
    exact (agree_u64 hOutM hb.1 hb.2).trans H.mktRew
  rw [hPreQMid] at hDst'
  rw [hPreVMid] at hVlt'
  rw [hPreMMid] at hMkt'
  obtain ⟨sPost, hTail, hPotP, hActP, hRollP, hOutP⟩ :=
    startEpochTail_exec (hSpT.trans (congrArg (· - 632) hSpM)) (hSlT.trans (hSlM.trans H.slot))
      ((hCfgT RewOff.rolloverQuote (by decide)).trans H.cfgRoll)
      ((hCfgT RewOff.minBatchQuote (by decide)).trans H.cfgMin)
      ((hCfgT RewOff.reserveRateE6 (by decide)).trans H.cfgRate)
      ((hCfgT RewOff.epochSlots (by decide)).trans H.cfgEpSl)
      ((hCfgT RewOff.activeEpochId (by decide)).trans H.cfgActId)
      H.cfgValid H.epValid H.cfgEpDisj
  obtain ⟨hIdP, hVirtP, hEndP, hPaidP⟩ :=
    startEpochTail_extra (hSpT.trans (congrArg (· - 632) hSpM)) (hSlT.trans (hSlM.trans H.slot))
      ((hCfgT RewOff.rolloverQuote (by decide)).trans H.cfgRoll)
      ((hCfgT RewOff.minBatchQuote (by decide)).trans H.cfgMin)
      ((hCfgT RewOff.reserveRateE6 (by decide)).trans H.cfgRate)
      ((hCfgT RewOff.epochSlots (by decide)).trans H.cfgEpSl)
      ((hCfgT RewOff.activeEpochId (by decide)).trans H.cfgActId)
      H.cfgValid H.epValid H.cfgEpDisj hTail
  have hBumpM : sMid.mem (cfg.dataPtr + RewOff.pdaBump) = 0 := by
    have hB := H.cfgValid.field_noWrap (off := RewOff.pdaBump) (w := 1) (by decide)
    have hLo : STACK_MEM_HI.toNat ≤ (cfg.dataPtr + RewOff.pdaBump).toNat := by
      have := H.cfgValid.1
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    rw [hOutM _ hLo, H.cfgBump]
  have hDisp := startEpoch_disp_of_seq H hA7 hBumpM hCpiRun hDst' hTail
  have hPostRead (p : Ptr) (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64)
      (hDisj : ∀ x, inSpan p 8 x → ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x) :
      sPost.readU64 p = t.readU64 p :=
    readU64_eq_of_mem_agree hNW fun x hx => by
      have hIn : inSpan p 8 x := by
        unfold inSpanNat at hx
        unfold inSpan
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      have hD := hDisj x hIn
      exact hOutP x (by
        unfold inSpanNat at hx
        omega) hD.1 hD.2
  have hHdrT (b : AccountView) (hb : b ∈ [cfg, ep]) (hm : inAccMem b 88) :
      t.readU64 (b + ABI.accDataLenOffset) = s.readU64 (b + ABI.accDataLenOffset) := by
    have h1 := hm.1
    have h2 := hm.2
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hL : (b + ABI.accDataLenOffset).toNat = b.toNat + 80 := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    have hIn : inSpan (b + ABI.accDataLenOffset) 8 x := by
      unfold inSpanNat at hx
      unfold inSpan
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    have hLo : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpanNat at hx
      omega
    exact (hOutT x hLo fun a ha => (hLensM a ha).symm ▸ H.hdrDisj7 b hb a ha x hIn).trans (hOutM x hLo)
  have hLenP (a : AccountView) (hm : inAccMem a 88)
      (hD : ∀ x, inSpan (a + ABI.accDataLenOffset) 8 x →
        ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x) :
      sPost.readU64 (a + ABI.accDataLenOffset) = t.readU64 (a + ABI.accDataLenOffset) := by
    have h1 := hm.1
    have h2 := hm.2
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hL : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact hPostRead (a + ABI.accDataLenOffset) (by omega) (by omega) hD
  have hBalP (a : AccountView) (ha : a ∈ [mkt, vault, qVault])
      (hm : inAccMem a 88) {len : Nat}
      (hl : a.dataPtr.toNat + len + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) (h64 : 64 + 8 ≤ len) :
      sPost.readU64 (a.dataPtr + 64) = t.readU64 (a.dataPtr + 64) := by
    have hb := dp_off_bounds hm hl (off := 64) (w := 8) h64
    exact hPostRead (a.dataPtr + 64) hb.1 hb.2 (H.tailDisj a ha).2
  have hMktP : sPost.readU64 (mkt.dataPtr + MktOff.rewardAccrued) =
      t.readU64 (mkt.dataPtr + MktOff.rewardAccrued) := by
    have hl := (H.claimPre.lens mkt (by simp)).1
    rw [H.claimPre.mktLen] at hl
    have hb := dp_off_bounds (H.claimPre.mems mkt (by simp)) hl
      (off := MktOff.rewardAccrued) (w := 8) (by decide)
    exact hPostRead (mkt.dataPtr + MktOff.rewardAccrued) hb.1 hb.2 H.mktRewDisj
  refine ⟨sPost, hDisp,
    (hBalP qVault (by simp) (H.claimPre.mems qVault (by simp)) (by
      have := (H.claimPre.lens qVault (by simp)).1
      rw [H.claimPre.destSz] at this
      exact this) (by decide)).trans hDst',
    hActP, hPotP,
    (hBalP vault (by simp) (H.claimPre.mems vault (by simp)) (by
      have := (H.claimPre.lens vault (by simp)).1
      rw [H.claimPre.vaultSz] at this
      exact this) (by decide)).trans hVlt',
    hMktP.trans hMkt',
    (hLenP cfg H.cfgMem (H.cfgHdrDisj cfg (by simp))).trans (hHdrT cfg (by simp) H.cfgMem),
    (hLenP ep H.epMem (H.cfgHdrDisj ep (by simp))).trans (hHdrT ep (by simp) H.epMem),
    (hLenP mkt (H.claimPre.mems mkt (by simp)) (H.tailDisj mkt (by simp)).1).trans
      (hDLm.trans (hLensM mkt (by simp))),
    (hLenP vault (H.claimPre.mems vault (by simp)) (H.tailDisj vault (by simp)).1).trans
      (hDLv.trans (hLensM vault (by simp))),
    (hLenP qVault (H.claimPre.mems qVault (by simp)) (H.tailDisj qVault (by simp)).1).trans
      (hDLq.trans (hLensM qVault (by simp))),
    hIdP, hVirtP, hEndP, hPaidP, hRollP⟩

theorem startEpoch_linked_dispatch {s : SvmState}
    {cfg ep dex mkt auth mint vault qVault tok prog : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : StartLinkedPre s cfg ep dex mkt auth mint vault qVault tok prog ix progId) :
    ∃ sPost, RewardModule.dispatch ACC_MEM_LO s = .ok () sPost ∧
      sPost.readU64 (qVault.dataPtr + 64) = 510 ∧
      sPost.readU64 (cfg.dataPtr + RewOff.activeQuote) = 510 ∧
      sPost.readU64 (ep.dataPtr + EpochOff.quotePot) = 510 ∧
      sPost.readU64 (vault.dataPtr + 64) = 500 ∧
      sPost.readU64 (mkt.dataPtr + MktOff.rewardAccrued) = 0 ∧
      sPost.readU64 (cfg + ABI.accDataLenOffset) = s.readU64 (cfg + ABI.accDataLenOffset) ∧
      sPost.readU64 (ep + ABI.accDataLenOffset) = s.readU64 (ep + ABI.accDataLenOffset) ∧
      sPost.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) ∧
      sPost.readU64 (vault + ABI.accDataLenOffset) = s.readU64 (vault + ABI.accDataLenOffset) ∧
      sPost.readU64 (qVault + ABI.accDataLenOffset) = s.readU64 (qVault + ABI.accDataLenOffset) := by
  obtain ⟨sPost, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := startEpoch_linked_dispatch_full H
  exact ⟨sPost, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Percolator.Verify.TypedRewardOpenWitnessStart

#print axioms Percolator.Verify.TypedRewardOpenWitnessStart.startEpoch_linked_dispatch_full
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessStart."
