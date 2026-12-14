import Percolator.Verify.TypedInsDelayedExitDirectMono
import LeanSVM.Verify.Hygiene

/-!
# Flat Direct-Mode Hypotheses & `WdHyps 0` Builder (Issue #148)

Defines `DirectWdFlatHyps` and proves `direct_wdHyps_and_cp`, constructing `WdHyps 0` and
pre-CPI `CorePoolCpiPremises 0` transport from flat initial-state hypotheses on `s`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectHyps

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectMono

/-- Flat `.committed`-mode hypotheses for Insurance Op 2 (`Withdraw`) with positive `payout`. -/
structure DirectWdFlatHyps (s : SvmState) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) (ins payout : UInt64)
    (fallback : VerifyCpiHandler) : Prop where
  parsed : Parsed10 s ACC_MEM_LO n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  ixOp : s.mem ix.ptr = 2
  kind0 : s.readU8 (AccountView.dataPtr pool + InsPoolOff.poolKind) = 0
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins
  payEq : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins = payout.toNat
  payPos : 0 < payout.toNat
  room : StackRoom s (96 + 56 + 736 + 1)
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolHdr : inAccMem pool 88
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  poolLen : s.readU64 (pool + ABI.accDataLenOffset) = 168
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  mktHdr : inAccMem mkt 88
  mktMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat
  mktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr
  mktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset)
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)
  mktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff 0) = ins
  percMem : inAccMem percProg 88
  handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback
  linked : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  wDex : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMkt : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDest : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVault : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  wCallerDex : SplTokenSpecs.accCallerWritable s dex = true
  wCallerMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wCallerDest : SplTokenSpecs.accCallerWritable s destTok = true
  wCallerVault : SplTokenSpecs.accCallerWritable s vault = true
  poolPda : pdaDerive (insSeedBytes (poolTag 0) (readPubkey s (AccountView.keyPtr mkt))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)))
    s.callerProgramId = pubkeyToBytes (accKey s pool)
  poolOffCurve : ConcreteIsOffCurvePda (accKey s pool)
  coreNeSpl : accKey s percProg ≠ splTokenProgId
  vaultDel0 : s.readU32 (AccountView.dataPtr vault + 72) = 0
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    (AccountView.dataPtr receipt).toNat + 136 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr receipt).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
    pool.toNat + 256 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ pool.toNat
  vaultOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, tokProg],
    vault.dataPtr.toNat + 165 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ vault.dataPtr.toNat
  percOut : ((AccountView.dataPtr receipt).toNat + 136 ≤ percProg.toNat ∨
      percProg.toNat + 88 ≤ (AccountView.dataPtr receipt).toNat) ∧
    ((AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ percProg.toNat ∨
      percProg.toNat + 88 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
  coreCpi : CorePoolCpiPremises 0 s percProg dex mkt pool destTok mint vault tokProg payout

/-- Builds `WdHyps 0` plus pre-CPI `MemKeep` and `CorePoolCpiPremises 0` transport from flat hypotheses. -/
theorem direct_wdHyps_and_cp {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins payout : UInt64} {fallback : VerifyCpiHandler}
    (H : DirectWdFlatHyps s n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix ins payout fallback) :
    WdHyps 0 s ACC_MEM_LO n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins ∧
    (∀ (off : UInt64) (sz : Nat), off.toNat + sz ≤ 168 → (off.toNat + sz ≤ 16 ∨ 24 ≤ off.toNat) →
      Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) (AccountView.dataPtr pool + off) sz) ∧
    (∀ {tE : SvmState},
      WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
      let P := payPre tE dex mkt pool destTok mint vault tokProg
      P.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback ∧
      MemKeep s P percProg 88 ∧ MemKeep s P pool 88 ∧
      (∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
        MemKeep s P a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) ∧
      CorePoolCpiPremises 0 P percProg dex mkt pool destTok mint vault tokProg payout ∧
      MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool))) := by
  have hDPool := dataPtr_toNat_of_lt (a := pool) H.poolHdr.2
  have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
    have hP2 := H.poolMem.2
    rw [u64_add_toNat_noWrap (by omega), hDPool, h16]
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hAcc6Clr : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) := fun a ha => by
    have ha7 : a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
    have hMa := H.coreCpi.mems a ha7
    have hDa := dataPtr_toNat_of_lt (a := a) hMa.2
    have hLa := (H.coreCpi.lens a ha7).1
    refine clear_of_wfoot_disj ⟨hMa.1, by omega⟩ ?_ ?_
    · rcases H.recOut a ha7 with hl | hr
      · exact Or.inr hl
      · exact Or.inl (by omega)
    · rcases H.poolOut a ha with hl | hr
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  have hPoolHdrClr : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) pool 88 := by
    refine clear_of_wfoot_disj H.poolHdr ?_ (Or.inl (by omega))
    rcases H.recOut pool (by simp) with hl | hr
    · exact Or.inr hl
    · exact Or.inl (by
        have := H.poolLen
        omega)
  have hAcc7Clr : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) a 88 := fun a ha => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl => exact hPoolHdrClr
    all_goals
      have hC := (hAcc6Clr a (by simp)).sub 0 88 (by
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
      rwa [UInt64.add_zero] at hC
  have hPercClr : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) percProg 88 :=
    clear_of_wfoot_disj H.percMem H.percOut.1.symm H.percOut.2.symm
  have hPoolSub : ∀ (off : UInt64) (sz : Nat), off.toNat + sz ≤ 168 → (off.toNat + sz ≤ 16 ∨ 24 ≤ off.toNat) →
      Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) (AccountView.dataPtr pool + off) sz :=
    fun off sz hFit hDis => by
      have hP2 := H.poolMem.2
      have hNW : (AccountView.dataPtr pool + off).toNat = pool.toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hDPool]
      refine clear_of_wfoot_disj (inAcc_sub H.poolMem off sz hFit) ?_ (by omega)
      rcases H.recOut pool (by simp) with hl | hr
      · exact Or.inr (by omega)
      · exact Or.inl (by
          have := H.poolLen
          omega)
  have hMkKeyClr := (hAcc7Clr mkt (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have hCdClr := hPoolSub InsPoolOff.cooldownSlots 8 (by decide) (by decide)
  have hDlClr := hPoolSub InsPoolOff.withdrawDelaySlots 8 (by decide) (by decide)
  have hBumpClr := hPoolSub InsPoolOff.bump 1 (by decide) (by decide)
  have hStatS : CpiStatic s dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag 0) :=
    ⟨H.coreCpi.mems, H.callerSlots, H.coreCpi.nodup, H.wCallerDex, H.wCallerMkt, H.wCallerDest, H.wCallerVault,
      hMkKeyClr.1, hCdClr.1, hDlClr.1, H.callerLen, H.poolPda, H.poolOffCurve, H.noBase⟩
  have hWdDisj : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
      (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat := by
    rcases H.recOut pool (by simp) with hl | hr
    · exact Or.inr (by omega)
    · exact Or.inl (by
        have := H.poolLen
        omega)
  have hCPOf : ∀ {tE : SvmState},
      WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
      let P := payPre tE dex mkt pool destTok mint vault tokProg
      P.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback ∧
      MemKeep s P percProg 88 ∧ MemKeep s P pool 88 ∧
      (∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
        MemKeep s P a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) ∧
      CorePoolCpiPremises 0 P percProg dex mkt pool destTok mint vault tokProg payout ∧
      MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) := by
    intro tE K P
    have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
    obtain ⟨cfgP, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
    have cfgSP : SameCfg s P := cfgP.trans K.1
    have memSP : MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) :=
      (K.2.1.trans_union memP).weaken fun _ hx => hx.elim id fun f => f.elim
    have uPerc := memKeep_of_clear memSP hPercClr
    have uPool := memKeep_of_clear memSP hPoolHdrClr
    have uAcc6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
        MemKeep s P a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) := fun a ha =>
      memKeep_of_clear memSP (hAcc6Clr a ha)
    have hSPHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have h56 : (56 : UInt64).toNat = 56 := rfl
      have hR1 := hRoomE.1
      have hR2 := hRoomE.2
      have hSub : (tE.stackSp - 56).toNat = tE.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
      change (tE.stackSp - 56).toNat ≤ _
      omega
    have hPK : accKey P percProg = accKey s percProg := rdPk_u uPerc H.percMem.2 (off := ABI.accKeyOffset) (by decide)
    have hHP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback := by
      rw [cfgSP.handler, H.handler, hPK]
    exact ⟨hSPHi, hHP, uPerc, uPool, uAcc6,
      corePoolCpiPremises_direct_mono cfgSP H.coreCpi uPerc H.percMem uPool uAcc6, memSP⟩
  refine ⟨
    { parsed := H.parsed, guards := H.guards, minOk := H.minOk, room := H.room.mono (by omega),
      align := H.align, receiptMem := H.receiptMem, poolMem := H.poolMem, disjoint := hWdDisj,
      cooled := H.cooled, delayed := H.delayed,
      market := fun _ hM => wdMarket_of_flat H.mktHdr H.mktMem H.poolMem H.percMem H.mktOwn H.mktLen
        H.mktMagic H.mktId H.mktCash hM,
      pay := fun tE K _ => by
        obtain ⟨hSPHi, hHP, _, _, _, CP, memSP⟩ := hCPOf K
        have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
        have hWrE : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
            tE.readU8 (a + ABI.accIsWritableOffset) = s.readU8 (a + ABI.accIsWritableOffset) := fun a ha =>
          rd8_u (memKeep_of_clear K.2.1 (hAcc7Clr a ha)) (H.coreCpi.mems a ha).2
            (off := ABI.accIsWritableOffset) (by decide)
        have hBmpE : tE.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
            s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
          have h := rd8_u (memKeep_of_clear K.2.1 hBumpClr) hBumpClr.1.2 (off := 0) (by decide)
          rwa [UInt64.add_zero] at h
        exact
          { wDx := (hWrE dex (by simp)).symm ▸ H.wDex, wMk := (hWrE mkt (by simp)).symm ▸ H.wMkt,
            wDt := (hWrE destTok (by simp)).symm ▸ H.wDest, wVl := (hWrE vault (by simp)).symm ▸ H.wVault,
            tok := (rdPk_u (memKeep_of_clear K.2.1 (hAcc7Clr tokProg (by simp)))
              (H.coreCpi.mems tokProg (by simp)).2 (off := ABI.accKeyOffset) (by decide)).trans H.coreCpi.tokId,
            room := hRoomE, bump := hBumpClr.1,
            static := hBmpE.symm ▸ hStatS.mono K.1 K.2.1 hAcc7Clr hMkKeyClr hCdClr hDlClr,
            recOut := fun a ha => Or.inr ⟨(rd64_u (memKeep_of_clear memSP (hAcc7Clr a ha))
              (H.coreCpi.mems a ha).2 (off := ABI.accDataLenOffset) (by decide)).symm ▸ (H.coreCpi.lens a ha).1,
              (rd64_u (memKeep_of_clear memSP (hAcc7Clr a ha))
              (H.coreCpi.mems a ha).2 (off := ABI.accDataLenOffset) (by decide)).symm ▸ H.recOut a ha⟩,
            callee := fun p' hp' => by
              have hEq : p' = payout := UInt64.toNat_inj.mp (hp'.trans H.payEq)
              subst hEq
              exact core_discharges_CalleeOk hSPHi H.percMem hHP CP } },
    hPoolSub, hCPOf⟩

#print axioms direct_wdHyps_and_cp

end Percolator.Verify.TypedInsDelayedExitDirectHyps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectHyps."
