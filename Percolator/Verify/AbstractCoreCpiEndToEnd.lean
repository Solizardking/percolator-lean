import Percolator.Verify.AbstractCoreCpiPayContract
import Percolator.Verify.AbstractCoreCpiMono

/-! End-to-end #82-A composition: module to compiled Core to SPL pool withdrawal. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractInsWithdrawPayment

/-- Complete concrete initial-state hypotheses for an end-to-end #82-A `InsuranceModule.handleWithdrawK`
    execution (zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra` hypotheses). -/
structure EndToEndPoolHyps (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  room : StackRoom s (96 + 56 + 736 + 1)
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolHdr : inAccMem pool 88
  poolMem : inAccMem (AccountView.dataPtr pool) 168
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
  mktPoolDisj : spansDisjoint mkt (88 + MktOff.size) pool (88 + InsPoolOff.size)
  mktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr
  mktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset)
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)
  mktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff kind) = ins
  percMem : inAccMem percProg 88
  handler : ∃ fallback, s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true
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
  poolPda : pdaDerive (insSeedBytes (poolTag kind) (readPubkey s (AccountView.keyPtr mkt))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)))
    s.callerProgramId = pubkeyToBytes (accKey s pool)
  poolOffCurve : ConcreteIsOffCurvePda (accKey s pool)
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    (AccountView.dataPtr receipt).toNat + 136 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr receipt).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  percClear : ((AccountView.dataPtr receipt).toNat + 136 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr receipt).toNat) ∧
    ((AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
  coreCpi : ∀ payout : UInt64,
    payout.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
    payout > 0 →
    CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg payout

section
variable {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}

/-- Initial market facts remain valid across every stack-only frame used before payout. -/
private theorem endToEnd_market
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (t : SvmState) (mem : MemStackOr s t (fun _ => False)) :
    wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t := by
  have cm : Clear (fun _ => False) mkt 88 := ⟨H.mktHdr, fun _ _ h => h⟩
  have cd : Clear (fun _ => False) (AccountView.dataPtr mkt) MktOff.size.toNat := ⟨H.mktMem, fun _ _ h => h⟩
  have cp : Clear (fun _ => False) (AccountView.dataPtr pool) 168 := ⟨H.poolMem, fun _ _ h => h⟩
  have ck : Clear (fun _ => False) percProg 88 := ⟨H.percMem, fun _ _ h => h⟩
  have own : readPubkey t (AccountView.ownerPtr mkt) = readPubkey t percProg.keyPtr := by
    change readPubkey t (mkt + ABI.accOwnerOffset) = readPubkey t (percProg + ABI.accKeyOffset)
    rw [rdPk mem (cm.sub ABI.accOwnerOffset 32 (by decide)), rdPk mem (ck.sub ABI.accKeyOffset 32 (by decide))]
    exact H.mktOwn
  have hOwn : pubkeyEq (AccountView.ownerPtr mkt) percProg.keyPtr t = .ok true t :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [own], rfl⟩
  unfold wdIns
  rw [bind_run hOwn]
  simp only [AccountView.dataLen, loadU32, loadU64, rawLoadU32, rawLoadU64, bind, SolanaM.bind, pure,
    rd64 mem (cm.sub ABI.accDataLenOffset 8 (by decide)), rd32 mem (cd.sub MktOff.magic 4 (by decide)),
    rd64 mem (cd.sub MktOff.marketId 8 (by decide)), rd64 mem (cp.sub InsPoolOff.marketId 8 (by decide)),
    H.mktMagic, H.mktId]
  simp [H.mktLen, rd64 mem (cd.sub (poolCashOff kind) 8 (pool_off_fits kind).2.1), H.mktCash]

private theorem endToEnd_wdDisjoint
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat := by
  have := UInt64.le_iff_toNat_le.mp H.guards.poolLen
  have := H.poolMem.2
  have := u64_add_toNat_noWrap (a := AccountView.dataPtr pool) (b := InsPoolOff.totalShares) (by uomega)
  have := dataPtr_toNat_of_lt (a := pool) H.poolHdr.2
  exact (H.recOut pool (by simp)).elim (fun _ => Or.inr (by uomega)) (fun _ => Or.inl (by uomega))

private theorem endToEnd_payPre_and_extra {tE : SvmState}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (K : WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE)
    (pos : 0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) :
    PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
      (AccountView.dataPtr receipt) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) ∧
    PayExtra kind tE percProg dex mkt pool destTok mint vault tokProg (AccountView.dataPtr receipt)
      (AccountView.dataPtr pool) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) := by
  have hPayLt : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (mulDiv_bound (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
      (UInt64.le_iff_toNat_le.mp H.guards.burnLeCur) (UInt64.le_iff_toNat_le.mp H.guards.curLeTot))))
  have hp0Nat : (UInt64.ofNat (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)).toNat =
      wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayLt]
  have Cs := H.coreCpi _ hp0Nat (UInt64.lt_iff_toNat_lt.mpr (by uomega))
  obtain ⟨hAcc6, hAcc7, hCd, hDl, hBump⟩ := clear7_and_acc Cs H.poolMem H.guards.poolLen H.recOut H.poolOut
  have hMkKey : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) (AccountView.keyPtr mkt) 32 :=
    (hAcc7 mkt (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
  let P := payPre tE dex mkt pool destTok mint vault tokProg
  obtain ⟨cfgP, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
  have cfgSP : SameCfg s P := cfgP.trans K.1
  have memSP : MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) :=
    (K.2.1.trans_union memP).weaken fun _ hx => hx.elim id fun f => f.elim
  have hP := hdr_reads memSP (Nat.le_refl 88) hAcc7
  have hPercClr : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) percProg.keyPtr 32 :=
    clear_of_disj (inAcc_sub H.percMem ABI.accKeyOffset 32 (by decide)) H.percClear.1.symm H.percClear.2.symm
  have hSPHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    le_of_eq_of_le (u64_sub_toNat_noWrap (b := 56) (Nat.le_trans (by decide) hRoomE.1))
      (Nat.le_trans (Nat.sub_le _ _) hRoomE.2)
  obtain ⟨fallback, hHandS⟩ := H.handler
  have hHandP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback := by
    rw [cfgSP.handler, hHandS, show accKey P percProg = accKey s percProg from rdPk memSP hPercClr]
  have hE := hdr_reads K.2.1 (Nat.le_refl 88) hAcc7
  have CP := fun payout hp => corePoolCpiPremises_mono (H.coreCpi payout hp (UInt64.lt_iff_toNat_lt.mpr (by uomega)))
    H.poolMem H.guards.poolLen H.recOut H.poolOut cfgSP memSP hPercClr
  have CP0 := CP _ hp0Nat
  have hCashFit := (pool_off_fits kind).2.1
  refine ⟨
    { wDx := (hE dex (by simp)).2.2.2.symm ▸ H.wDex, wMk := (hE mkt (by simp)).2.2.2.symm ▸ H.wMkt
      wDt := (hE destTok (by simp)).2.2.2.symm ▸ H.wDest, wVl := (hE vault (by simp)).2.2.2.symm ▸ H.wVault
      tok := (hE tokProg (by simp)).1.trans Cs.tokId
      room := hRoomE, bump := hBump.1
      static := (rd8 K.2.1 hBump).symm ▸ CpiStatic.mono
        ⟨Cs.mems, H.callerSlots, Cs.nodup, H.wCallerDex, H.wCallerMkt, H.wCallerDest, H.wCallerVault,
          hMkKey.1, hCd.1, hDl.1, H.callerLen, H.poolPda, H.poolOffCurve, H.noBase⟩ K.1 K.2.1 hAcc7 hMkKey hCd hDl
      recOut := fun a ha => Or.inr ⟨(CP0.lens a ha).1, (hP a ha).2.2.1.symm ▸ H.recOut a ha⟩
      callee := fun payout hp => core_discharges_CalleeOk hSPHi H.percMem hHandP (CP payout hp) },
    { facts :=
        { lens := fun b hb => CP0.lens b (by grind)
          vFit := CP0.vaultSz.symm ▸ (by decide : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (165 : UInt64).toNat)
          dFit := CP0.destSz.symm ▸ (by decide : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (165 : UInt64).toNat)
          mFit := CP0.mktLen.symm ▸ hCashFit
          poolOut := fun a ha =>
            Or.inr ⟨(CP0.lens a (mem6_to_mem7 ha)).1, (hP a (mem6_to_mem7 ha)).2.2.1.symm ▸ H.poolOut a ha⟩ }
      contract := fun _ _ => core_discharges_PayContract hSPHi H.percMem hHandP
        ⟨CP0.tokId, CP0.mems, CP0.nodup, CP0.lens, CP0.slotsDisj,
          CP0.vaultSz.symm ▸ Nat.le_refl 165, CP0.destSz.symm ▸ Nat.le_refl 165, CP0.mktLen.symm ▸ hCashFit⟩
      vBal := clear_accData (hAcc6 vault (by simp)) (len := 165) (Cs.vaultSz.symm ▸ Nat.le_refl 165) (by decide)
      dBal := clear_accData (hAcc6 destTok (by simp)) (len := 165) (Cs.destSz.symm ▸ Nat.le_refl 165) (by decide)
      cash := clear_accData (hAcc6 mkt (by simp)) (len := 464) (Cs.mktLen.symm ▸ Nat.le_refl 464) hCashFit
      prog := hPercClr }⟩

/-- **End-to-End Composition (#82-A, generic pool kind)**: under concrete module-level and Core/SPL
    preconditions `EndToEndPoolHyps` (with zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra`
    hypotheses), `InsuranceModule.handleWithdrawK` executes constructively, burns receipt & pool shares,
    and when `wdPayNat > 0` dispatches compiled `Percolator.Core.dispatch` → SPL `TransferChecked`, debiting
    vault & market cash and crediting destination by exact `payout`. -/
theorem handleWithdrawK_end_to_end
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl kind s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists
    { parsed := H.parsed, guards := H.guards, minOk := H.minOk, room := H.room.mono (by omega)
      align := H.align, receiptMem := H.receiptMem, poolMem := H.poolMem
      disjoint := endToEnd_wdDisjoint H, cooled := H.cooled, delayed := H.delayed
      market := endToEnd_market H, pay := fun _ K pos => (endToEnd_payPre_and_extra H K pos).1 }
    (fun _ K pos => (endToEnd_payPre_and_extra H K pos).2) H.link

/-- **End-to-End Composition (#82-A Insurance Pool, `kind = 0`)**: zero assumed CPI contracts. -/
theorem handleWithdrawInsurance_end_to_end
    (H : EndToEndPoolHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H

/-- **End-to-End Composition (#82-A Buffer Pool, `kind = 1`)**: zero assumed CPI contracts. -/
theorem handleWithdrawBuffer_end_to_end
    (H : EndToEndPoolHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H

/-- The module's pool-kind selector composes with the discharged generic withdrawal. -/
theorem handleWithdraw_end_to_end
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
  ∃ sPost, handleWithdraw input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) := by
  obtain ⟨t, run, post⟩ := handleWithdrawK_end_to_end H
  have hn : n ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 10)
    ((Bool.and_eq_true _ _).mp H.parsed.ok |>.1 |> of_decide_eq_true)
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp H.guards.poolLen))
  have peek : peekPoolKind input s = .ok kind s := by
    unfold peekPoolKind
    rw [bind_run H.parsed.parse]
    simp only [AccountView.dataLen, rawLoadU64, bind, SolanaM.bind, hn, hl, decide_true,
      Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, kindByte]
  exact ⟨t, bind_step peek run, post⟩

end

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
