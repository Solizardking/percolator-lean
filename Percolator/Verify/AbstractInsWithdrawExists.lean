import Percolator.Verify.AbstractInsWithdrawGate
/-! `handleWithdrawK_exists` (#82): forward existence of the
    insurance / buffer withdraw with its conclusion bundle. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.AbstractInsWithdrawExists

/-- Conclusion of `handleWithdrawK_exists`, with the Core opcode `op` named explicitly. -/
def WdConcl (kind op : UInt8) (s : SvmState) (input : Ptr)
    (pool receipt dex mkt destTok mint vault tokProg percProg : AccountView) (ix : LeanSVM.ByteSlice)
    (ins : UInt64) : Prop :=
  ∃ tE sPost, handleWithdrawK kind input s = .ok () sPost ∧
    WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE ∧
    tE.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    tE.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    (∃ capLimit : UInt64, capLimit.toNat = capNat (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
        (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) ∧
      tE.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) =
        (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) - s.readU64 (ix.ptr + 1)
        else s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) ∧
      tE.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) =
        (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 then
          (if s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) - s.readU64 (ix.ptr + 1) == 0
            then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) - capLimit)
        else s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))) ∧
    (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins = 0 → sPost.mem = tE.mem) ∧
    (0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
      ∃ (payout : UInt64) (u t : SvmState), payout.toNat =
          wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins ∧ sPost.mem = t.mem ∧
        CpiForwardSpec (payPre tE dex mkt pool destTok mint vault tokProg) u t
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).call percProg
          ⟨(payPre tE dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).entries
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).views 736 ∧
        memReadBytes u.mem ((withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool
          destTok mint vault tokProg).call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes payout ∧
        u.linkedCalleeProgs = tE.linkedCalleeProgs ∧
        ∀ o : UInt64, o.toNat + 8 ≤ 136 →
          sPost.readU64 (AccountView.dataPtr receipt + o) = tE.readU64 (AccountView.dataPtr receipt + o))

/-- Constructive compiled forward execution of `InsuranceModule.handleWithdrawK` for any pool kind.

    Scope. Under `WdHyps` (the `Parsed10` ten-account parse chain, the guards, stack room, cooldown/queued-exit
    windows, `WdHyps.market` and the pay-stage `PayPre` contract) it produces `tE` (the effect state) and `sPost`
    with `handleWithdrawK kind input s = .ok () sPost`, and proves:
    * `pool.totalShares` and the receipt `shares`/queue fields at `tE` (burn, pending shares, exit cap).
    * The receipt data is preserved from `tE` to `sPost` (`WdConcl`, last conjunct).
    * for `payout = 0`, `sPost.mem = tE.mem`, and for `payout > 0` the exact forwarded 9-byte CPI
      `[op] ++ u64ToLeBytes payout` as a `CpiForwardSpec`, with `sPost.mem = t.mem` of that call.
    It does not by itself state SPL balances or `pool.totalShares` at `sPost`, see `AbstractInsWithdrawPayment`. -/
theorem handleWithdrawK_exists {kind : UInt8} (op : UInt8) (hop : poolWithdrawOp kind = op) {s : SvmState}
    {input : Ptr} {n : UInt64} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl kind op s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins := by
  let pD := AccountView.dataPtr pool
  let rD := AccountView.dataPtr receipt
  let burn := s.readU64 (ix.ptr + 1)
  obtain ⟨P, G, room, al, hr, hp, hd, cool, delayed, hIns, minOk, hPay⟩ := H
  subst hop
  unfold WdConcl
  rw [handler_eq, bind_run P.parse]
  dsimp only
  rw [bind_same (guard P.ok), bind_same P.c1, bind_same P.c2, bind_same P.c3, bind_same P.c4, bind_same P.c5,
    bind_same P.c6, bind_same P.c7, bind_same P.c8, bind_same P.c9, wdGuard_run G]
  have hp' : inAccMem (pD + InsPoolOff.totalShares) 8 := inAcc_sub hp _ 8 (by decide)
  have iR : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inAccMem (rD + o) 8 := fun o ho => inAcc_sub hr o 8 ho
  obtain ⟨t, hGate, k1, al1, room1⟩ := wdGate_run (m := 7) (pData := pD) (rData := rD) (room.mono (by omega)) al
    (fun hc => ⟨iR _ (by decide), cool hc⟩)
  have eD := rd64 k1.2.1 (clr (inAcc_sub hp InsPoolOff.withdrawDelaySlots 8 (by decide)))
  have eN := rd64 k1.2.1 (clr (iR InsRecOff.pendingWithdrawShares (by decide)))
  have eX := rd64 k1.2.1 (clr (iR InsRecOff.exitCapPayout (by decide)))
  obtain ⟨capL, tC, hCap, k2, roomC, capPos, capNeg⟩ := wdCap_run (m := 7) (pData := pD) (rData := rD) room1 al1 (by
      rw [eD, eN, eX, rd64 k1.2.1 (clr (iR _ (by decide))), k1.1.slot]
      exact fun hdel => ⟨(delayed hdel).1, (delayed hdel).2.1, (delayed hdel).2.2, iR _ (by decide),
        mulDiv_bound (delayed hdel).2.1⟩)
  rw [hGate, hCap, eD]
  have m12 : MemStackOr s tC (fun _ => False) := (k1.2.1.trans_union k2.2.1).weaken fun _ h => h.elim id id
  obtain ⟨q, tM, run, qv, hPost, kE, memM⟩ := wdPost_run (hIns tC m12) (roomC.mono (by omega)) hr hp'
    (UInt64.pos_iff_ne_zero.mp G.totPos) (UInt64.le_trans G.burnLeCur G.curLeTot)
  rw [hPost]
  have K := ((k1.trans k2).trans kE).weaken (V := Wfoot rD pD) (l := 96)
    (fun x h => h.elim (fun h => h.elim (fun f => f.elim) fun f => f.elim) id) (by omega)
  have memS : MemStackOr s tM (fun _ => False) := (m12.trans_union memM).weaken fun _ h => h.elim id id
  have hcap : capL.toNat = capNat (s.readU64 (pD + InsPoolOff.withdrawDelaySlots)) burn
      (s.readU64 (rD + InsRecOff.exitCapPayout)) (s.readU64 (rD + InsRecOff.pendingWithdrawShares)) := by
    rw [capNat, ← eD, ← eN, ← eX]
    split
    next h => exact capPos h
    next h => exact (capNeg h).symm ▸ rfl
  have hpay : (if q ≤ capL then q else capL).toNat = wdPayNat s ix pD rD ins := by
    rw [wdPayNat, ← qv, ← hcap, Nat.min_def, apply_ite UInt64.toNat]
    simp only [UInt64.le_iff_toNat_le]
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (hpay ▸ minOk))]
  obtain ⟨pc1, pc2⟩ := eff_pc (tM := tM) (pData := pD) (burn := burn) hr hp' hd
  rw [rd64 memS (clr (iR InsRecOff.pendingWithdrawShares (by decide)))] at pc1 pc2
  rw [rd64 memS (clr (iR InsRecOff.exitCapPayout (by decide)))] at pc2
  by_cases hz : 0 < wdPayNat s ix pD rD ins
  · have pp := hPay _ K hz
    obtain ⟨u, t', sP, hrun, hmem, spec, bytes, lk⟩ := wdPay_pos (UInt64.lt_iff_toNat_lt.mpr (hpay.symm ▸ hz))
      pp.wDx pp.wMk pp.wDt pp.wVl pp.tok pp.room pp.bump pp.static (pp.callee _ hpay)
    exact ⟨_, sP, hrun, K, (eff_reads hr hp' hd).1, (eff_reads hr hp' hd).2, ⟨capL, hcap, pc1, pc2⟩,
      fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp hz),
      fun _ => ⟨_, u, t', hpay, hmem, spec, bytes, lk, recFrame (kind := kind) pp hr spec hmem⟩⟩
  · rw [show (if q ≤ capL then q else capL) = 0 from UInt64.toNat_inj.mp (hpay.trans (Nat.eq_zero_of_not_pos hz))]
    obtain ⟨sP, hrun, hmem, -⟩ := wdPay_zero
    exact ⟨_, sP, hrun, K, (eff_reads hr hp' hd).1, (eff_reads hr hp' hd).2, ⟨capL, hcap, pc1, pc2⟩, fun _ => hmem,
      fun h => absurd h hz⟩

/-- `kind = 0`: the Insurance pool, Core `WithdrawInsurance`. -/
theorem handleWithdrawInsurance_exists {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl 0 IxOp.withdrawInsurance s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins :=
  handleWithdrawK_exists _ rfl H

/-- `kind = 1`: the Buffer pool, Core `WithdrawBuffer`. -/
theorem handleWithdrawBuffer_exists {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl 1 IxOp.withdrawBuffer s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins :=
  handleWithdrawK_exists _ rfl H

end Percolator.Verify.AbstractInsWithdrawExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawExists."
