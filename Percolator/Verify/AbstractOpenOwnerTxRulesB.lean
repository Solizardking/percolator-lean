/-
  Percolator.Verify.AbstractOpenOwnerTxRulesB — Resolved-claim and clear-dead-leg
  compiled transaction rule extraction (`ResolvedClaimCreditStep`, `claimTransactionRules`, `clearTransactionRules`).
-/
import Percolator.Verify.AbstractOpenOwnerTxRulesA
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTxRulesB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Math
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractTradeAndLiqSpecs AbstractOpenOwnerTxRulesA

def ResolvedClaimCreditStep (d m p : Ptr) (pay pnl : UInt64) : SolanaM Unit := do
  if pay > 0 then
    let _ ← Market.sub_realizedPool m pay
    let _ ← Dex.sub_totalResidual d pay
    let _ ← PortfolioHeader.add_capital p pay
    let _ ← Dex.add_totalCapital d pay
  if pnl > 0 then
    let _ ← Market.sub_totalPosPnl m pnl

theorem resolvedClaimCredit_capital {d m p pay pnl : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (room : StackRoom s 8)
    (run : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    (PortfolioHeader.read t p).capital = (PortfolioHeader.read s p).capital + pay := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have dp := pf.dp
  have mp := pf.mp
  have low := room.1
  have high := room.2
  unfold ResolvedClaimCreditStep at run
  svm_symexec +split run
  all_goals
    first
    | have before : s₂.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff) := by
        rw [hs₂, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
          (by svm_frame_arith), hs₁,
          readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith) (by svm_frame_arith)]
      have after : t.readU64 (p + PortfolioHeader.capitalOff) = s₃.readU64 (p + PortfolioHeader.capitalOff) := by
        first
        | rw [hs₅, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
            (by svm_frame_arith), hs₄,
            readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
              (by svm_frame_arith)]
        | rw [hs₄, readU64_writeU64_disjoint_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith)
            (by svm_frame_arith)]
      change t.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff) + pay
      rw [after, hs₃, SvmState.readU64_writeU64_same, before]
    | rw [u64_eq_zero_of_not_pos hc, UInt64.add_zero]
      change t.readU64 (p + PortfolioHeader.capitalOff) = s.readU64 (p + PortfolioHeader.capitalOff)
      svm_frame_close

theorem resolvedClaimCredit_owner {d m p pay pnl : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (run : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner := by
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  have dp := pf.dp
  have mp := pf.mp
  unfold ResolvedClaimCreditStep at run
  svm_symexec +split run
  all_goals
    change readPubkey t (p + PortfolioHeader.ownerOff) = readPubkey s (p + PortfolioHeader.ownerOff)
    have fnw := (vp.mono (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat)).field_noWrap
      (off := PortfolioHeader.ownerOff) (w := 32) (by decide)
    exact readPubkey_eq_of_memEqRange fnw.2.1 fun x hx =>
      have whole := vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx
      by svm_frame_close

/-- Shared payout/credit/cleanup transition predicate for resolved-claim transactions. -/
abbrev ClaimTxCore (dex mkt pfl : AccountView) (checked : SvmState) (i pay : UInt64)
    (beforePay beforeZero afterZero afterFree post : SvmState) : Prop :=
  (8 ≤ checked.stackSp.toNat → pay.toNat =
    AbstractTradeAndLiqSpecs.resolvedPayout (Market.read checked (AccountView.dataPtr mkt))
      (AbstractTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i)) ∧
  pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr mkt)).realizedPool.toNat ∧
  ResolvedClaimCreditStep dex.dataPtr mkt.dataPtr pfl.dataPtr pay
    (AbstractTradeAndLiqSpecs.legAt checked pfl.dataPtr i).posPnl beforePay = .ok () beforeZero ∧
  (PortfolioHeader.read beforeZero pfl.dataPtr).capital =
    (PortfolioHeader.read checked pfl.dataPtr).capital + pay ∧
  Leg.set_posPnl (legPtrAt (AccountView.dataPtr pfl) i) 0 beforeZero = .ok () afterZero ∧
  freeLegIfEmpty (AccountView.dataPtr pfl) i afterZero = .ok () afterFree ∧
  sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt) afterFree = .ok () post ∧
  (if (Market.read checked (AccountView.dataPtr mkt)).resolvedDen == 0 ||
      (AbstractTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl == 0 then pure 0
    else LeanSVM.Math.mulDiv64 (AbstractTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).posPnl
      (Market.read checked (AccountView.dataPtr mkt)).resolvedNum
      (Market.read checked (AccountView.dataPtr mkt)).resolvedDen) checked = .ok pay beforePay

/-- Shared claim transaction rule body for `claimTransactionRules` and `OpenPortfolioRuleDeltaWith`. -/
abbrev ClaimTxRulesBody (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr) (parsed checked : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) checked (fun _ => False) ∧
    findLegLoop pfl.dataPtr (Market.read checked mkt.dataPtr).marketId 0 checked = .ok i checked ∧
    i.toNat < 8 ∧ (Market.read checked (AccountView.dataPtr mkt)).status = STATUS_RESOLVED ∧
    (AbstractTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).side = SIDE_FLAT ∧
    (AbstractTradeAndLiqSpecs.legAt checked (AccountView.dataPtr pfl) i).rawBasis = 0 ∧
    ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState),
      ClaimTxCore dex mkt pfl checked i pay beforePay beforeZero afterZero afterFree post

theorem claimRulesCore
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ∃ (u : DMPCtx c metas signers ix pid) (slice : LeanSVM.ByteSlice) (i : UInt64),
    let s0 := serializeTxWithCpi c metas signers ix pid cpi
    DexMarketPortfolioAccs.unpack ACC_MEM_LO s0 =
      .ok (u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr) s0 ∧
    findLegLoop (AccountView.dataPtr (u.b.slotPtr 2))
      (Market.read s0 (AccountView.dataPtr (u.b.slotPtr 1))).marketId 0 s0 = .ok i s0 ∧
    i.toNat < 8 ∧ (Market.read s0 (AccountView.dataPtr (u.b.slotPtr 1))).status = STATUS_RESOLVED ∧
    (AbstractTradeAndLiqSpecs.legAt s0 (AccountView.dataPtr (u.b.slotPtr 2)) i).side = SIDE_FLAT ∧
    (AbstractTradeAndLiqSpecs.legAt s0 (AccountView.dataPtr (u.b.slotPtr 2)) i).rawBasis = 0 ∧
    ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState),
      MemStackOr s0 beforePay (fun _ => False) ∧ StackRoom beforePay 2000 ∧
      ClaimTxCore (u.b.slotPtr 0) (u.b.slotPtr 1) (u.b.slotPtr 2)
        s0 i pay beforePay beforeZero afterZero afterFree post := by
  unfold handleClaimResolved at run
  open_dmp_prefix
  svm_symexec h using [openFindLegReadOnly]
  subst_vars
  obtain ⟨pay, beforePay, payout, h⟩ := KernelSpecs.do_if_val_jp_ok h
  have factored : (ResolvedClaimCreditStep (AccountView.dataPtr (u.b.slotPtr 0))
      (AccountView.dataPtr (u.b.slotPtr 1)) (AccountView.dataPtr (u.b.slotPtr 2)) pay
      ((serializeTxWithCpi c metas signers ix pid cpi).readU64
        (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.posPnlOff)) >>= fun _ => do
      Leg.set_posPnl (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx) 0
      freeLegIfEmpty (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx
      sweepResolvedDust (AccountView.dataPtr (u.b.slotPtr 0))
        (AccountView.dataPtr (u.b.slotPtr 1))) beforePay = .ok () post := by
    by_cases paid : pay > 0
    all_goals by_cases pnl : ((serializeTxWithCpi c metas signers ix pid cpi).readU64
      (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.posPnlOff) > 0)
    all_goals simpa only [ResolvedClaimCreditStep, paid, pnl, ↓reduceIte, bind_assoc, pure_bind] using h
  obtain ⟨⟨⟩, beforeZero, credit, h⟩ := (bind_ok_iff ..).mp factored
  obtain ⟨⟨⟩, afterZero, zero, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, afterFree, free, sweep⟩ := (bind_ok_iff ..).mp h
  have payoutFacts : MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforePay (fun _ => False) ∧
      StackRoom beforePay 2000 ∧ pay.toNat =
        resolvedPayout (Market.read (serializeTxWithCpi c metas signers ix pid cpi)
          (AccountView.dataPtr (u.b.slotPtr 1)))
          (legAt (serializeTxWithCpi c metas signers ix pid cpi)
            (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx) := by
    split at payout
    · rename_i zeroPayout
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp payout
      refine ⟨MemStackOr.refl _ _, room.mono (by omega), ?_⟩
      rcases (Bool.or_eq_true ..).mp zeroPayout with den | pnl
      · simp only [resolvedPayout, Market.read, beq_iff_eq.mp den, UInt64.toNat_zero, Nat.div_zero]
      · have zeroLeg : (legAt (serializeTxWithCpi c metas signers ix pid cpi)
            (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx).posPnl = 0 := beq_iff_eq.mp pnl
        simp only [resolvedPayout, zeroLeg, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_div]
    · have math := mulDiv64_step (room.mono (by omega)) payout
      exact ⟨math.2.2.2.1, math.2.2.1.room_after (room.mono (by omega)), math.2.1⟩
  have capSame := PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) payoutFacts.1
    (fun _ _ bad => bad)
  have capital := resolvedClaimCredit_capital pf (payoutFacts.2.1.mono (by omega)) credit
  have bound : pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr (u.b.slotPtr 1))).realizedPool.toNat := by
    unfold ResolvedClaimCreditStep at credit
    svm_symexec +split credit
    all_goals first | exact hsub | exact u64_eq_zero_of_not_pos hc ▸ Nat.zero_le _
  refine ⟨u, slice, slotIdx, parse, hfindLegLoop, UInt64.lt_iff_toNat_lt.mp hreq_1,
    hreq, hreq_2.1, hreq_2.2, pay, beforePay, beforeZero, afterZero, afterFree,
    payoutFacts.1, payoutFacts.2.1, fun _ => payoutFacts.2.2, bound, credit, ?_, zero, free, sweep, payout⟩
  exact capital.trans (congrArg (fun header : PortfolioHeader => header.capital + pay) capSame)

theorem claimTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ClaimTxRulesBody c metas signers ix pid cpi post := by
  obtain ⟨u, slice, i, parse, hfind, hi, hst, hsd, hrb, pay, bp, bz, az, af, _, _, rest⟩ :=
    claimRulesCore bounds run
  exact ⟨u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr, _, _, i, parse,
    MemStackOr.refl _ _, hfind, hi, hst, hsd, hrb, pay, bp, bz, az, af, rest⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTxRulesB."
end Percolator.Verify.AbstractOpenOwnerTxRulesB
