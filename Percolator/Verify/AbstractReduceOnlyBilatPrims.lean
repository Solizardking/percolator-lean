import Percolator.Verify.AbstractReduceOnlySpread

/-! No-ADL side-cap primitives and reduced market/header/leg models. -/

namespace Percolator.Verify.AbstractReduceOnlyBilatPrims

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit

theorem u64_eq_ofNat_of_lt {a : UInt64} {n : Nat} (ha : a.toNat = n) (hb : n < 2 ^ 64) :
    a = UInt64.ofNat n :=
  UInt64.toNat_inj.mp (ha.trans (Nat.mod_eq_of_lt hb).symm)
theorem u64_ofNat_eq_of_eq {a : UInt64} {n : Nat} (ha : a.toNat = n) :
    UInt64.ofNat n = a :=
  UInt64.toNat_inj.mp (by rw [← ha, UInt64.ofNat_toNat])
theorem stackStep_of_sp_eq {s1 s2 s3 : SvmState} {n : Nat}
    (h12 : StackStep s1 s2 n) (h23 : s3.stackSp = s2.stackSp) : StackStep s1 s3 n :=
  ⟨h23 ▸ h12.1, h23 ▸ h12.2⟩
theorem stackStep_of_sp_pre {s1 s2 s3 : SvmState} {n : Nat}
    (h12 : s2.stackSp = s1.stackSp) (h23 : StackStep s2 s3 n) : StackStep s1 s3 n :=
  ⟨h12 ▸ h23.1, h12 ▸ h23.2⟩
theorem stackStep_of_sp_eq_room {s1 s2 : SvmState} {n : Nat}
    (hSp : s2.stackSp = s1.stackSp) (_room : MathSpecs.StackRoom s1 n) : StackStep s1 s2 n :=
  ⟨hSp ▸ Nat.sub_le _ _, hSp ▸ Nat.le_refl _⟩
theorem sideCapAndRedU64_noAdl_ok (oi rLeg qty : UInt64) (s : SvmState)
    (hq : 0 < qty.toNat) (hl : qty ≤ rLeg) (hm : rLeg ≤ oi) :
    sideCapAndRedU64 oi oi rLeg qty s = .ok qty s := by
  have hqLe : qty.toNat ≤ rLeg.toNat := UInt64.le_iff_toNat_le.mp hl
  have hrLe : rLeg.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hm
  have ho : qty ≤ oi := UInt64.le_trans hl hm
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hrPos : (0 : UInt64) < rLeg := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hoPos : (0 : UInt64) < oi := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hqPos : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have hcap : (if qty < rLeg then qty else rLeg) = qty := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hl
  have hcap2 : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hm
  have hprop : proportionalRawRedU64 qty rLeg oi oi s = .ok qty s := by
    unfold proportionalRawRedU64
    have ho0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
      subst e
      simp at hoPos
    simp [ho0, hcap]
  unfold sideCapAndRedU64
  have h1 : (decide (qty ≤ oi) && decide (rLeg > 0) && decide (oi > 0)) = true := by
    simp [ho, hrPos, hoPos]
  have h2 : (if qty == rLeg then rLeg else qty) = qty := by
    split
    · exact (beq_iff_eq.mp ‹_›).symm
    · rfl
  have hEnd : (decide (qty > 0) && decide (rLeg ≥ qty) && decide (oi ≥ qty)) = true := by
    simp [hqPos, hl, ho]
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, h1, ↓reduceIte, beq_self_eq_true,
    Pure.pure, SolanaM.pure, hcap2, decide_eq_true hl, hprop]
  rw [h2]
  simp only [hEnd, ↓reduceIte]
  rfl
theorem deriveAdlU64_eq_ok (oi : UInt64) (s : SvmState) :
    deriveAdlU64 oi oi s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  simp
theorem legCloseCap_eq_ok (rem oi : UInt64) (ho : 0 < oi.toNat) (s : SvmState) :
    legCloseCap rem oi oi s = .ok rem s := by
  unfold legCloseCap
  have ho0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
    subst e
    simp at ho
  simp [ho0]
def baseRedMkt (M : Market) (qty : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty,
           rawBasisLong := M.rawBasisLong - qty, rawBasisShort := M.rawBasisShort - qty,
           adlLong := ADL_ONE, adlShort := ADL_ONE }
theorem debitedMkt_preserves (M : Market) (L : Leg) (q : UInt64) :
    (debitedMkt M L q).mmBps = M.mmBps ∧ (debitedMkt M L q).imBps = M.imBps ∧
    (debitedMkt M L q).minMm = M.minMm ∧ (debitedMkt M L q).markPrice = M.markPrice ∧
    (debitedMkt M L q).lastOracleSlot = M.lastOracleSlot ∧
    (debitedMkt M L q).oiLong = M.oiLong ∧ (debitedMkt M L q).oiShort = M.oiShort ∧
    (debitedMkt M L q).rawBasisLong = M.rawBasisLong ∧
    (debitedMkt M L q).rawBasisShort = M.rawBasisShort := by
  unfold debitedMkt
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem op17Wall_quadL {d m pL pS : Ptr} {slotL : UInt64} (pfL : PFrame d m pL) (hiL : slotL.toNat < 8)
    {s0 s1 : SvmState} (h : MemStackOr s0 s1 (Op17Wall d m pL (legPtrAt pL slotL))) :
    MemStackOr s0 s1 (QuadWall d m pL pS) :=
  MemStackOr.weaken (fun _ hx => by
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl (hdr_pfl hx)))
    · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl pfL hiL hx)))) h
theorem op17Wall_quadR {d m pL pS : Ptr} {slotS : UInt64} (pfS : PFrame d m pS) (hiS : slotS.toNat < 8)
    {s0 s1 : SvmState} (h : MemStackOr s0 s1 (Op17Wall d m pS (legPtrAt pS slotS))) :
    MemStackOr s0 s1 (QuadWall d m pL pS) :=
  MemStackOr.weaken (fun _ hx => by
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inr (hdr_pfl hx)))
    · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl pfS hiS hx)))) h
theorem bilateral_remCap_step {rem oi raw qty : UInt64} {s s' : SvmState}
    (hle : qty ≤ rem) (hOiEq : oi - qty = raw - qty) (hqRaw : qty ≤ raw)
    (hNoAdl : oi = raw) (hMkt : rem ≤ oi)
    {K : SolanaM Unit} (hK : K s = .ok () s') :
    (do
      if rem - qty > 0 then
        SolanaM.require ((← legCloseCap (rem - qty) (oi - qty) (raw - qty)) > 0) PErr.invalidParams
      K) s = .ok () s' := by
  by_cases h0 : rem - qty > 0
  · simp only [h0, ↓reduceIte]
    have h0n : 0 < (rem - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
    have hoiPos : 0 < (raw - qty).toNat := by
      have := UInt64.le_iff_toNat_le.mp hle
      have := UInt64.le_iff_toNat_le.mp hMkt
      rw [hNoAdl] at this
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)] at h0n
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hqRaw)]
      omega
    refine bind_step (by
      rw [hOiEq]
      exact legCloseCap_eq_ok _ _ hoiPos s) (bind_step (guard (decide_eq_true h0)) hK)
  · simpa only [h0, ↓reduceIte] using hK
def reducedMkt (M : Market) (LL LS : Leg) (qty : UInt64) : Market :=
  debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty
def reducedHdr (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty : UInt64) : PortfolioHeader :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
def reducedLeg (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty curSlot : UInt64) : Leg :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { L' with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
            postOracle := (if M_after.lastOracleSlot == curSlot then 1 else 0),
            lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }
theorem matcher_fill_bounds {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC fq : UInt64}
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping sM st k feedP feedC)
    (hFillEq : fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat
      (ammInvOf sM fData k)) :
    0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k := by
  have hFacts := amm_reducing_facts sM fData k mode takerIsLong HM.hk HM.hRed
  refine ⟨?_, ?_, ?_⟩
  · rw [hFillEq]
    simp only [execQty, ammInvOf, HM.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨HM.hq, HM.hmf⟩, hFacts.2⟩
  · rw [hFillEq]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  · rw [hFillEq]
    exact Nat.min_le_right _ _
theorem reducedMkt_oi (M : Market) (LL LS : Leg) (qty : UInt64) :
    (reducedMkt M LL LS qty).oiLong = M.oiLong - qty ∧
    (reducedMkt M LL LS qty).oiShort = M.oiShort - qty := by
  have p1 := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have p2 := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  exact ⟨p2.2.2.2.2.2.1.trans p1.2.2.2.2.2.1, p2.2.2.2.2.2.2.1.trans p1.2.2.2.2.2.2.1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyBilatPrims."

end Percolator.Verify.AbstractReduceOnlyBilatPrims
