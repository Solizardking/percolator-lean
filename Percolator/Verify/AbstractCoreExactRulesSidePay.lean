import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Hygiene
/-!
# Exact rules for the compiled Core handlers

The specifications cover side-pay rounding, market creation, oracle updates, liquidation fees and ADL,
and the argument and price checks on ordinary and matcher trades. Each rule starts from a successful
handler execution or identifies the compiled error path.
-/
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
namespace Percolator.Verify.AbstractCoreExactRules
/-! ## Section F-11: exact `applySidePay` -/
/-- Exact winner credit in k-units for `deltaK`: `⌊oiW·deltaK / rW⌋` unless `rW = 0 ∨ rW ≤ oiW`. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
/-- Exact loser debit in k-units for `deltaK`: `⌈oiL·deltaK / rL⌉` unless `rL = 0`. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL
private theorem sidePayAmount (winner : Bool) {m oi raw dk result : UInt64} {s t : SvmState}
    (hv : SpanValid m Market.size) (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if winner then winnerGainK oi raw dk else if raw == 0 then pure dk else mulDiv64Ceil oi dk raw)
      s = .ok result t) : Market.read t m = Market.read s m ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧
    result.toNat = (if winner then gainK else lossK) oi.toNat raw.toNat dk.toNat := by
  cases winner
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, winnerGainK] at h ⊢
    svm_symexec +split h
    all_goals
      subst hret
      simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero] at hc
      first
      | subst hpost
        exact ⟨rfl, hHi, by omega, ite_eq_left hc |>.symm⟩
      | unfold MathSpecs.StackStep at hstack
        exact ⟨by svm_frame_close, by omega, by omega, hmulDiv_2.trans (ite_eq_right hc).symm⟩
local notation "RoundingBounds(" oi "," r "," d "," k "," kC "," kD ")" =>
  oi * d ≤ (k - kD) * r ∧ (k - kD) * r < oi * d + r ∧ kD ≤ k ∧ (kC - k) * r ≤ oi * d ∧ k ≤ kC
private theorem sidePay_reduced (oi r d k kC kD : Nat) (hpos : 0 < oi) (hred : oi ≤ r)
    (hKC : kC = k + gainK oi r d) (hKD : kD = k - lossK oi r d) (hLe : lossK oi r d ≤ k) :
    RoundingBounds(oi, r, d, k, kC, kD) := by
  subst hKC hKD
  have hL : lossK oi r d = (oi * d + r - 1) / r := ite_eq_right (by omega)
  rw [Nat.sub_sub_self hLe, Nat.add_sub_cancel_left, hL]
  have hG := Nat.div_mul_le_self (oi * d) r
  exact ⟨MathAuto.le_ceilDiv_mul _ r (by omega), MathAuto.ceilDiv_mul_lt _ r (by omega), Nat.sub_le ..,
    by grind [gainK], Nat.le_add_right ..⟩
section SidePay
variable (mData delta : UInt64) (s s' sC sD : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
include hv hLo hHi hZ
set_option hygiene false in
local macro "SidePayFacts " kw:ident kl:ident ow:ident ol:ident rw:ident rl:ident restored:term : term =>
  `(let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat * K_SCALE.toNat
    dK < 2 ^ 64 ∧ (post.$kw).toNat = (pre.$kw).toNat + gainK (pre.$ow).toNat (pre.$rw).toNat dK ∧
    (pre.$kw).toNat + gainK (pre.$ow).toNat (pre.$rw).toNat dK < 2 ^ 64 ∧
    (post.$kl).toNat = (pre.$kl).toNat - lossK (pre.$ol).toNat (pre.$rl).toNat dK ∧
    lossK (pre.$ol).toNat (pre.$rl).toNat dK ≤ (pre.$kl).toNat ∧
    $restored = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16)
set_option quotPrecheck false in
set_option hygiene false in
local notation "LongSidePay" => SidePayFacts kLong kShort oiLong oiShort rawBasisLong rawBasisShort
  ({ post with kLong := pre.kLong, kShort := pre.kShort })
set_option quotPrecheck false in
set_option hygiene false in
local notation "ShortSidePay" => SidePayFacts kShort kLong oiShort oiLong rawBasisShort rawBasisLong
  ({ post with kShort := pre.kShort, kLong := pre.kLong })
theorem sidePayExact (winLong : Bool) (h : applySidePay mData winLong delta s = .ok () s') :
    if winLong then LongSidePay else ShortSidePay := by
  cases winLong
  all_goals
    unfold applySidePay at h
    simp only [show (delta == 0) = false by simpa using hZ, Bool.false_eq_true, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨gain, s1, hGain, h⟩ := (bind_ok_iff ..).mp h
    have ⟨hR1, hHi1, hBack1, hGv⟩ := sidePayAmount true hv (by omega) hHi hGain
    obtain ⟨_, s2, hAdd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hA2, -, -, hAddLt, -⟩ := by
      first
      | exact Market.read_after_add_kLong mData gain _ s1 s2 hv hAdd
      | exact Market.read_after_add_kShort mData gain _ s1 s2 hv hAdd
    have hSp2 := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kAddU64AtErr_sp hAdd)
    rw [hR1] at hA2 hAddLt
    obtain ⟨loss, s3, hLossRun, h⟩ := KernelSpecs.do_if_val_jp_ok h
    obtain ⟨hR3, hHi3, hBk3, hLv⟩ := sidePayAmount false hv (by omega) (by omega) hLossRun
    obtain ⟨_, s4, hSub, hRet⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hRet
    obtain ⟨hSubEq, -, -, hSubLe, -⟩ := by
      first
      | exact Market.read_after_sub_kShort mData loss _ _ s3 s' hv hSub
      | exact Market.read_after_sub_kLong mData loss _ _ s3 s' hv hSub
    have hSp' := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kSubU64At_sp hSub)
    rw [hR3, hA2] at hSubEq hSubLe
    simp only [Bool.false_eq_true, ↓reduceIte, hmul_1] at hGv hLv
    refine ⟨hmul, ?_, hGv ▸ hAddLt, ?_, hLv ▸ hSubLe, by rw [hSubEq], by omega, by omega⟩
    all_goals simp only [hSubEq, MathAuto.toNat_add_eq hAddLt, MathAuto.toNat_sub_eq hSubLe, hGv, hLv]
/-- Exact effect of `applySidePay` when the long side wins. -/
theorem applySidePay_long_exact (h : applySidePay mData true delta s = .ok () s') : LongSidePay :=
  sidePayExact mData delta s s' hv hLo hHi hZ true h
/-- Exact effect of `applySidePay` when the short side wins. -/
theorem applySidePay_short_exact (h : applySidePay mData false delta s = .ok () s') : ShortSidePay :=
  sidePayExact mData delta s s' hv hLo hHi hZ false h
/-- **F-11 (reduced-side bounds, long side).** On a long side with `0 < oiLong ≤ rawBasisLong`, a long debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a long credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound (hOiPos : 0 < (Market.read s mData).oiLong.toNat)
    (hRed : (Market.read s mData).oiLong.toNat ≤ (Market.read s mData).rawBasisLong.toNat)
    (hCredit : applySidePay mData true delta s = .ok () sC) (hDebit : applySidePay mData false delta s = .ok () sD) :
    RoundingBounds((Market.read s mData).oiLong.toNat, (Market.read s mData).rawBasisLong.toNat,
      delta.toNat * K_SCALE.toNat, (Market.read s mData).kLong.toNat,
      (Market.read sC mData).kLong.toNat, (Market.read sD mData).kLong.toNat) := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_long_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_short_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
/-- **F-11 (reduced-side bounds, short side).** On a short side with `0 < oiShort ≤ rawBasisShort`, a short debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a short credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound_short (hOiPos : 0 < (Market.read s mData).oiShort.toNat)
    (hRed : (Market.read s mData).oiShort.toNat ≤ (Market.read s mData).rawBasisShort.toNat)
    (hCredit : applySidePay mData false delta s = .ok () sC) (hDebit : applySidePay mData true delta s = .ok () sD) :
    RoundingBounds((Market.read s mData).oiShort.toNat, (Market.read s mData).rawBasisShort.toNat,
      delta.toNat * K_SCALE.toNat, (Market.read s mData).kShort.toNat,
      (Market.read sC mData).kShort.toNat, (Market.read sD mData).kShort.toNat) := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_short_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_long_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
end SidePay
private theorem roundtrip {k kC kD oi raw oiC rawC : UInt64} {d : Nat}
    (hC : kC.toNat = k.toNat + gainK oi.toNat raw.toNat d)
    (hD : kD.toNat = kC.toNat - lossK oiC.toNat rawC.toNat d)
    (hO : oiC = oi) (hR : rawC = raw) (hOi : oi = raw) (hr : 0 < raw.toNat) : kD = k := by
  subst oiC rawC oi
  simp only [gainK, Nat.le_refl, or_true, ↓reduceIte] at hC
  rw [lossK, ite_eq_right (Nat.ne_of_gt hr), Nat.mul_comm raw.toNat d,
    ← MathAuto.ceilDiv_eq, MathAuto.ceilDiv_mul_self d _ hr] at hD
  exact UInt64.toNat_inj.mp (by omega)
/-- **F-11 (unreduced round trip, long side).** On a long side with `oiLong = rawBasisLong > 0`, a long
credit of `Δ` followed by a long debit of `Δ` (two compiled `applySidePay` executions) restores
`kLong` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiLong = (Market.read s mData).rawBasisLong)
    (hPos : 0 < (Market.read s mData).rawBasisLong.toNat) (hCredit : applySidePay mData true delta s = .ok () s1)
    (hDebit : applySidePay mData false delta s1 = .ok () s2) :
    (Market.read s2 mData).kLong = (Market.read s mData).kLong := by
  obtain ⟨_, credit, _, _, _, frame, room, back⟩ :=
    applySidePay_long_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, debit, _⟩ := applySidePay_short_exact mData delta s1 s2 hv (by omega) room hZ hDebit
  exact roundtrip credit debit (congrArg Market.oiLong frame :) (congrArg Market.rawBasisLong frame :) hOi hPos
/-- **F-11 (unreduced round trip, short side).** On a short side with `oiShort = rawBasisShort > 0`, a long
credit of `Δ` followed by a short debit of `Δ` (two compiled `applySidePay` executions) restores
`kShort` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip_short (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiShort = (Market.read s mData).rawBasisShort)
    (hPos : 0 < (Market.read s mData).rawBasisShort.toNat) (hCredit : applySidePay mData false delta s = .ok () s1)
    (hDebit : applySidePay mData true delta s1 = .ok () s2) :
    (Market.read s2 mData).kShort = (Market.read s mData).kShort := by
  obtain ⟨_, credit, _, _, _, frame, room, back⟩ :=
    applySidePay_short_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, debit, _⟩ := applySidePay_long_exact mData delta s1 s2 hv (by omega) room hZ hDebit
  exact roundtrip credit debit (congrArg Market.oiShort frame :) (congrArg Market.rawBasisShort frame :) hOi hPos
/-! ## Section F-09a: `handleCreateMarket` birth rules -/
/-- `k5MoveBps = 5·m + ⌈12·m² / 10⁴⌉`, exactly as `handleCreateMarket` computes it. -/
def k5MoveBps (m : Nat) : Nat := 5 * m + (m * m * 12 + 9999) / 10000
/-- `liqAtP5 = f + ⌈f · k5MoveBps m / 10⁴⌉` for `m = maxMoveBps`, `f = liqFeeBps`. -/
def liqAtP5 (m f : Nat) : Nat := f + (f * k5MoveBps m + 9999) / 10000
open Lean in
local elab "simplePrivate% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))
private theorem pubkeyCopy_written {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : ∃ k, t = writePubkey s dst k := by
  cases h
  exact ⟨⟨_, _, _, _⟩, rfl⟩
theorem birthClock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨value, u, clock, next⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, _⟩ := AbstractTradeWire3.getClockSlot_stepB ⟨hLo, hHi⟩ clock
  exact ⟨u, AbstractTradeWire3.MemBelowBoundOr.to_memStackOr hHi mem, stack, next⟩
private theorem createMarket_tail {mData ixPtr ixLen fundingCfg : UInt64} {sA s' : SvmState}
    (hv : SpanValid mData Market.size) (h : (do
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      Market.set_premiumEwma mData PREM_ZERO
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sA = .ok () s') :
    ∃ v1 v3 v4, Market.read s' mData = { Market.read sA mData with
          rewardRecipient := v1, fundingCfg := fundingCfg, premiumEwma := PREM_ZERO,
          insuranceAuth := v3, bufferAuth := v4 } := by
  svm_symexec +split h
  all_goals exact ⟨readPubkey s' (mData + Market.rewardRecipientOff), readPubkey s' (mData + Market.insuranceAuthOff),
    readPubkey s' (mData + Market.bufferAuthOff), by svm_field_eq⟩
private theorem k5_toNat (m : UInt64) (hm : m.toNat ≤ 1500) :
    (5 * m + (m * m * 12 + 9999) / 10000).toNat = k5MoveBps m.toNat ∧ k5MoveBps m.toNat ≤ 10200 := by
  have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
  simp only [k5MoveBps]
  refine ⟨?_, by omega⟩
  svm_u64_arith
private theorem liq_toNat (m f : UInt64) (hm : m.toNat ≤ 1500) (hf : f.toNat ≤ 10000) :
    (f + (f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999) / 10000).toNat = liqAtP5 m.toNat f.toNat := by
  have hfk := Nat.mul_le_mul hf (k5_toNat m hm).2
  rw [liqAtP5, ← (k5_toNat m hm).1] at *
  generalize 5 * m + (m * m * 12 + 9999) / 10000 = k at *
  svm_u64_arith
private theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    (c → a s = .ok () s ∧ ∃ z, b s = .ok z s ∧ cc z s = .ok () s) ∧ jp () s = .ok r s' := by
  split at h
  · obtain ⟨ha', h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, hz, h⟩ := bind_pureM_ok hb h
    obtain ⟨hcz, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact ⟨fun _ => ⟨ha', z, hz, hcz⟩, h⟩
  · exact ⟨fun h' => absurd h' ‹_›, h⟩
/-- Every birth-checked parameter written to a freshly created market (`Op 2`). All value links are
to the instruction bytes (`ix.ptr + off`) read in the pre-execution state `s`. -/
def BirthRules (s : SvmState) (ix : LeanSVM.ByteSlice) (m : Market) : Prop := m.markPrice = s.readU64 (ix.ptr + 1) ∧
  m.imBps = s.readU64 (ix.ptr + 9) ∧ m.mmBps = s.readU64 (ix.ptr + 17) ∧
  m.liqFeeBps = s.readU64 (ix.ptr + 25) ∧ m.tradeFeeBps = s.readU64 (ix.ptr + 33) ∧
  m.maxMoveBps = s.readU64 (ix.ptr + 41) ∧ m.maxOi = s.readU64 (ix.ptr + 49) ∧
  m.maxStaleness = s.readU64 (ix.ptr + 65) ∧ m.minMm = s.readU64 (ix.ptr + 73) ∧
  m.maxFrontBps = (if ix.len ≥ 123 then s.readU16 (ix.ptr + 121) else 0) ∧
  m.fundingCfg = (if ix.len ≥ 121 then s.readU64 (ix.ptr + 113) else 0) ∧
  0 < m.minMm.toNat ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  0 < m.markPrice.toNat ∧ m.markPrice.toNat ≤ MAX_PRICE.toNat ∧
  1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat ∧
  0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat ∧
  m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
  k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
  m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat ∧
  m.tradeFeeBps.toNat ≤ 1000 ∧ (0 < m.tradeFeeBps.toNat → 113 ≤ ix.len.toNat) ∧
  0 < m.maxOi.toNat ∧ m.maxOi.toNat ≤ MAX_OI.toNat ∧ m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.kShort = K_ZERO ∧
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧
  m.totalPosPnl = 0 ∧ m.insurance = 0 ∧ m.insFronted = 0 ∧ m.buffer = 0 ∧ m.premiumEwma = PREM_ZERO
/-- **F-09 (birth rules).** A successful compiled `handleCreateMarket` writes a market whose every
risk parameter equals its instruction bytes and satisfies every birth check, starting at
`ADL_ONE`/`STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer. -/
theorem handleCreateMarket_birth_rules (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        BirthRules s ix (Market.read s' (AccountView.dataPtr mkt))) := by
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack4 input _).pureM fun _ => PureM.pure _) h
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, fun hv => ?_⟩
  svm_symexec h using [simplePrivate% checkFreshAccount]
  iterate 2 replace h := AbstractTradeAndLiqSpecs.conditionalRead h rfl rfl
  svm_symexec h
  obtain ⟨hTr, h⟩ := tradeSplit (PureM.require _ _) (PeelFrameAuto.pureM_pubkeyIsZero _) (fun z => PureM.require _ _) h
  svm_symexec h
  obtain ⟨_, h⟩ := bind_pureM_unit_ok (PureM.ite _ (fun _ => PureM.require _ _) fun _ => PureM.pure _) h
  svm_symexec h using [zeroWordsRun, birthClock]
  obtain ⟨v1, v3, v4, tailRead⟩ := createMarket_tail hv h
  obtain ⟨dk, _⟩ := pubkeyCopy_written hcopy
  obtain ⟨ok, _⟩ := pubkeyCopy_written hcopy_1
  have readMarket := (show Market.read s₂₄ mkt.dataPtr = _ from by svm_struct_update)
  rw [tailRead, readMarket]
  have hB10000 : BPS_DEN.toNat = 10000 := rfl
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt16.toNat_toUInt64, UInt64.reduceToNat, hB10000]
    at hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8
  rw [MathAuto.toNat_add_eq hadd, MathAuto.toNat_add_eq hadd_1, (k5_toNat (s.readU64 (ix.ptr + 41)) (by omega)).1,
    liq_toNat (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 25)) (by omega) (by omega)] at hreq_7
  have hTrade : 0 < (s.readU64 (ix.ptr + 33)).toNat → 113 ≤ ix.len.toNat := fun hpos => by
    simpa [UInt64.le_iff_toNat_le] using (require_ok_iff ..).mp (hTr (UInt64.lt_iff_toNat_lt.mpr hpos)).1
  dsimp only [BirthRules]
  and_intros
  all_goals first | rfl | assumption | omega
end Percolator.Verify.AbstractCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExactRules."
