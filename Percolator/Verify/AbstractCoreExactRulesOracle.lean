import Percolator.Verify.AbstractCoreExactRulesSidePay
/-!
# Exact rules for the compiled Core handlers: `handleUpdateOracle` funding, snap and `k` direction
-/
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
namespace Percolator.Verify.AbstractCoreExactRules
private theorem ca_keep {m : Ptr} {s t : SvmState} (hv : SpanValid m Market.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fr : SymFrame (fun _ => False) s t) :
    Market.read t m = Market.read s m := Market.read_eq_of_memStackOr hv (fr.to_memStackOr hi) fun _ _ => id
/-! ## Section F-09b: `handleUpdateOracle` funding, snap and `k` direction -/
/-- The compiled `(netLong, netDelta)` of `handleUpdateOracle` (price move combined with funding). -/
def oracleNet (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 : UInt64) : Bool × UInt64 :=
  if newPrice > oldPrice then
    if fundE6 == 0 then (true, diff)
    else if fundSign != 0 then (true, diff + fundE6)
    else if diff >= fundE6 then (true, diff - fundE6)
    else (false, fundE6 - diff)
  else if oldPrice > newPrice then
    if fundE6 == 0 then (false, diff)
    else if fundSign == 0 then (false, diff + fundE6)
    else if diff >= fundE6 then (false, diff - fundE6)
    else (true, fundE6 - diff)
  else
    (fundSign != 0, fundE6)
/-- Exact `kLong`/`kShort` effect of the single combined `applySidePay` call of `handleUpdateOracle`:
nothing moves when `netDelta = 0` and otherwise the net winner side gains `gainK` and the loser side
is debited `lossK`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧ (netDelta ≠ 0 → netLong = true → kL.toNat = pre.kLong.toNat +
        gainK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kS.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false → kS.toNat = pre.kShort.toNat +
        gainK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kL.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ≤ pre.kLong.toNat)
private def orcPrice (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 curSlot dt : UInt64) (empty : Bool) : SolanaM Unit := do
  let (netLong, netDelta) : Bool × UInt64 := oracleNet newPrice oldPrice diff fundSign fundE6
  if netDelta > 0 then
    applySidePay mData netLong netDelta
  let cfg ← Market.get_fundingCfg mData
  let prem ← Market.get_premiumEwma mData
  Market.set_premiumEwma mData (oraclePremium empty cfg dt prem)
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot
private def orcJoin (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot dt : UInt64) (empty : Bool) : SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
  orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot dt empty
private def OraclePriceUpdate (pre post : Market) (newPrice slot dt : UInt64)
    (empty : Bool) (net : Bool × UInt64) : Prop :=
  ∃ kL kS, post = { pre with
      kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := slot
      premiumEwma := oraclePremium empty pre.fundingCfg dt pre.premiumEwma } ∧
    KUpdate pre net.1 net.2 kL kS

private theorem ca_price (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 curSlot dt : UInt64)
    (empty : Bool) (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot dt empty s = .ok () s') :
    OraclePriceUpdate (Market.read s mData) (Market.read s' mData) newPrice curSlot dt empty
      (oracleNet newPrice oldPrice diff fundSign fundE6) := by
  unfold OraclePriceUpdate orcPrice at *
  generalize oracleNet newPrice oldPrice diff fundSign fundE6 = net at h ⊢
  obtain ⟨netLong, netDelta⟩ := net
  obtain ⟨s1, hSide, h⟩ := KernelSpecs.do_if_jp_ok h
  svm_symexec h
  have hS : Market.read s' mData = { Market.read s1 mData with
      markPrice := newPrice, lastOracleSlot := curSlot
      premiumEwma := oraclePremium empty (Market.read s1 mData).fundingCfg dt (Market.read s1 mData).premiumEwma } := by
    svm_struct_update
  split at hSide
  · rename_i hn
    have hZ : netDelta ≠ 0 := fun hz => by simp [hz] at hn
    have pay := sidePayExact mData netDelta s s1 hv (by omega) hHi hZ netLong hSide
    cases netLong
    all_goals
      obtain ⟨_, hGain, _, hLoss, hLe, hFrame, _, _⟩ := pay
      refine ⟨(Market.read s1 mData).kLong, (Market.read s1 mData).kShort, ?_,
        fun hz => absurd hz hZ, by simp_all, by simp_all⟩
      rw [hS, ← hFrame]
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hSide
    have hz := Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos ‹_›
    exact ⟨_, _, hS, fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hz h0, fun h0 => absurd hz h0⟩
private theorem ca_join (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot dt : UInt64)
    (empty : Bool) (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 48 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot dt empty s = .ok () s') :
    OraclePriceUpdate (Market.read s mData) (Market.read s' mData) newPrice curSlot dt empty
      (oracleNet newPrice oldPrice diff fundSign fundE6) := by
  unfold orcJoin at h
  svm_symexec +split h
  · have hR : Market.read s₁ mData = Market.read s mData := by svm_frame_close
    unfold MathSpecs.StackStep at hstack
    rw [← hR]
    exact ca_price _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
  · exact ca_price _ _ _ _ _ _ _ _ _ _ _ hv (by omega) hHi h
/-- Every funding / snap / `k`-direction fact of a successful oracle step (`Op 4`), in terms of the
pre-state market `pre`, the post-state market `post` and the instruction bytes. -/
def OracleRules (s : SvmState) (ix : LeanSVM.ByteSlice) (pre post : Market) : Prop :=
  let price := s.readU64 (ix.ptr + 1)
  let sign := s.readU8 (ix.ptr + 9)
  let funding := s.readU64 (ix.ptr + 10)
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let empty := pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
  let net := oracleNet price pre.markPrice diff sign funding
  let premium := oraclePremium
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
    pre.fundingCfg (s.slot - pre.lastOracleSlot) pre.premiumEwma
  let fundingRateCap := pre.markPrice.toNat *
      (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 *
        min (s.slot - pre.lastOracleSlot).toNat 720000) /
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
  pre.lastOracleSlot < s.slot ∧ 0 < price.toNat ∧ price ≤ MAX_PRICE ∧
    post.markPrice = price ∧ post.lastOracleSlot = s.slot ∧
    (empty → sign = 0 ∧ funding = 0) ∧ (pre.fundingCfg = 0 → sign = 0 ∧ funding = 0) ∧
    (¬ empty → diff.toNat + funding.toNat ≤ pre.markPrice.toNat *
      (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧ (pre.fundingCfg ≠ 0 → sign ≤ 1)) ∧
    (¬ empty ∧ pre.fundingCfg ≠ 0 → funding.toNat ≤ fundingRateCap) ∧
    KUpdate pre net.1 net.2 post.kLong post.kShort ∧
    { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice, lastOracleSlot := pre.lastOracleSlot } =
        { pre with premiumEwma := premium }

private theorem fundingNumerator_toNat (cfg dt : UInt64) (hdt : dt.toNat ≤ 720000) :
    (((cfg >>> 32) &&& 0xFFFF) * 100 * dt).toNat =
      ((cfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat := by
  have hmask : ((cfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := UInt64.toNat_and .. ▸ Nat.and_le_right
  have := Nat.mul_le_mul (Nat.mul_le_mul_right 100 hmask) hdt
  svm_u64_arith

private theorem fundingZero_of_le_if_zero {fund cap : UInt64}
    (h : fund ≤ if 0 < cap then 0 else cap) : fund.toNat = 0 := by
  grind

private theorem ite_lt_le_right (a b : UInt64) : (if a < b then a else b) ≤ b := by
  grind

private theorem oracle_rate_bound {cfg dt maxFundDelta remBudget fund oldPrice : UInt64}
    (hRate : maxFundDelta.toNat = oldPrice.toNat *
      (((cfg >>> 32) &&& 0xFFFF) * 100 * if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10).toNat /
      (POS_SCALE * SLOTS_PER_8H).toNat)
    (hLe : fund ≤ if maxFundDelta < remBudget then maxFundDelta else remBudget) :
    fund.toNat ≤ oldPrice.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min dt.toNat 720000) /
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat) := by
  have hc : (SLOTS_PER_8H * 10 : UInt64).toNat = 720000 := rfl
  have hdt : (if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10).toNat = min dt.toNat 720000 := by grind
  rw [fundingNumerator_toNat cfg _ (by omega), hdt] at hRate
  have : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := rfl
  grind

/-- **F-09 (oracle funding & snap).** A successful compiled `handleUpdateOracle` caps price move plus
funding by the clamp, forces zero funding when funding is disabled or the market is empty, snaps the
mark to `newPrice`, and moves `kLong`/`kShort` exactly as the single combined `applySidePay` does. -/
theorem handleUpdateOracle_funding_and_snap (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s (AccountView.dataPtr mkt)) (Market.read s' (AccountView.dataPtr mkt))) := by
  have _ := hNe
  obtain ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack2 input _).pureM fun _ => PureM.pure _) h
  refine ⟨mkt, oracleAuth, ix, progId, hUn, fun hv hix => ?_⟩
  svm_symexec h using [birthClock]
  unfold MathSpecs.StackStep at hstack
  have hR : Market.read s₁ mkt.dataPtr = Market.read s mkt.dataPtr := by svm_frame_close
  have e1 : s₁.readU64 (ix.ptr + 1) = s.readU64 (ix.ptr + 1) := by svm_frame_close
  have e9 : s₁.readU8 (ix.ptr + 9) = s.readU8 (ix.ptr + 9) := by svm_frame_close
  have e10 : s₁.readU64 (ix.ptr + 10) = s.readU64 (ix.ptr + 10) := by svm_frame_close
  dsimp only [OracleRules]
  rw [← hR, ← e1, ← e9, ← e10]
  rcases (DoStep.do_ite_ok_iff ..).mp h with ⟨hE, h⟩ | ⟨hE, h⟩
  · obtain ⟨hz, h⟩ := bind_require_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hz hE
    obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
    rw [hP]
    exact ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, rfl, rfl, fun _ => hz, fun _ => hz,
      fun hn => absurd ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩ hn,
      fun hr => absurd ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩ hr.1, hK, rfl⟩
  · generalize joinEq : (if (if (_ : UInt64) > _ then _ else _) > (0 : UInt64) then _ else _ : SolanaM Unit) = tail at h
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hE
    have clockRange := hstack
    clear hreq hreq_1 hstack
    let pre := Market.read s₁ mkt.dataPtr
    let price := s₁.readU64 (ix.ptr + 1)
    let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
    have hHi1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    svm_symexec +split h
    all_goals
      unfold MathSpecs.StackStep at hstack
      have hF := congrArg Market.fundingCfg (ca_keep hv hHi1 hF₁)
      rw [← joinEq] at h
      obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
      rw [ca_keep hv hHi1 hframe] at hP hK
      rw [hP]
      have hd := UInt64.le_iff_toNat_le.mp hreq
      change diff.toNat ≤ maxAllowed.toNat at hd
      have hcap : (s₁.readU64 (ix.ptr + 10)).toNat ≤ maxAllowed.toNat - diff.toNat := by
        first
        | simp only [hreq_1.2, UInt64.toNat_zero, Nat.zero_le]
        | rw [← MathAuto.toNat_sub_eq hd]
          exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans hreq_1.2 (ite_lt_le_right ..))
      simp only [beq_iff_eq] at hmulDiv_2 ⊢
      refine ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, trivial, trivial, fun hz => (hE hz).elim,
        ?_, fun _ => ⟨?_, ?_⟩, ?_, hK, rfl⟩
      all_goals first
        | exact fun _ => hreq_1
        | exact fun h0 => absurd (hF.trans h0) hc
        | exact fun h0 => absurd (hF.symm.trans hc) h0
        | exact fun _ => hreq_1.1
        | exact fun _ => by
            have hcfg : s₁₁.readU64 (mkt.dataPtr + Market.fundingCfgOff) = pre.fundingCfg := hF
            rw [hcfg] at hmulDiv_2_1
            exact oracle_rate_bound hmulDiv_2_1 hreq_1.2
        | change diff.toNat + _ ≤ _
          exact Nat.le_trans (by omega : diff.toNat + _ ≤ maxAllowed.toNat) (Nat.le_of_eq hmulDiv_2)
        | exact fun _ => by
            have hfund : (s₁.readU64 (ix.ptr + 10)).toNat = 0 := by
              first
              | simp [hreq_1.2]
              | exact fundingZero_of_le_if_zero hreq_1.2
            exact Nat.le_trans (by omega) (Nat.zero_le _)
end Percolator.Verify.AbstractCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExactRules."
