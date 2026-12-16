import Percolator.Verify.AbstractWindDownLosingLegA

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
theorem closeWdM_oi_zero_of_raw_zero {M : Market} {side : UInt8} {rawB : UInt64}
    (hrPos : 0 < rawB.toNat) (hrFit : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hz : (if side = SIDE_LONG then (closeWdM M side rawB).rawBasisLong
      else (closeWdM M side rawB).rawBasisShort) = 0) :
    (if side = SIDE_LONG then (closeWdM M side rawB).oiLong else (closeWdM M side rawB).oiShort) = 0 := by
  unfold closeWdM at hz ⊢
  by_cases hs : side = SIDE_LONG
  all_goals
    simp only [hs, ↓reduceIte] at hrFit hz ⊢
    have hEq : (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = rawB :=
      UInt64.toNat_inj.mp (by
        simp only [hs, ↓reduceIte]
        have := congrArg UInt64.toNat hz
        rw [u64_sub_toNat hrFit, UInt64.toNat_zero] at this
        omega)
    simp only [hs, ↓reduceIte] at hEq
    rw [hEq]
    exact wdOiRed_eq_self_of_raw_eq hrPos

theorem losingClearedM_oi_zero_of_raw_zero {M : Market} {L : Leg} {H : PortfolioHeader}
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hz : (if L.side = SIDE_LONG then (losingClearedM M L H).rawBasisLong
      else (losingClearedM M L H).rawBasisShort) = 0) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).oiLong else (losingClearedM M L H).oiShort) = 0 := by
  let Mwf := waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  have hZ := closeWdM_oi_zero_of_raw_zero (M := Mwf) hrPos
    (by rwa [wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by
      unfold losingClearedM at hz
      by_cases hs : L.side = SIDE_LONG
      all_goals simpa only [hs, ↓reduceIte, Mwf] using hz)
  unfold losingClearedM
  by_cases hs : L.side = SIDE_LONG
  all_goals simpa only [hs, ↓reduceIte, Mwf] using hZ

theorem losingClearedM_unchanged_fields (M : Market) (L : Leg) (H : PortfolioHeader) :
    (losingClearedM M L H).magic = M.magic ∧
    (losingClearedM M L H).dex = M.dex ∧
    (losingClearedM M L H).status = M.status :=
  let wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  let cw := closeWdM_unchanged_fields (waterfallM M (minU (lossOf L M) L.posPnl)
    (bufChargeOf L M H) (capDebOf L M H)) L.side L.rawBasis
  ⟨cw.1.trans wf.1, cw.2.2.2.1.trans wf.2.2.2.1, cw.2.1.trans wf.2.1⟩

theorem waterfallM_eval_eq (L : Leg) (M : Market) (pb buf capDeb : UInt64) :
    effNat L (waterfallM M pb buf capDeb) = effNat L M ∧
    kSideOf L (waterfallM M pb buf capDeb) = kSideOf L M ∧
    newMarginNat L (waterfallM M pb buf capDeb) (waterfallM M pb buf capDeb).mmBps = newMarginNat L M M.mmBps := by
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  have heff : effNat L (waterfallM M pb buf capDeb) = effNat L M := by
    unfold effNat
    rw [wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1,
      wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
  refine ⟨heff, by
    unfold TypedGeneralLiveness.kSideOf
    rw [wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], ?_⟩
  unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat
  rw [heff, wf.2.2.2.2.1, wf.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.1,
    wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1,
    wf.2.2.2.2.2.2.2.2.2.2.2.2.1]

theorem creditedD_bucketSum {D : Dex} {M : Market} {amt : UInt64}
    (hTIns : D.totalInsurance.toNat + (minU amt M.insFronted).toNat < 2 ^ 64)
    (hTRes : D.totalResidual.toNat + (amt - minU amt M.insFronted).toNat < 2 ^ 64) :
    let D' := creditedD D M amt
    D'.totalInsurance.toNat + D'.totalResidual.toNat =
      D.totalInsurance.toNat + D.totalResidual.toNat + amt.toNat ∧
    D'.totalCapital = D.totalCapital ∧ D'.totalBuffer = D.totalBuffer ∧
    D'.totalRewards = D.totalRewards ∧ D'.vaultBalance = D.vaultBalance := by
  dsimp only [creditedD]
  have hm := minU_le_left_toNat amt M.insFronted
  rw [u64_add_toNat hTIns, u64_add_toNat hTRes, u64_sub_toNat hm]
  exact ⟨by omega, rfl, rfl, rfl, rfl⟩

/-! ### 2. Kernel Building Blocks (Waterfall, Margin Sync, Trailing Market Lookup, Freshness Loop) -/

theorem afterAct {α β : Type} {op : SolanaM α} {k : α → SolanaM β}
    {s0 s : SvmState} {Q : β → SvmState → Prop} (hsp0 : s.stackSp = s0.stackSp)
    (run : ∃ a t, op s = .ok a t ∧ t.stackSp = s.stackSp)
    (next : ∀ a t, (op >>= pure) s = .ok a t → t.stackSp = s0.stackSp → ExecAuto.ExecOk (k a) t Q) :
    ExecAuto.ExecOk (op >>= k) s Q := by
  obtain ⟨a, t, h, hsp⟩ := run
  exact ExecAuto.ExecOk.bind_of_eq h (next a t (bind_step h rfl) (hsp.trans hsp0))

theorem sp_sub {ptr off delta : UInt64} {s : SvmState}
    (hv : delta.toNat ≤ (s.readU64 (ptr + off)).toNat) :
    ∃ r t, LeanSVM.subU64At ptr off delta Err.arithmeticOverflow s = .ok r t ∧ t.stackSp = s.stackSp :=
  let ⟨r, t, h⟩ := op17_sub_ok hv
  ⟨r, t, h, kSubU64At_sp h⟩

theorem sp_add {ptr off delta : UInt64} {s : SvmState}
    (hv : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64) :
    ∃ r t, addU64AtErr ptr off delta Err.arithmeticOverflow s = .ok r t ∧ t.stackSp = s.stackSp :=
  let ⟨r, t, h⟩ := op17_add_ok hv
  ⟨r, t, h, kAddU64AtErr_sp h⟩

private theorem ite_zero_lt (x : UInt64) : (if (0 : UInt64) < x then 0 else x) = 0 :=
  minU_zero_left x

local macro "ctx_act " h:ident hsp:ident run:term : tactic => `(tactic| (
  refine afterAct $hsp $run fun _ _ $h $hsp => ?_
  try dsimp only
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAct rfl $run fun _ _ $h _ => ?_
  try dsimp only
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))

theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L := by
  suffices ExecAuto.ExecOk (Core.Kernels.creditMarketFromLoser d m capDeb) s
      (fun _ s' => s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L) by
    obtain ⟨_, s', r, h⟩ := this
    exact ⟨s', r, h⟩
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.insFronted c.rm) ?_
  have hsp : s.stackSp = s.stackSp := rfl
  by_cases hp : (if capDeb < M.insFronted then capDeb else M.insFronted) > 0
  case' pos =>
    rw [ite_eq_left hp]
    ctx_act h hsp (sp_sub (show _ ≤ (Market.read _ m).insFronted.toNat from c.rm ▸ minU_le_right_toNat ..))
    ctx_act h hsp (sp_add (show (Market.read _ m).insurance.toNat + _ < _ from c.rm ▸ hIns))
    ctx_act h hsp (sp_add (show (Dex.read _ d).totalInsurance.toNat + _ < _ from c.rd ▸ hTIns))
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.cumRepaid c.rm) ?_
    ctx_act h hsp ⟨(), _, rfl, rfl⟩
  case' neg =>
    rw [ite_eq_right hp]
  all_goals
    by_cases hq : capDeb - (if capDeb < M.insFronted then capDeb else M.insFronted) > 0
    case' pos =>
      rw [ite_eq_left hq]
      ctx_act h hsp (sp_add (show (Market.read _ m).realizedPool.toNat + _ < _ from c.rm ▸ hPool))
      ctx_act h hsp (sp_add (show (Dex.read _ d).totalResidual.toNat + _ < _ from c.rd ▸ hRes))
    case' neg =>
      rw [ite_eq_right hq]
      have hz2 := u64_eq_zero_of_not_pos hq
    all_goals
      refine ⟨(), _, rfl, hsp, ?_⟩
      all_goals
        cases D
        cases M
        simp_all [creditedD, creditedM, minU]
        all_goals try simp only [ite_zero_lt, UInt64.add_zero, UInt64.sub_zero]
        all_goals try exact c

theorem writeOffShortfall_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (sf : UInt64)
    (allowBankrupt : Bool) (hab : sf ≠ 0 → allowBankrupt = true)
    (hTBuf : (minU sf M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64) :
    let bufCharge := minU sf M.buffer
    let M1 := { M with buffer := M.buffer - bufCharge, cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
    let D1 := { D with totalBuffer := D.totalBuffer - bufCharge }
    ∃ s', Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok sf s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) H L := by
  by_cases hsf : sf = 0
  · subst hsf
    refine ⟨s, by simp [Core.Kernels.writeOffShortfall], rfl, c.cc ?_ ?_ rfl rfl⟩
    · cases D
      simp [creditedD, minU_zero_left]
    · cases M
      simp [creditedM, minU_zero_left]
  obtain rfl := hab hsf
  let bufCharge := minU sf M.buffer
  let M1 := { M with buffer := M.buffer - bufCharge, cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
  let D1 := { D with totalBuffer := D.totalBuffer - bufCharge }
  suffices ExecAuto.ExecOk (Core.Kernels.writeOffShortfall d m sf true) s
      (fun r s' => r = sf ∧ s'.stackSp = s.stackSp ∧
        Ctx s0 s' d m p lp (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) H L) by
    obtain ⟨_, s', r, rfl, hsp, ct⟩ := this
    exact ⟨s', r, hsp, ct⟩
  have hsp : s.stackSp = s.stackSp := rfl
  unfold Core.Kernels.writeOffShortfall
  rw [ite_eq_right (by simpa using hsf), ite_eq_right (by decide)]
  refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.buffer c.rm) ?_
  by_cases hc : (if sf < M.buffer then sf else M.buffer) > 0
  · rw [ite_eq_left hc]
    ctx_act h hsp (sp_sub (show _ ≤ (Market.read _ m).buffer.toNat from c.rm ▸ minU_le_right_toNat sf M.buffer))
    ctx_act h hsp (sp_sub (show _ ≤ (Dex.read _ d).totalBuffer.toNat from c.rd ▸ hTBuf))
    refine ExecAuto.ExecOk.bind_of_eq (fieldRun Market.cumBadDebtPaid c.rm) ?_
    ctx_act h hsp ⟨(), _, rfl, rfl⟩
    obtain ⟨s4, h4, sp4, c4⟩ := creditMarketFromLoser_exists f c (minU sf M.buffer) hIns hTIns hPool hRes
    exact ExecAuto.ExecOk.bind_of_eq h4 ⟨sf, s4, rfl, rfl, sp4.trans hsp, c4⟩
  · rw [ite_eq_right hc]
    have hb0 : bufCharge = 0 := u64_eq_zero_of_not_pos hc
    refine ⟨sf, s, rfl, rfl, rfl, c.cc ?_ ?_ rfl rfl⟩
    · cases D
      simp [D1, hb0, creditedD, minU_zero_left]
    · cases M
      simp [M1, hb0, creditedM, minU_zero_left]
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
