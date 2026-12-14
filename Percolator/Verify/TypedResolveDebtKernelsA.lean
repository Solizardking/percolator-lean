import Percolator.Verify.TypedResolveDebtBase
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.Hygiene

/-!
# Kernel Helper Lemmas: `PotMutex`, Firewall Shortfall, and `finK` Fields (Issue #158)

Proves `PotMutex`, `ResolvedOk`, and structural field preservation across
`creditMarketFromLoser`, `realizeWinnerPnl`, `settleFirewallLoss`, `tailK`,
and `finK` without requiring `DexBucketsConserved`.
-/

namespace Percolator.Verify.TypedResolveDebtKernelsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase

/-- Resolved-market invariants carried inside `MktDebtOk`. -/
def ResolvedOk (m : Market) : Prop :=
  m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧ m.insFronted = 0 ∧
    m.rawBasisLong = 0 ∧ m.rawBasisShort = 0

/-- Position-structural market fields unchanged by settlement kernels. -/
def MktPosFieldsEq (a b : Market) : Prop :=
  b.magic = a.magic ∧ b.dex = a.dex ∧ b.marketId = a.marketId ∧
  b.kLong = a.kLong ∧ b.kShort = a.kShort ∧
  b.oiLong = a.oiLong ∧ b.oiShort = a.oiShort ∧
  b.rawBasisLong = a.rawBasisLong ∧ b.rawBasisShort = a.rawBasisShort

theorem MktPosFieldsEq.refl (a : Market) : MktPosFieldsEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem MktPosFieldsEq.trans {a b c : Market}
    (h1 : MktPosFieldsEq a b) (h2 : MktPosFieldsEq b c) : MktPosFieldsEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩
/-- Leg identity/position fields unchanged by settlement kernels. -/
def LegPosFieldsEq (a b : Leg) : Prop :=
  b.active = a.active ∧ b.market = a.market ∧ b.marketId = a.marketId ∧
  b.side = a.side ∧ b.rawBasis = a.rawBasis
theorem LegPosFieldsEq.refl (a : Leg) : LegPosFieldsEq a a := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem LegPosFieldsEq.trans {a b c : Leg}
    (h1 : LegPosFieldsEq a b) (h2 : LegPosFieldsEq b c) : LegPosFieldsEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem potMutex_creditMarketFromLoser {d m p lp : Ptr} {pay : UInt64} {s t : SvmState}
    (f : Frame d m p lp) (h : creditMarketFromLoser d m pay s = .ok () t)
    (pm : PotMutex (Market.read s m)) (res : ResolvedOk (Market.read s m)) :
    PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
      MktPosFieldsEq (Market.read s m) (Market.read t m) ∧
      (Market.read t m).status = (Market.read s m).status ∧
      Leg.read t lp = Leg.read s lp := by
  obtain ⟨_, mt, ctx, _, update, -, -⟩ :=
    creditMarketFromLoser_spec f pay s t rfl rfl rfl rfl h
  rw [ctx.rm, ctx.rl, update]
  refine ⟨?_, ?_, MktPosFieldsEq.refl _, rfl, rfl⟩
  · by_cases hle : pay < (Market.read s m).insFronted
    · have hsub : pay - minU pay (Market.read s m).insFronted = 0 := by
        simp [minU, hle]
      rcases pm with hR | hF
      · exact Or.inl (by simp [hsub, hR])
      · simp [hF] at hle
    · have hmin : minU pay (Market.read s m).insFronted = (Market.read s m).insFronted := by
        simp [minU, hle]
      exact Or.inr (by simp [hmin])
  · intro hst
    obtain ⟨hNum, hF, hRL, hRS⟩ := res hst
    have hmin : minU pay (Market.read s m).insFronted = 0 := by
      simp [minU, hF]
    exact ⟨hNum, by
      rw [hmin, hF]
      rfl, hRL, hRS⟩

theorem potMutex_realizeWinnerPnl {d m p lp : Ptr} {pos ret : UInt64} {s t : SvmState}
    (f : Frame d m p lp) (room : StackRoom s 8) (h : realizeWinnerPnl d m p pos s = .ok ret t)
    (pm : PotMutex (Market.read s m)) (res : ResolvedOk (Market.read s m)) :
    PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
      MktPosFieldsEq (Market.read s m) (Market.read t m) ∧
      (Market.read t m).status = (Market.read s m).status ∧
      Leg.read t lp = Leg.read s lp := by
  rcases realizeWinnerPnl_spec f pos ret s t rfl rfl rfl rfl room h with
    ⟨_, ctx⟩ | ⟨_, hpos, _, mt, _, ctx, _, _, _, _, paid⟩
  · rw [ctx.rm, ctx.rl]
    exact ⟨pm, res, MktPosFieldsEq.refl _, rfl, rfl⟩
  · rw [ctx.rm, ctx.rl]
    rcases paid with ⟨hpool, _, update, _⟩ | ⟨_, update, _⟩
    · rw [update]
      refine ⟨?_, fun hst => res hst, MktPosFieldsEq.refl _, rfl, rfl⟩
      rcases pm with hR | hF
      · exact Or.inl (by
          apply UInt64.toNat_inj.mp
          rw [u64_sub_toNat (Nat.le_trans hpos hpool), hR]
          simp)
      · exact Or.inr hF
    · rw [update]
      refine ⟨?_, ?_, MktPosFieldsEq.refl _, rfl, rfl⟩
      · by_cases hlt : pos < (Market.read s m).realizedPool
        · have hsub : pos - minU pos (Market.read s m).realizedPool = 0 := by
            simp [minU, hlt]
          rcases pm with hR | hF
          · simp [hR] at hlt
          · exact Or.inr (by simp [hsub, hF])
        · have hmin : minU pos (Market.read s m).realizedPool = (Market.read s m).realizedPool := by
            simp [minU, hlt]
          exact Or.inl (by simp [hmin])
      · intro hst
        unfold realizeWinnerPnl at h
        split at h
        · obtain ⟨_, _⟩ := (pure_ok_iff ..).mp h
          have hpos0 : pos = 0 := eq_of_beq (by assumption)
          obtain ⟨hNum, hF, hRL, hRS⟩ := res hst
          exact ⟨hNum, by
            rw [hpos0, minU_zero_left, hF]
            rfl, hRL, hRS⟩
        · have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
          ctx_peel h
          have hne : (Market.read s m).status != STATUS_ACTIVE := by
            rw [hst]
            decide
          simp only [hne, ↓reduceIte] at h
          obtain ⟨_, hstEq⟩ := (pure_ok_iff ..).mp h
          have hEq := ctx.rm
          rw [hstEq, update] at hEq
          have hF : (Market.read s m).insFronted =
              (Market.read s m).insFronted + (pos - minU pos (Market.read s m).realizedPool) :=
            congrArg Market.insFronted hEq
          exact ⟨(res hst).1, hF.symm.trans (res hst).2.1, (res hst).2.2.1, (res hst).2.2.2⟩

private theorem creditedMkt_inv (M : Market) (pay : UInt64)
    (pm : PotMutex M) (res : ResolvedOk M) :
    let rep := minU pay M.insFronted
    let M' : Market := { M with
      insFronted := M.insFronted - rep, insurance := M.insurance + rep,
      cumRepaid := M.cumRepaid + rep, realizedPool := M.realizedPool + (pay - rep) }
    PotMutex M' ∧ ResolvedOk M' ∧ MktPosFieldsEq M M' ∧ M'.status = M.status := by
  dsimp only
  refine ⟨?_, ?_, MktPosFieldsEq.refl M, rfl⟩
  · by_cases hle : pay < M.insFronted
    · have hsub : pay - minU pay M.insFronted = 0 := by simp [minU, hle]
      rcases pm with hR | hF
      · exact Or.inl (by simp [hsub, hR])
      · simp [hF] at hle
    · have hmin : minU pay M.insFronted = M.insFronted := by simp [minU, hle]
      exact Or.inr (by simp [hmin])
  · intro hst
    obtain ⟨hNum, hF, hRL, hRS⟩ := res hst
    have hmin : minU pay M.insFronted = 0 := by simp [minU, hF]
    exact ⟨hNum, by
      rw [hmin, hF]
      rfl, hRL, hRS⟩

theorem firewall_shortfall_and_inv {d m p lp : Ptr} {pos loss : UInt64} {ret : UInt64 × UInt64}
    {ab : Bool} {s t : SvmState} (f : Frame d m p lp)
    (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t)
    (pm : PotMutex (Market.read s m)) (res : ResolvedOk (Market.read s m)) :
    ret.2.toNat = loss.toNat -
      (pos.toNat + (PortfolioHeader.read s p).capital.toNat + (Leg.read s lp).lockedMm.toNat) ∧
    PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
    MktPosFieldsEq (Market.read s m) (Market.read t m) ∧
    (Market.read t m).status = (Market.read s m).status ∧
    LegPosFieldsEq (Leg.read s lp) (Leg.read t lp) ∧
    (Leg.read t lp).entryK = (Leg.read s lp).entryK := by
  let pb := minU loss pos
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = pb from rfl] at h
  bdn v s1 hb
  obtain ⟨M1, c, eqM1, _⟩ := burnStep_spec f pb c hb
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bdn v s2 hf
  obtain ⟨H2, c, eqH2⟩ := freeStep_spec f _ fd c rfl hf
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bdn v s3 hl
  obtain ⟨H3, L3, c, eqH3, eqL3, _⟩ := lockStep_spec f _ ld c rfl hl
  bdn sf s4 hw
  obtain ⟨hSfEq, _, D2, M2, c, _, eqM2, _, _, _⟩ := writeOff_unified f _ _ ab c hw
  bdn v s5 hc
  obtain ⟨D3, M3, c, _, _, eqM3, _, _, _⟩ := capStep_spec f (fd + ld) c hc
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  subst ret
  have hSfNat : sf.toNat = loss.toNat -
      (pos.toNat + (PortfolioHeader.read s p).capital.toNat + (Leg.read s lp).lockedMm.toNat) := by
    change sf = loss - pb - fd - ld at hSfEq
    have m1 : pb.toNat = min loss.toNat pos.toNat := minU_toNat loss pos
    have m2 : fd.toNat = min (loss - pb).toNat (PortfolioHeader.read s p).capital.toNat :=
      minU_toNat (loss - pb) (PortfolioHeader.read s p).capital
    have m3 : ld.toNat = min (loss - pb - fd).toNat (Leg.read s lp).lockedMm.toNat :=
      minU_toNat (loss - pb - fd) (Leg.read s lp).lockedMm
    have h1 := u64_sub_toNat (show pb.toNat ≤ loss.toNat by omega)
    have h2 := u64_sub_toNat (show fd.toNat ≤ (loss - pb).toNat by omega)
    have h3 := u64_sub_toNat (show ld.toNat ≤ (loss - pb - fd).toNat by omega)
    rw [hSfEq, h3, m3, h2, m2, h1, m1]
    omega
  have hInv1 : PotMutex M1 ∧ ResolvedOk M1 ∧ MktPosFieldsEq (Market.read s m) M1 ∧
      M1.status = (Market.read s m).status := by
    subst eqM1
    exact ⟨pm, res, MktPosFieldsEq.refl _, rfl⟩
  let M1b : Market := { M1 with
    buffer := M1.buffer - minU (loss - pb - fd - ld) M1.buffer,
    cumBadDebtPaid := M1.cumBadDebtPaid + minU (loss - pb - fd - ld) M1.buffer }
  have hInv1b : PotMutex M1b ∧ ResolvedOk M1b ∧ MktPosFieldsEq M1 M1b ∧ M1b.status = M1.status :=
    ⟨hInv1.1, hInv1.2.1, MktPosFieldsEq.refl _, rfl⟩
  have hInv2 : PotMutex M2 ∧ ResolvedOk M2 ∧ MktPosFieldsEq M1b M2 ∧ M2.status = M1b.status := by
    rw [eqM2]
    exact creditedMkt_inv M1b (minU (loss - pb - fd - ld) M1.buffer) hInv1b.1 hInv1b.2.1
  have hInv3 : PotMutex M3 ∧ ResolvedOk M3 ∧ MktPosFieldsEq M2 M3 ∧ M3.status = M2.status := by
    rw [eqM3]
    exact creditedMkt_inv M2 (fd + ld) hInv2.1 hInv2.2.1
  rw [c.rm, c.rl, eqL3]
  exact ⟨hSfNat, hInv3.1, hInv3.2.1,
    hInv1.2.2.1.trans (hInv1b.2.2.1.trans (hInv2.2.2.1.trans hInv3.2.2.1)),
    hInv3.2.2.2.trans (hInv2.2.2.2.trans (hInv1b.2.2.2.trans hInv1.2.2.2)),
    LegPosFieldsEq.refl _, rfl⟩

theorem tailK_fields {d m p : Ptr} {idx slot pp r0 ret : UInt64} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p idx slot pp r0 s = .ok ret t)
    (pm : PotMutex (Market.read s m)) (res : ResolvedOk (Market.read s m)) :
    ret = r0 ∧ PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
    MktPosFieldsEq (Market.read s m) (Market.read t m) ∧
    (Market.read t m).status = (Market.read s m).status ∧
    LegPosFieldsEq (Leg.read s (legPtrAt p idx)) (Leg.read t (legPtrAt p idx)) ∧
    (Leg.read t (legPtrAt p idx)).entryK = (Leg.read s (legPtrAt p idx)).entryK := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  unfold tailK at h
  bdn v s1 hw
  have hW := potMutex_realizeWinnerPnl f (room.mono (by decide)) hw pm res
  obtain ⟨_, _, _, cw, -, -, -, -⟩ :=
    winner_norm (realizeWinnerPnl_spec f pp v s s1 rfl rfl rfl rfl (room.mono (by decide)) hw)
  have c := c.trans cw
  setL Leg.read_after_set_posPnl
  bdn _ s3 hs
  have room3 : StackRoom _ 40 :=
    StackRoom.of_sp_eq ((winner _ _ _ _ (room.mono (by decide)) hw).room_after (room.mono (by decide)))
      (storeU64_sp hk)
  obtain ⟨_, _, _, _, cm, -⟩ := syncLegMargins_spec pf hi slot _ s3 c.rd c.rm c.rh c.rl room3 hs
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  rw [cm.rm, cm.rl, ← cw.rm]
  refine ⟨hr, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_, ?_⟩
  · rw [← cw.rl]
    exact LegPosFieldsEq.refl _
  · rw [← cw.rl]

theorem finK_fields {d m p : Ptr} {idx slot k pp r0 ret : UInt64} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p idx slot k pp r0 s = .ok ret t)
    (pm : PotMutex (Market.read s m)) (res : ResolvedOk (Market.read s m)) :
    ret = r0 ∧ PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
    MktPosFieldsEq (Market.read s m) (Market.read t m) ∧
    (Market.read t m).status = (Market.read s m).status ∧
    LegPosFieldsEq (Leg.read s (legPtrAt p idx)) (Leg.read t (legPtrAt p idx)) ∧
    (Leg.read t (legPtrAt p idx)).entryK = k := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  have r := tailK_fields pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) winner h (c.rm ▸ pm) (c.rm ▸ res)
  rw [c.rm, c.rl] at r
  exact r

#print axioms potMutex_creditMarketFromLoser
#print axioms potMutex_realizeWinnerPnl
#print axioms firewall_shortfall_and_inv
#print axioms finK_fields

end Percolator.Verify.TypedResolveDebtKernelsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtKernelsA."
