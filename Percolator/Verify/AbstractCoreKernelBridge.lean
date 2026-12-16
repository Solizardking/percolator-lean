/-
  Percolator.Verify.AbstractCoreKernelBridge
  Kernel-level postconditions for `sweepResolvedDust` and the `handleClaimResolved` tail,
  connecting compiled Core state updates directly to exact typed records.
-/
import Percolator.Verify.AbstractTradeWire1
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreKernelBridge

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1

/-! ## 1. Pure Dust-Sweep Postcondition -/

/-- Exact abstract postcondition of `sweepResolvedDust` on `(Dex, Market)`. -/
def DustSwept (d d' : Dex) (m m' : Market) : Prop :=
  d'.magic = d.magic ∧ d'.quoteMint = d.quoteMint ∧ d'.vaultPda = d.vaultPda ∧
  d'.vaultBalance = d.vaultBalance ∧ d'.totalCapital = d.totalCapital ∧
  (DexBucketsConserved d → DexBucketsConserved d') ∧
  m'.magic = m.magic ∧ m'.dex = m.dex ∧ m'.marketId = m.marketId ∧
  m'.status = m.status ∧ m'.totalPosPnl = m.totalPosPnl ∧
  m'.resolvedNum = m.resolvedNum ∧ m'.resolvedDen = m.resolvedDen ∧
  m'.realizedPool.toNat ≤ m.realizedPool.toNat ∧
  (m.totalPosPnl ≠ 0 → d' = d ∧ m' = m) ∧
  m'.insurance.toNat + d.totalInsurance.toNat = m.insurance.toNat + d'.totalInsurance.toNat ∧
  m'.buffer.toNat + d.totalBuffer.toNat = m.buffer.toNat + d'.totalBuffer.toNat ∧
  mktFrozenFields m' = mktFrozenFields m ∧ (MktGlobalInv m → MktGlobalInv m') ∧
  m'.cumBadDebtPaid = m.cumBadDebtPaid

/-- `sweepResolvedDust` satisfies `DustSwept` on any valid `(Dex, Market)` frame. -/
theorem sweepResolvedDust_dustSwept {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    DustSwept (Dex.read s d) (Dex.read t d) (Market.read s m) (Market.read t m) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) :=
    ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · rename_i hZ
    have hPnl0 : (Market.read s m).totalPosPnl = 0 := beq_iff_eq.mp hZ
    ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p)
          (Leg.read s (legPtrAt p 0)))
        (hMid : DustSwept (Dex.read s d) DX (Market.read s m) MX)
        (h : tail st = .ok () t) :
        DustSwept (Dex.read s d) (Dex.read t d) (Market.read s m) (Market.read t m) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd, c.rm]
        unfold DustSwept DexBucketsConserved at hMid ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h15, h16, h17, h18, h19⟩ := hMid
        refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12, h13, h14,
          fun hne => absurd hPnl0 hne, ?_, ?_, h17, ?_, h19⟩
        · intro hCon
          have hC := h6 hCon
          first
          | exact hC
          | (try dsimp only at hC ⊢
             grind)
        · first
          | exact h15
          | (try dsimp only at h15 ⊢
             grind)
        · first
          | exact h16
          | (try dsimp only at h16 ⊢
             grind)
        · intro hInv
          have hX := h18 hInv
          dsimp only [MktGlobalInv] at hX ⊢
          first
          | exact hX
          | exact ⟨hX.1, hX.2.1, hX.2.2.1, Or.inr rfl, fun _ => rfl, hX.2.2.2.2.2⟩
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      refine finish c ?_ h
      unfold DustSwept DexBucketsConserved
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        fun hne => absurd hPnl0 hne, ?_, ?_, rfl, ?_, rfl⟩
      · intro hCon
        first | exact hCon | (try dsimp only at hCon ⊢
                              grind)
      · first | exact Nat.le_refl _ | exact Nat.zero_le _
      · try dsimp only
        all_goals first | rfl | grind
      · try dsimp only
        all_goals first | rfl | grind
      · intro hInv
        first | exact hInv | exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, Or.inl rfl, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  · fin
    rw [c.rd, c.rm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, id, rfl⟩

/-! ## 2. Exact `handleClaimResolved` Tail Extraction -/

/-- Exact postcondition of the `handleClaimResolved` tail (credit, pnl debit, leg zero/free,
    and dust sweep) on a valid `(Dex, Market, Portfolio)` frame. -/
theorem claim_tail_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s post : SvmState} (pay posPnl : UInt64)
    (hRun : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if posPnl > 0 then
        let _ ← Market.sub_totalPosPnl m posPnl
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () post) :
    let D := Dex.read s d
    let M := Market.read s m
    let H := PortfolioHeader.read s p
    let Dmid : Dex :=
      { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay }
    let Mmid : Market :=
      { M with realizedPool := M.realizedPool - pay, totalPosPnl := M.totalPosPnl - posPnl }
    pay.toNat ≤ M.realizedPool.toNat ∧ pay.toNat ≤ D.totalResidual.toNat ∧
    H.capital.toNat + pay.toNat < 2 ^ 64 ∧ D.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
    posPnl.toNat ≤ M.totalPosPnl.toNat ∧
    DustSwept Dmid (Dex.read post d) Mmid (Market.read post m) ∧
    PortfolioHeader.read post p = { H with capital := H.capital + pay } ∧
    (Leg.read post (legPtrAt p i)).posPnl = 0 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i →
      Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c0 : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) :=
    ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  have hTail {st : SvmState}
      (c : Ctx s st d m p (legPtrAt p i)
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay
          totalCapital := (Dex.read s d).totalCapital + pay }
        { Market.read s m with
          realizedPool := (Market.read s m).realizedPool - pay
          totalPosPnl := (Market.read s m).totalPosPnl - posPnl }
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay }
        { Leg.read s (legPtrAt p i) with posPnl := 0 })
      (hFS : (do
        freeLegIfEmpty p i
        sweepResolvedDust d m : SolanaM Unit) st = .ok () post) :
      DustSwept
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay
          totalCapital := (Dex.read s d).totalCapital + pay }
        (Dex.read post d)
        { Market.read s m with
          realizedPool := (Market.read s m).realizedPool - pay
          totalPosPnl := (Market.read s m).totalPosPnl - posPnl }
        (Market.read post m) ∧
      PortfolioHeader.read post p =
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay } ∧
      (Leg.read post (legPtrAt p i)).posPnl = 0 ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
    obtain ⟨_, s4, hFree, hSweep⟩ := (bind_ok_iff ..).mp hFS
    obtain ⟨_, hClr, hKeep, hOthF, hHdrF, hDexF, hMktF⟩ := freeLegIfEmpty_spec pf i hi st s4 hFree
    have hDust := sweepResolvedDust_dustSwept pf hSweep
    obtain ⟨_, hHdrS, hLegsS⟩ := sweepResolvedDust_id pf hSweep
    rw [hDexF, hMktF, c.rd, c.rm] at hDust
    have hPnl4 : (Leg.read s4 (legPtrAt p i)).posPnl = 0 := by
      by_cases hCond : (Leg.read st (legPtrAt p i)).active ≠ 0 ∧
          (Leg.read st (legPtrAt p i)).side = SIDE_FLAT ∧
          (Leg.read st (legPtrAt p i)).rawBasis = 0 ∧
          (Leg.read st (legPtrAt p i)).posPnl = 0 ∧
          (Leg.read st (legPtrAt p i)).lockedMm = 0
      · rw [hClr hCond]
        rfl
      · rw [hKeep hCond, c.rl]
    refine ⟨hDust, hHdrS.trans (hHdrF.trans c.rh), ?_, fun j hj hne => ?_⟩
    · rw [hLegsS i hi]
      exact hPnl4
    · rw [hLegsS j hj, hOthF j hj hne]
      exact Ctx.other_leg pf hi hj hne.symm c
  have hAfterPay {s1 : SvmState}
      (c1 : Ctx s s1 d m p (legPtrAt p i)
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay
          totalCapital := (Dex.read s d).totalCapital + pay }
        { Market.read s m with realizedPool := (Market.read s m).realizedPool - pay }
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay }
        (Leg.read s (legPtrAt p i)))
      (h : (do
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (legPtrAt p i) 0
        freeLegIfEmpty p i
        sweepResolvedDust d m : SolanaM Unit) s1 = .ok () post) :
      posPnl.toNat ≤ (Market.read s m).totalPosPnl.toNat ∧
      DustSwept
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay
          totalCapital := (Dex.read s d).totalCapital + pay }
        (Dex.read post d)
        { Market.read s m with
          realizedPool := (Market.read s m).realizedPool - pay
          totalPosPnl := (Market.read s m).totalPosPnl - posPnl }
        (Market.read post m) ∧
      PortfolioHeader.read post p =
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay } ∧
      (Leg.read post (legPtrAt p i)).posPnl = 0 ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
    have c := c1
    by_cases hPos : posPnl > 0
    · simp only [hPos, ↓reduceIte] at h
      ctx_peel_step h
      ctx_peel_step h
      exact ⟨by omega, hTail c h⟩
    · simp only [hPos, ↓reduceIte] at h
      have hP0 : posPnl = 0 := u64_eq_zero_of_not_pos hPos
      subst hP0
      change (do
        Leg.set_posPnl (legPtrAt p i) 0
        freeLegIfEmpty p i
        sweepResolvedDust d m : SolanaM Unit) s1 = .ok () post at h
      ctx_peel_step h
      refine ⟨Nat.zero_le _, ?_⟩
      exact hTail (by simpa only [UInt64.sub_zero] using c) h
  have c := c0
  have h := hRun
  by_cases hPay : pay > 0
  · simp only [hPay, ↓reduceIte] at h
    ctx_peel_step h
    ctx_peel_step h
    ctx_peel_step h
    ctx_peel_step h
    obtain ⟨hPnlLe, hRest⟩ := hAfterPay c h
    exact ⟨by omega, by omega, by omega, by omega, hPnlLe, hRest⟩
  · simp only [hPay, ↓reduceIte] at h
    have hZ : pay = 0 := u64_eq_zero_of_not_pos hPay
    subst hZ
    have c1 : Ctx s s d m p (legPtrAt p i)
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - 0
          totalCapital := (Dex.read s d).totalCapital + 0 }
        { Market.read s m with realizedPool := (Market.read s m).realizedPool - 0 }
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + 0 }
        (Leg.read s (legPtrAt p i)) := by
      simpa only [UInt64.sub_zero, UInt64.add_zero] using c0
    obtain ⟨hPnlLe, hRest⟩ := hAfterPay c1 h
    have hHlt : (PortfolioHeader.read s p).capital.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
    have hDlt : (Dex.read s d).totalCapital.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
    exact ⟨Nat.zero_le _, Nat.zero_le _, by simpa using hHlt, by simpa using hDlt, hPnlLe, hRest⟩

end Percolator.Verify.AbstractCoreKernelBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreKernelBridge."
