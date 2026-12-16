import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractExactCoreSpecSettleModel
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `handleClaimResolved` (Op 17) (Issue #171, keystone)

`handleClaimResolved_run` steps the compiled handler ONCE: prefix context (`DMPCtx`), resolved-status
guard, leg lookup, market-key and flat-leg checks, and the payout quotient. It returns the found slot,
the payout, the exact typed records after the handler's direct field writes (`claimQ`) with their
no-wrap guards, and the two kernel calls of the tail (`freeLegIfEmpty`, `sweepResolvedDust`).
-/namespace Percolator.Verify.AbstractExactCoreSpecClaimResolved
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1 AgaveAuto TxCommitFrame Classical
open AbstractExactCoreSpecRefreshLeg AbstractExactCoreSpecSettleModel
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- Records after the direct payout writes of `handleClaimResolved`: `pay` moves from the market's
    realized pool (and the dex residual) into portfolio capital, and the claimed `pp` leaves
    `totalPosPnl` and the leg. -/
def claimQ (q : Quad) (pay pp : UInt64) : Quad :=
  { dex := { q.dex with totalResidual := q.dex.totalResidual - pay, totalCapital := q.dex.totalCapital + pay },
    mkt := { q.mkt with realizedPool := q.mkt.realizedPool - pay, totalPosPnl := q.mkt.totalPosPnl - pp },
    hdr := { q.hdr with capital := q.hdr.capital + pay },
    leg := { q.leg with posPnl := 0 } }

/-- The compiled tail of `handleClaimResolved` after the payout quotient `pay` is known. -/
def claimTail (d m p idx pay pp : UInt64) : SolanaM Unit := do
  if pay > 0 then
    let _ ← Market.sub_realizedPool m pay
    let _ ← Dex.sub_totalResidual d pay
    let _ ← PortfolioHeader.add_capital p pay
    let _ ← Dex.add_totalCapital d pay
  if pp > 0 then
    let _ ← Market.sub_totalPosPnl m pp
  Leg.set_posPnl (legPtrAt p idx) 0
  freeLegIfEmpty p idx
  sweepResolvedDust d m

/-- The direct writes of the claim tail refine `claimQ` exactly, never wrap, and leave the two
    kernel calls `freeLegIfEmpty` and `sweepResolvedDust`. -/
theorem claimTail_exact {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8) {s t : SvmState}
    (pay pp : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p idx) = L) (h : claimTail d m p idx pay pp s = .ok () t) :
    ∃ sA sF, Ctx s sA d m p (legPtrAt p idx) (claimQ ⟨D, M, H, L⟩ pay pp).dex (claimQ ⟨D, M, H, L⟩ pay pp).mkt
        (claimQ ⟨D, M, H, L⟩ pay pp).hdr (claimQ ⟨D, M, H, L⟩ pay pp).leg ∧
      (pay.toNat ≤ M.realizedPool.toNat ∧ pay.toNat ≤ D.totalResidual.toNat ∧
        H.capital.toNat + pay.toNat < 2 ^ 64 ∧ D.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
        pp.toNat ≤ M.totalPosPnl.toNat) ∧
      freeLegIfEmpty p idx sA = .ok () sF ∧ sweepResolvedDust d m sF = .ok () t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p idx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold claimTail at h
  by_cases hpay : pay > 0
  all_goals by_cases hpp : pp > 0
  all_goals
    try obtain rfl := u64_eq_zero_of_not_pos hpay
    try obtain rfl := u64_eq_zero_of_not_pos hpp
    simp only [hpay, hpp, ↓reduceIte] at h
    repeat (first | ctx_peel_step h | unlet_run h)
    obtain ⟨_, sF, free, sweep⟩ := (bind_ok_iff ..).mp h
    refine ⟨_, sF, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, free, sweep⟩
    · simp only [claimQ, UInt64.sub_zero, UInt64.add_zero]
      exact c
    all_goals first
      | assumption
      | exact Nat.zero_le _
      | exact UInt64.toNat_lt _

/-- The typed records the claim tail starts from, read at `sC`. -/
def preQ (u : DMPCtx c metas signers ix w.progId) (sC : SvmState) (idx : UInt64) : Quad :=
  ⟨Dex.read sC (u.b.dataPtr 0), Market.read sC (u.b.dataPtr 1), PortfolioHeader.read sC (u.b.dataPtr 2),
    Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)⟩

/-- The payout decided by the handler: zero when the ratio is unset or nothing is claimable, else the
    floor quotient `posPnl * resolvedNum / resolvedDen` (which fits in a `UInt64`). -/
def ClaimPay (M : Market) (L : Leg) (pay : UInt64) : Prop :=
  ((M.resolvedDen = 0 ∨ L.posPnl = 0) ∧ pay = 0) ∨
  (M.resolvedDen ≠ 0 ∧ L.posPnl ≠ 0 ∧ 0 < M.resolvedDen.toNat ∧
    pay.toNat = L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat)

/-- Factorization of a successful `handleClaimResolved`: `sC` is the state the writes start from
    (stack-only away from the CPI-staged input, where every guard was read), `idx` the found leg
    slot, `pay` the payout. -/
structure ClaimRun (u : DMPCtx c metas signers ix w.progId) (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (idx pay : UInt64) (sC : SvmState) : Prop where
  stack : MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False)
  hi : idx.toNat < 8
  status : (Market.read sC (u.b.dataPtr 1)).status = STATUS_RESOLVED
  find : findLegLoop (u.b.dataPtr 2) (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).marketId 0
    (u.b.sPreCpi hCpi) = .ok idx (u.b.sPreCpi hCpi)
  market : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1
  flat : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_FLAT ∧
    (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis = 0
  payEq : ClaimPay (preQ u sC idx).mkt (preQ u sC idx).leg pay
  cert : TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
  guards : pay.toNat ≤ (preQ u sC idx).mkt.realizedPool.toNat ∧
    pay.toNat ≤ (preQ u sC idx).dex.totalResidual.toNat ∧
    (preQ u sC idx).hdr.capital.toNat + pay.toNat < 2 ^ 64 ∧
    (preQ u sC idx).dex.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
    (preQ u sC idx).leg.posPnl.toNat ≤ (preQ u sC idx).mkt.totalPosPnl.toNat
  body : ∃ sA sF, Ctx sC sA (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) (legPtrAt (u.b.dataPtr 2) idx)
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).dex
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).mkt
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).hdr
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).leg ∧
    freeLegIfEmpty (u.b.dataPtr 2) idx sA = .ok () sF ∧
    sweepResolvedDust (u.b.dataPtr 0) (u.b.dataPtr 1) sF = .ok () sPost

/-- Op 17 (`claimResolved`), stepped once: every successful run factors as a `ClaimRun`. -/
theorem handleClaimResolved_run (w : TypedWorld) (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (u : DMPCtx c metas signers ix w.progId) (idx pay : UInt64) (sC : SvmState),
      ClaimRun u hCpi sPost idx pay sC := by
  obtain ⟨u0, cert⟩ := handleClaimResolved_cert w bounds run
  unfold Core.TradeAndLiqOps.handleClaimResolved at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf
  svm_peel_step h
  have hSt0 : (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_RESOLVED := hg
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, -⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  obtain ⟨_, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqMk, hEqRm⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hRm
  subst sRm
  have hMk0 : (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hEqMk.trans (bundle_key_after_stackOnly 1 (u.hnd 1) (MemStackOr.refl _ _))
  svm_peel_step h
  have hFlat : (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_FLAT ∧
    (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)).rawBasis = 0 := hg
  svm_peel_all h
  have finish : ∀ (pay : UInt64) (sC : SvmState), MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False) →
      ClaimPay (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
        (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)) pay →
      claimTail (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx pay
        (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)).posPnl sC = .ok () sPost →
      ClaimRun u hCpi sPost idx pay sC := by
    intro pay sC stack hPay hT
    have eM := Market.read_eq_of_memStackOr pf.vm stack fun _ _ hF => hF.elim
    have eL := Leg.read_eq_of_memStackOr (pf.leg hi).vl stack fun _ _ hF => hF.elim
    obtain ⟨sA, sF, cA, g, free, sweep⟩ := claimTail_exact pf hi pay _ rfl rfl rfl rfl hT
    rw [← eL] at cA g hPay
    rw [← eM] at hPay
    exact ⟨stack, hi, eM ▸ hSt0, find, eL ▸ hMk0, eL ▸ hFlat, hPay, cert, g, sA, sF, cA, free, sweep⟩
  rcases dmp_ifRun h with ⟨hz, h⟩ | ⟨hz, h⟩
  · obtain ⟨pay, s0, hPure, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    have hP : ClaimPay (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
        (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)) 0 :=
      Or.inl ⟨hz, rfl⟩
    have hT : claimTail (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx 0
        (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) idx)).posPnl (u.b.sPreCpi hCpi) = .ok () sPost := by
      unfold claimTail
      exact h
    exact ⟨u, idx, 0, _, finish 0 (u.b.sPreCpi hCpi) (MemStackOr.refl _ _) hP hT⟩
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    obtain ⟨hDen, hVal, hStep⟩ := mulDiv64_step room hp
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    refine ⟨u, idx, pay, mid, finish pay mid hStep.2.1 (Or.inr ⟨hz.1, hz.2, hDen, hVal⟩) ?_⟩
    unfold claimTail
    exact h

end Percolator.Verify.AbstractExactCoreSpecClaimResolved

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecClaimResolved."
