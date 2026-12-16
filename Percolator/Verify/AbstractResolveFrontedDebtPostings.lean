import Percolator.Verify.AbstractResolveFrontedDebtModel
import Percolator.Verify.AbstractExactCoreSpecSettleFrame

/-!
Posting bridges: compiled loss, loser payment, fronting, write-off and firewall postings.
The kernel facts come from the exact settlement specs (`AbstractExactCoreSpecSettle*`).
-/
namespace Percolator.Verify.AbstractResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettleNet AbstractExactCoreSpecSettle
open AbstractExactCoreSpecSettleFrame

/-- Loss-side settlement accounting, with the saturation excess fixed by the compiled quotient.
`posting` and `lossSplit` are local accounting obligations, not solvency assumptions.
-/
theorem compiled_loss_posting_preserves_debt
    {m n : Market} {xs ys fresh : List Leg} {l : Leg} {U burn cash sf buffer : Nat}
    {diff loss : UInt64} {s t : SvmState}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf n l.side)
    (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT)
    (losing : TypedChainComposition.kSideOf m l.side ≤ l.entryK.toNat)
    (difference : diff.toNat = l.entryK.toNat - TypedChainComposition.kSideOf m l.side)
    (room : StackRoom s 8)
    (run : mulDiv64CeilSat l.rawBasis diff (POS_SCALE * K_SCALE) s = .ok loss t)
    (lossSplit : loss.toNat = burn + cash + sf)
    (posting : poolNet n - poolNet m = (burn : Int) + cash + min sf buffer) :
    FrontedDebtInv n (xs ++ fresh ++ ys)
      (U + uncovered sf buffer + satExcess l.rawBasis.toNat diff.toNat loss.toNat) := by
  have rounded := Int.ofNat_le.mpr (compiled_loss_with_excess_covers room run)
  rw [difference, Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub losing, ← singleton_unreal side] at rounded
  apply frontedDebtInv_preserved_step (a := ⟨m, xs ++ [l] ++ ys, U⟩) (b := ⟨n, xs ++ fresh ++ ys, _⟩) _ inv
  exact .settlement rfl rfl long short settled burn cash sf buffer 0 loss.toNat _ lossSplit
    (by simpa only [Int.natCast_zero, Int.sub_zero] using posting)
    (by simpa only [difference, Int.natCast_add, Int.natCast_zero, Int.sub_zero] using rounded) rfl

/-- Under NoSatLoss the historical increment is exactly the shortfall beyond buffer. -/
theorem compiled_loss_noSat_posting_preserves_debt
    {m n : Market} {xs ys fresh : List Leg} {l : Leg} {U burn cash sf buffer : Nat}
    {diff loss : UInt64} {s t : SvmState}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf n l.side)
    (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT)
    (losing : TypedChainComposition.kSideOf m l.side ≤ l.entryK.toNat)
    (difference : diff.toNat = l.entryK.toNat - TypedChainComposition.kSideOf m l.side)
    (room : StackRoom s 8) (noSat : NoSatLoss l.rawBasis.toNat diff.toNat)
    (run : mulDiv64CeilSat l.rawBasis diff (POS_SCALE * K_SCALE) s = .ok loss t)
    (lossSplit : loss.toNat = burn + cash + sf)
    (posting : poolNet n - poolNet m = (burn : Int) + cash + min sf buffer) :
    FrontedDebtInv n (xs ++ fresh ++ ys) (U + uncovered sf buffer) := by
  have result := compiled_loss_posting_preserves_debt inv long short settled side losing difference
    room run lossSplit posting
  simpa only [compiled_loss_satExcess_zero room noSat run, Nat.add_zero] using result

/-- Cash insurance and buffer withdrawals leave R, P, F, and U unchanged. -/
theorem cash_edit_preserves_debt {m : Market} {legs : List Leg} {U : Nat}
    (insurance buffer : UInt64) (inv : FrontedDebtInv m legs U) :
    FrontedDebtInv {m with insurance := insurance, buffer := buffer} legs U := inv

/-- Exact compiled loser/buffer payments include senior repayment automatically. -/
theorem compiled_loser_payment_net {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    (frame : Frame d m p lp) (run : creditMarketFromLoser d m pay s = .ok () t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) + pay.toNat :=
  loser_payment_poolNet frame run

/-- A market edit that keeps both marks and does not lower `poolNet` preserves the invariant. -/
private theorem debt_mono {m n : Market} {legs : List Leg} {U : Nat}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort) (net : poolNet m ≤ poolNet n)
    (inv : FrontedDebtInv m legs U) : FrontedDebtInv n legs U := by
  apply frontedDebtInv_preserved_step (a := ⟨m, legs, U⟩) (b := ⟨n, legs, U⟩) _ inv
  refine .unchanged net (Int.le_of_eq ?_) rfl
  simp only [unrealLong, unrealShort, long, short]

theorem compiled_loser_payment_preserves_debt {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    {legs : List Leg} {U : Nat} (frame : Frame d m p lp)
    (run : creditMarketFromLoser d m pay s = .ok () t)
    (inv : FrontedDebtInv (Market.read s m) legs U) : FrontedDebtInv (Market.read t m) legs U := by
  have posting := compiled_loser_payment_net frame run
  obtain ⟨_, mt, ctx, _, update, _, _⟩ :=
    creditMarketFromLoser_spec frame pay s t rfl rfl rfl rfl run
  refine debt_mono ?_ ?_ (Int.le.intro _ posting.symm) inv
  all_goals rw [ctx.rm, update]

/-- Winner realization cannot decrease the debt potential, even at the word boundary. -/
theorem debt_winner_effect {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (f : Frame d m p lp) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    poolNet (Market.read s m) ≤ poolNet (Market.read t m) ∧ Leg.read t lp = Leg.read s lp := by
  obtain ⟨-, c⟩ := realizeWinnerPnl_exact f pos ret rfl rfl rfl rfl room run
  have net := realizeWinnerPnl_net f pos ret rfl rfl rfl rfl room run
  have mk := (winnerQ_mkt ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s lp⟩ pos).1
  rw [c.rm, c.rl]
  exact ⟨mk.2.2.2.1, mk.2.2.2.2.1, Int.le_of_eq net.symm, rfl⟩

theorem compiled_fronting_net {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (frame : Frame d m p lp) (room : StackRoom s 8)
    (bound : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) :=
  winner_realization_poolNet frame room bound run

theorem compiled_fronting_preserves_debt {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    {legs : List Leg} {U : Nat} (frame : Frame d m p lp) (room : StackRoom s 8)
    (bound : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) legs U) : FrontedDebtInv (Market.read t m) legs U := by
  have effect := debt_winner_effect (lp := lp) frame room run
  exact debt_mono effect.1 effect.2.1 (Int.le_of_eq (compiled_fronting_net frame room bound run).symm) inv

/-- One-leg replacement: the pool move plus the new debt `V` must cover the released exposure. -/
theorem debt_leg_step {m n : Market} {l q : Leg} {xs ys : List Leg} {U V : Nat} {C : Int}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (side : q.side = l.side) (raw : q.rawBasis = l.rawBasis)
    (valid : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ q.entryK = l.entryK)
    (sum : poolNet n - poolNet m + V = C)
    (cover : (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - q.entryK.toNat) ≤ C * D)
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U) : FrontedDebtInv n (xs ++ [q] ++ ys) (U + V) := by
  subst sum
  rw [frontedDebtInv_iff] at inv ⊢
  have pot := replace_potential (xs := xs) (ys := ys) (old := [l]) (fresh := [q]) long short
  have unreal : unrealLong n [q] + unrealShort n [q] - (unrealLong m [l] + unrealShort m [l]) =
      (l.rawBasis.toNat : Int) * ((q.entryK.toNat : Int) - l.entryK.toNat) := by
    grind [unrealLong, unrealShort, sideUnreal, legUnreal, SIDE_LONG, SIDE_SHORT]
  generalize (D : Int) = scale at *
  grind

theorem debt_same_exposure {m n : Market} {l q : Leg} {xs ys : List Leg} {U : Nat}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (net : poolNet m ≤ poolNet n) (side : q.side = l.side)
    (raw : q.rawBasis = l.rawBasis) (entry : q.entryK = l.entryK)
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U) : FrontedDebtInv n (xs ++ [q] ++ ys) U := by
  refine debt_leg_step (V := 0) (C := poolNet n - poolNet m) long short side raw (Or.inr (Or.inr entry))
    (Int.add_zero _) ?_ inv
  rw [entry, Int.sub_self, Int.mul_zero]
  exact Int.mul_nonneg (Int.sub_nonneg.mpr net) (by decide)

theorem debt_kSide_read (m : Ptr) (s : SvmState) (side : UInt8) :
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) side := by
  unfold Percolator.Core.Kernels.Specs.kSideOf
  cases side == SIDE_LONG
  all_goals rfl

end Percolator.Verify.AbstractResolveFrontedDebt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveFrontedDebt."
