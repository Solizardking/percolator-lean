import Percolator.Verify.AbstractResolveFrontedDebtSettle

/-!
Compiled-kernel posting corollaries of the `AbstractResolveFrontedDebt` head (write-off, capital step,
firewall, tail and final K steps), derived from the kept lemmas and the exact settlement specs.
-/
namespace Percolator.Verify.AbstractResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettleNet AbstractExactCoreSpecSettle
open AbstractExactCoreSpecSettleFrame

/-- The compiled buffer write-off posts exactly the covered part to the debt ledger. -/
theorem debt_writeOff_posting {d m p lp : Ptr} {s t : SvmState} {sf ret : UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : writeOffShortfall d m sf ab s = .ok ret t) :
    poolNet (Market.read t m) - poolNet (Market.read s m) =
      min sf.toNat (Market.read s m).buffer.toNat := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  obtain ⟨-, -, D', M', c', -, rfl, -⟩ := writeOff_unified f sf ret ab c h
  rw [c'.rm]
  exact writeOffShortfall_net f sf ret ab c h

/-- The capital collection step also repays senior fronting before growing realizedPool. -/
theorem debt_capStep_posting {d m p lp : Ptr} {s t : SvmState} {cash : UInt64}
    (f : Frame d m p lp) (h : capStep d m cash s = .ok () t) :
    poolNet (Market.read t m) - poolNet (Market.read s m) = cash.toNat := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  obtain ⟨D', M', c', -, -, rfl, -⟩ := capStep_spec f cash c h
  rw [c'.rm]
  exact capStep_net f cash c h

/-- The firewall waterfall splits the charged loss, and the two capital debits add without wrap. -/
private theorem debt_fw_split (cap lock pos loss : UInt64) :
    loss.toNat = (minU loss pos).toNat + ((minU (loss - minU loss pos) cap).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat) +
      (loss - minU loss pos - minU (loss - minU loss pos) cap -
        minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat ∧
    (minU (loss - minU loss pos) cap +
      minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat =
      (minU (loss - minU loss pos) cap).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat := by
  have pb := minU_toNat loss pos
  have fd := minU_toNat (loss - minU loss pos) cap
  have ld := minU_toNat (loss - minU loss pos - minU (loss - minU loss pos) cap) lock
  constructor
  all_goals u64_arith

/-- Exact loss splitting and posting, obtained by peeling the actual compiled firewall. -/
theorem debt_firewall_posting {d m p lp : Ptr} {s t : SvmState}
    {pos loss : UInt64} {ret : UInt64 × UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    let burn := (minU loss pos).toNat
    let cash := (minU (loss - minU loss pos) (PortfolioHeader.read s p).capital).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat
    loss.toNat = burn + cash + ret.2.toNat ∧
      poolNet (Market.read t m) - poolNet (Market.read s m) =
        (burn : Int) + cash + min ret.2.toNat (Market.read s m).buffer.toNat := by
  have net := settleFirewallLoss_net f pos loss ab ret rfl rfl rfl rfl h
  obtain ⟨rfl, -, -, c⟩ := settleFirewallLoss_exact f pos loss ab ret rfl rfl rfl rfl h
  have split := debt_fw_split (PortfolioHeader.read s p).capital (Leg.read s lp).lockedMm pos loss
  rw [c.rm, net]
  simp only [fwBurn, fwFree, fwLock, fwShortfall]
  omega

theorem debt_firewall_marks {d m p lp : Ptr} {s t : SvmState}
    {pos loss : UInt64} {ret : UInt64 × UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort := by
  obtain ⟨-, -, -, c⟩ := settleFirewallLoss_exact f pos loss ab ret rfl rfl rfl rfl h
  rw [c.rm]
  exact ⟨rfl, rfl⟩

/-- Realization and margin synchronization preserve marks and the leg's unrealized exposure. -/
theorem debt_tailK_preserves {d m p : Ptr} {idx slot pp r0 ret : UInt64} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p idx slot pp r0 s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    ret = r0 ∧ FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) U := by
  have _ := winner
  obtain ⟨hr, c, net⟩ := tailK_exact pf hi (q := ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p,
    Leg.read s (legPtrAt p idx)⟩) Ctx.init room h
  have mk := (winnerQ_mkt ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p,
    Leg.read s (legPtrAt p idx)⟩ pp).1
  rw [c.rm, c.rl]
  exact ⟨hr, debt_same_exposure (m := Market.read s m) (l := Leg.read s (legPtrAt p idx)) mk.2.2.2.1
    mk.2.2.2.2.1 (Int.le_of_eq net.symm) rfl rfl rfl inv⟩

theorem debt_finK_preserves {d m p : Ptr} {idx slot k pp r0 ret : UInt64} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p idx slot k pp r0 s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m)
      (xs ++ [{Leg.read s (legPtrAt p idx) with entryK := k}] ++ ys) U) :
    ret = r0 ∧ FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) U := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  apply debt_tailK_preserves pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) winner h
  rw [c.rm, c.rl]
  exact inv

theorem debt_kSide_nat (m : Market) (side : UInt8) :
    (Percolator.Core.Kernels.Specs.kSideOf m side).toNat = TypedChainComposition.kSideOf m side := by
  unfold Percolator.Core.Kernels.Specs.kSideOf TypedChainComposition.kSideOf
  split
  all_goals rfl

end Percolator.Verify.AbstractResolveFrontedDebt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveFrontedDebt."
