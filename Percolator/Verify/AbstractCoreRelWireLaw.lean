import Percolator.Verify.AbstractCoreRelWireCommit
import Percolator.Verify.AbstractCoreExactRules
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractExactCoreSpecLiqClear
import LeanSVM.Verify.Hygiene

/-!
# `SumLaw L`: the obligations of a cross-account sum measure

`SumLaw L` lists what a measure `L` (market value `mv`, DEX total `dv`) owes the transaction wiring.
Most fields are pure record algebra: which market and DEX field updates leave the measure alone
(`status`, `book`, `resolve`, `oracle`, `capital`) and how the five market-credit vault moves
balance. The remaining fields are run-level deltas for the kernels that move value between the DEX
totals and a market (`sweep`, `settle`, `claim`, `tradeFee`) and the two facts about fresh and
closed markets. `AbstractCoreRelWire*` proves once that `Sums L` is preserved by all 21 live Core
ops and along every vault-scoped Agave trace for any lawful `L`.
-/

namespace Percolator.Verify.AbstractCoreRelWireLaw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TypedChainComposition AbstractTradeWire1
open TypedLiqPhases AgaveAuto Percolator.TypedAccounts AbstractCoreRelWireBase AbstractCoreRelWireCommit
open AbstractExactCoreSpecLiqModel (closeM clearM adlM mode0M debitM)

/-- Everything the transaction wiring needs to know about a sum measure `L`. -/
structure SumLaw (L : Meas) : Prop where
  /-- `createMarket` leaves the fresh market with zero value. -/
  create : ∀ {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    {t : SvmState}, AgaveTxBounds c metas signers ix →
    Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t →
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, L.mv (Market.read t b.mktData) = 0
  /-- A market that passed the `closeAccount` zero guards has zero value. -/
  closed : ∀ {s : SvmState} {data : Ptr}, CloseZero s data → L.mv (Market.read s data) = 0
  /-- `updateOracle`: the exact oracle rules keep the value. -/
  oracle : ∀ {s : SvmState} {ix : LeanSVM.ByteSlice} {pre post : Market},
    AbstractCoreExactRules.OracleRules s ix pre post → L.mv post = L.mv pre
  /-- Status flips (`startWindDown`, the bankruptcy wind-down flip) keep the value. -/
  status : ∀ (M : Market) (st : UInt8), L.mv { M with status := st } = L.mv M
  /-- `resolveMarket`: the resolution record written before the dust sweep keeps the value. -/
  resolve : ∀ (M : Market), L.mv { M with
    status := STATUS_RESOLVED, insFronted := 0
    resolvedNum := min M.realizedPool M.totalPosPnl, resolvedDen := M.totalPosPnl } = L.mv M
  /-- Open-interest book fields (both sides, ADL factors, live-leg count) do not carry value. -/
  book : ∀ (M : Market) (oiL oiS rL rS aL aS act : UInt64), L.mv { M with
    oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS
    adlLong := aL, adlShort := aS, activeLegs := act } = L.mv M
  /-- Collateral-side DEX fields (capital total and vault balance) are not part of the total. -/
  capital : ∀ (D : Dex) (tc vb : UInt64), L.dv { D with totalCapital := tc, vaultBalance := vb } = L.dv D
  /-- Insurance deposit: the vault, the DEX insurance total and the market insurance grow together. -/
  depIns : ∀ (D : Dex) (M : Market) (a : UInt64), DexBucketsConserved D → L.mv M ≤ L.dv D →
    D.vaultBalance.toNat + a.toNat < 2 ^ 64 →
    DexBucketsConserved { D with vaultBalance := D.vaultBalance + a, totalInsurance := D.totalInsurance + a } →
    L.dv { D with vaultBalance := D.vaultBalance + a, totalInsurance := D.totalInsurance + a } + L.mv M =
      L.dv D + L.mv { M with insurance := M.insurance + a }
  /-- Insurance withdrawal. -/
  wdIns : ∀ (D : Dex) (M : Market) (a : UInt64), DexBucketsConserved D → L.mv M ≤ L.dv D →
    a.toNat ≤ M.insurance.toNat → a.toNat ≤ D.vaultBalance.toNat →
    DexBucketsConserved { D with vaultBalance := D.vaultBalance - a, totalInsurance := D.totalInsurance - a } →
    L.dv { D with vaultBalance := D.vaultBalance - a, totalInsurance := D.totalInsurance - a } + L.mv M =
      L.dv D + L.mv { M with insurance := M.insurance - a }
  /-- Buffer deposit. -/
  depBuf : ∀ (D : Dex) (M : Market) (a : UInt64), DexBucketsConserved D → L.mv M ≤ L.dv D →
    D.vaultBalance.toNat + a.toNat < 2 ^ 64 →
    DexBucketsConserved { D with vaultBalance := D.vaultBalance + a, totalBuffer := D.totalBuffer + a } →
    L.dv { D with vaultBalance := D.vaultBalance + a, totalBuffer := D.totalBuffer + a } + L.mv M =
      L.dv D + L.mv { M with buffer := M.buffer + a }
  /-- Buffer withdrawal. -/
  wdBuf : ∀ (D : Dex) (M : Market) (a : UInt64), DexBucketsConserved D → L.mv M ≤ L.dv D →
    a.toNat ≤ M.buffer.toNat → a.toNat ≤ D.vaultBalance.toNat →
    DexBucketsConserved { D with vaultBalance := D.vaultBalance - a, totalBuffer := D.totalBuffer - a } →
    L.dv { D with vaultBalance := D.vaultBalance - a, totalBuffer := D.totalBuffer - a } + L.mv M =
      L.dv D + L.mv { M with buffer := M.buffer - a }
  /-- Reward claim. -/
  reward : ∀ (D : Dex) (M : Market) (a : UInt64), DexBucketsConserved D → L.mv M ≤ L.dv D →
    a.toNat ≤ M.rewardAccrued.toNat → a.toNat ≤ D.vaultBalance.toNat →
    DexBucketsConserved { D with vaultBalance := D.vaultBalance - a, totalRewards := D.totalRewards - a } →
    L.dv { D with vaultBalance := D.vaultBalance - a, totalRewards := D.totalRewards - a } + L.mv M =
      L.dv D + L.mv { M with rewardAccrued := M.rewardAccrued - a }
  /-- The DEX id counters are not part of the total. -/
  ids : ∀ (D : Dex) (mid pid : UInt64), L.dv { D with nextMarketId := mid, nextPortfolioId := pid } = L.dv D
  /-- The funding premium EWMA does not carry value. -/
  premium : ∀ (M : Market) (x : UInt64), L.mv { M with premiumEwma := x } = L.mv M
  /-- `creditTradeFee`: the fee leaves collateral and lands in the market reward and its DEX total. -/
  tradeFee : ∀ (D : Dex) (M : Market) (c : UInt64), c.toNat ≤ D.totalCapital.toNat →
    D.totalRewards.toNat + c.toNat < 2 ^ 64 → M.rewardAccrued.toNat + c.toNat < 2 ^ 64 →
    L.dv { D with totalCapital := D.totalCapital - c, totalRewards := D.totalRewards + c } + L.mv M =
      L.dv D + L.mv { M with rewardAccrued := M.rewardAccrued + c }
  /-- `sweepResolvedDust`. -/
  sweep : ∀ {d m p : Ptr} {s t : SvmState}, PFrame d m p → sweepResolvedDust d m s = .ok () t →
    Delta L s t d m
  /-- `settleAndRefreshLeg`. -/
  settle : ∀ {d m p i cur rr : UInt64} {ab : Bool} {s t : SvmState}, PFrame d m p → i.toNat < 8 →
    StackRoom s 56 → settleAndRefreshLeg d m p i cur ab s = .ok rr t → Delta L s t d m
  /-- The `claimResolved` tail: pay out of the realized pool, burn the leg PnL, free the slot, sweep. -/
  claim : ∀ {d m p i : Ptr} {s t : SvmState}, PFrame d m p → i.toNat < 8 → ∀ (pay pp : UInt64),
    (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t → Delta L s t d m

variable {L : Meas}

/-- Stack-only memory motion moves neither side. -/
theorem stack_delta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : Delta L s t d m :=
  .of_reads (Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id))
    (Market.read_eq_of_memStackOr pf.vm mem (fun _ _ => id))

theorem free_delta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) : Delta L s t d m := by
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact .of_reads hd hm

/-- `creditLegRaw` / `debitLegRaw` only move the live-leg count. -/
theorem raw_delta (law : SumLaw L) {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : AbstractKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) : Delta L s t d m := by
  obtain ⟨a, _, _, c, _⟩ := AbstractKernelInvPfl.rawLeg_effect pf hi room run
  have e : L.mv { Market.read s m with activeLegs := a } = L.mv (Market.read s m) :=
    law.book _ _ _ _ _ _ _ _
  unfold Delta
  rw [c.rd, c.rm]
  exact congrArg (L.dv (Dex.read s d) + ·) e.symm

theorem mv_closeM (law : SumLaw L) (long wd : Bool) (M : Market) (raw : UInt64) :
    L.mv (closeM long wd M raw) = L.mv M := by
  cases long
  all_goals exact law.book M _ _ _ _ _ _ _

theorem mv_clearM (law : SumLaw L) (long wd : Bool) (M : Market) (raw : UInt64) :
    L.mv (clearM long wd M raw) = L.mv M :=
  (law.book (closeM long wd M raw) _ _ _ _ _ _ (M.activeLegs - 1)).trans (mv_closeM law long wd M raw)

theorem mv_debitM (law : SumLaw L) (M : Market) (lg : Leg) (raw : UInt64) :
    L.mv (debitM M lg raw) = L.mv M := by
  unfold debitM
  split
  · exact law.book M _ _ _ _ _ _ _
  · rfl

theorem mv_mode0M (law : SumLaw L) (side : UInt8) (M : Market) (raw : UInt64) :
    L.mv (mode0M side M raw) = L.mv M := by
  unfold mode0M adlM
  split
  · exact mv_closeM law _ true M raw
  · split
    · exact (mv_closeM law _ true _ raw).trans (law.status M _)
    · exact law.book M _ _ _ _ _ _ _

/-- The `clearDeadLeg` tail (`o13Rest`, i.e. `clearTail`). -/
theorem clear_delta (law : SumLaw L) {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : Delta L s t d m := by
  obtain ⟨q, -⟩ := AbstractExactCoreSpecLiqClear.clearTail_exact pf hi side raw wd slot Ctx.init room h
  simp only [Delta, q.rd, q.rm, mv_clearM law]

/-- Liquidation mode 0. -/
theorem mode0_delta (law : SumLaw L) {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : StackRoom s 128)
    (h : mode0Phase m p i side raw cur s = .ok () t) : Delta L s t d m := by
  obtain ⟨q, -⟩ := AbstractExactCoreSpecLiqClear.mode0Phase_exact pf hi side raw cur Ctx.init room h
  simp only [Delta, q.rd, q.rm, mv_mode0M law, mv_debitM law]

/-- The stale-leg probe of `refreshLeg` only marks the leg. -/
theorem probe_delta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : Delta L s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold Delta
  rw [c.rd, c.rm]

end Percolator.Verify.AbstractCoreRelWireLaw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireLaw."
