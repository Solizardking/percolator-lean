import Percolator.Verify.AbstractCoreTxWireBase
import Percolator.Verify.AbstractCoreSpecDefs
import LeanSVM.Verify.Hygiene

/-!
# Per-Market `oi <= rawBasis` (`OiLeRawMkt`) Base & `ROiRaw` Frame (Issue #135)

Defines `OiLeRawMkt` (`oiLong <= rawBasisLong` and `oiShort <= rawBasisShort`), its direct
implication `RawOi`, the chain-level invariant `AllMarketsOiLeRaw`, transport combinators,
the `ROiRaw`/`QOiRaw` frame on `[m + 208, m + 240)`, and the wind-down arithmetic law.
-/

namespace Percolator.Verify.AbstractOiLeRawBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedChainComposition TypedChainSums AbstractMarketSumsTransport
open AbstractTradeWire1 TypedGenesisNonFlatBacking AbstractPoolBucketBase AbstractWindDownLosingComplete
open AgaveAuto TxCommitFrame FrameAuto SymExec SvmPeel Classical AbstractCoreTxWireBase

export Percolator.Verify.AbstractCoreSpecDefs (OiLeRawMkt OiLeRawMkt.toRawOi OiRawEq OiRawEq.toOiLeRaw ROiRaw QOiRaw
  QOiRaw.toEq clOiRaw NonOiRawOff safe_mkt_nonOiRaw safe_other_span_oiRaw QOiRaw.of_memStackOr QOiRaw.of_stackOnly
  QOiRaw.of_disj_span)

/-- Chain-level invariant: every live market of `(prog, dex)` satisfies `OiLeRawMkt`. -/
def AllMarketsOiLeRaw (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∀ k a, MarketAt prog dex db k a → OiLeRawMkt (mktOf a)

theorem AllMarketsOiLeRaw.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : AllMarketsOiLeRaw p d db) (eq : post.accts = db.accts) : AllMarketsOiLeRaw p d post :=
  AllMkts.of_accts_eq h eq

theorem AllMarketsOiLeRaw.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : AllMarketsOiLeRaw w.progId w.dexKey db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    AllMarketsOiLeRaw w.progId w.dexKey post :=
  AllMkts.of_external h ne step

theorem AllMarketsOiLeRaw.of_initDex_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    AllMarketsOiLeRaw w.progId w.dexKey c1 :=
  AllMkts.of_initDex_genesis OiLeRawMkt w genesis step

/-- Pure arithmetic law for wind-down proportional OI reduction: `oi <= r` is always preserved. -/
theorem wd_oi_sub_le_raw_sub {oi r rawB : Nat} (hle : oi ≤ r) (hfit : rawB ≤ r) :
    oi - (if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi else rawB * oi / r) ≤ r - rawB := by
  by_cases hz : oi = 0 ∨ r = 0
  · simp only [hz, ↓reduceIte]
    omega
  · simp only [hz, ↓reduceIte]
    by_cases heq : rawB = r
    · simp only [heq, ↓reduceIte]
      omega
    · simp only [heq, ↓reduceIte]
      have hrPos : 0 < r := by omega
      by_cases hsum : oi + rawB ≤ r
      · exact Nat.le_trans (Nat.sub_le oi _) (by omega)
      · have hleDiv : oi + rawB - r ≤ rawB * oi / r := by
          rw [Nat.le_div_iff_mul_le hrPos]
          have h1 : (r - oi) * (r - rawB) + (r - oi) * rawB = (r - oi) * r := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hfit]
          have h2 : (r - oi) * r + oi * r = r * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have h3 : (r - oi) * rawB + oi * rawB = r * rawB := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have h4 : (oi + rawB - r) * r + r * r = oi * r + rawB * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
          have h5 : rawB * oi = oi * rawB := Nat.mul_comm rawB oi
          have h6 : rawB * r = r * rawB := Nat.mul_comm rawB r
          omega
        omega

end Percolator.Verify.AbstractOiLeRawBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOiLeRawBase."
