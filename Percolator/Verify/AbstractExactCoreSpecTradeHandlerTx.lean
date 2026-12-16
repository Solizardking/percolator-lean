import Percolator.Verify.AbstractExactCoreSpecTradeHandler
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractMarketSumsLaw
import LeanSVM.Verify.Hygiene
/-!
# `handleTrade` (Op 11) on a serialized transaction (Issue #171, keystone)

`handleTrade_tx` instantiates the one-time factorization `handleTrade_split` at the entry state of a
serialized transaction: the unpacked accounts are the bundle slots 0 to 4, the four program accounts
(dex, market, two portfolios) are `Owned`, and the market key read through the `TradeArgs.mktKey`
pointer at the hand-off state is the key of slot 1.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandlerTx
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto AbstractTradeWire3
open TxCommitFrame Classical
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractExactCoreSpecTradeHandlerArgs AbstractExactCoreSpecTradeHandler

/-- Op 11 (`trade`) on a serialized transaction: slots 0, 1, 2, 4 are owned program accounts, the run
    factors as a `TradeSplit` over the bundle slot pointers, and the market key pointer handed to the
    Core kernel reads the key of slot 1 at the hand-off state. -/
theorem handleTrade_tx (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (len : 6 ≤ metas.length) (ownerS : AccountView) (args fc : Ptr) (sA : SvmState),
      Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧
      Owned (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧
      Owned (fullBundle hB w.progId) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      TradeSplit ACC_MEM_LO ((fullBundle hB w.progId).sPreCpi hCpi) sPost
        ((fullBundle hB w.progId).slotPtr 0) ((fullBundle hB w.progId).slotPtr 1)
        ((fullBundle hB w.progId).slotPtr 2) ((fullBundle hB w.progId).slotPtr 3)
        ((fullBundle hB w.progId).slotPtr 4) ownerS (TxBuilderAuto.ixSlice (fullBundle hB w.progId))
        (fullBundle hB w.progId).progIdPtr args fc sA ∧
      readPubkey sA (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 1)) =
        (fullBundle hB w.progId).key ⟨1, by omega⟩ := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid, args, fc, sA, spl⟩ :=
    handleTrade_split (s := b.sPreCpi hCpi) (by decide : 128 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) hRun
  have unpack := spl.unpack
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨hTup, -⟩ := (pure_ok_iff ..).mp unpack
  simp only [Prod.mk.injEq] at hTup
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hTup
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ hreq) (by decide) spl.wrD spl.ownD spl.lenD spl.magD
  have market : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET :=
    .of_checks (canonical ⟨1, by omega⟩ hreq_1) (by decide) spl.wrM spl.ownM spl.lenM spl.magM
  have left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨2, by omega⟩ hreq_2) (by decide) spl.wrL spl.ownL spl.lenL spl.magL
  have right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨4, by omega⟩ hreq_4) (by decide) spl.wrS spl.ownS spl.lenS spl.magS
  exact ⟨len, _, args, fc, sA, dex, market, left, right, spl,
    AbstractExactCoreSpecRefreshLeg.bundle_key_after_stackOnly (b := b) ⟨1, by omega⟩ market.nd
      (spl.body.mem.to_memStackOr (Nat.le_refl _))⟩

end Percolator.Verify.AbstractExactCoreSpecTradeHandlerTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandlerTx."
