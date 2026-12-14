import Percolator.Verify.TypedBalancedHaircutFixture
import LeanSVM.Verify.Hygiene

/-!
Closed compiled non-vacuity witness for the **balanced-market bankrupt-loser haircut sequence**
on `concreteTypedWorld` (`CreateMarketBounds` satisfied, `M0.oiLong = M0.oiShort = 2_000_000 > 0`,
`M0.totalPosPnl = 0`, `M0.realizedPool = 91`):
  1. Permissionless Op 12 `Liquidate (mode 0)` (`signers = []`) on bankrupt Short `bLoser`
     (`STATUS_ACTIVE → STATUS_WINDDOWN`, `oiShort: 2_000_000 → 0`, `oiLong = 2_000_000` still open!)
  2. Permissionless Op 13 `ClearDeadLeg` (`signers = []`) on surviving open Long `bWin1`
     (`winPnl = 100`, `capital: 100 → 150`, `oiLong: 2_000_000 → 1_000_000`, `totalPosPnl: 0 → 100`)
  3. Permissionless Op 13 `ClearDeadLeg` (`signers = []`) on surviving open Long `bWin2`
     (`oiLong: 1_000_000 → 0`, `activeLegs: 1 → 0`, `totalPosPnl: 100 → 200`)
  4. Permissionless Op 16 `ResolveMarket` (`signers = []`)
     (`STATUS_WINDDOWN → STATUS_RESOLVED`, `resolvedNum = 91`, `resolvedDen = 200`)
  5. Permissionless Op 17 `ClaimResolved` (`signers = []`) on `bWin1`
     (`pay = floor(100 * 91 / 200) = 45`, **`0 < 45 < 100`**, `bWin1.capital = 195`,
      `bWin1.slot0 = zeroLeg`, `M_final.realizedPool = 46`, `M_final.totalPosPnl = 100`)!
-/

namespace Percolator.Verify.TypedBalancedHaircutWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedOutageExit (AT bounds_of_cdb)
open Percolator.Verify.TypedWinnerPayoutBytes Percolator.Verify.TypedPfl1Bytes
open Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedBalancedHaircutClear Percolator.Verify.TypedBalancedHaircut
open Percolator.Verify.TypedBalancedHaircutFixture Percolator.Verify.TypedMarketCreateRules

private theorem bCdb : ChainDataBounded bChain := by
  intro k a ha
  change bChain.accts k = some a at ha
  unfold bChain at ha
  dsimp only at ha
  unfold bAcctLookup at ha
  repeat' split at ha
  all_goals cases ha
  all_goals first
    | exact (wSparse_size _ _).symm ▸ (by decide : _ ≤ MAX_PERMITTED_DATA_LENGTH)
    | decide

private theorem bLookup_dex : bChain.accts concreteTypedWorld.dexKey = some bDexAcct := by
  simp [bChain, bAcctLookup]
private theorem bLookup_mkt : bChain.accts bMkt = some bMktAcct := by
  simp [bChain, bAcctLookup, show bMkt ≠ concreteTypedWorld.dexKey from by decide]
private theorem bLookup_loser : bChain.accts bLoser = some bLoserAcct := by
  simp [bChain, bAcctLookup, show bLoser ≠ concreteTypedWorld.dexKey from by decide,
    show bLoser ≠ bMkt from by decide]
private theorem bLookup_win1 : bChain.accts bWin1 = some bWin1Acct := by
  simp [bChain, bAcctLookup, show bWin1 ≠ concreteTypedWorld.dexKey from by decide,
    show bWin1 ≠ bMkt from by decide, show bWin1 ≠ bLoser from by decide]
private theorem bLookup_win2 : bChain.accts bWin2 = some bWin2Acct := by
  simp [bChain, bAcctLookup, show bWin2 ≠ concreteTypedWorld.dexKey from by decide,
    show bWin2 ≠ bMkt from by decide, show bWin2 ≠ bLoser from by decide,
    show bWin2 ≠ bWin1 from by decide]
private theorem bLookup_liqTok : bChain.accts bLiqTok = some bLiqTokAcct := by
  simp [bChain, bAcctLookup, show bLiqTok ≠ concreteTypedWorld.dexKey from by decide,
    show bLiqTok ≠ bMkt from by decide, show bLiqTok ≠ bLoser from by decide,
    show bLiqTok ≠ bWin1 from by decide, show bLiqTok ≠ bWin2 from by decide]
private theorem bLookup_mint : bChain.accts bMint = some bMintAcct := by
  simp [bChain, bAcctLookup, show bMint ≠ concreteTypedWorld.dexKey from by decide,
    show bMint ≠ bMkt from by decide, show bMint ≠ bLoser from by decide,
    show bMint ≠ bWin1 from by decide, show bMint ≠ bWin2 from by decide,
    show bMint ≠ bLiqTok from by decide]
private theorem bLookup_vlt : bChain.accts concreteTypedWorld.vaultKey = some bVltAcct := by
  simp [bChain, bAcctLookup, show concreteTypedWorld.vaultKey ≠ concreteTypedWorld.dexKey from by decide,
    show concreteTypedWorld.vaultKey ≠ bMkt from by decide,
    show concreteTypedWorld.vaultKey ≠ bLoser from by decide,
    show concreteTypedWorld.vaultKey ≠ bWin1 from by decide,
    show concreteTypedWorld.vaultKey ≠ bWin2 from by decide,
    show concreteTypedWorld.vaultKey ≠ bLiqTok from by decide,
    show concreteTypedWorld.vaultKey ≠ bMint from by decide]
private theorem bLookup_tok : bChain.accts splTokenProgId = some bTokProgAcct := by
  simp [bChain, bAcctLookup, show splTokenProgId ≠ concreteTypedWorld.dexKey from by decide,
    show splTokenProgId ≠ bMkt from by decide, show splTokenProgId ≠ bLoser from by decide,
    show splTokenProgId ≠ bWin1 from by decide, show splTokenProgId ≠ bWin2 from by decide,
    show splTokenProgId ≠ bLiqTok from by decide, show splTokenProgId ≠ bMint from by decide,
    show splTokenProgId ≠ concreteTypedWorld.vaultKey from by decide]

private def bMode0 : Mode0ChainConditions bChain concreteTypedWorld.progId concreteTypedWorld.dexKey
    bMkt bLoser bLiqTok bMint concreteTypedWorld.vaultKey splTokenProgId where
  bounds := bounds_of_cdb bChain _ _ bCdb (by simp [liqMetas]) (by decide)
  d := bDexAcct
  m := bMktAcct
  f := bLoserAcct
  q := bLiqTokAcct
  mint := bMintAcct
  v := bVltAcct
  token := bTokProgAcct
  hd := bLookup_dex
  hm := bLookup_mkt
  hf := bLookup_loser
  hq := bLookup_liqTok
  hmint := bLookup_mint
  hv := bLookup_vlt
  htoken := bLookup_tok
  keys := by decide
  owner := ⟨rfl, rfl, rfl⟩
  size := ⟨wSparse_size 136 _, wSparse_size 464 _, wSparse_size 976 _⟩
  magic := by
    rw [bDex_read, bMkt_read, bLoser_hdr]
    exact ⟨rfl, rfl, rfl⟩
  linked := by
    rw [bMkt_read, bLoser_hdr]
    exact ⟨rfl, rfl⟩
  vault := by
    rw [bDex_read]
    exact ⟨rfl, rfl, rfl⟩
  mintOwner := rfl
  vaultOwner := rfl
  i := 0
  idx := by decide
  first := fun _ h => absurd h (Nat.not_lt_zero _)
  target := by
    rw [UInt64.toNat_zero, bLoser_slot0, bMkt_read]
    exact ⟨rfl, rfl⟩
  data := by
    rw [UInt64.toNat_zero, bMkt_read, bLoser_hdr, bLoser_slot0]
    refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
      ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
    unfold SyncFits
    decide
  other := fun j hj hne => Or.inl (by
    change (portfolioLayout.readSlotBytes (bPfl1Data concreteTypedWorld.dexKey bMkt bOwnerL
      0 0 0 0 SIDE_SHORT 2000000 (K_ZERO + 100 * K_SCALE)) j).active = 0
    rw [bPfl1_other_zero _ _ _ _ _ _ _ _ _ _ j hj (UInt64.toNat_zero ▸ hne)]
    rfl)

/-- Closed compiled concrete balanced-market bankrupt-loser haircut witness on `concreteTypedWorld`
(`CreateMarketBounds` valid, `M0.oiLong = M0.oiShort = 2_000_000 > 0`, 5 permissionless compiled
`Core.dispatch` transactions with `signers = []` and opcodes `[12, 13, 13, 16, 17]`,
exact pro-rata haircut **`pay = 45 = floor(100 * 91 / 200)`** with **`0 < 45 < 100`**). -/
theorem balanced_bankrupt_loser_haircut_concrete_witness :
    concreteTypedWorld.Inv bChain ∧
    CreateMarketBounds (Market.readBytes bMktAcct.data) ∧
    (Market.readBytes bMktAcct.data).oiLong = 2000000 ∧
    (Market.readBytes bMktAcct.data).oiShort = 2000000 ∧
    (Market.readBytes bMktAcct.data).totalPosPnl = 0 ∧
    (Market.readBytes bMktAcct.data).realizedPool = 91 ∧
    let steps :=
      [liqMode0StepSpec concreteTypedWorld.dexKey bMkt bLoser bLiqTok bMint
          concreteTypedWorld.vaultKey splTokenProgId,
       clearDeadStepSpec concreteTypedWorld.dexKey bMkt bWin1,
       clearDeadStepSpec concreteTypedWorld.dexKey bMkt bWin2,
       resolveStepSpec concreteTypedWorld.dexKey bMkt,
       claimStepSpec concreteTypedWorld.dexKey bMkt bWin1]
    ∃ cFinal d' m' fW',
      CompiledTxSeq concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) steps bChain cFinal ∧
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) bChain cFinal ∧
      cFinal.accts concreteTypedWorld.dexKey = some d' ∧ cFinal.accts bMkt = some m' ∧
      cFinal.accts bWin1 = some fW' ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      (Market.readBytes m'.data).resolvedNum = 91 ∧
      (Market.readBytes m'.data).resolvedDen = 200 ∧
      (Market.readBytes m'.data).realizedPool = 46 ∧
      (Market.readBytes m'.data).totalPosPnl = 100 ∧
      (Dex.readBytes d'.data).totalResidual = 46 ∧
      (Dex.readBytes d'.data).totalCapital = 345 ∧
      (PortfolioHeader.readBytes fW'.data).capital = 195 ∧
      portfolioLayout.readSlotBytes fW'.data 0 = zeroLeg ∧
      (0 < (45 : Nat) ∧ (45 : Nat) < 100) := by
  let M1 := postBankruptLiqM bMktRec (bLegRec SIDE_SHORT 2000000 (K_ZERO + 100 * K_SCALE) 0 0 0)
  let L1 := bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50
  let M2 := clearNonLosingM M1 L1
  let M3 := clearNonLosingM M2 L1
  have hM1Eq : postBankruptLiqM (Market.readBytes bMode0.m.data)
      (portfolioLayout.readSlotBytes bMode0.f.data bMode0.i.toNat) = M1 := by
    change postBankruptLiqM (Market.readBytes bMktAcct.data)
        (portfolioLayout.readSlotBytes bLoserAcct.data 0) = M1
    rw [bMkt_read, bLoser_slot0]
  have hRec1 : ClearNonLosingRec concreteTypedWorld.dexKey bMkt M1 bWin1Acct 0 := by
    refine ⟨bWin1_hdr ▸ rfl, bWin1_hdr ▸ rfl, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_zero, bWin1_slot0]
      exact ⟨by decide, rfl, rfl, by decide, by decide⟩
    · rw [UInt64.toNat_zero, bWin1_slot0]
      decide
    · rw [UInt64.toNat_zero, bWin1_slot0]
      decide
    · decide
    · rw [UInt64.toNat_zero, bWin1_slot0, bWin1_hdr]
      unfold SyncFits
      decide
  have hRec2 : ClearNonLosingRec concreteTypedWorld.dexKey bMkt M2 bWin2Acct 0 := by
    refine ⟨bWin2_hdr ▸ rfl, bWin2_hdr ▸ rfl, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_zero, bWin2_slot0]
      exact ⟨by decide, rfl, rfl, by decide, by decide⟩
    · rw [UInt64.toNat_zero, bWin2_slot0]
      decide
    · rw [UInt64.toNat_zero, bWin2_slot0]
      decide
    · decide
    · rw [UInt64.toNat_zero, bWin2_slot0, bWin2_hdr]
      unfold SyncFits
      decide
  have hRest : ClearNonLosingReady concreteTypedWorld.progId concreteTypedWorld.dexKey bMkt bChain
      M2 [(bWin2, 0)] M3 :=
    .cons (by decide) (by decide) (by simp) bLookup_win2 rfl (wSparse_size 976 _) hRec2
      (by
        rw [UInt64.toNat_zero, bWin2_slot0]
        exact .nil M3)
  obtain ⟨cFinal, d', m', fW', hSeq, hAT, hd', hm', hfW', rD', rM', hRes, rH', rL'⟩ :=
    permissionless_balanced_bankrupt_loser_haircut_seq
      (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey)
      (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
      (matcherIxGuard := fun _ => True)
      bChain concreteTypedWorld.progId concreteTypedWorld.dexKey bMkt bLoser bWin1 bLiqTok bMint
      concreteTypedWorld.vaultKey splTokenProgId bCdb bMode0 bMkt_creation_valid.2
      (by decide) (by decide) (by decide) bLookup_win1 rfl (wSparse_size 976 _) 0
      (hM1Eq.symm ▸ hRec1)
      (by
        dsimp only
        rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0]
        decide)
      (restOpen := [(bWin2, 0)]) (M3 := M3) (by decide) (by decide)
      (by
        rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0]
        exact hRest)
      (by decide) (by decide)
      (by
        dsimp only
        rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0, bWin1_hdr]
        change _ ∧ _ ∧ _ ≤ (Dex.readBytes bDexAcct.data).totalResidual.toNat ∧ _ ∧
          (Dex.readBytes bDexAcct.data).totalCapital.toNat + _ < _ ∧ _
        rw [bDex_read]
        decide)
  have hPay45 : balancedHaircutPay (L1.posPnl + winGain L1 M1) M3 = 45 := by decide
  have hWin100 : L1.posPnl + winGain L1 M1 = 100 := by decide
  dsimp only at rD' rM' rH'
  rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0, hPay45] at rD' rM' rH'
  rw [hWin100] at rM'
  rw [bWin1_hdr] at rH'
  change Dex.readBytes d'.data = { Dex.readBytes bDexAcct.data with
    totalResidual := (Dex.readBytes bDexAcct.data).totalResidual - 45
    totalCapital := (Dex.readBytes bDexAcct.data).totalCapital + 45 } at rD'
  rw [bDex_read] at rD'
  refine ⟨bChain_inv, bMkt_creation_valid.1, bMkt_read ▸ rfl, bMkt_read ▸ rfl, bMkt_read ▸ rfl,
    bMkt_read ▸ rfl, cFinal, d', m', fW', hSeq, hAT, hd', hm', hfW', hRes,
    (congrArg Market.resolvedNum rM').trans (by decide),
    (congrArg Market.resolvedDen rM').trans (by decide),
    (congrArg Market.realizedPool rM').trans (by decide),
    (congrArg Market.totalPosPnl rM').trans (by decide),
    (congrArg Dex.totalResidual rD').trans (by decide),
    (congrArg Dex.totalCapital rD').trans (by decide),
    (congrArg PortfolioHeader.capital rH').trans (by decide),
    UInt64.toNat_zero ▸ rL', by decide⟩

#print axioms balanced_bankrupt_loser_haircut_concrete_witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBalancedHaircutWitness."

end Percolator.Verify.TypedBalancedHaircutWitness
