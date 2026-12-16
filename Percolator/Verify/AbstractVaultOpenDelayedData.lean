import Percolator.Verify.AbstractVaultOpenDispatch
import LeanSVM.Verify.Hygiene

/-!
# Delayed Open-Leg Slot-100 Fixture State (Issues #114, #115, #171)

Provides the concrete slot-100 delayed open-leg fixture (`witnessState`, `witnessAccs`,
`witnessAcc`, `pvAccounts`, `fixtureSpecs`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultOpenDelayedData

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.PercolatorVault Percolator.TypedAccounts
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultOpenTrailBase

private def pkCore : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkDest : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkReceipt : Pubkey := ⟨106, 0, 0, 0⟩
private def pkVault : Pubkey := ⟨107, 0, 0, 0⟩
private def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩
private def pkAmm : Pubkey := ⟨109, 0, 0, 0⟩
private def pkMatcher : Pubkey := ⟨110, 0, 0, 0⟩
private def pkFeed : Pubkey := ⟨111, 0, 0, 0⟩
private def pkFeedOwner : Pubkey := ⟨112, 0, 0, 0⟩
private def pkPv : Pubkey := ⟨201, 0, 0, 0⟩
private def pkTokenVault : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def pkAuth : Pubkey :=
  ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

private def dataImage (words : List (UInt64 × UInt64 × Nat)) (keys : List (UInt64 × Pubkey))
    (n : Nat) : UInt8 :=
  match keys.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + 32) with
  | some kv => pubkeyByte kv.2 (n - kv.1.toNat)
  | none =>
    match words.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + kv.2.2) with
    | some kv => u64Byte kv.2.1 (n - kv.1.toNat)
    | none => 0

private def dexImage : Nat → UInt8 :=
  dataImage [(DexOff.magic, MAGIC_DEX.toUInt64, 4), (DexOff.decimals, 6, 1),
    (DexOff.totalCapital, 2000, 8), (DexOff.vaultBalance, 2000, 8),
    (DexOff.totalInsurance, 0, 8), (DexOff.totalBuffer, 0, 8)]
    [(DexOff.quoteMint, pkMint), (DexOff.vaultPda, pkTokenVault)]
private def tokImage (auth : Pubkey) (bal : UInt64) : Nat → UInt8 :=
  dataImage [(64, bal, 8), (108, 1, 1)] [(0, pkMint), (32, auth)]
private def mintImage : Nat → UInt8 := dataImage [(44, 6, 1), (45, 1, 1)] []
private def vaultImage : Nat → UInt8 :=
  dataImage [(PvOff.magic, MAGIC_PVAULT.toUInt64, 4), (PvOff.pdaBump, 3, 1),
    (PvOff.depositCap, 5000, 8), (PvOff.totalShares, 2000, 8), (PvOff.withdrawDelaySlots, 10, 8),
    (PvOff.totalPendingShares, 1, 8)]
    [(PvOff.percProg, pkCore), (PvOff.dex, pkDex), (PvOff.vaultPortfolio, pkPortfolio),
      (PvOff.allowedMatcherProg, pkMatcher)]
private def pvReceiptImage : Nat → UInt8 :=
  dataImage [(PvRecOff.magic, MAGIC_PVREC.toUInt64, 4), (PvRecOff.shares, 100, 8),
    (PvRecOff.pendingWithdrawShares, 1, 8), (PvRecOff.withdrawRequestSlot, 80, 8),
    (PvRecOff.withdrawUnlockSlot, 90, 8), (PvRecOff.exitCapPayout, 1, 8)]
    [(PvRecOff.vault, pkVault), (PvRecOff.owner, pkOwner)]
private def portfolioImage : Nat → UInt8 :=
  dataImage [(PflOff.magic, MAGIC_PORTFOLIO.toUInt64, 4), (PflOff.capital, 2000, 8),
    (PflOff.totalIm, 1, 8), (PflOff.totalMm, 1, 8), (PflOff.totalLockedMm, 1, 8),
    (PflOff.legCount, 1, 1), (144 + LegOff.active, 1, 1), (144 + LegOff.side, 1, 1),
    (144 + LegOff.postOracle, 1, 1), (144 + LegOff.rawBasis, 1, 8),
    (144 + LegOff.cachedMm, 1, 8), (144 + LegOff.cachedIm, 1, 8),
    (144 + LegOff.lastRefreshSlot, 100, 8), (144 + LegOff.lockedMm, 1, 8)]
    [(PflOff.dex, pkDex), (PflOff.owner, pkAuth), (PflOff.matcherCtx, pkAmm), (144 + LegOff.market, pkMarket)]
private def marketImage : Nat → UInt8 :=
  dataImage [(MktOff.magic, MAGIC_MARKET.toUInt64, 4), (MktOff.markPrice, 1000000, 8),
    (MktOff.lastOracleSlot, 100, 8), (MktOff.oiLong, 1, 8), (MktOff.rawBasisLong, 1, 8),
    (MktOff.imBps, 10000, 8), (MktOff.mmBps, 10000, 8), (MktOff.minMm, 1, 8)] [(MktOff.dex, pkDex)]
private def ammImage : Nat → UInt8 :=
  dataImage [(0, MAGIC_MRET.toUInt64, 4), (OracleAmmMatcher.AmmOff.allowedCount, 1, 1),
    (OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedType, 1, 1)]
    [(OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedAccount, pkFeed),
      (OracleAmmMatcher.AmmOff.slotsBase + OracleAmmMatcher.AmmSlotOff.feedOwner, pkFeedOwner)]
private def feedImage : Nat → UInt8 :=
  dataImage [(0, OracleAdapter.DISC_PYTH_V2, 8), (OracleAdapter.PythOff.verLevel, 1, 1),
    (OracleAdapter.PythOff.price, 1, 8), (OracleAdapter.PythOff.postedSlot, 100, 8)] []

private structure FixtureAcc where
  spec : SerializedAccSpec
  data : Nat → UInt8
private def fixtureAcc (key owner : Pubkey) (len : UInt64) (data : Nat → UInt8 := fun _ => 0)
    (signer : UInt8 := 0) : FixtureAcc :=
  ⟨{ key, owner, dataLen := len, lamports := 1000, isSigner := signer, isWritable := 1 }, data⟩
private def pvAccounts : List FixtureAcc :=
  [fixtureAcc pkVault pkPv PvOff.size vaultImage, fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage,
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100), fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage, fixtureAcc pkAuth systemProgId 0,
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0,
    fixtureAcc pkMarket pkCore MktOff.size marketImage,
    fixtureAcc pkAmm pkMatcher OracleAmmMatcher.AmmOff.size ammImage,
    fixtureAcc pkFeed pkFeedOwner OracleAdapter.PythOff.minSize feedImage]
private def fixtureSpecs (accs : List FixtureAcc) : List SerializedAccSpec := accs.map (·.spec)
private def fixtureByte (a : FixtureAcc) (rel : Nat) : UInt8 :=
  cpiSlotByte (fun p => a.data p.toNat) a.spec ⟨0, 0, 0, a.spec.dataLen, 0, 0, false, false⟩ rel

abbrev witnessAcc (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879832
  | 2 => 17179890320
  | 3 => 17179900656
  | 4 => 17179911160
  | 5 => 17179921632
  | 6 => 17179932944
  | 7 => 17179943280
  | 8 => 17179953704
  | 9 => 17179964208
  | 10 => 17179974544
  | 11 => 17179984880
  | 12 => 17179995680
  | 13 => 17180007872
  | _ => 17180018344
private def witnessAccMem (n : Nat) : Nat → UInt8
  | 0 => 0
  | k + 1 =>
    if n < (witnessAcc (14 - k)).toNat then
      fixtureByte (pvAccounts.getD (13 - k) (fixtureAcc pkCore systemProgId 0)) (n - (witnessAcc (13 - k)).toNat)
    else witnessAccMem n k

private def witnessMem (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 14 (n - 17179869184)
  else if n < 17180018344 then witnessAccMem n 14
  else if n < 17180018352 then u64Byte 9 (n - 17180018344)
  else if n == 17180018352 then 3
  else if n < 17180018361 then u64Byte 1 (n - 17180018353)
  else if n < 17180018393 then pubkeyByte pkPv (n - 17180018361)
  else 0

def witnessState : SvmState :=
  { mem := witnessMem, stackSp := STACK_MEM_HI, slot := 100, callerProgramId := pubkeyToBytes pkPv,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore (coreDispatchAtSlot 100) defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }

def witnessAccs : Accs :=
  ⟨witnessAcc 0, witnessAcc 1, witnessAcc 2, witnessAcc 3, witnessAcc 4, witnessAcc 5,
    witnessAcc 6, witnessAcc 7, witnessAcc 8, witnessAcc 9, witnessAcc 10⟩

/-- Exact initial values: a positive delay, matured queued receipt, and a same-slot active open leg. -/
theorem open_delayed_fixture_initial_values :
    witnessState.slot = 100 ∧
    witnessState.readU64 ((witnessAcc 0).dataPtr + PvOff.withdrawDelaySlots) = 10 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.withdrawRequestSlot) = 80 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.withdrawUnlockSlot) = 90 ∧
    witnessState.readU64 ((witnessAcc 1).dataPtr + PvRecOff.pendingWithdrawShares) = 1 ∧
    witnessState.readU64 ((witnessAcc 5).dataPtr + PflOff.totalIm) = 1 ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).active = 1 ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).side = SIDE_LONG ∧
    (Leg.read witnessState ((witnessAcc 5).dataPtr + 144)).lastRefreshSlot = witnessState.slot ∧
    (Market.read witnessState (witnessAcc 11).dataPtr).status = STATUS_ACTIVE := by
  decide +kernel

/-- The fixture installs the clock-propagated wrapper around compiled Core. -/
theorem open_delayed_fixture_handler :
    witnessState.cpiHandler = calleeLinkedProgramCpiHandler (accKey witnessState witnessAccs.percProg)
      (coreDispatchAtSlot witnessState.slot) defaultCpiHandler := by
  have key : accKey witnessState witnessAccs.percProg = pkCore := by decide +kernel
  rw [key]
  rfl

end Percolator.Verify.AbstractVaultOpenDelayedData

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenDelayedData."
