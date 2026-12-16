import Percolator.Verify.AbstractVaultLpOracleAmmFixture
import Percolator.Verify.AbstractVaultPackLpWithdraw
import Percolator.Verify.AbstractVaultOpenTrailBase
import LeanSVM.Verify.Hygiene

/-!
# Inventory-Bearing Exit Fixture (Issue #195)

One account world in three stages (`ixDb 0`, `ixDb 1`, `ixDb 2`), all at slot `10`:
- stage `0`: a vault with `withdrawDelaySlots = 5` whose LP (`sampleUser2Key`) has queued `960000` of
  `1000000` shares (matured at slot `8`), an LP portfolio short `100000` units (`totalIm = 10000`,
  `capital + totalLockedMm = 1000000`), a live `OracleAmmMatcher` context with exit word `0`, and a taker
  portfolio holding the opposite long. The vault's `20%` exit gate is closed: a `960000` payout would
  leave `10000 > (1000000 - 960000) / 5`.
- stage `1`: stage `0` after the compiled vault Op 7 (`RequestVaultAmmExit`): the four AMM context words
  `exitRequestSlot = exitUnlockSlot = cumActiveSlots = lastRewardSlot = 10`.
- stage `2`: stage `1` after the compiled Core Op 23 reducing fill of `50000` units: both portfolios hold
  `50000` (`totalIm = 5000`), so the exit gate is open (`5000 <= 40000 / 5`). The market open interest
  and the matcher context words the quote wrote (`seq`, quote, `minEquity`, statistics) are updated too.
The three serializations are `armS` (5-account vault Op 7 on stage `0`), `fillS` (8-account Core Op 23
on stage `1`) and `wdS st` (14-account vault Op 3 layout of stage `st`, the unified `VaultConcRaw.svm`).
`matcherCpi` links the compiled `OracleAmmMatcher.dispatch` for both the Op 7 CPI and the fill quote.
Stage `1` and stage `2` data are literals. `AbstractVaultInvExitRuns` kernel-checks them against the
compiled post-states.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitData

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultLpOracleAmmFixture Percolator.Verify.AbstractVaultLpOracleAmmHandler
open Percolator.Verify.AbstractVaultPackLpWithdraw Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultWithdrawExists

/-- 304-byte vault: `depositCap = 2000000`, `totalShares = 1000000`, `withdrawDelaySlots = 5`,
    `totalPendingShares = 960000`. -/
def ixVaultData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((253 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)) ++
    wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub sampleLpPflKey ++
    wZeros 32 ++ wWord 0 ++ wWord 2000000 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++
    wWord 5 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wWord 960000

/-- 152-byte receipt of `sampleUser2Key`: `shares = pendingWithdrawShares = 960000`,
    `withdrawUnlockSlot = 8`, `withdrawRequestSlot = 3`, `exitCapPayout = 960000`. -/
def ixRecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleUser2Key ++
    wWord 960000 ++ wWord 0 ++ wWord 960000 ++ wWord 8 ++ wWord 0 ++ wWord 3 ++ wWord 960000 ++ wZeros 24

/-- 136-byte `Dex` backing both portfolios (`vaultBalance = totalCapital = 2000000`). -/
def ixDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40) ||| ((6 : UInt64) <<< 48)) ++
    wPub sampleMintKey ++ wPub sampleDexVaultKey ++
    wWord 1 ++ wWord 2 ++ wWord 2000000 ++ wWord 2000000 ++ wZeros 32

/-- 104-byte active leg on market 1 holding `q` units (`cachedMm = lockedMm = q / 20`, `cachedIm = q / 10`). -/
def ixLegData (side q : UInt64) : ByteArray :=
  wWord ((1 : UInt64) ||| (side <<< 8) ||| ((1 : UInt64) <<< 24)) ++
    wWord 1 ++ wPub sampleMktKey ++ wWord q ++ wWord Percolator.K_ZERO ++
    wWord 0 ++ wWord (q / 20) ++ wWord (q / 10) ++ wWord 10 ++ wWord (q / 20)

/-- 976-byte portfolio with one `q`-unit leg and `capital + totalLockedMm = 1000000`. -/
def ixPflData (id side q : UInt64) (owner : Pubkey) (ctx : ByteArray) : ByteArray :=
  wWord (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord id ++ wWord (q / 20) ++
    wPub concreteTypedWorld.dexKey ++ wPub owner ++
    wWord (1000000 - q / 20) ++ wWord (q / 20) ++ wWord (q / 10) ++ ctx ++ ixLegData side q ++ wZeros 728

/-- Units held by each side: `100000` before the fill (stages `0`, `1`), `50000` after it (stage `2`). -/
def ixQty (st : Nat) : UInt64 := if st = 2 then 50000 else 100000

/-- 464-byte active market with `q` units of open interest on each side. -/
def ixMktData (q : UInt64) : ByteArray :=
  wWord MAGIC_MARKET.toUInt64 ++ wWord 1 ++
    wPub concreteTypedWorld.dexKey ++ wPub samplePayerKey ++
    wWord 1000000 ++ wWord 10 ++ wWord 0 ++ wWord 100 ++ wWord 60 ++ wWord 0 ++
    wWord 1000 ++ wWord 500 ++ wWord 50 ++ wWord 0 ++ wWord 500 ++ wWord 1000000000 ++
    wZeros 32 ++ wWord q ++ wWord q ++ wWord q ++ wWord q ++
    wWord ADL_ONE ++ wWord ADL_ONE ++ wWord Percolator.K_ZERO ++ wWord Percolator.K_ZERO ++
    wZeros 16 ++ wWord 2 ++ wWord 100 ++ wZeros 160

/-- 1856-byte live `OracleAmmMatcher` context of the LP portfolio. `quote` is the 72-byte block at
    offsets `8..80` (`seq`, the returned quote), `exit` the 80-byte block at `304..384` (`cooldownSlots`,
    `startSlot`, `exitRequestSlot`, `exitUnlockSlot`, counters, `minEquity`) and `stats` the 72-byte
    per-market statistics block at `488..560`. -/
def ixCtxData (quote exit stats : ByteArray) : ByteArray :=
  wWord MAGIC_MRET.toUInt64 ++ quote ++
    wPub sampleLpPflKey ++ wPub concreteTypedWorld.dexKey ++
    wWord 10 ++ wWord 0 ++ wWord 0 ++ wWord ((1 : UInt64) <<< 8) ++
    wWord 1 ++ wZeros 56 ++ wWord 0 ++ wWord 10000 ++ wWord 10000 ++ wZeros 8 ++
    wPub concreteTypedWorld.progId ++ exit ++
    wWord ((1 : UInt64) ||| ((1000 : UInt64) <<< 48)) ++
    wWord 1000000 ++ wWord 1000000 ++ wWord 60 ++ wWord 100 ++
    wPub sampleFeedKey ++ wPub sampleFeedOwnerKey ++
    stats ++ wWord 100 ++ wZeros 1288

/-- The quote block: zero before the fill, and `seq = 1` with the quote `(1000000, 50000)` after it. -/
def ixQuoteBlock (st : Nat) : ByteArray :=
  if st = 2 then wWord 1 ++ wWord 1000000 ++ wWord 50000 ++ wZeros 48 else wZeros 72

/-- The exit block: all zero at stage `0`, the four words written by the matcher's `RequestAmmExit`
    at slot `10` from stage `1` on, and `minEquity = 1000000` recorded by the fill at stage `2`. -/
def ixExitBlock (st : Nat) : ByteArray :=
  if st = 0 then wZeros 80
  else wZeros 16 ++ wWord 10 ++ wWord 10 ++ wZeros 24 ++ wWord 10 ++ wWord 10 ++
    (if st = 2 then wWord 1000000 else wZeros 8)

/-- The statistics block: zero before the fill, and the pre-fill inventory (`100000`, short) after it. -/
def ixStatsBlock (st : Nat) : ByteArray :=
  if st = 2 then wZeros 56 ++ wWord 100000 ++ wWord 2 else wZeros 72

def ixAccts (st : Nat) : List ChainAcct :=
  [wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
     (ixPflData 1 2 (ixQty st) sampleVaultAuthPda (wPub sampleAmmCtxKey)),
   wAcct sampleVaultKey sampleVaultProgId 2000000 ixVaultData,
   wAcct sampleUser2RecKey sampleVaultProgId 500000 ixRecData,
   wAcct concreteTypedWorld.dexKey concreteTypedWorld.progId 1000000 ixDexData,
   wAcct sampleTakerPflKey concreteTypedWorld.progId 1000000 (ixPflData 2 1 (ixQty st) sampleUser2Key (wZeros 32)),
   sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct,
   wAcct sampleDexVaultKey splTokenProgId 1000000 (wTokData sampleMintKey sampleDexVaultKey 2000000),
   sampleVaultAuthAcct, sampleTokProgAcct, sampleCoreProgAcct, ammMatcherProgAcct,
   wAcct sampleAmmCtxKey sampleMatcherProgId 1000000 (ixCtxData (ixQuoteBlock st) (ixExitBlock st) (ixStatsBlock st)),
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 (ixMktData (ixQty st)), ammFeedAcct]

def ixDb (st : Nat) : AccountDb where
  slot := 10
  unixTimestamp := 1000
  accts := fun k => (ixAccts st).find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

/-- Agave-marshaling CPI handler that links the compiled `OracleAmmMatcher.dispatch` at `(slot, ts)`,
    commits only matcher-owned writable bytes, and delegates other targets to `defaultCpiHandler`. -/
def matcherCpi (slot ts : UInt64) : VerifyCpiHandler := fun mem inv =>
  if isProgInvBool sampleMatcherProgId mem inv then
    match marshalCpiCalleeState sampleMatcherProgId mem inv with
    | none => (1, mem)
    | some cs0 =>
      match OracleAmmMatcher.dispatch ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } with
      | .ok () cs' =>
        let raw := commitCpiCalleeWritable mem inv cs'
        (0, fun x => if oracleAmmWriteAllowed mem inv x then raw x else mem x)
      | .err e _ => (if e == 0 then 1 else e, mem)
  else defaultCpiHandler mem inv

/-- Vault Op 7 accounts: `vault`, `vaultPfl`, `vaultAuthPda`, `matcherProg`, `ammCtx (W)`. -/
def armMetas : List TxAccMeta :=
  [⟨sampleVaultKey, false⟩, ⟨sampleLpPflKey, false⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleMatcherProgId, false⟩, ⟨sampleAmmCtxKey, true⟩]

/-- Serialized permissionless vault Op 7 (`RequestVaultAmmExit`) on stage `0`. -/
def armS : SvmState :=
  serializeTxWithCpi (ixDb 0) armMetas [] (ByteArray.mk #[7]) sampleVaultProgId (matcherCpi 10 1000)

/-- Core Op 23 (`k = 1`, reduce-only, `maxQty = 50000`, `limitPrice = 990000`): the taker closes half
    of its long against the LP short at `execPrice = 1000000`. -/
def fillIx : ByteArray := ByteArray.mk #[23, 1, 1, 1] ++ wWord 50000 ++ wWord 990000

/-- Serialized Core `TradeWithMatcher` on stage `1` (accounts `ammMetas`, signer `sampleUser2Key`). -/
def fillS : SvmState :=
  serializeTxWithCpi (ixDb 1) ammMetas ammSigners fillIx concreteTypedWorld.progId (matcherCpi 10 1000)

/-- Vault Op 3 accounts: the 11 withdrawal accounts, then market, AMM context and feed. -/
def wdMetas : List TxAccMeta :=
  wdrPvMetas ++ [⟨sampleMktKey, false⟩, ⟨sampleAmmCtxKey, false⟩, ⟨sampleFeedKey, false⟩]

/-- `WithdrawVault` burning the full queued `960000` shares. -/
def wdIx : ByteArray := ByteArray.mk #[3] ++ wWord 960000

/-- 14-account vault Op 3 serialization of stage `st` with the linked compiled Core at slot `10`. -/
def wdS (st : Nat) : SvmState :=
  { serializeTx (ixDb st) wdMetas [sampleUser2Key] wdIx sampleVaultProgId with
    cpiHandler := calleeLinkedProgramCpiHandler concreteTypedWorld.progId (coreDispatchAtSlot 10)
      defaultCpiHandler
    linkedCalleeProgs := [pubkeyToBytes concreteTypedWorld.progId] }

/-- The 11 Op 3 account pointers (shared by all stages: account sizes never change). -/
abbrev wdA : Accs :=
  ⟨17179869192, 17179879832, 17179890320, 17179900656, 17179911160, 17179921632,
   17179932944, 17179943280, 17179953704, 17179964208, 17179974544⟩
abbrev wdMkt : AccountView := 17179984880
abbrev wdAmm : AccountView := 17179995680
abbrev wdFeed : AccountView := 17180007872
abbrev wdIxS : LeanSVM.ByteSlice := ⟨17180018352, 9⟩
abbrev wdPid : Ptr := 17180018361

/-- Data pointer of account `i` of a serialized transaction. -/
def txData (db : AccountDb) (m : List TxAccMeta) (sg : List Pubkey) (i : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs db m sg) i)

theorem ixAccts_stride (st : Nat) (h : st = 0 ∨ st = 1 ∨ st = 2) (k : Pubkey) :
    ((ixDb st).acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  have hAll : ∀ i : Fin 3, (ixAccts i.val).all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by decide +kernel
  have hSt : (ixAccts st).all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
    rcases h with rfl | rfl | rfl
    · exact hAll 0
    · exact hAll 1
    · exact hAll 2
  unfold Chain.acctOrEmpty ixDb
  dsimp only
  cases hF : (ixAccts st).find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hSt a (List.mem_of_find?_eq_some hF))

theorem arm_bounds : AgaveTxBounds (ixDb 0) armMetas [] (ByteArray.mk #[7]) :=
  ⟨by decide, fun m _ => ixAccts_stride 0 (Or.inl rfl) m.key, by decide +kernel⟩

theorem fill_bounds : AgaveTxBounds (ixDb 1) ammMetas ammSigners fillIx :=
  ⟨by decide, fun m _ => ixAccts_stride 1 (Or.inr (Or.inl rfl)) m.key, by decide +kernel⟩

theorem wd_bounds (st : Nat) (h : st = 0 ∨ st = 1 ∨ st = 2) :
    AgaveTxBounds (ixDb st) wdMetas [sampleUser2Key] wdIx :=
  ⟨by decide, fun m _ => ixAccts_stride st h m.key, by
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel⟩

end Percolator.Verify.AbstractVaultInvExitData

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitData."
