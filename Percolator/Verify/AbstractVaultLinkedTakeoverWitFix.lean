import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.AbstractLinkedCoreClock
import Percolator.PercolatorVault
import LeanSVM.Verify.Hygiene

/-!
Concrete fixture for the linked `PercolatorVault` Op 4 witness (Issue #176).

A thirteen-account vault takeover at slot 100. The victim portfolio holds one short leg of 1000000 raw units
on market 7 with no capital, 40000 of locked maintenance margin, a fresh oracle mark of 1000000 and a zero
liquidation fee, so the takeover has no fee to sweep. The vault
portfolio is flat with capital 10000000 and its matcher context is a paused AMM. `pkAuth` is the real vault
authority PDA (`"pvlt"`, vault key, bump 3, vault program), which the marshal check of the witness verifies.
`pkTv` is intended as the DEX token vault PDA, but with a zero fee no nested SPL transfer runs, so nothing
in the witness checks that derivation. The chain also carries a second, protected DEX `pkDex2` with its own
SPL vault `pkTv2`, outside the transaction.
All account data are piece lists so that the kernel reads them without materializing byte arrays.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitFix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCoreClock

def pkCore : Pubkey := ⟨100, 0, 0, 0⟩
def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩
def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
def pkVault : Pubkey := ⟨107, 0, 0, 0⟩
def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩
def pkAmm : Pubkey := ⟨109, 0, 0, 0⟩
def pkMatcher : Pubkey := ⟨110, 0, 0, 0⟩
def pkFeed : Pubkey := ⟨111, 0, 0, 0⟩
def pkFeedOwner : Pubkey := ⟨112, 0, 0, 0⟩
def pkFee : Pubkey := ⟨113, 0, 0, 0⟩
def pkVictim : Pubkey := ⟨114, 0, 0, 0⟩
def pkVicOwner : Pubkey := ⟨115, 0, 0, 0⟩
def pkDex2 : Pubkey := ⟨120, 0, 0, 0⟩
def pkTv2 : Pubkey := ⟨121, 0, 0, 0⟩
def pkPv : Pubkey := ⟨201, 0, 0, 0⟩
def pkTv : Pubkey := ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
def pkAuth : Pubkey := ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

/-- Vault record with takeover counters `cnt` and `fees`. -/
def vaultP (cnt fees : UInt64) : List BufPiece :=
  [.word 1113810818640, .pub pkCore, .pub pkDex, .pub pkPortfolio, .pub pkFee, .zeros 16, .word 2000, .zeros 8,
   .pub pkMatcher, .word 7, .zeros 72, .word cnt, .word fees, .zeros 8]
def ammP : List BufPiece :=
  [.word 1413829197, .zeros 104, .pub pkDex, .zeros 24, .word 257, .word 7, .zeros 88, .pub pkCore, .zeros 80,
   .word 1, .zeros 16, .word 1000, .word 100, .pub pkFeed, .pub pkFeedOwner, .zeros 1368]
def dexP (vault : Pubkey) (bal : UInt64) : List BufPiece :=
  [.word 1688851341198416, .pub pkMint, .pub vault, .zeros 16, .word bal, .word bal, .zeros 32]
def mktP : List BufPiece :=
  [.word 1347701581, .word 7, .pub pkDex, .zeros 32, .word 1000000, .word 100, .zeros 16, .word 1000, .zeros 8,
   .word 1000, .word 500, .word 0, .zeros 16, .word 1000000000000, .zeros 32, .word 1000000, .word 1000000,
   .word 1000000, .word 1000000, .word 1000000000, .word 1000000000, .word K_ZERO, .word K_ZERO, .zeros 16,
   .word 2, .word 1, .zeros 160]
def vicPre : List BufPiece :=
  [.word 5625366096, .zeros 8, .word 40000, .pub pkDex, .pub pkVicOwner, .zeros 8, .word 50000, .word 100000,
   .zeros 32, .word 16777473, .word 7, .pub pkMarket, .word 1000000, .word K_ZERO, .zeros 8, .word 50000,
   .word 100000, .word 100, .word 40000, .zeros 728]
def tokP (owner : Pubkey) (bal : UInt64) : List BufPiece :=
  [.pub pkMint, .pub owner, .word bal, .zeros 36, .u8 1, .zeros 56]
def mintP : List BufPiece := [.zeros 44, .u8 6, .u8 1, .zeros 36]
def pflPre : List BufPiece :=
  [.word 1330398800, .zeros 16, .pub pkDex, .pub pkAuth, .word 10000000, .zeros 16, .pub pkAmm, .zeros 832]
def feedP : List BufPiece :=
  [.word 14840625886530892066, .zeros 32, .word 1, .zeros 25, .u8 1, .zeros 51, .u8 100, .zeros 7]

def mkS (key owner : Pubkey) (sig wr : Bool) (len : UInt64) : SerializedAccSpec :=
  { key := key, owner := owner, lamports := 1, dataLen := len,
    isSigner := if sig then 1 else 0, isWritable := if wr then 1 else 0 }
def specs : List SerializedAccSpec :=
  [mkS pkVault pkPv false true 304, mkS pkAmm pkMatcher false false 1856, mkS pkDex pkCore false true 136,
   mkS pkMarket pkCore false true 464, mkS pkVictim pkCore false true 976, mkS pkFee splTokenProgId false true 165,
   mkS pkMint splTokenProgId false false 82, mkS pkTv splTokenProgId false true 165,
   mkS splTokenProgId systemProgId false false 0, mkS pkPortfolio pkCore false true 976,
   mkS pkAuth systemProgId false false 0, mkS pkCore systemProgId false false 0,
   mkS pkFeed pkFeedOwner false false 133]
/-- Slot contents of the caller for vault, DEX, victim, fee account, DEX token vault and vault portfolio
    pieces. -/
def dpairsOf (vP dP cP fP tP pP : List BufPiece) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(vP, 304, specs[0]), (ammP, 1856, specs[1]), (dP, 136, specs[2]), (mktP, 464, specs[3]), (cP, 976, specs[4]),
   (fP, 165, specs[5]), (mintP, 82, specs[6]), (tP, 165, specs[7]), ([], 0, specs[8]), (pP, 976, specs[9]),
   ([], 0, specs[10]), ([], 0, specs[11]), (feedP, 133, specs[12])]
def dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  dpairsOf (vaultP 0 0) (dexP pkTv 10040000) vicPre (tokP pkAuth 0) (tokP pkTv 10040000) pflPre
def metasT : List TxAccMeta :=
  [⟨pkVault, true⟩, ⟨pkAmm, false⟩, ⟨pkDex, true⟩, ⟨pkMarket, true⟩, ⟨pkVictim, true⟩, ⟨pkFee, true⟩,
   ⟨pkMint, false⟩, ⟨pkTv, true⟩, ⟨splTokenProgId, false⟩, ⟨pkPortfolio, true⟩, ⟨pkAuth, false⟩,
   ⟨pkCore, false⟩, ⟨pkFeed, false⟩]
def ixT : ByteArray := ByteArray.mk #[4, 0, 0, 0, 0, 0, 0, 0, 0]
def chainOf (vP dP cP fP tP pP : List BufPiece) : Chain :=
  mkChain 100
    [mkAcct pkVault pkPv 1 (baOfPieces vP), mkAcct pkAmm pkMatcher 1 (baOfPieces ammP),
     mkAcct pkDex pkCore 1 (baOfPieces dP), mkAcct pkMarket pkCore 1 (baOfPieces mktP),
     mkAcct pkVictim pkCore 1 (baOfPieces cP), mkAcct pkFee splTokenProgId 1 (baOfPieces fP),
     mkAcct pkMint splTokenProgId 1 (baOfPieces mintP), mkAcct pkTv splTokenProgId 1 (baOfPieces tP),
     mkAcct splTokenProgId systemProgId 1 ByteArray.empty, mkAcct pkPortfolio pkCore 1 (baOfPieces pP),
     mkAcct pkAuth systemProgId 1 ByteArray.empty, mkAcct pkCore systemProgId 1 ByteArray.empty,
     mkAcct pkFeed pkFeedOwner 1 (baOfPieces feedP), mkAcct pkDex2 pkCore 1 (baOfPieces (dexP pkTv2 500)),
     mkAcct pkTv2 splTokenProgId 1 (baOfPieces (tokP pkTv2 500))]
/-- The chain before the takeover. -/
def c0 : Chain := chainOf (vaultP 0 0) (dexP pkTv 10040000) vicPre (tokP pkAuth 0) (tokP pkTv 10040000) pflPre
def sT : SvmState :=
  fastSerializeLinkedTx c0 specs dpairs 13 (totalAccsBytes specs) ixT pkPv pkCore (coreDispatchClock c0)
    defaultCpiHandler
theorem sT_eq : serializeLinkedCoreTx pkCore c0 metasT [] ixT pkPv (linkedCoreClock pkCore c0) = sT := by
  apply serializeLinkedTx_eq_fast c0 metasT [] ixT pkPv pkCore (coreDispatchClock c0) defaultCpiHandler
    specs dpairs 13 (totalAccsBytes specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩

abbrev acc (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitFix."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitFix
