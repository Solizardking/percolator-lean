import Percolator.Verify.TypedInsDelayedExitFixture
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Resolved-Market Delayed-Exit Witness Fixture (Issue #163)

Defines `WitnessAuto.BufPiece`-backed accounts for the full 5-stage compiled witness:
1. LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)` (`delay = 2800`, `xCap = 1000`)
2. LP B `InsuranceModule.dispatch` Op 1 `Deposit(2000)` (`I : 2000 -> 4000`, `S : 2000 -> 4000`)
3. Bankruptcy & wind-down (`Core.dispatch` `RefreshLeg` W -> `Liquidate mode=0` L ->
   `ClearDeadLeg` W: `I = 3949`, `insFronted = 51`, `status = STATUS_WINDDOWN`)
4. `Core.dispatch` Op 16 `ResolveMarket` (`insFronted : 51 -> 0`, `status = STATUS_RESOLVED`)
5. `slotTick` (`2900 -> 5700`) + LP A `InsuranceModule.dispatch` Op 2 `Withdraw(1000)` on the
   `STATUS_RESOLVED` market (`splPayout = 987 = xCap - ceilDivN (1000 * 51) 4000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessFixture

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture

def rPflW : Pubkey := wKey 520
def rPflL : Pubkey := wKey 521
def rOwnerW : Pubkey := wKey 522
def rOwnerL : Pubkey := wKey 523
def rTokLiq : Pubkey := wKey 524
def rOracle : Pubkey := wKey 525

def rDexPieces (vBal totCap totIns : UInt64) : List BufPiece :=
  [.u32 MAGIC_DEX, .u8 2, .u8 255, .u8 6, .u8 0, .pub fMintKey, .pub fVaultKey,
   .word 10, .word 3, .word vBal, .word totCap, .word totIns, .word 0, .word 0, .word 0]

def rMktPieces (st : UInt8) (wdSl ins oiL oiS rbL rbS actLegs insFr cumFr cumRep cumBd : UInt64) :
    List BufPiece :=
  [.u32 MAGIC_MARKET, .u8 st, .u8 0, .u16 5000, .word 7, .pub fDexKey, .pub rOracle,
   .word 1771, .word 2899, .word wdSl, .word 0, .word 10000, .zeros 8,
   .word 7200, .word 6200, .word 0, .word 0, .word 1000, .word (10 * POS_SCALE),
   .word 0, .word ins, .word 0, .word 0,
   .word oiL, .word oiS, .word rbL, .word rbS,
   .word ADL_ONE, .word ADL_ONE,
   .word (K_ZERO + 771 * K_SCALE), .word (K_ZERO - 771 * K_SCALE),
   .word 0, .word 0, .word actLegs, .word 0, .word 0, .pub Pubkey.zero,
   .word 0, .word 0, .word insFr, .pub fInsPool, .word 0, .pub fBufPool,
   .word cumFr, .word cumRep, .word cumBd]

def rPoolPieces (kind bump : UInt8) (totSh : UInt64) : List BufPiece :=
  [.u32 MAGIC_INS_POOL, .u8 bump, .u8 kind, .zeros 2, .word 0, .word totSh,
   .pub fCoreProg, .pub fDexKey, .pub fMktKey, .pub fMintKey, .word 2800, .word 7]

def rRecPieces (pool owner : Pubkey)
    (sh lastDep pend unlock startSl reqSl xCap minSh : UInt64) (bucket : UInt32 := 0) :
    List BufPiece :=
  [.u32 MAGIC_INS_RECPT, .u32 bucket, .word sh, .pub pool, .pub owner,
   .word lastDep, .word pend, .word unlock, .word startSl, .word reqSl, .word xCap, .word minSh]

def rMintPieces : List BufPiece := [.zeros 44, .u8 6, .u8 1, .zeros 36]

def rTokPieces (auth : Pubkey) (bal : UInt64) : List BufPiece :=
  [.pub fMintKey, .pub auth, .word bal, .zeros 36, .u8 1, .zeros 56]

def rPflPieces (legCnt : UInt8) (pflId totLock : UInt64) (owner : Pubkey)
    (cap totMm totIm : UInt64) (act side : UInt8)
    (mktId : UInt64) (mkt : Pubkey) (rb entryK cMm cIm lRef lMm : UInt64) : List BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .u8 legCnt, .zeros 3, .word pflId, .word totLock,
   .pub fDexKey, .pub owner, .word cap, .word totMm, .word totIm, .pub Pubkey.zero,
   .u8 act, .u8 side, .u8 0, .u8 0, .zeros 4, .word mktId, .pub mkt,
   .word rb, .word entryK, .word 0, .word cMm, .word cIm, .word lRef, .word lMm, .zeros 728]

def rPflW0Pieces : List BufPiece :=
  rPflPieces 1 1 620 rOwnerW 180 620 720 1 SIDE_LONG 7 fMktKey POS_SCALE K_ZERO 620 720 2900 620

def rPflWRefPieces : List BufPiece :=
  rPflPieces 1 1 1099 rOwnerW 472 1099 1276 1 SIDE_LONG 7 fMktKey POS_SCALE
    (K_ZERO + 771 * K_SCALE) 1099 1276 2900 1099

def rPflWClrPieces : List BufPiece :=
  rPflPieces 1 1 0 rOwnerW 1571 0 0 0 0 0 Pubkey.zero 0 0 0 0 0 0

def rPflL0Pieces : List BufPiece :=
  rPflPieces 1 2 620 rOwnerL 100 620 720 1 SIDE_SHORT 7 fMktKey POS_SCALE K_ZERO 620 720 2900 620

def rPflLLiqPieces : List BufPiece :=
  rPflPieces 1 2 0 rOwnerL 0 0 0 0 0 0 Pubkey.zero 0 0 0 0 0 0

def rRecA0Pieces : List BufPiece := rRecPieces fInsPool fOwnerA 1000 0 0 0 0 0 0 1000
def rRecAReqPieces : List BufPiece := rRecPieces fInsPool fOwnerA 1000 0 1000 5700 0 2900 1000 1000
def rRecB0Pieces : List BufPiece := rRecPieces fInsPool fOwnerB 1000 0 0 0 0 0 0 1000
def rRecBDepPieces : List BufPiece := rRecPieces fInsPool fOwnerB 3000 2900 0 0 2900 0 0 1000 181

def rMkt0Pieces : List BufPiece :=
  rMktPieces STATUS_ACTIVE 0 2000 POS_SCALE POS_SCALE POS_SCALE POS_SCALE 2 0 0 0 0
def rMkt2Pieces : List BufPiece :=
  rMktPieces STATUS_ACTIVE 0 4000 POS_SCALE POS_SCALE POS_SCALE POS_SCALE 2 0 0 0 0
def rMkt3Pieces : List BufPiece :=
  rMktPieces STATUS_ACTIVE 0 3229 POS_SCALE POS_SCALE POS_SCALE POS_SCALE 2 771 771 0 0
def rMkt4Pieces : List BufPiece :=
  rMktPieces STATUS_WINDDOWN 0 3949 POS_SCALE 0 POS_SCALE 0 1 51 771 720 0
def rMkt5Pieces : List BufPiece :=
  rMktPieces STATUS_WINDDOWN 0 3949 0 0 0 0 0 51 771 720 0
def rMkt6Pieces : List BufPiece :=
  rMktPieces STATUS_RESOLVED 0 3949 0 0 0 0 0 0 771 720 0

def rChainOf (slot : UInt64) (dexP mktP insPoolP recAP recBP destAP srcBP vltP pflWP pflLP :
    List BufPiece) : Chain :=
  mkChain slot
    [mkAcct fMktKey fCoreProg 10000000 (baOfPieces mktP),
     mkAcct fInsPool fModProg 10000000 (baOfPieces insPoolP),
     mkAcct fBufPool fModProg 10000000 (baOfPieces (rPoolPieces 1 254 2000)),
     mkAcct fDexKey fCoreProg 10000000 (baOfPieces dexP),
     mkAcct fRecA fModProg 10000000 (baOfPieces recAP),
     mkAcct fOwnerA systemProgId 10000000 .empty,
     mkAcct fDestA splTokenProgId 10000000 (baOfPieces destAP),
     mkAcct fRecB fModProg 10000000 (baOfPieces recBP),
     mkAcct fOwnerB systemProgId 10000000 .empty,
     mkAcct fSrcB splTokenProgId 10000000 (baOfPieces srcBP),
     mkAcct fMintKey splTokenProgId 10000000 (baOfPieces rMintPieces),
     mkAcct fVaultKey splTokenProgId 10000000 (baOfPieces vltP),
     mkAcct splTokenProgId systemProgId 10000000 .empty true,
     mkAcct fCoreProg systemProgId 10000000 .empty true,
     mkAcct rPflW fCoreProg 10000000 (baOfPieces pflWP),
     mkAcct rPflL fCoreProg 10000000 (baOfPieces pflLP),
     mkAcct rTokLiq splTokenProgId 10000000 (baOfPieces (rTokPieces rOracle 0))]

def rChain0 : Chain :=
  rChainOf 2900 (rDexPieces 3520 1520 2000) rMkt0Pieces (rPoolPieces 0 1 2000)
    rRecA0Pieces rRecB0Pieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000)
    (rTokPieces fVaultKey 3520) rPflW0Pieces rPflL0Pieces

def rChain1 : Chain :=
  rChainOf 2900 (rDexPieces 3520 1520 2000) rMkt0Pieces (rPoolPieces 0 1 2000)
    rRecAReqPieces rRecB0Pieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000)
    (rTokPieces fVaultKey 3520) rPflW0Pieces rPflL0Pieces

def rChain2 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1520 4000) rMkt2Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflW0Pieces rPflL0Pieces

def rChain3 : Chain :=
  rChainOf 2900 (rDexPieces 5520 2291 3229) rMkt3Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflWRefPieces rPflL0Pieces

def rChain4 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt4Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflWRefPieces rPflLLiqPieces

def rChain5 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt5Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflWClrPieces rPflLLiqPieces

def rChain6 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt6Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflWClrPieces rPflLLiqPieces

def rChain7 : Chain :=
  rChainOf 5700 (rDexPieces 5520 1571 3949) rMkt6Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 3000)
    (rTokPieces fVaultKey 5520) rPflWClrPieces rPflLLiqPieces

/-! ### Transaction Metadata and Instruction Bytes for All 5 Stages -/

def rMetasReq : List TxAccMeta := fMetasR
def rSgReq : List Pubkey := [fOwnerA]
def rIxReq : ByteArray := ByteArray.mk #[4] ++ WitnessAuto.wWord 1000

def rMetasDep : List TxAccMeta :=
  [⟨fInsPool, true⟩, ⟨fRecB, true⟩, ⟨fOwnerB, false⟩, ⟨fDexKey, true⟩,
   ⟨fMktKey, true⟩, ⟨fSrcB, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨fCoreProg, false⟩]
def rSgDep : List Pubkey := [fOwnerB]
def rIxDep : ByteArray := ByteArray.mk #[1] ++ WitnessAuto.wWord 2000 ++ WitnessAuto.wWord 0

def rMetasRef : List TxAccMeta :=
  [⟨fDexKey, true⟩, ⟨fMktKey, true⟩, ⟨rPflW, true⟩]
def rIxRef : ByteArray := ByteArray.mk #[IxOp.refreshLeg]

def rMetasLiq : List TxAccMeta :=
  [⟨fDexKey, true⟩, ⟨fMktKey, true⟩, ⟨rPflL, true⟩, ⟨rTokLiq, true⟩,
   ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩]
def rIxLiq : ByteArray := ByteArray.mk #[IxOp.liquidate, 0]

def rMetasClr : List TxAccMeta :=
  [⟨fDexKey, true⟩, ⟨fMktKey, true⟩, ⟨rPflW, true⟩]
def rIxClr : ByteArray := ByteArray.mk #[IxOp.clearDeadLeg]

def rMetasRes : List TxAccMeta :=
  [⟨fDexKey, true⟩, ⟨fMktKey, true⟩]
def rIxRes : ByteArray := ByteArray.mk #[IxOp.resolveMarket]

def rMetasWd : List TxAccMeta := fMetasW
def rSgWd : List Pubkey := [fOwnerA]
def rIxWd : ByteArray := ByteArray.mk #[2] ++ WitnessAuto.wWord 1000

theorem rChain0_slot : rChain0.slot = 2900 := rfl

end Percolator.Verify.TypedInsResolvedExitWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessFixture."
