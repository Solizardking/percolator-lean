import Percolator.Verify.TypedInsDelayedExitFixture
import Percolator.Verify.TypedShareLedgerTrace
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
# Concrete 5-Stage Resolved-Market Delayed-Exit Witness Fixture (Issue #163)

Defines `WitnessAuto.BufPiece`-backed accounts for the full 5-stage compiled witness with
genesis-compatible market creation params (`minMm = 1 > 0`, `maxStaleness = 100 <= 9000`,
`premiumEwma = PREM_ZERO`) and permanently locked dead shares (`DEAD_INS_SHARES = 1000`,
`totalShares = 3000 = 1000 + 1000 + 1000`):
1. LP A `InsuranceModule.dispatch` Op 4 `RequestWithdraw(1000)` (`delay = 2800`, `xCap = 1000`)
2. LP B `InsuranceModule.dispatch` Op 1 `Deposit(1000)` (`I : 3000 -> 4000`, `S : 3000 -> 4000`)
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
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedShareLedgerTrace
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
   .word 1771, .word 2899, .word wdSl, .word 0, .word 100, .zeros 8,
   .word 7200, .word 6200, .word 0, .word 0, .word 1000, .word (10 * POS_SCALE),
   .word 0, .word ins, .word 0, .word 0,
   .word oiL, .word oiS, .word rbL, .word rbS,
   .word ADL_ONE, .word ADL_ONE,
   .word (K_ZERO + 771 * K_SCALE), .word (K_ZERO - 771 * K_SCALE),
   .word 0, .word 0, .word actLegs, .word 1, .word 0, .pub Pubkey.zero,
   .word 0, .word PREM_ZERO, .word insFr, .pub fInsPool, .word 0, .pub fBufPool,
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
def rRecBDepPieces : List BufPiece := rRecPieces fInsPool fOwnerB 2000 2900 0 0 2900 0 0 1000 181

def rMkt0Pieces : List BufPiece :=
  rMktPieces STATUS_ACTIVE 0 3000 POS_SCALE POS_SCALE POS_SCALE POS_SCALE 2 0 0 0 0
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
  rChainOf 2900 (rDexPieces 4520 1520 3000) rMkt0Pieces (rPoolPieces 0 1 3000)
    rRecA0Pieces rRecB0Pieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000)
    (rTokPieces fVaultKey 4520) rPflW0Pieces rPflL0Pieces

def rChain1 : Chain :=
  rChainOf 2900 (rDexPieces 4520 1520 3000) rMkt0Pieces (rPoolPieces 0 1 3000)
    rRecAReqPieces rRecB0Pieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000)
    (rTokPieces fVaultKey 4520) rPflW0Pieces rPflL0Pieces

def rChain2 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1520 4000) rMkt2Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
    (rTokPieces fVaultKey 5520) rPflW0Pieces rPflL0Pieces

def rChain3 : Chain :=
  rChainOf 2900 (rDexPieces 5520 2291 3229) rMkt3Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
    (rTokPieces fVaultKey 5520) rPflWRefPieces rPflL0Pieces

def rChain4 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt4Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
    (rTokPieces fVaultKey 5520) rPflWRefPieces rPflLLiqPieces

def rChain5 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt5Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
    (rTokPieces fVaultKey 5520) rPflWClrPieces rPflLLiqPieces

def rChain6 : Chain :=
  rChainOf 2900 (rDexPieces 5520 1571 3949) rMkt6Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
    (rTokPieces fVaultKey 5520) rPflWClrPieces rPflLLiqPieces

def rChain7 : Chain :=
  rChainOf 5700 (rDexPieces 5520 1571 3949) rMkt6Pieces (rPoolPieces 0 1 4000)
    rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 4000)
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
def rIxDep : ByteArray := ByteArray.mk #[1] ++ WitnessAuto.wWord 1000 ++ WitnessAuto.wWord 0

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

/-- `rChain0` market risk parameters satisfy every `handleCreateMarket` creation guard
    (`SimpleOps.lean:89-109`): `minMm > 0`, `1 ≤ maxStaleness ≤ MAX_STALENESS`, `k5 + liq5 ≤ mmBps`,
    `mmBps + maxMoveBps ≤ imBps`, `initNot ≤ MAX_MKT_NOTIONAL`, and `fundingCfg = 0`. -/
theorem rChain0_market_create_params_ok :
    let m := Market.readBytes (rChain0.acctOrEmpty fMktKey).data
    let k5 := 5 * m.maxMoveBps + (m.maxMoveBps * m.maxMoveBps * 12 + 9999) / 10000
    let liq5 := m.liqFeeBps + (m.liqFeeBps * k5 + 9999) / 10000
    0 < m.minMm ∧ m.maxFrontBps.toUInt64 ≤ BPS_DEN ∧
    0 < m.markPrice ∧ m.markPrice ≤ MAX_PRICE ∧
    1 ≤ m.maxStaleness ∧ m.maxStaleness ≤ MAX_STALENESS ∧
    0 < m.mmBps ∧ m.mmBps < m.imBps ∧ m.imBps ≤ BPS_DEN ∧
    m.liqFeeBps ≤ m.mmBps ∧ m.maxMoveBps ≤ 1500 ∧
    k5 + liq5 ≤ m.mmBps ∧ m.mmBps + m.maxMoveBps ≤ m.imBps ∧
    m.tradeFeeBps ≤ 1000 ∧ 0 < m.maxOi ∧ m.maxOi ≤ MAX_OI ∧
    m.fundingCfg = 0 ∧
    (m.maxOi.toNat * m.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
      MAX_MKT_NOTIONAL.toNat := by
  decide +kernel

/-- Frozen `marketRules` remain identical from `rChain0` through `rChain6` and `rChain7`. -/
theorem rChain_marketRules_frozen :
    marketRules (Market.readBytes (rChain6.acctOrEmpty fMktKey).data) =
      marketRules (Market.readBytes (rChain0.acctOrEmpty fMktKey).data) ∧
    marketRules (Market.readBytes (rChain7.acctOrEmpty fMktKey).data) =
      marketRules (Market.readBytes (rChain0.acctOrEmpty fMktKey).data) := by
  decide +kernel

/-- `rChain0` satisfies the share-ledger invariant `InsShareLedgerInv` with permanently locked
    `DEAD_INS_SHARES` (`1000` dead shares + `1000` LP A + `1000` LP B = `3000` total shares). -/
theorem rChain0_insShareLedgerInv :
    InsShareLedgerInv fModProg fInsPool [fRecA, fRecB] DEAD_INS_SHARES.toNat rChain0 := by
  have hNe : (fMktKey == fInsPool) = false ∧ (fInsPool == fInsPool) = true ∧
      (fMktKey == fRecA) = false ∧ (fInsPool == fRecA) = false ∧ (fBufPool == fRecA) = false ∧
      (fDexKey == fRecA) = false ∧ (fRecA == fRecA) = true ∧ (fMktKey == fRecB) = false ∧
      (fInsPool == fRecB) = false ∧ (fBufPool == fRecB) = false ∧ (fDexKey == fRecB) = false ∧
      (fRecA == fRecB) = false ∧ (fOwnerA == fRecB) = false ∧ (fDestA == fRecB) = false ∧
      (fRecB == fRecB) = true := by
    decide
  have hPool : rChain0.accts fInsPool =
      some (mkAcct fInsPool fModProg 10000000 (baOfPieces (rPoolPieces 0 1 3000))) := by
    rw [rChain0, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hNe]
  have hRecA : rChain0.accts fRecA =
      some (mkAcct fRecA fModProg 10000000 (baOfPieces rRecA0Pieces)) := by
    rw [rChain0, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hNe]
  have hRecB : rChain0.accts fRecB =
      some (mkAcct fRecB fModProg 10000000 (baOfPieces rRecB0Pieces)) := by
    rw [rChain0, rChainOf, mkChain_accts]
    simp only [List.find?, mkAcct, hNe]
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨_, hPool⟩, by decide +kernel,
    ⟨_, hPool, rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, Or.inr (Nat.le_refl _), ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hRecA, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨_, hRecB, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro k ⟨a, ha, hOwn, hSz, _, _⟩
    have hK : a.key = k := rChain0.keysConsistent k a ha
    rw [rChain0, rChainOf, mkChain_accts] at ha
    have hFind := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFind
    rcases hFind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd hOwn (by decide)
      | exact absurd hSz (by decide +kernel)
      | (rw [← hK]
         decide)
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    all_goals decide +kernel
  · intro k hk hNe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    all_goals exact absurd (by decide +kernel) hNe

end Percolator.Verify.TypedInsResolvedExitWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessFixture."
