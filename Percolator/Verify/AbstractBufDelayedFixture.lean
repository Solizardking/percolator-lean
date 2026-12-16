import Percolator.Verify.AbstractBufDelayedEndToEnd
import Percolator.Verify.AbstractInsDelayedStepsA
import Percolator.Verify.AbstractInsDelayedBytes
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Fixture for Buffer Delayed Exit Witness (Issues #167, #171)

Reuses `concreteTypedWorld`, RFC 8032 Ed25519 LP signer keys (`fOwnerA`, `fOwnerB`), and canonical
`tryFindPda` off-curve `fBufPool` (`kind = 1`, `withdrawDelaySlots = 2800`, `bump = 254`) from
`AbstractInsDelayedFixture`, with `mkt.buffer = 4000`, `dex.totalBuffer = 4000`,
`dex.vaultBalance = 6000`, `splVault = 10000`, Bob (`fOwnerA`) holding 400 buffer shares, and LP B
(`fOwnerB`) holding a matured 100-share withdrawal request on `fBufPool`.  `bChain2` / `bChain3` are the closed
chains after LP B's `Withdraw(100)` and after the 2,800-slot tick.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractBufDelayedFixture

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractAuthenticModuleExec
open Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.AbstractInsDelayedFixture Percolator.Verify.AbstractInsDelayedStepsA
open Percolator.Verify.AbstractInsDelayedBytes (fInsPool_offCurve fBufPool_offCurve)
open Percolator.Verify.AbstractCpiWitnessKit

def bProtInsRec : Pubkey := wKey 509

def bDexData (vBal totBuf : UInt64) : ByteArray :=
  wU32 MAGIC_DEX ++ ByteArray.mk #[2, 255, 6, 0] ++ wPub fMintKey ++ wPub fVaultKey ++
    wWord 10 ++ wWord 1 ++ wWord vBal ++ wWord 0 ++ wWord 2000 ++
    wWord 0 ++ wWord 0 ++ wWord totBuf

def bMktData (bufCash : UInt64) : ByteArray :=
  wU32 MAGIC_MARKET ++ ByteArray.mk #[0, 0, u64Byte 2000 0, u64Byte 2000 1] ++
    wWord 7 ++ wPub fDexKey ++ wZeros 136 ++ wWord 2000 ++ wZeros 168 ++ wWord 0 ++
    wPub fInsPool ++ wWord bufCash ++ wPub fBufPool ++ wZeros 24

def bRecA0Data : ByteArray := fRecData fBufPool fOwnerA 400 0 0 0 0 0 0 400
def bRecAReqData : ByteArray := fRecData fBufPool fOwnerA 400 0 400 5700 0 2900 800 400
def bRecB0Data : ByteArray := fRecData fBufPool fOwnerB 500 0 100 2900 0 100 200 500
def bRecB1Data : ByteArray := fRecData fBufPool fOwnerB 400 0 0 0 0 0 0 400
def bProtInsData : ByteArray := fRecData fInsPool fOwnerA 400 0 0 0 0 0 0 400

def bAcctsOf (recAData recBData : ByteArray)
    (bufCash totSh dexBuf dexVlt srcBBal vltSplBal : UInt64) : List ChainAcct :=
  [wAcct fMktKey fCoreProg (bMktData bufCash),
   wAcct fInsPool fModProg (fPoolData 0 1 2000),
   wAcct fBufPool fModProg (fPoolData 1 254 totSh),
   wAcct fDexKey fCoreProg (bDexData dexVlt dexBuf),
   wAcct fRecA fModProg recAData,
   wAcct fOwnerA systemProgId .empty,
   wAcct fDestA splTokenProgId (fTokData fOwnerA 100),
   wAcct fRecB fModProg recBData,
   wAcct fOwnerB systemProgId .empty,
   wAcct fSrcB splTokenProgId (fTokData fOwnerB srcBBal),
   wAcct fMintKey splTokenProgId fMintData,
   wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal),
   wAcct bProtInsRec fModProg bProtInsData,
   wAcct splTokenProgId systemProgId .empty,
   wAcct fCoreProg systemProgId .empty]

def bChainOf (slot : UInt64) (recAData recBData : ByteArray)
    (bufCash totSh dexBuf dexVlt srcBBal vltSplBal : UInt64) : Chain where
  accts := fun k =>
    (bAcctsOf recAData recBData bufCash totSh dexBuf dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == k)
  slot := slot
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def bChain0 : Chain := bChainOf 2900 bRecA0Data bRecB0Data 4000 2000 4000 6000 5000 10000
def bChain1 : Chain := bChainOf 2900 bRecAReqData bRecB0Data 4000 2000 4000 6000 5000 10000
def bChain2 : Chain := bChainOf 2900 bRecAReqData bRecB1Data 3800 1900 3800 5800 5200 9800
def bChain3 : Chain := bChainOf 5700 bRecAReqData bRecB1Data 3800 1900 3800 5800 5200 9800

def bMetasR : List TxAccMeta :=
  [⟨fBufPool, false⟩, ⟨fRecA, true⟩, ⟨fOwnerA, false⟩, ⟨fMktKey, false⟩]
def bSgR : List Pubkey := [fOwnerA]
def bIxR : ByteArray := ByteArray.mk #[4] ++ wWord 400

def bMetasB : List TxAccMeta :=
  [⟨fBufPool, true⟩, ⟨fRecB, true⟩, ⟨fOwnerB, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
   ⟨fSrcB, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨fCoreProg, false⟩]
def bSgB : List Pubkey := [fOwnerB]
def bIxB : ByteArray := ByteArray.mk #[2] ++ wWord 100

def bMetasW : List TxAccMeta :=
  [⟨fBufPool, true⟩, ⟨fRecA, true⟩, ⟨fOwnerA, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
   ⟨fDestA, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨fCoreProg, false⟩]
def bSgW : List Pubkey := [fOwnerA]
def bIxW : ByteArray := ByteArray.mk #[2] ++ wWord 400

def bNav0 : PoolNavState where
  market := wAcct fMktKey fCoreProg (bMktData 4000)
  insuranceShares := 2000
  buffer := ⟨4000, 2000, 4000, 0, 0⟩

theorem bNav0_good : bNav0.Good :=
  ⟨fun _ => by decide +kernel, by decide +kernel, by decide, by decide⟩

theorem bBound1 : Bound fTrack bChain1 bNav0 := by
  have hMkt : bChain1.accts fMktKey = some (wAcct fMktKey fCoreProg (bMktData 4000)) :=
    acctEqB_eq (by decide +kernel)
  have hInsLk : bChain1.accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 2000)) :=
    acctEqB_eq (by decide +kernel)
  have hBufLk : bChain1.accts fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 2000)) :=
    acctEqB_eq (by decide +kernel)
  exact ⟨hMkt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨_, hInsLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨_, hBufLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def bSnap1 : Snapshot fTrack := ⟨bChain1, bNav0, bBound1⟩

/-- Ghost NAV after LP B's `Withdraw(100)`: `cash : 4000 -> 3800`, `totalShares : 2000 -> 1900`, no charge. -/
def bNav1 : PoolNavState where
  market := wAcct fMktKey fCoreProg (bMktData 3800)
  insuranceShares := 2000
  buffer := ⟨3800, 1900, 4000, 200, 0⟩

theorem bBound2 : Bound fTrack bChain2 bNav1 := by
  have hMkt : bChain2.accts fMktKey = some (wAcct fMktKey fCoreProg (bMktData 3800)) :=
    acctEqB_eq (by decide +kernel)
  have hInsLk : bChain2.accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 2000)) :=
    acctEqB_eq (by decide +kernel)
  have hBufLk : bChain2.accts fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 1900)) :=
    acctEqB_eq (by decide +kernel)
  exact ⟨hMkt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨_, hInsLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨_, hBufLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def bSnap2 : Snapshot fTrack := ⟨bChain2, bNav1, bBound2⟩
def bSnap3 : Snapshot fTrack :=
  let b := bBound2
  ⟨bChain3, bNav1, ⟨b.market, b.live, b.marketId, b.insuranceAuthority, b.bufferAuthority, b.cap, b.insurancePool,
    b.bufferPool, b.cash⟩⟩

theorem bBoundsR0 : AgaveTxBounds bChain0 bMetasR bSgR bIxR := ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem bBoundsB0 : AgaveTxBounds bChain1 bMetasB bSgB bIxB := ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem bBoundsW3 : AgaveTxBounds bChain3 bMetasW bSgW bIxW := ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem bEnv : ModuleEnv concreteTypedWorld fTrack :=
  ⟨by decide, by decide, by decide, by decide, fInsPool_offCurve,
    show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fBufPool_offCurve,
    show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun bump => ⟨bump, rfl⟩⟩

theorem bChain1_inv : concreteTypedWorld.Inv bChain1 := by
  have hCore {k : Pubkey} {a : ChainAcct} (ha : bChain1.accts k = some a) (hOwn : a.owner = fCoreProg) :
      a = wAcct fMktKey fCoreProg (bMktData 4000) ∨ a = wAcct fDexKey fCoreProg (bDexData 6000 4000) := by
    have hMem := List.mem_of_find?_eq_some ha
    have h := List.all_eq_true.mp (by decide +kernel : (bAcctsOf bRecAReqData bRecB0Data 4000 2000 4000 6000 5000
      10000).all (fun x => x.owner != fCoreProg || acctEqb x (wAcct fMktKey fCoreProg (bMktData 4000)) ||
        acctEqb x (wAcct fDexKey fCoreProg (bDexData 6000 4000))) = true) a hMem
    simp only [Bool.or_eq_true, bne_iff_ne] at h
    exact h.elim (fun h => h.elim (absurd hOwn) (Or.inl ∘ acctEqb_eq)) (Or.inr ∘ acctEqb_eq)
  refine ⟨wAcct fDexKey fCoreProg (bDexData 6000 4000),
    wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000), acctEqB_eq (by decide +kernel),
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by unfold DexBucketsConserved
       decide +kernel,
    acctEqB_eq (by decide +kernel), ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun k a ha hM _ => ?_, fun k a ha hP _ => ?_⟩
  · rcases hCore ha hM.1 with rfl | rfl
    · unfold MktGlobalInv
      decide +kernel
    · exact absurd hM.2.1 (by decide +kernel)
  · rcases hCore ha hP.1 with rfl | rfl
    all_goals exact absurd hP.2.1 (by decide +kernel)

theorem bBothProtRO_B : BothProtRO bMetasB bProtInsRec fRecA := by decide +kernel

theorem bAccts_eq_except_recA (slot : UInt64) (rA1 rA2 : ByteArray) (k : Pubkey) (hNe : k ≠ fRecA) :
    (bChainOf slot rA1 bRecB0Data 4000 2000 4000 6000 5000 10000).accts k =
      (bChainOf slot rA2 bRecB0Data 4000 2000 4000 6000 5000 10000).accts k := by
  change (bAcctsOf rA1 bRecB0Data 4000 2000 4000 6000 5000 10000).find? (fun a => a.key == k) =
    (bAcctsOf rA2 bRecB0Data 4000 2000 4000 6000 5000 10000).find? (fun a => a.key == k)
  unfold bAcctsOf
  simp only [List.find?_cons]
  have hFalse : (fRecA == k) = false := beq_false_of_ne hNe.symm
  dsimp only [wAcct]
  simp only [hFalse]

/-- LP B's `Withdraw(100)` only changes its six writable accounts. -/
theorem bAccts_eq_except_lpB (k : Pubkey) (h1 : k ≠ fMktKey) (h2 : k ≠ fBufPool) (h3 : k ≠ fDexKey)
    (h4 : k ≠ fRecB) (h5 : k ≠ fSrcB) (h6 : k ≠ fVaultKey) : bChain1.accts k = bChain2.accts k := by
  change (bAcctsOf bRecAReqData bRecB0Data 4000 2000 4000 6000 5000 10000).find? (fun a => a.key == k) =
    (bAcctsOf bRecAReqData bRecB1Data 3800 1900 3800 5800 5200 9800).find? (fun a => a.key == k)
  unfold bAcctsOf
  simp only [List.find?_cons]
  dsimp only [wAcct]
  simp only [beq_false_of_ne h1.symm, beq_false_of_ne h2.symm, beq_false_of_ne h3.symm, beq_false_of_ne h4.symm,
    beq_false_of_ne h5.symm, beq_false_of_ne h6.symm]

/-- Bob's compiled `RequestWithdraw(400)` on `bChain0` commits exactly to `bChain1` (kernel `commitCheck`). -/
theorem bReq_commit_eq :
    ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler) = .ok () s1 →
      bSnap1.chain = commitTx bChain0 bMetasR bSgR s1 := by
  obtain ⟨t, hT, hC⟩ := checkedResult_ok (by decide +kernel : checkedResult (InsuranceModule.dispatch ACC_MEM_LO
    (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler))
    (fun t => commitCheck bChain0 bMetasR bSgR t.mem bChain1 [fRecA] = true) = true)
  intro s1 hDisp
  obtain rfl := (SvmStep.ok.inj (hT.symm.trans hDisp)).2
  exact (commitTx_eq_of_commitCheck hC fun k hw =>
    bAccts_eq_except_recA 2900 bRecA0Data bRecAReqData k fun h => Bool.noConfusion (h ▸ hw)).symm

#print axioms bBound1
#print axioms bChain1_inv
#print axioms bBothProtRO_B
#print axioms bReq_commit_eq

end Percolator.Verify.AbstractBufDelayedFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedFixture."
