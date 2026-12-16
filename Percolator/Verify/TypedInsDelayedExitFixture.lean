import Percolator.Verify.TypedInsCancelRequeueExit
import Percolator.Verify.AbstractAuthenticModuleExec
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Fixture for Insurance Delayed Exit & Cancel-Requeue Witnesses (Issue #148)

Defines a concrete `concreteTypedWorld` chain with:
- Real 5-seed off-curve `InsPool` PDA (`withdrawDelaySlots = 2800`, `bump = 1`),
- Canonical `tryFindPda`-derived off-curve `BufPool` PDA (`withdrawDelaySlots = 2800`, `bump = 254`),
- Real off-curve `Dex` vault PDA (`concreteTypedWorld.vaultKey`, `vaultBump = 255`),
- Genuine RFC 8032 Ed25519 LP signer keys (`fOwnerA`, `fOwnerB`, on-curve),
- Real SPL Mint, Vault, LP A dest, and LP B dest token accounts,
- Consistent `withdrawDelaySlots = 2800` slot history (initial slot `2900`, LP B queued at `100`
  with `unlockSlot = 2900`, LP A requests at `2900` with `unlockSlot = 5700`, clock ticks
  `2900 -> 5700`),
- Flat explicit post-tx chains matching compiled `InsuranceModule.dispatch` Op 5 (`CancelWithdraw`),
  Op 4 (`RequestWithdraw`), and LP B's committed-CPI Op 2 (`Withdraw(100)`) -> Core Op 9 ->
  SPL `TransferChecked` (`pool.totalShares : 2000 -> 1900`, `mkt.insurance : 4000 -> 3800`,
  `splVault : 10000 -> 9800`, `fSrcB : 5000 -> 5200`), demonstrating non-trivial multi-user
  pool/vault/market mutation across the delay with ZERO `InsCrossTxSync` hypothesis.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitFixture

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractAuthenticModuleExec

def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1,
    u64Byte v.toUInt64 2, u64Byte v.toUInt64 3]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def wKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
def wAcct (key owner : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, 10000000, data, false⟩

def fCoreProg : Pubkey := concreteTypedWorld.progId
def fDexKey : Pubkey := concreteTypedWorld.dexKey
def fVaultKey : Pubkey := concreteTypedWorld.vaultKey
def fModProg : Pubkey := wKey 504
def fMktKey : Pubkey := wKey 501
/-- Real 5-seed off-curve PDA `["ins_pool", fMktKey, 0, 2800, 1]` under `fModProg`. -/
def fInsPool : Pubkey :=
  ⟨7742698306276524571, 10700444070886472862, 7604708535864243271, 18042824079039312334⟩
/-- Canonical `tryFindPda` off-curve PDA `["buf_pool", fMktKey, 0, 2800, 254]` under `fModProg`. -/
def fBufPool : Pubkey :=
  ⟨4108964624256019472, 12594764046210929835, 4941605697302849756, 8773808961399397498⟩
def fRecB : Pubkey := wKey 505
/-- RFC 8032 Section 7.1 Test Vector 2 genuine Ed25519 public key (on-curve). -/
def fOwnerB : Pubkey :=
  ⟨6523820202207428669, 13582323546524923794, 10130500117139855516, 893670041354358208⟩
def fRecA : Pubkey := wKey 507
/-- RFC 8032 Section 7.1 Test Vector 1 genuine Ed25519 public key (on-curve). -/
def fOwnerA : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩
def fProtBufRec : Pubkey := wKey 509
def fMintKey : Pubkey := wKey 510
def fDestA : Pubkey := wKey 511
def fSrcB : Pubkey := wKey 512

def fAuthCpi : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler

def fDexData (vBal totIns : UInt64) : ByteArray :=
  wU32 MAGIC_DEX ++ ByteArray.mk #[2, 255, 6, 0] ++ wPub fMintKey ++ wPub fVaultKey ++
    wWord 10 ++ wWord 1 ++ wWord vBal ++ wWord 0 ++ wWord totIns ++
    wWord 0 ++ wWord 0 ++ wWord 2000

def fMktData (insCash : UInt64) : ByteArray :=
  wU32 MAGIC_MARKET ++ ByteArray.mk #[0, 0, u64Byte 2000 0, u64Byte 2000 1] ++
    wWord 7 ++ wPub fDexKey ++ wZeros 136 ++ wWord insCash ++ wZeros 168 ++ wWord 0 ++
    wPub fInsPool ++ wWord 2000 ++ wPub fBufPool ++ wZeros 24

def fPoolData (kind bump : UInt8) (totSh : UInt64) : ByteArray :=
  wU32 MAGIC_INS_POOL ++ ByteArray.mk #[bump, kind, 0, 0] ++
    wWord 0 ++ wWord totSh ++ wPub fCoreProg ++ wPub fDexKey ++ wPub fMktKey ++
    wPub fMintKey ++ wWord 2800 ++ wWord 7

def fRecData (pool owner : Pubkey) (sh lastDep pend unlock startSl reqSl xCap minSh : UInt64)
    (bucket : UInt32 := 0) : ByteArray :=
  wU32 MAGIC_INS_RECPT ++ wU32 bucket ++ wWord sh ++ wPub pool ++ wPub owner ++
    wWord lastDep ++ wWord pend ++ wWord unlock ++ wWord startSl ++ wWord reqSl ++
    wWord xCap ++ wWord minSh

def fMintData : ByteArray := wZeros 44 ++ ByteArray.mk #[6, 1] ++ wZeros 36

def fTokData (auth : Pubkey) (bal : UInt64) : ByteArray :=
  wPub fMintKey ++ wPub auth ++ wWord bal ++ wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

def fRecA0Data : ByteArray := fRecData fInsPool fOwnerA 400 0 0 0 0 0 0 400
def fRecAOldQData : ByteArray := fRecData fInsPool fOwnerA 400 0 400 2850 0 50 400 400
def fRecACancData : ByteArray := fRecData fInsPool fOwnerA 400 0 0 0 2900 0 0 400
def fRecAReqData (stSl : UInt64) : ByteArray :=
  fRecData fInsPool fOwnerA 400 0 400 5700 stSl 2900 800 400
def fRecB0Data : ByteArray := fRecData fInsPool fOwnerB 500 0 100 2900 0 100 200 500
def fRecB1Data : ByteArray := fRecData fInsPool fOwnerB 400 0 0 0 0 0 0 400
def fProtBufData : ByteArray := fRecData fBufPool fOwnerA 400 0 0 0 0 0 0 400

def fAcctsOf (recAData recBData : ByteArray)
    (insCash totSh dexIns dexVlt srcBBal vltSplBal : UInt64) : List ChainAcct :=
  [wAcct fMktKey fCoreProg (fMktData insCash),
   wAcct fInsPool fModProg (fPoolData 0 1 totSh),
   wAcct fBufPool fModProg (fPoolData 1 254 2000),
   wAcct fDexKey fCoreProg (fDexData dexVlt dexIns),
   wAcct fRecA fModProg recAData,
   wAcct fOwnerA systemProgId .empty,
   wAcct fDestA splTokenProgId (fTokData fOwnerA 100),
   wAcct fRecB fModProg recBData,
   wAcct fOwnerB systemProgId .empty,
   wAcct fSrcB splTokenProgId (fTokData fOwnerB srcBBal),
   wAcct fMintKey splTokenProgId fMintData,
   wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal),
   wAcct fProtBufRec fModProg fProtBufData,
   wAcct splTokenProgId systemProgId .empty,
   wAcct fCoreProg systemProgId .empty]

def fChainOf (slot : UInt64) (recAData recBData : ByteArray)
    (insCash totSh dexIns dexVlt srcBBal vltSplBal : UInt64) : Chain where
  accts := fun k =>
    (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == k)
  slot := slot
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def fChain0 : Chain := fChainOf 2900 fRecA0Data fRecB0Data 4000 2000 4000 6000 5000 10000
def fChain0Cancel : Chain := fChainOf 2900 fRecAOldQData fRecB0Data 4000 2000 4000 6000 5000 10000
def fChainAfterCancel : Chain :=
  fChainOf 2900 fRecACancData fRecB0Data 4000 2000 4000 6000 5000 10000
def fChain1 (stSl : UInt64) : Chain :=
  fChainOf 2900 (fRecAReqData stSl) fRecB0Data 4000 2000 4000 6000 5000 10000
def fChain2 (stSl : UInt64) : Chain :=
  fChainOf 2900 (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800
def fChain3 (stSl : UInt64) : Chain :=
  fChainOf 5700 (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800

def fMetasC : List TxAccMeta := [⟨fRecA, true⟩, ⟨fOwnerA, false⟩]
def fSgC : List Pubkey := [fOwnerA]
def fIxC : ByteArray := ByteArray.mk #[5]

def fMetasR : List TxAccMeta :=
  [⟨fInsPool, false⟩, ⟨fRecA, true⟩, ⟨fOwnerA, false⟩, ⟨fMktKey, false⟩]
def fSgR : List Pubkey := [fOwnerA]
def fIxR : ByteArray := ByteArray.mk #[4] ++ wWord 400

def fMetasB : List TxAccMeta :=
  [⟨fInsPool, true⟩, ⟨fRecB, true⟩, ⟨fOwnerB, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
   ⟨fSrcB, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨fCoreProg, false⟩]
def fSgB : List Pubkey := [fOwnerB]
def fIxB : ByteArray := ByteArray.mk #[2] ++ wWord 100

def fMetasW : List TxAccMeta :=
  [⟨fInsPool, true⟩, ⟨fRecA, true⟩, ⟨fOwnerA, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
   ⟨fDestA, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨fCoreProg, false⟩]
def fSgW : List Pubkey := [fOwnerA]
def fIxW : ByteArray := ByteArray.mk #[2] ++ wWord 400

def fTrack : Tracking concreteTypedWorld where
  key := fMktKey
  marketId := 7
  insPool := fInsPool
  bufPool := fBufPool
  moduleId := fModProg
  cap := 2000
  insNonzero := by decide +kernel
  bufNonzero := by decide +kernel
  distinct := by decide +kernel

def fNav0 : PoolNavState where
  market := wAcct fMktKey fCoreProg (fMktData 4000)
  insuranceShares := 2000
  buffer := ⟨2000, 2000, 0, 0, 0⟩

def fNav1 : PoolNavState where
  market := wAcct fMktKey fCoreProg (fMktData 3800)
  insuranceShares := 1900
  buffer := ⟨2000, 2000, 0, 0, 0⟩

theorem chain_ext {c1 c2 : Chain} (hA : ∀ k, c1.accts k = c2.accts k) (hS : c1.slot = c2.slot)
    (hE1 : c1.epochStartTimestamp = c2.epochStartTimestamp) (hE2 : c1.epoch = c2.epoch)
    (hE3 : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hE4 : c1.unixTimestamp = c2.unixTimestamp) (hE5 : c1.rent = c2.rent) : c1 = c2 := by
  cases c1
  cases c2
  simp only [Chain.mk.injEq]
  exact ⟨funext hA, hS, hE1, hE2, hE3, hE4, hE5⟩

theorem fBound_of (slot : UInt64) (recAData recBData : ByteArray)
    (insCash totSh dexIns dexVlt srcBBal vltSplBal : UInt64)
    (hIns : insCash = 4000 ∧ totSh = 2000 ∨ insCash = 3800 ∧ totSh = 1900) :
    Bound fTrack (fChainOf slot recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal)
      (if insCash == 4000 then fNav0 else fNav1) := by
  have hMkt : (fChainOf slot recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).accts
      fMktKey = some (wAcct fMktKey fCoreProg (fMktData insCash)) := by
    change (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == fMktKey) = _
    unfold fAcctsOf
    apply List.find?_cons_of_pos
    dsimp only [wAcct]
    decide +kernel
  have hInsLk : (fChainOf slot recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).accts
      fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 totSh)) := by
    change (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == fInsPool) = _
    unfold fAcctsOf
    rw [List.find?_cons_of_neg (by
      dsimp only [wAcct]
      decide +kernel)]
    apply List.find?_cons_of_pos
    dsimp only [wAcct]
    decide +kernel
  have hBufLk : (fChainOf slot recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).accts
      fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 2000)) := by
    change (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == fBufPool) = _
    unfold fAcctsOf
    rw [List.find?_cons_of_neg (by
      dsimp only [wAcct]
      decide +kernel),
      List.find?_cons_of_neg (by
      dsimp only [wAcct]
      decide +kernel)]
    apply List.find?_cons_of_pos
    dsimp only [wAcct]
    decide +kernel
  rcases hIns with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨hMkt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨_, hInsLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨_, hBufLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · simp only [show ((3800 : UInt64) == 4000) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hMkt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨_, hInsLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨_, hBufLk, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def fSnapAfterCancel : Snapshot fTrack :=
  ⟨fChainAfterCancel, fNav0, fBound_of 2900 fRecACancData fRecB0Data 4000 2000 4000 6000 5000 10000
    (Or.inl ⟨rfl, rfl⟩)⟩

def fSnap1 (stSl : UInt64) : Snapshot fTrack :=
  ⟨fChain1 stSl, fNav0, fBound_of 2900 (fRecAReqData stSl) fRecB0Data 4000 2000 4000 6000 5000 10000
    (Or.inl ⟨rfl, rfl⟩)⟩

def fSnap2 (stSl : UInt64) : Snapshot fTrack :=
  ⟨fChain2 stSl, fNav1, fBound_of 2900 (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800
    (Or.inr ⟨rfl, rfl⟩)⟩

def fSnap3 (stSl : UInt64) : Snapshot fTrack :=
  ⟨fChain3 stSl, fNav1, fBound_of 5700 (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800
    (Or.inr ⟨rfl, rfl⟩)⟩

/-- Pool bytes strictly differ before vs after LP B's withdrawal (`totalShares: 2000 -> 1900`),
    demonstrating non-trivial multi-user pool mutation across the 2,800-slot delay. -/
theorem fPool_mutated_by_lpB (stSl : UInt64) :
    (fChain3 stSl).acctOrEmpty fInsPool ≠ (fChain1 stSl).acctOrEmpty fInsPool ∧
    fieldNat ((fChain1 stSl).acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 ∧
    fieldNat ((fChain3 stSl).acctOrEmpty fInsPool) InsPoolOff.totalShares = 1900 := by
  have h1 : fieldNat ((fChain1 stSl).acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 := by
    unfold fChain1 fChainOf Chain.acctOrEmpty fAcctsOf
    dsimp only
    rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_pos (by decide +kernel)]
    decide +kernel
  have h3 : fieldNat ((fChain3 stSl).acctOrEmpty fInsPool) InsPoolOff.totalShares = 1900 := by
    unfold fChain3 fChainOf Chain.acctOrEmpty fAcctsOf
    dsimp only
    rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_pos (by decide +kernel)]
    decide +kernel
  refine ⟨fun hEq => ?_, h1, h3⟩
  have h2000 := congrArg (fun a => fieldNat a InsPoolOff.totalShares) hEq
  omega

#print axioms fBound_of
#print axioms fPool_mutated_by_lpB

end Percolator.Verify.TypedInsDelayedExitFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitFixture."
