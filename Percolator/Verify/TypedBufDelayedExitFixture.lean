import Percolator.Verify.TypedBufDelayedExitEndToEnd
import Percolator.Verify.TypedInsDelayedExitStepsA
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Fixture for Buffer Delayed Exit Witness (Issue #167)

Reuses `concreteTypedWorld`, RFC 8032 Ed25519 LP signer keys (`fOwnerA`, `fOwnerB`), and canonical
`tryFindPda` off-curve `fBufPool` (`kind = 1`, `withdrawDelaySlots = 2800`, `bump = 254`) from
`TypedInsDelayedExitFixture`, with `mkt.buffer = 4000`, `dex.totalBuffer = 4000`,
`dex.vaultBalance = 6000`, `splVault = 10000`, Bob (`fOwnerA`) holding 400 buffer shares, and LP B
(`fOwnerB`) holding a matured 100-share withdrawal request on `fBufPool`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitFixture

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractAuthenticModuleExec
open Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA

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

theorem bStride_of_all {slot : UInt64} {recAData recBData : ByteArray}
    {bufCash totSh dexBuf dexVlt srcBBal vltSplBal : UInt64}
    (hAll : (bAcctsOf recAData recBData bufCash totSh dexBuf dexVlt srcBBal vltSplBal).all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true) (k : Pubkey) :
    ((bChainOf slot recAData recBData bufCash totSh dexBuf dexVlt srcBBal vltSplBal).acctOrEmpty
      k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty bChainOf
  dsimp only
  cases h : (bAcctsOf recAData recBData bufCash totSh dexBuf dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h))

theorem bBoundsR0 : AgaveTxBounds bChain0 bMetasR bSgR bIxR :=
  ⟨by decide, fun m _ => bStride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem bBoundsB0 : AgaveTxBounds bChain1 bMetasB bSgB bIxB :=
  ⟨by decide, fun m _ => bStride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem bEnv : ModuleEnv concreteTypedWorld fTrack :=
  ⟨by decide, by decide, by decide, by decide,
    by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
       decide +kernel,
    show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide,
    by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
       decide +kernel,
    show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun bump => ⟨bump, rfl⟩⟩

theorem bChain1_inv : concreteTypedWorld.Inv bChain1 := by
  have hDex : bChain1.accts fDexKey = some (wAcct fDexKey fCoreProg (bDexData 6000 4000)) :=
    acctEqB_eq (by decide +kernel)
  have hVlt : bChain1.accts fVaultKey =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)) :=
    acctEqB_eq (by decide +kernel)
  have hCoreMem : ∀ {k : Pubkey} {a : ChainAcct}, bChain1.accts k = some a →
      a.owner = fCoreProg →
      a = wAcct fMktKey fCoreProg (bMktData 4000) ∨
        a = wAcct fDexKey fCoreProg (bDexData 6000 4000) := by
    intro k a ha hOwn
    have hMem := List.mem_of_find?_eq_some ha
    simp only [bAcctsOf, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact Or.inr rfl
    all_goals
      dsimp only [wAcct] at hOwn
      exact absurd hOwn (by decide)
  refine ⟨wAcct fDexKey fCoreProg (bDexData 6000 4000),
    wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000), hDex,
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by unfold DexBucketsConserved
       decide +kernel,
    hVlt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k a ha hM _ => ?_, fun k a ha hP _ => ?_⟩
  · rcases hCoreMem ha hM.1 with rfl | rfl
    · unfold MktGlobalInv
      decide +kernel
    · exact absurd hM.2.1 (by decide +kernel)
  · rcases hCoreMem ha hP.1 with rfl | rfl
    all_goals exact absurd hP.2.1 (by decide +kernel)

theorem bBothProtRO_B : BothProtRO bMetasB bProtInsRec fRecA := by
  have hAll : ∀ (target : Pubkey),
      bMetasB.all (fun m => !m.isWritable || (m.key != target)) = true →
      ∀ m ∈ bMetasB, m.isWritable = true → m.key ≠ target := fun target hA m hm hw => by
    have hM := List.all_eq_true.mp hA m hm
    simp only [hw, Bool.not_true, Bool.false_or, bne_iff_ne] at hM
    exact hM
  exact fun m hm hw =>
    ⟨hAll bProtInsRec (by decide +kernel) m hm hw, hAll fRecA (by decide +kernel) m hm hw⟩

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

theorem bReq_commit_eq :
    ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler) = .ok () s1 →
      bSnap1.chain = commitTx bChain0 bMetasR bSgR s1 := by
  have hChk : (match InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler) with
    | .ok () t => acctEqB (bChain1.accts fRecA)
        ((commitTx bChain0 bMetasR bSgR t).accts fRecA)
    | .err _ _ => false) = true := by decide +kernel
  intro s1 hDisp
  rw [hDisp] at hChk
  have hAtA := acctEqB_eq hChk
  refine chain_ext (fun k => ?_) rfl rfl rfl rfl rfl rfl
  by_cases hk : k = fRecA
  · subst hk
    exact hAtA
  · have hRO : metaIsWritable bMetasR k = false := by
      unfold metaIsWritable bMetasR
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.or_false, Bool.and_true,
        Bool.false_or]
      exact beq_false_of_ne (Ne.symm hk)
    exact (bAccts_eq_except_recA 2900 bRecAReqData bRecA0Data k hk).trans
      (commitTx_readOnly_eq bChain0 bMetasR bSgR s1 hRO).symm

private theorem bTxAccSpecsAux_nd {c : Chain} {allMetas : List TxAccMeta} {sg : List Pubkey}
    {seen : List Pubkey} {ms : List TxAccMeta} (hDisj : ∀ m ∈ ms, m.key ∉ seen)
    (hNodup : (ms.map TxAccMeta.key).Nodup) :
    ∀ s ∈ txAccSpecsAux c allMetas sg seen ms, s.isDup = false := by
  induction ms generalizing seen with
  | nil => intro s hs
           cases hs
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hNone : findKeyIdx m.key seen.reverse = none :=
      findKeyIdx_eq_none_of_forall_ne m.key seen.reverse (fun pk hpk hEq => by
        subst hEq
        exact hDisj m (List.Mem.head _) (List.mem_reverse.mp hpk))
    dsimp only
    rw [hNone]
    simp only [List.mem_cons]
    rintro s (rfl | hs)
    · rfl
    · rw [List.map_cons, List.nodup_cons] at hNodup
      refine ih (fun x hx hIn => ?_) hNodup.2 s hs
      simp only [List.mem_cons] at hIn
      rcases hIn with hEq | hIn
      · exact hNodup.1 (List.mem_map.mpr ⟨x, hx, hEq⟩)
      · exact hDisj x (List.Mem.tail _ hx) hIn

theorem bTxAccSpecs_nd {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    (hNodup : (metas.map TxAccMeta.key).Nodup) (k : Nat) (hk : k < metas.length) :
    ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
  bTxAccSpecsAux_nd (fun _ _ h => List.not_mem_nil h) hNodup _ (List.getElem_mem _)

theorem bAcctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, h]

#print axioms bBound1
#print axioms bChain1_inv
#print axioms bBothProtRO_B
#print axioms bReq_commit_eq

end Percolator.Verify.TypedBufDelayedExitFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitFixture."
