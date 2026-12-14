import Percolator.Verify.TypedInsNoDilutionTrace
import Percolator.Verify.TypedAuthenticPoolWitnessCore

/-!
Concrete deployment setup for the Issue #149 multi-step LP no-dilution witness on
`concreteTypedWorld`. Extends `witChain0` with LP A's live insurance & buffer receipts (`200`
shares each), LP B's buffer receipt (`50` shares), LP C's empty receipt (`0` shares), and
`witBufPool` (`totalShares = 1000`, `withdrawDelaySlots = 10`), while agreeing identically with
`witChain0` on all 10 keys of `witMetas` so Step 7 reuses `wit_dispatch_ok` verbatim!
-/
namespace Percolator.Verify.TypedInsNoDilutionWitnessSetup

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticPoolWitnessSetup
open Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedInsNoDilutionStep Percolator.Verify.TypedInsNoDilutionTrace

def ndOwnerA : Pubkey := ⟨0xB001, 0, 0, 0⟩
def ndInsRecA : Pubkey := ⟨0xB002, 0, 0, 0⟩
def ndBufRecA : Pubkey := ⟨0xB003, 0, 0, 0⟩
def ndBufRecB : Pubkey := ⟨0xB004, 0, 0, 0⟩
def ndOwnerC : Pubkey := ⟨0xB005, 0, 0, 0⟩
def ndRecC : Pubkey := ⟨0xB006, 0, 0, 0⟩

def ndBufPoolFn (totSh : UInt64) (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_INS_POOL.toUInt64 n
  else if n == 4 then 255 else if n == 5 then 1
  else if 16 ≤ n ∧ n < 24 then u64B totSh (n - 16)
  else if 24 ≤ n ∧ n < 56 then pkB concreteTypedWorld.progId (n - 24)
  else if 56 ≤ n ∧ n < 88 then pkB concreteTypedWorld.dexKey (n - 56)
  else if 88 ≤ n ∧ n < 120 then pkB witMktKey (n - 88)
  else if 120 ≤ n ∧ n < 152 then pkB witMintKey (n - 120)
  else if 152 ≤ n ∧ n < 160 then u64B 10 (n - 152)
  else if 160 ≤ n ∧ n < 168 then u64B 1 (n - 160) else 0

def ndRecFn (pool owner : Pubkey) (shares pending unlock : UInt64) (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_INS_RECPT.toUInt64 n
  else if 8 ≤ n ∧ n < 16 then u64B shares (n - 8)
  else if 16 ≤ n ∧ n < 48 then pkB pool (n - 16)
  else if 48 ≤ n ∧ n < 80 then pkB owner (n - 48)
  else if 88 ≤ n ∧ n < 96 then u64B pending (n - 88)
  else if 96 ≤ n ∧ n < 104 then u64B unlock (n - 96) else 0

def ndBufPoolAcct0 : ChainAcct := ⟨witBufPool, witModId, 1000, mkBytes 168 (ndBufPoolFn 1000), false⟩
def ndBufPoolAcct1 : ChainAcct := ⟨witBufPool, witModId, 1000, mkBytes 168 (ndBufPoolFn 999), false⟩
def ndInsRecAAcct : ChainAcct :=
  ⟨ndInsRecA, witModId, 1000, mkBytes 136 (ndRecFn witInsPool ndOwnerA 200 0 0), false⟩
def ndBufRecAAcct : ChainAcct :=
  ⟨ndBufRecA, witModId, 1000, mkBytes 136 (ndRecFn witBufPool ndOwnerA 200 0 0), false⟩
def ndBufRecBAcct0 : ChainAcct :=
  ⟨ndBufRecB, witModId, 1000, mkBytes 136 (ndRecFn witBufPool witUserKey 50 0 0), false⟩
def ndBufRecBAcctQ : ChainAcct :=
  ⟨ndBufRecB, witModId, 1000, mkBytes 136 (ndRecFn witBufPool witUserKey 50 1 10), false⟩
def ndBufRecBAcctW : ChainAcct :=
  ⟨ndBufRecB, witModId, 1000, mkBytes 136 (ndRecFn witBufPool witUserKey 49 0 0), false⟩
def ndOwnerCAcct : ChainAcct := ⟨ndOwnerC, systemProgId, 1000, ByteArray.empty, false⟩
def ndRecCAcct : ChainAcct :=
  ⟨ndRecC, witModId, 1000, mkBytes 136 (ndRecFn witInsPool ndOwnerC 0 0 0), false⟩

def ndAccts0 (k : Pubkey) : Option ChainAcct :=
  if k == witBufPool then some ndBufPoolAcct0
  else if k == ndInsRecA then some ndInsRecAAcct
  else if k == ndBufRecA then some ndBufRecAAcct
  else if k == ndBufRecB then some ndBufRecBAcct0
  else if k == ndOwnerC then some ndOwnerCAcct
  else if k == ndRecC then some ndRecCAcct
  else witAccts k

def ndChain0 : AccountDb where
  accts := ndAccts0
  slot := 0
  keysConsistent := by
    intro k a h
    unfold ndAccts0 at h
    repeat (first
      | (split at h
         · cases h
           exact (beq_iff_eq.mp (by assumption)).symm)
      | (exact witChain0.keysConsistent k a h))

theorem ndAccts0_eq_wit (k : Pubkey)
    (h1 : k ≠ witBufPool) (h2 : k ≠ ndInsRecA) (h3 : k ≠ ndBufRecA)
    (h4 : k ≠ ndBufRecB) (h5 : k ≠ ndOwnerC) (h6 : k ≠ ndRecC) :
    ndChain0.accts k = witChain0.accts k := by
  change ndAccts0 k = witAccts k
  unfold ndAccts0
  simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3,
    beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
    Bool.false_eq_true, ↓reduceIte]

theorem ndChain0_inv : concreteTypedWorld.Inv ndChain0 := by
  have hDex : ndChain0.accts concreteTypedWorld.dexKey = witChain0.accts concreteTypedWorld.dexKey :=
    ndAccts0_eq_wit _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hVlt : ndChain0.accts concreteTypedWorld.vaultKey = witChain0.accts concreteTypedWorld.vaultKey :=
    ndAccts0_eq_wit _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCore (k : Pubkey) (a : ChainAcct) (ha : ndChain0.accts k = some a)
      (hOwn : a.owner = concreteTypedWorld.progId) : witChain0.accts k = some a := by
    change ndAccts0 k = some a at ha
    unfold ndAccts0 at ha
    split at ha
    · cases ha
      exact absurd hOwn (by decide)
    · split at ha
      · cases ha
        exact absurd hOwn (by decide)
      · split at ha
        · cases ha
          exact absurd hOwn (by decide)
        · split at ha
          · cases ha
            exact absurd hOwn (by decide)
          · split at ha
            · cases ha
              exact absurd hOwn (by decide)
            · split at ha
              · cases ha
                exact absurd hOwn (by decide)
              · exact ha
  obtain ⟨dex, vlt, hD, hDL, hDV, hDB, hV, hVL, hVM, hVO, hVDel, hSol, hMkt, hPort⟩ := witChain0_inv
  exact ⟨dex, vlt, hDex.trans hD, hDL, hDV, hDB, hVlt.trans hV, hVL, hVM, hVO, hVDel, hSol,
    fun k a ha hM hNR => hMkt k a (hCore k a ha hM.1) hM hNR,
    fun k a ha hP hNR => hPort k a (hCore k a ha hP.1) hP hNR⟩

def ndSnap0 : Snapshot witTracking where
  chain := ndChain0
  nav := { market := witMktAcct, insuranceShares := 500, buffer := BufferState.mk 500 1000 0 0 0 }
  bound := by
    refine ⟨rfl, witSnap0.bound.live, witSnap0.bound.marketId, witSnap0.bound.insuranceAuthority,
      witSnap0.bound.bufferAuthority, witSnap0.bound.cap, ?_, ?_, witSnap0.bound.cash⟩
    · obtain ⟨p, hp, hR⟩ := witSnap0.bound.insurancePool
      exact ⟨p, (ndAccts0_eq_wit _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hp, hR⟩
    · refine ⟨ndBufPoolAcct0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ndBufPoolAcct0, mkBytes_size]
        decide
      all_goals simp only [ndBufPoolAcct0, witMktAcct, byteArrayRead_mkBytes, byteArrayReadU32_mkBytes,
        byteArrayReadU64_mkBytes, byteArrayReadPubkey_mkBytes]
      all_goals decide

theorem ndLpIns0 : LpHolding ndChain0 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 := by
  refine ⟨ndInsRecAAcct, rfl, rfl, mkBytes_size 136 _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ndInsRecAAcct, byteArrayReadU32_mkBytes, byteArrayReadU64_mkBytes,
    byteArrayReadPubkey_mkBytes]
  all_goals decide

theorem ndLpBuf0 : LpHolding ndChain0 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 := by
  refine ⟨ndBufRecAAcct, rfl, rfl, mkBytes_size 136 _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ndBufRecAAcct, byteArrayReadU32_mkBytes, byteArrayReadU64_mkBytes,
    byteArrayReadPubkey_mkBytes]
  all_goals decide

theorem txAccSpecsAux_eq_of_accts_eq {c1 c2 : AccountDb} {allM : List TxAccMeta} {sg : List Pubkey}
    (seenRev : List Pubkey) (rest : List TxAccMeta)
    (hAccts : ∀ m ∈ rest, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allM sg seenRev rest = txAccSpecsAux c2 allM sg seenRev rest := by
  induction rest generalizing seenRev with
  | nil => rfl
  | cons m tl ih =>
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hAccts m (List.mem_cons_self ..)]
    unfold txAccSpecsAux
    dsimp only
    rw [ih (m.key :: seenRev) (fun x hx => hAccts x (List.mem_cons_of_mem m hx))]
    cases findKeyIdx m.key seenRev.reverse with
    | some _ => rfl
    | none => rw [hm]

theorem txAccSpecs_eq_of_accts_eq {c1 c2 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey}
    (hAccts : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    txAccSpecs c1 metas sg = txAccSpecs c2 metas sg :=
  txAccSpecsAux_eq_of_accts_eq [] metas hAccts

private theorem readAccsMem_eq_of_accts_eq {c1 c2 : AccountDb} (rel : Nat)
    (pairs : List (TxAccMeta × SerializedAccSpec))
    (hAccts : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) :
    readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p tl ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hAccts p (List.mem_cons_self ..)]
    rw [hp, ih (rel - p.2.stride.toNat) (fun q hq => hAccts q (List.mem_cons_of_mem p hq))]

theorem serializeLinkedCoreTx_eq_of_accts_eq {coreId modId : Pubkey} {c1 c2 : AccountDb}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hSlot : c1.slot = c2.slot) (hEpS : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hTs : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAccts : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeLinkedCoreTx coreId c1 metas sg ix modId hCpi =
      serializeLinkedCoreTx coreId c2 metas sg ix modId hCpi := by
  have hSp := txAccSpecs_eq_of_accts_eq (sg := sg) hAccts
  have hMem : serializeMem c1 metas sg ix modId = serializeMem c2 metas sg ix modId := by
    funext addr
    unfold serializeMem
    simp only [hSp]
    have hP : ∀ p ∈ metas.zip (txAccSpecs c2 metas sg), c1.accts p.1.key = c2.accts p.1.key :=
      fun p hp => hAccts p.1 (List.of_mem_zip hp).1
    rw [readAccsMem_eq_of_accts_eq _ _ hP]
  unfold serializeLinkedCoreTx serializeTxWithCpi serializeTx
  simp only [hMem, hSp, hSlot, hEpS, hEp, hLse, hTs, hRent]

theorem agaveTxBounds_of_accts_eq {c1 c2 : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hAccts : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key)
    (hB : AgaveTxBounds c2 metas sg ix) : AgaveTxBounds c1 metas sg ix := by
  refine ⟨hB.1, fun m hm => ?_, ?_⟩
  · have hEq : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hAccts m hm]
    rw [hEq]
    exact hB.2.1 m hm
  · rw [txAccSpecs_eq_of_accts_eq hAccts]
    exact hB.2.2

theorem nd_core_ne_sys : concreteTypedWorld.progId ≠ systemProgId := by decide

#print axioms ndChain0_inv
#print axioms serializeLinkedCoreTx_eq_of_accts_eq
end Percolator.Verify.TypedInsNoDilutionWitnessSetup
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionWitnessSetup."
