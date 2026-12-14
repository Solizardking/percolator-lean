import Percolator.Verify.TypedAuthenticModuleLinkedBundle

/-!
Reusable slot-readback and unaffected-pool preservation helpers on `serializeLinkedCoreTx`,
shared by both Deposit and Withdraw committed-mode proofs.
-/
namespace Percolator.Verify.TypedAuthenticModuleSlotRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedMidInv Percolator.Verify.TypedAuthenticModulePoolHelpers
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.TypedInsuranceSpecs

theorem linked_slot_readU8 {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {k : Nat} {acct : ChainAcct}
    {off : UInt64} (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false)
    (hAcc : c.accts (metas[k]'hk).key = some acct) (hOff : off.toNat < acct.data.size) :
    (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayRead acct.data off.toNat := by
  have hIk := serializeTx_slot_info c metas sg ix modId bounds hk hNd
  have hOr : c.acctOrEmpty (metas[k]'hk).key = acct := acctOrEmpty_eq_of_lookup hAcc
  have hB := hIk.2.2.2.2.2.2.2.2.2 off.toNat (hOr.symm ▸ hOff)
  rw [hOr] at hB
  have hOf : UInt64.ofNat off.toNat = off := UInt64.ofNat_toNat
  rw [hOf] at hB
  exact hB

theorem linked_slot_readU64 {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {k : Nat} {acct : ChainAcct}
    {off : UInt64} (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false)
    (hAcc : c.accts (metas[k]'hk).key = some acct) (hOff : off.toNat + 8 ≤ acct.data.size) :
    (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadU64 acct.data off.toNat := by
  have hIk := serializeTx_slot_info c metas sg ix modId bounds hk hNd
  have hOr : c.acctOrEmpty (metas[k]'hk).key = acct := acctOrEmpty_eq_of_lookup hAcc
  have hLt : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + 88 + acct.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hOr ▸ hIk.2.1
  have hB (j : Nat) (hj : j < 8) :
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + UInt64.ofNat j) =
        byteArrayRead acct.data (off.toNat + j) := by
    have h1 := hIk.2.2.2.2.2.2.2.2.2 (off.toNat + j) (hOr.symm ▸ by omega)
    rw [hOr] at h1
    have hPtr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) +
        UInt64.ofNat (off.toNat + j) =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + UInt64.ofNat j := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hJ : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hPtr] at h1
    exact h1
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h0 := hB 0 (by decide)
  have h1 := hB 1 (by decide)
  have h2 := hB 2 (by decide)
  have h3 := hB 3 (by decide)
  have h4 := hB 4 (by decide)
  have h5 := hB 5 (by decide)
  have h6 := hB 6 (by decide)
  have h7 := hB 7 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at h0
  rw [show (UInt64.ofNat 1) = 1 from rfl] at h1
  rw [show (UInt64.ofNat 2) = 2 from rfl] at h2
  rw [show (UInt64.ofNat 3) = 3 from rfl] at h3
  rw [show (UInt64.ofNat 4) = 4 from rfl] at h4
  rw [show (UInt64.ofNat 5) = 5 from rfl] at h5
  rw [show (UInt64.ofNat 6) = 6 from rfl] at h6
  rw [show (UInt64.ofNat 7) = 7 from rfl] at h7
  have h41 : off.toNat + 4 + 1 = off.toNat + 5 := by omega
  have h42 : off.toNat + 4 + 2 = off.toNat + 6 := by omega
  have h43 : off.toNat + 4 + 3 = off.toNat + 7 := by omega
  have hp5 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 4 + 1 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 5 := by
    rw [u64_add_assoc]
    rfl
  have hp6 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 4 + 2 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 6 := by
    rw [u64_add_assoc]
    rfl
  have hp7 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 4 + 3 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + 7 := by
    rw [u64_add_assoc]
    rfl
  rw [h41, h42, h43, hp5, hp6, hp7, h0, h1, h2, h3, h4, h5, h6, h7]

theorem linked_slot_readPubkey {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {k : Nat} {acct : ChainAcct}
    {off : UInt64} (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false)
    (hAcc : c.accts (metas[k]'hk).key = some acct) (hOff : off.toNat + 32 ≤ acct.data.size) :
    readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadPubkey acct.data off.toNat := by
  have hIk := serializeTx_slot_info c metas sg ix modId bounds hk hNd
  have hOr : c.acctOrEmpty (metas[k]'hk).key = acct := acctOrEmpty_eq_of_lookup hAcc
  have hLt : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + 88 + acct.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hOr ▸ hIk.2.1
  have hW (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off + d) =
        byteArrayReadU64 acct.data (off.toNat + d.toNat) := by
    have hD : (off + d).toNat = off.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    rw [u64_add_assoc, linked_slot_readU64 bounds hk hNd hAcc (by omega), hD]
  have h0 : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadU64 acct.data off.toNat := linked_slot_readU64 bounds hk hNd hAcc (by omega)
  unfold readPubkey byteArrayReadPubkey
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  rfl

theorem linked_slot_header {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {k : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false) :
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
    readPubkey s (AccountView.keyPtr p) = (metas[k]'hk).key ∧
    readPubkey s (AccountView.ownerPtr p) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
    s.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size ∧
    (s.readU8 (p + ABI.accIsSignerOffset) ≠ 0 → (metas[k]'hk).key ∈ sg) ∧
    (s.readU8 (p + ABI.accIsWritableOffset) ≠ 0 → metaIsWritable metas (metas[k]'hk).key = true) := by
  have hIk := serializeTx_slot_info c metas sg ix modId bounds hk hNd
  have hMem : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem =
      (serializeTx c metas sg ix modId).mem := rfl
  have hPk (q : Ptr) : readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q =
      readPubkey (serializeTx c metas sg ix modId) q := by
    unfold readPubkey SvmState.readU64 SvmState.readU32
    rw [hMem]
  have h64 (q : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64 q =
      (serializeTx c metas sg ix modId).readU64 q := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hMem]
  have h8 (q : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU8 q =
      (serializeTx c metas sg ix modId).mem q := by
    unfold SvmState.readU8
    rw [hMem]
  refine ⟨(hPk _).trans hIk.2.2.2.1, (hPk _).trans hIk.2.2.2.2.1,
    (h64 _).trans hIk.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro h
    rw [h8] at h
    exact hIk.2.2.2.2.2.2.2.1.mp h
  · intro h
    rw [h8] at h
    exact hIk.2.2.2.2.2.2.2.2.1.mp h

theorem linked_progId_eq {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) :
    readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = modId := by
  have hMem : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem =
      (serializeTx c metas sg ix modId).mem := rfl
  have hPk : readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) =
      readPubkey (serializeTx c metas sg ix modId)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) := by
    unfold readPubkey SvmState.readU64 SvmState.readU32
    rw [hMem]
  exact hPk.trans (serializeTx_progId_eq c metas sg ix modId bounds)

theorem other_pool_preserved_of_cpi {w : TypedWorld} {t : Tracking w} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {cpiStart : SvmState} {poolKey otherKey : Pubkey} {otherKind : UInt8}
    {m1 m2 : ChainAcct} {sh : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hInv : w.Inv c) (env : ModuleEnv w t)
    (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hRecSz : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = InsRecOff.size.toNat)
    (hK3 : (metas[3]'(by omega)).key = w.dexKey)
    (hK4 : (metas[4]'(by omega)).key = t.key)
    (hOwn5 : (c.acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId)
    (hK7 : (metas[7]'(by omega)).key = w.vaultKey)
    (hOth : ∀ key, key ≠ (metas[3]'(by omega)).key → key ≠ (metas[4]'(by omega)).key →
      key ≠ (metas[5]'(by omega)).key → key ≠ (metas[7]'(by omega)).key →
      c'.accts key = (commitTx c metas sg cpiStart).accts key)
    (hPb : PoolBound t c otherKey otherKind m1 sh) (hNe0 : otherKey ≠ poolKey)
    (hMktPre : c.accts t.key = some m1) (hLive1 : isLiveMktAcct w.progId m1)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' otherKey otherKind m2 sh := by
  obtain ⟨dA, vA, hdA, hIsDex, _, _, hvA, hIsV, _, _, _, _, _, _⟩ := hInv
  have ⟨pOth, hpOth, hOwnOth, hSzOth, _, _, _, _, _⟩ := hPb
  have hNeK0 : otherKey ≠ (metas[0]'(by omega)).key := hK0.symm ▸ hNe0
  have hNeK1 : otherKey ≠ (metas[1]'(by omega)).key := by
    intro hEq
    rw [← hEq, acctOrEmpty_eq_of_lookup hpOth] at hRecSz
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    have h136 : InsRecOff.size.toNat = 136 := rfl
    omega
  have hNeK3 : otherKey ≠ (metas[3]'(by omega)).key := by
    intro hEq
    rw [hK3] at hEq
    subst hEq
    have := Option.some.inj (hpOth.symm.trans hdA)
    exact env.modNeCore (hOwnOth.symm.trans ((congrArg ChainAcct.owner this).trans hIsDex.1))
  have hNeK4 : otherKey ≠ (metas[4]'(by omega)).key := by
    intro hEq
    rw [hK4] at hEq
    subst hEq
    have := Option.some.inj (hpOth.symm.trans hMktPre)
    exact env.modNeCore (hOwnOth.symm.trans ((congrArg ChainAcct.owner this).trans hLive1.1))
  have hNeK5 : otherKey ≠ (metas[5]'(by omega)).key := by
    intro hEq
    rw [← hEq, acctOrEmpty_eq_of_lookup hpOth] at hOwn5
    exact env.modNeSpl (hOwnOth.symm.trans hOwn5)
  have hNeK7 : otherKey ≠ (metas[7]'(by omega)).key := by
    intro hEq
    rw [hK7] at hEq
    subst hEq
    have := Option.some.inj (hpOth.symm.trans hvA)
    exact env.modNeSpl (hOwnOth.symm.trans ((congrArg ChainAcct.owner this).trans hIsV.1))
  refine unaffected_pool_bound hPb (fun p hp => ?_) hMktId
  obtain ⟨p', hp', hO', hD', _⟩ := (cMid_accts_other bounds hLen hNd hFr hNeK0 hNeK1).1 p hp
  exact ⟨p', (hOth otherKey hNeK3 hNeK4 hNeK5 hNeK7).trans hp', hO', hD'⟩

#print axioms linked_slot_readU8
#print axioms linked_slot_readU64
#print axioms linked_slot_readPubkey
#print axioms linked_slot_header
#print axioms linked_progId_eq
#print axioms other_pool_preserved_of_cpi
end Percolator.Verify.TypedAuthenticModuleSlotRead
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleSlotRead."
