import Percolator.Verify.TypedBufDelayedExitFixture
import Percolator.Verify.TypedInsDelayedExitTxGeom
import LeanSVM.Verify.Hygiene

/-!
# Shared Buffer Withdraw Slot-Read Helpers (`kind = 1`) (Issue #167)

Defines field-based `BufWdInputs` (working on BOTH flat `bChain1` and post-`commitTx` `s3.chain`)
and algebraic slot-read helpers via `ChainLiveness.serializeTx_slot_*`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWdSlots

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedBufDelayedExitFixture

structure BufWdInputs (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (recKey ownerKey destKey : Pubkey)
    (bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay : UInt64) : Type where
  bounds : AgaveTxBounds c metas sg ix
  metasEq : metas =
    [⟨fBufPool, true⟩, ⟨recKey, true⟩, ⟨ownerKey, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
     ⟨destKey, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
     ⟨fCoreProg, false⟩]
  sgEq : sg = [ownerKey]
  ixEq : ix = ByteArray.mk #[2] ++ wWord burn
  keysNodup : (metas.map TxAccMeta.key).Nodup
  p0 : ChainAcct
  p1 : ChainAcct
  p2 : ChainAcct
  p3 : ChainAcct
  p4 : ChainAcct
  p5 : ChainAcct
  p6 : ChainAcct
  p7 : ChainAcct
  p8 : ChainAcct
  p9 : ChainAcct
  a0 : c.accts fBufPool = some p0
  a1 : c.accts recKey = some p1
  a2 : c.accts ownerKey = some p2
  a3 : c.accts fDexKey = some p3
  a4 : c.accts fMktKey = some p4
  a5 : c.accts destKey = some p5
  a6 : c.accts fMintKey = some p6
  a7 : c.accts fVaultKey = some p7
  a8 : c.accts splTokenProgId = some p8
  a9 : c.accts fCoreProg = some p9
  p0Own : p0.owner = fModProg
  p0Sz : p0.data.size = 168
  p0Mag : byteArrayReadU32 p0.data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  p0Kind : byteArrayRead p0.data InsPoolOff.poolKind.toNat = 1
  p0Bump : byteArrayRead p0.data InsPoolOff.bump.toNat = 254
  p0Cd : byteArrayReadU64 p0.data InsPoolOff.cooldownSlots.toNat = 0
  p0Tot : byteArrayReadU64 p0.data InsPoolOff.totalShares.toNat = totSh
  p0Core : byteArrayReadPubkey p0.data InsPoolOff.percolatorProg.toNat = fCoreProg
  p0Dex : byteArrayReadPubkey p0.data InsPoolOff.dex.toNat = fDexKey
  p0Mkt : byteArrayReadPubkey p0.data InsPoolOff.market.toNat = fMktKey
  p0Mint : byteArrayReadPubkey p0.data InsPoolOff.quoteMint.toNat = fMintKey
  p0Delay : byteArrayReadU64 p0.data InsPoolOff.withdrawDelaySlots.toNat = 2800
  p0MId : byteArrayReadU64 p0.data InsPoolOff.marketId.toNat = 7
  p1Own : p1.owner = fModProg
  p1Sz : p1.data.size = 136
  p1Mag : byteArrayReadU32 p1.data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  p1Pool : byteArrayReadPubkey p1.data InsRecOff.pool.toNat = fBufPool
  p1Owner : byteArrayReadPubkey p1.data InsRecOff.owner.toNat = ownerKey
  p1Sh : byteArrayReadU64 p1.data InsRecOff.shares.toNat = curSh
  p1Pend : byteArrayReadU64 p1.data InsRecOff.pendingWithdrawShares.toNat = pend
  p1Unl : byteArrayReadU64 p1.data InsRecOff.withdrawUnlockSlot.toNat = unl
  p1Cap : byteArrayReadU64 p1.data InsRecOff.exitCapPayout.toNat = xCap
  p2Sz : p2.data.size = 0
  p3Own : p3.owner = fCoreProg
  p3Sz : p3.data.size = 136
  p3Mag : byteArrayReadU32 p3.data DexOff.magic.toNat = MAGIC_DEX
  p3Dec : byteArrayRead p3.data DexOff.decimals.toNat = 6
  p3Mint : byteArrayReadPubkey p3.data DexOff.quoteMint.toNat = fMintKey
  p3Vlt : byteArrayReadPubkey p3.data DexOff.vaultPda.toNat = fVaultKey
  p3VBump : byteArrayRead p3.data DexOff.vaultBump.toNat = 255
  p3Buf : byteArrayReadU64 p3.data DexOff.totalBuffer.toNat = dexBuf
  p3VBal : byteArrayReadU64 p3.data DexOff.vaultBalance.toNat = dexVlt
  p4Own : p4.owner = fCoreProg
  p4Sz : p4.data.size = 464
  p4Mag : byteArrayReadU32 p4.data MktOff.magic.toNat = MAGIC_MARKET
  p4MId : byteArrayReadU64 p4.data MktOff.marketId.toNat = 7
  p4Dex : byteArrayReadPubkey p4.data MktOff.dex.toNat = fDexKey
  p4Buf : byteArrayReadU64 p4.data MktOff.buffer.toNat = bufCash
  p4Auth : byteArrayReadPubkey p4.data MktOff.bufferAuth.toNat = fBufPool
  p5Own : p5.owner = splTokenProgId
  p5Sz : p5.data.size = 165
  p5Mint : byteArrayReadPubkey p5.data 0 = fMintKey
  p5Bal : byteArrayReadU64 p5.data 64 = destBal
  p5Init : byteArrayRead p5.data 108 = 1
  p5NN : byteArrayReadU32 p5.data 109 = 0
  p6Eq : p6 = wAcct fMintKey splTokenProgId fMintData
  p7Own : p7.owner = splTokenProgId
  p7Sz : p7.data.size = 165
  p7Mint : byteArrayReadPubkey p7.data 0 = fMintKey
  p7Auth : byteArrayReadPubkey p7.data 32 = fVaultKey
  p7Bal : byteArrayReadU64 p7.data 64 = vltSplBal
  p7Del : byteArrayReadU32 p7.data 72 = 0
  p7Init : byteArrayRead p7.data 108 = 1
  p7NN : byteArrayReadU32 p7.data 109 = 0
  p8Sz : p8.data.size = 0
  p9Sz : p9.data.size = 0
  burnOk : burn = 100 ∨ burn = 400
  burnPos : 0 < burn
  burnLeCur : burn ≤ curSh
  curLeTot : curSh ≤ totSh
  totPos : 0 < totSh
  pendPos : 0 < pend
  burnLePend : burn ≤ pend
  matured : unl ≤ c.slot
  payEq : pay.toNat = min (burn.toNat * bufCash.toNat / totSh.toNat)
    (burn.toNat * xCap.toNat / pend.toNat)
  payPos : pay > 0
  payLeCash : pay.toNat ≤ bufCash.toNat
  payLeDexBuf : pay.toNat ≤ dexBuf.toNat
  payLeDexVlt : pay.toNat ≤ dexVlt.toNat
  payLeVlt : pay.toNat ≤ vltSplBal.toNat
  destNoWrap : destBal.toNat + pay.toNat < 2 ^ 64

section Helpers
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {recKey ownerKey destKey : Pubkey}
  {bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay : UInt64}

theorem bwd_metasLen (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay) :
    metas.length = 10 := by
  rw [I.metasEq]
  rfl

theorem bwd_nd (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    (k : Nat) (hk : k < 10) :
    ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length, bwd_metasLen I]
      exact hk)).isDup = false :=
  bTxAccSpecs_nd I.keysNodup k (bwd_metasLen I ▸ hk)

theorem bwd_slotKey (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) :
    accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) =
      (metas[j]'(bwd_metasLen I ▸ hj)).key := by
  have h := serializeTx_slot_accKey c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj)
  unfold accKey readPubkey SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_slotOwner (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) :
    accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) =
      (c.acctOrEmpty (metas[j]'(bwd_metasLen I ▸ hj)).key).owner := by
  have h := serializeTx_slot_accOwner c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj)
  unfold accOwner readPubkey SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_slotLen (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) :
    s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'(bwd_metasLen I ▸ hj)).key).data.size := by
  have h := serializeTx_slot_accDataLen c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj)
  unfold SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_rd64 (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) {a : ChainAcct}
    (ha : c.accts (metas[j]'(bwd_metasLen I ▸ hj)).key = some a)
    (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + off) =
      byteArrayReadU64 a.data off.toNat := by
  have h := serializeTx_slot_readU64_at c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj) ha off ho
  unfold SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_rd32 (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) {a : ChainAcct}
    (ha : c.accts (metas[j]'(bwd_metasLen I ▸ hj)).key = some a)
    (off : UInt64) (ho : off.toNat + 4 ≤ a.data.size) :
    s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + off) =
      byteArrayReadU32 a.data off.toNat := by
  have h := serializeTx_slot_readU32_at c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj) ha off ho
  unfold SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_rd8 (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) {a : ChainAcct}
    (ha : c.accts (metas[j]'(bwd_metasLen I ▸ hj)).key = some a)
    (off : UInt64) (ho : off.toNat < a.data.size) :
    s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + off) =
      byteArrayRead a.data off.toNat := by
  have h := serializeTx_slot_readU8_at c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj) ha off ho
  unfold SvmState.readU8 at h
  simpa only [hMem] using h

theorem bwd_rdPk (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) {a : ChainAcct}
    (ha : c.accts (metas[j]'(bwd_metasLen I ▸ hj)).key = some a)
    (off : UInt64) (ho : off.toNat + 32 ≤ a.data.size) :
    readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + off) =
      byteArrayReadPubkey a.data off.toNat := by
  have h := serializeTx_slot_readPubkey_at c metas sg ix fModProg I.bounds (bwd_metasLen I ▸ hj)
    (bwd_nd I j hj) ha off ho
  unfold readPubkey SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_inAcc (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (j : Nat) (hj : j < 10) :
    let v := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j
    inAccMem v 88 ∧
    (AccountView.dataPtr v).toNat + (s.readU64 (v + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (v + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hSz : (c.acctOrEmpty (metas[j]'(bwd_metasLen I ▸ hj)).key).data.size ≤ 10485760 := by
    have hM := I.metasEq
    have h10 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
      omega
    rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hM, List.getElem_cons_zero, bAcctOrEmpty I.a0, I.p0Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a1, I.p1Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a2, I.p2Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a3, I.p3Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a4, I.p4Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a5, I.p5Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a6, I.p6Eq]
      decide +kernel
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a7, I.p7Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a8, I.p8Sz]
      decide
    · simp only [hM, List.getElem_cons_succ, List.getElem_cons_zero, bAcctOrEmpty I.a9, I.p9Sz]
      decide
  have h := slot_inAccMem_and_len (progId := fModProg) I.bounds (bwd_metasLen I ▸ hj) (bwd_nd I j hj)
    hSz
  unfold SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

theorem bwd_disj (I : BufWdInputs c metas sg ix recKey ownerKey destKey
    bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
    let vi := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i
    let vj := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j
    (AccountView.dataPtr vi).toNat + (s.readU64 (vi + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ vj.toNat ∨
    (AccountView.dataPtr vj).toNat + (s.readU64 (vj + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ vi.toNat := by
  have h := slot_disj_10240 (progId := fModProg) I.bounds (bwd_metasLen I ▸ hi) (bwd_metasLen I ▸ hj)
    hne (bwd_nd I i hi) (bwd_nd I j hj)
  unfold SvmState.readU64 SvmState.readU32 at h ⊢
  simpa only [hMem] using h

end Helpers

#print axioms bwd_inAcc
#print axioms bwd_disj

end Percolator.Verify.TypedBufDelayedExitWdSlots

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWdSlots."
