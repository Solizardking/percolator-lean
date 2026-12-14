import Percolator.Verify.TypedVaultQueueNiTrace
import Percolator.Core.Dispatch
import LeanSVM.Verify.Hygiene

/-! # Concrete Vault Fixture and O(1) Serialized-Memory Readback Helpers -/

namespace Percolator.Verify.TypedVaultQueueNiFixture

open LeanSVM LeanSVM.Verify Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiTrace

def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def wKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
def wAcct (key owner : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, 10000000, data, false⟩

def vVaultProg : Pubkey := wKey 404
def vPercProg : Pubkey := wKey 409
def vVaultKey : Pubkey := wKey 401
def vCancelRec : Pubkey := wKey 402
def vOtherOwn : Pubkey := wKey 403
def vPflKey : Pubkey := wKey 405
def vProtRec : Pubkey := wKey 406
def vProtOwn : Pubkey := wKey 407
def vWdRec : Pubkey := wKey 408
def vWdOwn : Pubkey := wKey 410
def vDexKey : Pubkey := wKey 411
def vVaultAuth : Pubkey := wKey 412
def vMintKey : Pubkey := wKey 413
def vDexVaultKey : Pubkey := wKey 414
def vDepTokKey : Pubkey := wKey 415
def vDestTokKey : Pubkey := wKey 416

def vVaultData : ByteArray :=
  wWord MAGIC_PVAULT.toUInt64 ++ wPub vPercProg ++ wPub vDexKey ++ wPub vPflKey ++
    wZeros 48 ++ wWord 1502 ++ wZeros 104 ++ wWord 10 ++ wZeros 24 ++ wWord 502

def vPflData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wZeros 16 ++ wPub vDexKey ++ wPub vVaultAuth ++
    wWord 1000 ++ wZeros 880

def vDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((2 : UInt64) <<< 32) ||| ((6 : UInt64) <<< 48)) ++
    wPub vMintKey ++ wPub vDexVaultKey ++ wZeros 16 ++ wWord 1000 ++ wWord 1000 ++ wZeros 32

def vMintData : ByteArray :=
  wZeros 44 ++ ByteArray.mk #[6, 1] ++ wZeros 36

def vTokData (owner : Pubkey) (amt : UInt64) : ByteArray :=
  wPub vMintKey ++ wPub owner ++ wWord amt ++ wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

def vRecData (owner : Pubkey) (sh pend unlock cap : UInt64) : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub vVaultKey ++ wPub owner ++
    wWord sh ++ wWord 0 ++ wWord pend ++ wWord unlock ++ wWord 0 ++ wWord 0 ++ wWord cap ++ wZeros 24

def vVaultAcct : ChainAcct := wAcct vVaultKey vVaultProg vVaultData
def vPflAcct : ChainAcct := wAcct vPflKey vPercProg vPflData
def vProtAcct : ChainAcct := wAcct vProtRec vVaultProg (vRecData vProtOwn 500 500 10 800)

def vAccts : List ChainAcct :=
  [vVaultAcct, wAcct vCancelRec vVaultProg (vRecData vOtherOwn 1 1 10 1),
    wAcct vOtherOwn vVaultProg .empty, vPflAcct, vProtAcct,
    wAcct vWdRec vVaultProg (vRecData vWdOwn 1 1 10 1),
    wAcct vWdOwn vVaultProg .empty, wAcct vDexKey vPercProg vDexData,
    wAcct vVaultAuth vVaultProg .empty, wAcct vMintKey splTokenProgId vMintData,
    wAcct vDexVaultKey splTokenProgId (vTokData vDexVaultKey 1000),
    wAcct vDepTokKey splTokenProgId (vTokData vOtherOwn 5000),
    wAcct vDestTokKey splTokenProgId (vTokData vWdOwn 0),
    wAcct splTokenProgId vVaultProg .empty, wAcct vPercProg vVaultProg .empty]

def vChain0 : Chain where
  accts := fun k => vAccts.find? (fun a => a.key == k)
  slot := 10
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def vCancelMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨vCancelRec, true⟩, ⟨vOtherOwn, false⟩]
def vCancelIx : ByteArray := ByteArray.mk #[6]
def vChainCancel : Chain :=
  executeChainTxnWithCpi vChain0 vVaultProg PercolatorVault.dispatch vCancelMetas [vOtherOwn]
    vCancelIx defaultCpiHandler

def vWdMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨vWdRec, true⟩, ⟨vWdOwn, true⟩, ⟨vDestTokKey, true⟩,
    ⟨vDexKey, true⟩, ⟨vPflKey, true⟩, ⟨vVaultAuth, false⟩, ⟨vMintKey, false⟩,
    ⟨vDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨vPercProg, false⟩]
def vWdIx : ByteArray := ByteArray.mk #[3] ++ wWord 1
def vWdS0 : SvmState :=
  serializeTxWithCpi vChain0 vWdMetas [vWdOwn] vWdIx vVaultProg rejectCpiHandler
def vChainWd : Chain :=
  executeChainTxnWithCpi vChain0 vVaultProg PercolatorVault.dispatch vWdMetas [vWdOwn]
    vWdIx rejectCpiHandler

def vDepMetas : List TxAccMeta :=
  [⟨vVaultKey, true⟩, ⟨vCancelRec, true⟩, ⟨vOtherOwn, false⟩, ⟨vDepTokKey, true⟩,
    ⟨vDexKey, true⟩, ⟨vPflKey, true⟩, ⟨vMintKey, false⟩, ⟨vDexVaultKey, true⟩,
    ⟨splTokenProgId, false⟩, ⟨vPercProg, false⟩]
def vDepIx : ByteArray := ByteArray.mk #[2] ++ wWord 1000
def vDepCpi : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler vPercProg Core.dispatch defaultCpiHandler
def vDepS0 : SvmState :=
  serializeTxWithLinkedCpi vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg vDepCpi
    [pubkeyToBytes vPercProg]
def vChainDep : Chain :=
  executeChainTxnWithLinkedCpi vChain0 vVaultProg PercolatorVault.dispatch vDepMetas [vOtherOwn]
    vDepIx vDepCpi [pubkeyToBytes vPercProg]

theorem vLookupVault : vChain0.accts vVaultKey = some vVaultAcct := by
  change vAccts.find? (fun a => a.key == vVaultKey) = some vVaultAcct
  unfold vAccts
  apply List.find?_cons_of_pos
  decide +kernel

theorem vLookupPfl : vChain0.accts vPflKey = some vPflAcct := by
  change vAccts.find? (fun a => a.key == vPflKey) = some vPflAcct
  unfold vAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem vLookupProt : vChain0.accts vProtRec = some vProtAcct := by
  change vAccts.find? (fun a => a.key == vProtRec) = some vProtAcct
  unfold vAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem vBoundsCancel : AgaveTxBounds vChain0 vCancelMetas [vOtherOwn] vCancelIx := by
  unfold AgaveTxBounds
  decide +kernel

theorem vBoundsWd : AgaveTxBounds vChain0 vWdMetas [vWdOwn] vWdIx := by
  unfold AgaveTxBounds
  decide +kernel

theorem vBoundsDep : AgaveTxBounds vChain0 vDepMetas [vOtherOwn] vDepIx := by
  unfold AgaveTxBounds
  decide +kernel

theorem vLive0 : VaultLive vVaultProg vPercProg vVaultKey vPflKey vChain0 :=
  ⟨⟨vVaultAcct, vLookupVault, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨vPflAcct, vLookupPfl, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem vProt0 :
    ProtectedVaultReceipt vChain0 vVaultProg vVaultKey vProtRec vProtOwn 500 500 10 800 0 :=
  ⟨vProtAcct, vLookupProt, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem tx_data_u8 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(by rw [txAccSpecs_length]
                                           exact hk)).isDup = false)
    {off : Nat} (hOff : off < (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data off := by
  change s.mem _ = _
  rw [hMem]
  exact serializeTx_data_byte c metas sg ix pid hB.2.1 hB.2.2 hk hNd hOff

theorem tx_data_u32 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(by rw [txAccSpecs_length]
                                           exact hk)).isDup = false)
    {off : Nat} (hOff : off + 4 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayReadU32 (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hb (j : Nat) (hj : j < 4) :
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) +
        UInt64.ofNat off + UInt64.ofNat j) =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data (off + j) := by
    rw [u64_add_assoc, ← UInt64.ofNat_add]
    exact tx_data_u8 hMem hB hk hNd (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  have h0 : s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data off := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using hb 0 (by decide)
  have h1 : s.mem (_ + 1) = _ := hb 1 (by decide)
  have h2 : s.mem (_ + 2) = _ := hb 2 (by decide)
  have h3 : s.mem (_ + 3) = _ := hb 3 (by decide)
  rw [h0, h1, h2, h3]

theorem tx_data_u64 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(by rw [txAccSpecs_length]
                                           exact hk)).isDup = false)
    {off : Nat} (hOff : off + 8 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hlo := tx_data_u32 hMem hB hk hNd (off := off) (by omega)
  have hhi : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) +
      UInt64.ofNat off + 4) = byteArrayReadU32 (c.acctOrEmpty (metas[k]'hk).key).data (off + 4) := by
    rw [u64_add_assoc, show UInt64.ofNat off + (4 : UInt64) = UInt64.ofNat (off + 4) from by
      change UInt64.ofNat off + UInt64.ofNat 4 = _
      rw [← UInt64.ofNat_add]]
    exact tx_data_u32 hMem hB hk hNd (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  rw [hlo, hhi]

theorem tx_data_pubkey {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(by rw [txAccSpecs_length]
                                           exact hk)).isDup = false)
    {off : Nat} (hOff : off + 32 ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (metas[k]'hk).key).data off := by
  have hw (j : Nat) (hj : j + 8 ≤ 32) :
      s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) +
        UInt64.ofNat off + UInt64.ofNat j) =
      byteArrayReadU64 (c.acctOrEmpty (metas[k]'hk).key).data (off + j) := by
    rw [u64_add_assoc, ← UInt64.ofNat_add]
    exact tx_data_u64 hMem hB hk hNd (by omega)
  unfold readPubkey byteArrayReadPubkey
  have h0 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[k]'hk).key).data off := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using hw 0 (by decide)
  have h8 : s.readU64 (_ + 8) = _ := hw 8 (by decide)
  have h16 : s.readU64 (_ + 16) = _ := hw 16 (by decide)
  have h24 : s.readU64 (_ + 24) = _ := hw 24 (by decide)
  rw [h0, h8, h16, h24]

theorem tx_ix_u8 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {off : Nat} (hOff : off < ix.size) :
    s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off := by
  change s.mem _ = _
  rw [hMem]
  exact serializeTx_ix_byte c metas sg ix pid hB.2.2 hOff

theorem tx_ix_u32 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {off : Nat} (hOff : off + 4 ≤ ix.size) :
    s.readU32 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU32 ix off := by
  have hb (j : Nat) (hj : j < 4) :
      s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 +
        UInt64.ofNat off + UInt64.ofNat j) = byteArrayRead ix (off + j) := by
    rw [u64_add_assoc, ← UInt64.ofNat_add]
    exact tx_ix_u8 hMem hB (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  have h0 : s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using hb 0 (by decide)
  have h1 : s.mem (_ + 1) = _ := hb 1 (by decide)
  have h2 : s.mem (_ + 2) = _ := hb 2 (by decide)
  have h3 : s.mem (_ + 3) = _ := hb 3 (by decide)
  rw [h0, h1, h2, h3]

theorem tx_ix_u64 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (hMem : s.mem = (serializeTx c metas sg ix pid).mem)
    (hB : AgaveTxBounds c metas sg ix) {off : Nat} (hOff : off + 8 ≤ ix.size) :
    s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hlo := tx_ix_u32 hMem hB (off := off) (by omega)
  have hhi : s.readU32 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 +
      UInt64.ofNat off + 4) = byteArrayReadU32 ix (off + 4) := by
    rw [u64_add_assoc, show UInt64.ofNat off + (4 : UInt64) = UInt64.ofNat (off + 4) from by
      change UInt64.ofNat off + UInt64.ofNat 4 = _
      rw [← UInt64.ofNat_add]]
    exact tx_ix_u32 hMem hB (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  rw [hlo, hhi]

end Percolator.Verify.TypedVaultQueueNiFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiFixture."
