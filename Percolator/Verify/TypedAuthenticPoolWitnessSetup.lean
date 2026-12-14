import Percolator.Verify.TypedAuthenticInterleavedPoolHistory

/-!
Concrete deployment setup for the non-vacuity witness closing Astra 6.3 P2 (#4):
instantiates `witTracking : Tracking concreteTypedWorld` and
`witEnv : ModuleEnv concreteTypedWorld witTracking` with distinct off-curve PDAs
`witInsPool ≠ witBufPool ≠ concreteTypedWorld.vaultKey`, plus the funded initial chain
`witChain0` at the exact boundary `dex.vaultBalance = 4000 = vault.splAmount`.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessSetup

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticInterleavedPoolHistory

def witModId : Pubkey := ⟨0xA100, 0, 0, 0⟩
def witMktKey : Pubkey := ⟨0xA101, 0, 0, 0⟩
def witRecKey : Pubkey := ⟨0xA102, 0, 0, 0⟩
def witUserKey : Pubkey := ⟨1, 0, 0, 0⟩
def witUserTokKey : Pubkey := ⟨0xA104, 0, 0, 0⟩
def witMintKey : Pubkey := ⟨0xA105, 0, 0, 0⟩
def witInsPool : Pubkey := ⟨2, 0, 0, 0⟩
def witBufPool : Pubkey := ⟨7, 0, 0, 0⟩

def witTracking : Tracking concreteTypedWorld where
  key := witMktKey
  marketId := 1
  insPool := witInsPool
  bufPool := witBufPool
  moduleId := witModId
  cap := 5000
  insNonzero := by decide
  bufNonzero := by decide
  distinct := by decide

theorem witInsPool_offCurve : concreteTypedWorld.isOffCurve witInsPool := by
  unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
  decide +kernel

theorem witBufPool_offCurve : concreteTypedWorld.isOffCurve witBufPool := by
  unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
  decide +kernel

theorem witUserKey_onCurve : ¬ concreteTypedWorld.isOffCurve witUserKey := by
  unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
  decide +kernel

theorem witEnv : ModuleEnv concreteTypedWorld witTracking where
  modNeCore := by decide
  modNeSpl := by decide
  modNe22 := by decide
  modNeSys := by decide
  insOffCurve := witInsPool_offCurve
  insInbound := show witInsPool ≠ concreteTypedWorld.vaultKey by decide
  insNeVault := by decide
  bufOffCurve := witBufPool_offCurve
  bufInbound := show witBufPool ≠ concreteTypedWorld.vaultKey by decide
  bufNeVault := by decide
  dexSeedScope := fun bump => ⟨bump, rfl⟩

def u64B (v : UInt64) (i : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * i)).toUInt8

def pkB (pk : Pubkey) (i : Nat) : UInt8 :=
  if i < 8 then u64B pk.w0 i else if i < 16 then u64B pk.w1 (i - 8)
  else if i < 24 then u64B pk.w2 (i - 16) else u64B pk.w3 (i - 24)

def mkBytes (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n) fun j => f j.val)

theorem mkBytes_size (n : Nat) (f : Nat → UInt8) : (mkBytes n f).size = n := by
  simp only [mkBytes, ByteArray.size, Array.size_ofFn]

theorem byteArrayRead_mkBytes (n : Nat) (f : Nat → UInt8) (i : Nat) :
    byteArrayRead (mkBytes n f) i = if i < n then f i else 0 := by
  unfold byteArrayRead mkBytes
  split
  · next h =>
    have hLt : i < n := by simpa only [ByteArray.size, Array.size_ofFn] using h
    simp only [hLt, ↓reduceIte]
    change (Array.ofFn (n := n) fun j => f j.val)[i] = f i
    exact Array.getElem_ofFn (f := fun j : Fin n => f j.val) (i := i) (by
      simp only [Array.size_ofFn]
      exact hLt)
  · next h =>
    have hGe : ¬ i < n := by simpa only [ByteArray.size, Array.size_ofFn] using h
    simp only [hGe, ↓reduceIte]

def fnReadU16 (n : Nat) (f : Nat → UInt8) (off : Nat) : UInt16 :=
  let b (k : Nat) := if off + k < n then f (off + k) else 0
  (b 0).toUInt16 ||| ((b 1).toUInt16 <<< 8)

def fnReadU32 (n : Nat) (f : Nat → UInt8) (off : Nat) : UInt32 :=
  let b (k : Nat) := if off + k < n then f (off + k) else 0
  (b 0).toUInt32 ||| ((b 1).toUInt32 <<< 8) ||| ((b 2).toUInt32 <<< 16) ||| ((b 3).toUInt32 <<< 24)

def fnReadU64 (n : Nat) (f : Nat → UInt8) (off : Nat) : UInt64 :=
  (fnReadU32 n f off).toUInt64 ||| ((fnReadU32 n f (off + 4)).toUInt64 <<< 32)

def fnReadPk (n : Nat) (f : Nat → UInt8) (off : Nat) : Pubkey :=
  ⟨fnReadU64 n f off, fnReadU64 n f (off + 8), fnReadU64 n f (off + 16), fnReadU64 n f (off + 24)⟩

theorem byteArrayReadU16_mkBytes (n : Nat) (f : Nat → UInt8) (off : Nat) :
    byteArrayReadU16 (mkBytes n f) off = fnReadU16 n f off := by
  simp only [byteArrayReadU16, fnReadU16, byteArrayRead_mkBytes, Nat.add_zero]

theorem byteArrayReadU32_mkBytes (n : Nat) (f : Nat → UInt8) (off : Nat) :
    byteArrayReadU32 (mkBytes n f) off = fnReadU32 n f off := by
  simp only [byteArrayReadU32, fnReadU32, byteArrayRead_mkBytes, Nat.add_zero]

theorem byteArrayReadU64_mkBytes (n : Nat) (f : Nat → UInt8) (off : Nat) :
    byteArrayReadU64 (mkBytes n f) off = fnReadU64 n f off := by
  simp only [byteArrayReadU64, fnReadU64, byteArrayReadU32_mkBytes]

theorem byteArrayReadPubkey_mkBytes (n : Nat) (f : Nat → UInt8) (off : Nat) :
    byteArrayReadPubkey (mkBytes n f) off = fnReadPk n f off := by
  simp only [byteArrayReadPubkey, fnReadPk, byteArrayReadU64_mkBytes]

def witDexFn (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_DEX.toUInt64 n
  else if n == 4 then 2 else if n == 5 then 255 else if n == 6 then 6
  else if 8 ≤ n ∧ n < 40 then pkB witMintKey (n - 8)
  else if 40 ≤ n ∧ n < 72 then pkB concreteTypedWorld.vaultKey (n - 40)
  else if 72 ≤ n ∧ n < 80 then u64B 2 (n - 72)
  else if 88 ≤ n ∧ n < 96 then u64B 4000 (n - 88)
  else if 96 ≤ n ∧ n < 104 then u64B 3000 (n - 96)
  else if 104 ≤ n ∧ n < 112 then u64B 500 (n - 104)
  else if 128 ≤ n ∧ n < 136 then u64B 500 (n - 128) else 0

def witMktFn (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_MARKET.toUInt64 n
  else if n == 4 then STATUS_ACTIVE
  else if 6 ≤ n ∧ n < 8 then u64B 5000 (n - 6)
  else if 8 ≤ n ∧ n < 16 then u64B 1 (n - 8)
  else if 16 ≤ n ∧ n < 48 then pkB concreteTypedWorld.dexKey (n - 16)
  else if 184 ≤ n ∧ n < 192 then u64B 500 (n - 184)
  else if 368 ≤ n ∧ n < 400 then pkB witInsPool (n - 368)
  else if 400 ≤ n ∧ n < 408 then u64B 500 (n - 400)
  else if 408 ≤ n ∧ n < 440 then pkB witBufPool (n - 408) else 0

def witPoolFn (kind : UInt8) (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_INS_POOL.toUInt64 n
  else if n == 4 then 255 else if n == 5 then kind
  else if 16 ≤ n ∧ n < 24 then u64B 500 (n - 16)
  else if 24 ≤ n ∧ n < 56 then pkB concreteTypedWorld.progId (n - 24)
  else if 56 ≤ n ∧ n < 88 then pkB concreteTypedWorld.dexKey (n - 56)
  else if 88 ≤ n ∧ n < 120 then pkB witMktKey (n - 88)
  else if 120 ≤ n ∧ n < 152 then pkB witMintKey (n - 120)
  else if 160 ≤ n ∧ n < 168 then u64B 1 (n - 160) else 0

def witRecFn (n : Nat) : UInt8 :=
  if n < 4 then u64B MAGIC_INS_RECPT.toUInt64 n
  else if 16 ≤ n ∧ n < 48 then pkB witInsPool (n - 16)
  else if 48 ≤ n ∧ n < 80 then pkB witUserKey (n - 48) else 0

def witTokFn (owner : Pubkey) (amt : UInt64) (n : Nat) : UInt8 :=
  if n < 32 then pkB witMintKey n else if n < 64 then pkB owner (n - 32)
  else if n < 72 then u64B amt (n - 64) else if n == 108 then 1 else 0

def witMintFn (n : Nat) : UInt8 := if n == 44 then 6 else if n == 45 then 1 else 0

def witDexAcct : ChainAcct :=
  ⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1000, mkBytes 136 witDexFn, false⟩
def witMktAcct : ChainAcct :=
  ⟨witMktKey, concreteTypedWorld.progId, 1000, mkBytes 464 witMktFn, false⟩
def witVaultAcct : ChainAcct :=
  ⟨concreteTypedWorld.vaultKey, splTokenProgId, 1000,
   mkBytes 165 (witTokFn concreteTypedWorld.vaultKey 4000), false⟩
def witInsPoolAcct : ChainAcct := ⟨witInsPool, witModId, 1000, mkBytes 168 (witPoolFn 0), false⟩
def witBufPoolAcct : ChainAcct := ⟨witBufPool, witModId, 1000, mkBytes 168 (witPoolFn 1), false⟩
def witRecAcct : ChainAcct := ⟨witRecKey, witModId, 1000, mkBytes 136 witRecFn, false⟩
def witUserAcct : ChainAcct := ⟨witUserKey, systemProgId, 1000, ByteArray.empty, false⟩
def witUserTokAcct : ChainAcct :=
  ⟨witUserTokKey, splTokenProgId, 1000, mkBytes 165 (witTokFn witUserKey 1000), false⟩
def witMintAcct : ChainAcct := ⟨witMintKey, splTokenProgId, 1000, mkBytes 82 witMintFn, false⟩
def witTokProgAcct : ChainAcct := ⟨splTokenProgId, systemProgId, 1000, ByteArray.empty, true⟩
def witCoreProgAcct : ChainAcct := ⟨concreteTypedWorld.progId, systemProgId, 1000, ByteArray.empty, true⟩

def witAccts (k : Pubkey) : Option ChainAcct :=
  if k == concreteTypedWorld.dexKey then some witDexAcct
  else if k == witMktKey then some witMktAcct
  else if k == concreteTypedWorld.vaultKey then some witVaultAcct
  else if k == witInsPool then some witInsPoolAcct
  else if k == witBufPool then some witBufPoolAcct
  else if k == witRecKey then some witRecAcct
  else if k == witUserKey then some witUserAcct
  else if k == witUserTokKey then some witUserTokAcct
  else if k == witMintKey then some witMintAcct
  else if k == splTokenProgId then some witTokProgAcct
  else if k == concreteTypedWorld.progId then some witCoreProgAcct
  else none

def witChain0 : AccountDb where
  accts := witAccts
  slot := 10
  keysConsistent := by
    intro k a h
    unfold witAccts at h
    repeat (first | (split at h
                     · cases h
                       exact (beq_iff_eq.mp (by assumption)).symm) | (cases h))

def witMetas : List TxAccMeta :=
  [⟨witInsPool, true⟩, ⟨witRecKey, true⟩, ⟨witUserKey, false⟩,
   ⟨concreteTypedWorld.dexKey, true⟩, ⟨witMktKey, true⟩, ⟨witUserTokKey, true⟩,
   ⟨witMintKey, false⟩, ⟨concreteTypedWorld.vaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]

def witIx : ByteArray := ByteArray.mk #[1, 100, 0, 0, 0, 0, 0, 0, 0]

def witCpi : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler concreteTypedWorld.progId Core.dispatch defaultCpiHandler

def witInitState : SvmState :=
  serializeLinkedCoreTx concreteTypedWorld.progId witChain0 witMetas [witUserKey] witIx witModId witCpi

private def mkS (key owner : Pubkey) (dataLen : UInt64) (isS isW isEx : UInt8) : SerializedAccSpec :=
  { key, owner, lamports := 1000, dataLen, isSigner := isS, isWritable := isW, isExecutable := isEx }

def witSpecs : List SerializedAccSpec :=
  [mkS witInsPool witModId 168 0 1 0, mkS witRecKey witModId 136 0 1 0,
   mkS witUserKey systemProgId 0 1 0 0,
   mkS concreteTypedWorld.dexKey concreteTypedWorld.progId 136 0 1 0,
   mkS witMktKey concreteTypedWorld.progId 464 0 1 0,
   mkS witUserTokKey splTokenProgId 165 0 1 0, mkS witMintKey splTokenProgId 82 0 0 0,
   mkS concreteTypedWorld.vaultKey splTokenProgId 165 0 1 0,
   mkS splTokenProgId systemProgId 0 0 0 1,
   mkS concreteTypedWorld.progId systemProgId 0 0 0 1]

private theorem wit_acctOrEmpty_eq :
    witChain0.acctOrEmpty witInsPool = witInsPoolAcct ∧ witChain0.acctOrEmpty witRecKey = witRecAcct ∧
    witChain0.acctOrEmpty witUserKey = witUserAcct ∧
    witChain0.acctOrEmpty concreteTypedWorld.dexKey = witDexAcct ∧
    witChain0.acctOrEmpty witMktKey = witMktAcct ∧ witChain0.acctOrEmpty witUserTokKey = witUserTokAcct ∧
    witChain0.acctOrEmpty witMintKey = witMintAcct ∧
    witChain0.acctOrEmpty concreteTypedWorld.vaultKey = witVaultAcct ∧
    witChain0.acctOrEmpty splTokenProgId = witTokProgAcct ∧
    witChain0.acctOrEmpty concreteTypedWorld.progId = witCoreProgAcct := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witSpecs_eq : txAccSpecs witChain0 witMetas [witUserKey] = witSpecs := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := wit_acctOrEmpty_eq
  unfold txAccSpecs witMetas
  simp only [txAccSpecsAux, findKeyIdx, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.contains, List.elem_cons, List.elem_nil, metaIsWritable,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  dsimp only [witInsPoolAcct, witRecAcct, witUserAcct, witDexAcct, witMktAcct, witUserTokAcct,
    witMintAcct, witVaultAcct, witTokProgAcct, witCoreProgAcct]
  simp only [mkBytes_size]
  decide

theorem witBounds : AgaveTxBounds witChain0 witMetas [witUserKey] witIx := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := wit_acctOrEmpty_eq
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [witMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    all_goals dsimp only [witInsPoolAcct, witRecAcct, witUserAcct, witDexAcct, witMktAcct,
      witUserTokAcct, witMintAcct, witVaultAcct, witTokProgAcct, witCoreProgAcct]
    all_goals try rw [mkBytes_size]
    all_goals decide
  · rw [witSpecs_eq]
    decide

theorem witAccts_size_mem {k : Pubkey} {a : ChainAcct} (h : witChain0.accts k = some a) :
    a = witMktAcct ∨ (a.data.size ≠ Market.size.toNat ∧ a.data.size ≠ portfolioLayout.totalSize.toNat) := by
  unfold witChain0 witAccts at h
  dsimp only at h
  repeat (first | (split at h
                   · cases h
                     first
                     | exact Or.inl rfl
                     | exact Or.inr ⟨by
                           dsimp only [witDexAcct, witVaultAcct, witInsPoolAcct, witBufPoolAcct,
                             witRecAcct, witUserAcct, witUserTokAcct, witMintAcct, witTokProgAcct,
                             witCoreProgAcct]
                           try rw [mkBytes_size]
                           decide, by
                           dsimp only [witDexAcct, witVaultAcct, witInsPoolAcct, witBufPoolAcct,
                             witRecAcct, witUserAcct, witUserTokAcct, witMintAcct, witTokProgAcct,
                             witCoreProgAcct]
                           try rw [mkBytes_size]
                           decide⟩) | (cases h))

end Percolator.Verify.TypedAuthenticPoolWitnessSetup
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessSetup."
