import Percolator.Verify.AbstractGenesisReachable
import LeanSVM.Verify.Hygiene

/-!
# Concrete Genesis-to-Resolve Bad-Debt Witness Fixture (Issue #158, kit rebuild for #171)

The concrete `CleanGenesis` chain `wC0` on `concreteTypedWorld`, its key and byte-layout helpers and the
`InitDex` transaction of the closed compiled `Core.dispatch` witness (`AbstractResolveDebtWitness`).
Definitions keep the bodies of the legacy `AbstractResolveDebtWitnessFixture` leaf.
-/

namespace Percolator.Verify.AbstractResolveDebtWitFix

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractGenesisReachable

/-- Oracle authority key (also the authority of the liquidator token account). -/
def wOracle : Pubkey := ⟨1, 0, 0, 0⟩
/-- Market account key. -/
def wMkt : Pubkey := ⟨2, 0, 0, 0⟩
/-- Owner of the winning portfolio. -/
def wOwnerW : Pubkey := ⟨3, 0, 0, 0⟩
/-- Owner of the losing portfolio. -/
def wOwnerL : Pubkey := ⟨4, 0, 0, 0⟩
/-- Insurance depositor. -/
def wInsAuth : Pubkey := ⟨5, 0, 0, 0⟩
/-- Winning portfolio account key. -/
def wPflW : Pubkey := ⟨6, 0, 0, 0⟩
/-- Losing portfolio account key. -/
def wPflL : Pubkey := ⟨7, 0, 0, 0⟩
/-- Token account of the insurance depositor. -/
def wTokIns : Pubkey := ⟨8, 0, 0, 0⟩
/-- Token account of the winner. -/
def wTokW : Pubkey := ⟨9, 0, 0, 0⟩
/-- Token account of the loser. -/
def wTokL : Pubkey := ⟨10, 0, 0, 0⟩
/-- Token account of the liquidator. -/
def wTokLiq : Pubkey := ⟨12, 0, 0, 0⟩
/-- Quote mint key. -/
def wMint : Pubkey := ⟨22, 0, 0, 0⟩
/-- Fee payer of `InitDex` (an on-curve key). -/
def wPayer : Pubkey :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩

/-- Little-endian bytes of a `UInt16`. -/
def encU16 (v : UInt16) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1]

/-- Little-endian bytes of a `UInt64`. -/
def encU64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

/-- The 32 bytes of a `Pubkey`. -/
def encPk (k : Pubkey) : ByteArray :=
  encU64 k.w0 ++ encU64 k.w1 ++ encU64 k.w2 ++ encU64 k.w3

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- Initialized SPL token account data on `wMint` with the given authority and amount. -/
def mkTokData (auth : Pubkey) (amt : UInt64) : ByteArray :=
  encPk wMint ++ encPk auth ++ encU64 amt ++ zeros 36 ++ ByteArray.mk #[1] ++ zeros 56

/-- Initialized SPL mint data with zero decimals. -/
def mkMintData : ByteArray :=
  zeros 45 ++ ByteArray.mk #[1] ++ zeros 36

/-- The eleven genesis accounts. -/
def wC0Accts : List ChainAcct :=
  [ ⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1, zeros Dex.size.toNat, false⟩,
    ⟨concreteTypedWorld.vaultKey, systemProgId, 2_039_280, ByteArray.empty, false⟩,
    ⟨wMint, splTokenProgId, 1, mkMintData, false⟩,
    ⟨wPayer, systemProgId, 3_000_000, ByteArray.empty, false⟩,
    ⟨wMkt, concreteTypedWorld.progId, 1, zeros Market.size.toNat, false⟩,
    ⟨wPflW, concreteTypedWorld.progId, 1, zeros PflOff.size.toNat, false⟩,
    ⟨wPflL, concreteTypedWorld.progId, 1, zeros PflOff.size.toNat, false⟩,
    ⟨wTokIns, splTokenProgId, 1, mkTokData wInsAuth 5000, false⟩,
    ⟨wTokW, splTokenProgId, 1, mkTokData wOwnerW 5000, false⟩,
    ⟨wTokL, splTokenProgId, 1, mkTokData wOwnerL 5000, false⟩,
    ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩ ]

/-- Account lookup of the genesis chain. -/
def wC0Lookup (k : Pubkey) : Option ChainAcct :=
  wC0Accts.find? fun a => a.key == k

/-- The genesis chain. -/
def wC0 : Chain where
  slot := 1
  accts := wC0Lookup
  keysConsistent := by
    intro k a h
    unfold wC0Lookup at h
    exact eq_of_beq (List.find?_some (p := fun x : ChainAcct => x.key == k) h)

/-- The world of the witness. -/
abbrev wW : TypedWorld := concreteTypedWorld
/-- Its program id. -/
abbrev wPid : Pubkey := wW.progId
/-- Its dex key. -/
abbrev wDex : Pubkey := wW.dexKey
/-- Its vault PDA. -/
abbrev wVlt : Pubkey := wW.vaultKey
/-- The all-zero portfolio header. -/
abbrev zeroPflHdr : PortfolioHeader := PortfolioHeader.readBytes ByteArray.empty

/-- Account metas of `InitDex`. -/
def initMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wPayer, true⟩, ⟨wMint, false⟩,
   ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨systemProgId, false⟩]

/-- Instruction data of `InitDex` (bump 255, vault rent). -/
def initIx : ByteArray :=
  ByteArray.mk #[0, 255, 0, 0] ++ encU64 2_039_280

/-- Every account of `wC0` is one of the eleven listed ones. -/
theorem wC0_mem {k : Pubkey} {a : ChainAcct} (h : wC0.accts k = some a) : a ∈ wC0Accts :=
  List.mem_of_find?_eq_some (p := fun x : ChainAcct => x.key == k) h

/-- No genesis account owned by the program carries a nonzero magic. -/
theorem wC0_noMagic : ∀ a ∈ wC0Accts, a.owner = wPid → byteArrayReadU32 a.data 0 = 0 := by
  decide +kernel

/-- Lookup miss at the head of an account list. -/
theorem find_skip {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey} (h : (a.key == k) = false) :
    (a :: xs).find? (fun x => x.key == k) = xs.find? (fun x => x.key == k) := by
  simp only [List.find?, h]

/-- Lookup hit at the head of an account list. -/
theorem find_hit {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey} (h : (a.key == k) = true) :
    (a :: xs).find? (fun x => x.key == k) = some a := by
  simp only [List.find?, h]

/-- The genesis mint account. -/
theorem wC0_acct_mint : wC0.accts wMint = some ⟨wMint, splTokenProgId, 1, mkMintData, false⟩ := by
  change wC0Accts.find? (fun x => x.key == wMint) = _
  dsimp only [wC0Accts]
  iterate 2 rw [find_skip (by decide)]
  exact find_hit (by decide)

/-- The genesis liquidator token account. -/
theorem wC0_acct_tokLiq : wC0.accts wTokLiq = some ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩ := by
  change wC0Accts.find? (fun x => x.key == wTokLiq) = _
  dsimp only [wC0Accts]
  iterate 10 rw [find_skip (by decide)]
  exact find_hit (by decide)

/-- The first bump tried by `tryFindPda` wins when its digest is off-curve. -/
theorem tryFindPda_at255 (seeds progId digest : List UInt8)
    (hHash : Sha256.hash (seeds ++ [255] ++ progId ++ pdaMarkerBytes) = digest)
    (hOff : LeanSVM.Ed25519.isOffCurveBytes digest = true) :
    tryFindPda seeds progId = some (digest, 255) := by
  unfold tryFindPda tryFindPdaLoop
  have hB : UInt8.ofNat (254 + 1) = (255 : UInt8) := rfl
  simp only [hB, hHash, hOff, ↓reduceIte]

/-- `wC0` is a clean genesis: zeroed dex, system-owned empty vault PDA at bump 255, initialized mint,
    funded payer, and neither a market nor a portfolio. -/
theorem wC0_cleanGenesis : CleanGenesis concreteTypedWorld wC0 wMint wPayer where
  dex := ⟨⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1, zeros Dex.size.toNat, false⟩, by
    change wC0Accts.find? (fun x => x.key == concreteTypedWorld.dexKey) = _
    dsimp only [wC0Accts]
    exact find_hit (by decide), rfl, rfl⟩
  vault := by
    have hV : wC0.accts concreteTypedWorld.vaultKey =
        some ⟨concreteTypedWorld.vaultKey, systemProgId, 2_039_280, ByteArray.empty, false⟩ := by
      change wC0Accts.find? (fun x => x.key == concreteTypedWorld.vaultKey) = _
      dsimp only [wC0Accts]
      rw [find_skip (by decide), find_hit (by decide)]
    rw [Chain.acctOrEmpty, hV]
    exact ⟨rfl, rfl⟩
  vaultAddress := tryFindPda_at255 _ _ _
    (by
      have hB : concreteTypedWorld.vaultBump = 255 := rfl
      simpa only [pdaDerive, pda3SeedsBytes, List.append_assoc, hB] using concreteTypedWorld.hVaultDerived)
    concreteTypedWorld.hVaultOff
  mint := ⟨_, wC0_acct_mint, rfl, by decide +kernel, by decide +kernel⟩
  payerFunds := by
    have hP : wC0.accts wPayer = some ⟨wPayer, systemProgId, 3_000_000, ByteArray.empty, false⟩ := by
      change wC0Accts.find? (fun x => x.key == wPayer) = _
      dsimp only [wC0Accts]
      iterate 3 rw [find_skip (by decide)]
      exact find_hit (by decide)
    rw [Chain.acctOrEmpty, hP]
    decide
  noMarket := fun _ a h hM => (by decide : (0 : UInt32) ≠ MAGIC_MARKET)
    ((wC0_noMagic a (wC0_mem h) hM.1).symm.trans hM.2.2)
  noPortfolio := fun _ a h hP => (by decide : (0 : UInt32) ≠ MAGIC_PORTFOLIO)
    ((wC0_noMagic a (wC0_mem h) hP.1).symm.trans hP.2.2)

end Percolator.Verify.AbstractResolveDebtWitFix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitFix."
