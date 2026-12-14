import Percolator.Verify.TypedResolveDebtTrace
import LeanSVM.Verify.Hygiene

/-!
# Concrete Genesis-to-Resolve Bad-Debt Witness Fixture (Issue #158)

Constructs a concrete `CleanGenesis` chain on `concreteTypedWorld` (real SHA-256 vault PDA
at bump 255, real Ed25519 off-curve checks, real SPL Token CPIs) and the 18-step compiled
`Core.dispatch` plan:
  InitDex → CreateMarket (maxFrontBps = 5000, imBps = 7200, mmBps = 6200, maxMoveBps = 1000)
  → DepositInsurance (1500) → InitPortfolio (W, L) → DepositCollateral (800, 720)
  → Trade Open (qty = POS_SCALE @ 1000) → 6×(tick + UpdateOracle: 1000 → 1771, +771)
  → RefreshLeg W (fronts 750: I = 750, F = 750, totalPosPnl = 21)
  → Liquidate mode=0 L (shortfall = 51 = uncovered debt, repays 720: I = 1470, F = 30, WINDDOWN)
  → ClearDeadLeg W (oi = rawBasis = activeLegs = 0)
  → ResolveMarket Op 16 (writes off F = 30 → 0, resolvedNum = 0, I = 1470).
-/

namespace Percolator.Verify.TypedResolveDebtWitnessFixture

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt Percolator.Verify.TypedResolveDebtBase
open Percolator.Verify.TypedResolveDebtSteps Percolator.Verify.TypedResolveDebtTrace

def wOracle : Pubkey := ⟨1, 0, 0, 0⟩
def wMkt : Pubkey := ⟨2, 0, 0, 0⟩
def wOwnerW : Pubkey := ⟨3, 0, 0, 0⟩
def wOwnerL : Pubkey := ⟨4, 0, 0, 0⟩
def wInsAuth : Pubkey := ⟨5, 0, 0, 0⟩
def wPflW : Pubkey := ⟨6, 0, 0, 0⟩
def wPflL : Pubkey := ⟨7, 0, 0, 0⟩
def wTokIns : Pubkey := ⟨8, 0, 0, 0⟩
def wTokW : Pubkey := ⟨9, 0, 0, 0⟩
def wTokL : Pubkey := ⟨10, 0, 0, 0⟩
def wTokLiq : Pubkey := ⟨12, 0, 0, 0⟩
def wMint : Pubkey := ⟨22, 0, 0, 0⟩
def wPayer : Pubkey :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩

def encU16 (v : UInt16) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1]

def encU64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def encPk (k : Pubkey) : ByteArray :=
  encU64 k.w0 ++ encU64 k.w1 ++ encU64 k.w2 ++ encU64 k.w3

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def mkTokData (auth : Pubkey) (amt : UInt64) : ByteArray :=
  encPk wMint ++ encPk auth ++ encU64 amt ++ zeros 36 ++ ByteArray.mk #[1] ++ zeros 56

def mkMintData : ByteArray :=
  zeros 45 ++ ByteArray.mk #[1] ++ zeros 36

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

def wC0Lookup (k : Pubkey) : Option ChainAcct :=
  wC0Accts.find? fun a => a.key == k

def wC0 : Chain where
  slot := 1
  accts := wC0Lookup
  keysConsistent := by
    intro k a h
    unfold wC0Lookup at h
    exact eq_of_beq (List.find?_some (p := fun x : ChainAcct => x.key == k) h)

private theorem zeros_byte (n i : Nat) : byteArrayRead (zeros n) i = 0 := by
  unfold byteArrayRead zeros
  split
  · rename_i h
    exact Array.getElem_replicate h
  · rfl

private theorem zeros_u32_0 (n : Nat) : byteArrayReadU32 (zeros n) 0 = 0 := by
  unfold byteArrayReadU32
  simp [zeros_byte]

private theorem zeros_not_mkt {k p : Pubkey} {l : UInt64} {n : Nat} {e : Bool} :
    ¬ IsMktAcct concreteTypedWorld.progId ⟨k, p, l, zeros n, e⟩ := by
  intro hM
  have hz : (mktOf ⟨k, p, l, zeros n, e⟩).magic = 0 := zeros_u32_0 n
  exact (by decide : (0 : UInt32) ≠ MAGIC_MARKET) (hz.symm.trans hM.2.2)

private theorem zeros_not_pfl {k p : Pubkey} {l : UInt64} {n : Nat} {e : Bool} :
    ¬ IsPflAcct concreteTypedWorld.progId ⟨k, p, l, zeros n, e⟩ := by
  intro hP
  have hz : (pflOf ⟨k, p, l, zeros n, e⟩).magic = 0 := zeros_u32_0 n
  exact (by decide : (0 : UInt32) ≠ MAGIC_PORTFOLIO) (hz.symm.trans hP.2.2)

private theorem tryFindPda_at255 (seeds progId digest : List UInt8)
    (hHash : Sha256.hash (seeds ++ [255] ++ progId ++ pdaMarkerBytes) = digest)
    (hOff : LeanSVM.Ed25519.isOffCurveBytes digest = true) :
    tryFindPda seeds progId = some (digest, 255) := by
  unfold tryFindPda tryFindPdaLoop
  have hB : UInt8.ofNat (254 + 1) = (255 : UInt8) := rfl
  simp only [hB, hHash, hOff, ↓reduceIte]

private theorem find?_skip {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey}
    (h : (a.key == k) = false) :
    (a :: xs).find? (fun x => x.key == k) = xs.find? (fun x => x.key == k) := by
  simp only [List.find?, h]

private theorem find?_hit {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey}
    (h : (a.key == k) = true) :
    (a :: xs).find? (fun x => x.key == k) = some a := by
  simp only [List.find?, h]

theorem wC0_cleanGenesis : CleanGenesis concreteTypedWorld wC0 wMint wPayer where
  dex := ⟨⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1, zeros Dex.size.toNat, false⟩,
    by
      change wC0Accts.find? (fun x => x.key == concreteTypedWorld.dexKey) = _
      dsimp only [wC0Accts]
      exact find?_hit (by decide), rfl, rfl⟩
  vault := by
    have hV : wC0.accts concreteTypedWorld.vaultKey =
        some ⟨concreteTypedWorld.vaultKey, systemProgId, 2_039_280, ByteArray.empty, false⟩ := by
      change wC0Accts.find? (fun x => x.key == concreteTypedWorld.vaultKey) = _
      dsimp only [wC0Accts]
      rw [find?_skip (by decide), find?_hit (by decide)]
    rw [Chain.acctOrEmpty, hV]
    exact ⟨rfl, rfl⟩
  vaultAddress := tryFindPda_at255 _ _ _
    (by
      have hB : concreteTypedWorld.vaultBump = 255 := rfl
      simpa only [pdaDerive, pda3SeedsBytes, List.append_assoc, hB] using concreteTypedWorld.hVaultDerived)
    concreteTypedWorld.hVaultOff
  mint := by
    have hM : wC0.accts wMint = some ⟨wMint, splTokenProgId, 1, mkMintData, false⟩ := by
      change wC0Accts.find? (fun x => x.key == wMint) = _
      dsimp only [wC0Accts]
      rw [find?_skip (by decide), find?_skip (by decide), find?_hit (by decide)]
    exact ⟨_, hM, rfl, by decide +kernel, by decide +kernel⟩
  payerFunds := by
    have hP : wC0.accts wPayer = some ⟨wPayer, systemProgId, 3_000_000, ByteArray.empty, false⟩ := by
      change wC0Accts.find? (fun x => x.key == wPayer) = _
      dsimp only [wC0Accts]
      rw [find?_skip (by decide), find?_skip (by decide), find?_skip (by decide), find?_hit (by decide)]
    rw [Chain.acctOrEmpty, hP]
    decide
  noMarket := by
    intro k a h hM
    unfold wC0 wC0Lookup at h
    have hm := List.mem_of_find?_eq_some h
    simp only [wC0Accts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zeros_not_mkt hM
    · exact (by decide : systemProgId ≠ concreteTypedWorld.progId) hM.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hM.1
    · exact (by decide : systemProgId ≠ concreteTypedWorld.progId) hM.1
    · exact zeros_not_mkt hM
    · exact zeros_not_mkt hM
    · exact zeros_not_mkt hM
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hM.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hM.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hM.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hM.1
  noPortfolio := by
    intro k a h hP
    unfold wC0 wC0Lookup at h
    have hm := List.mem_of_find?_eq_some h
    simp only [wC0Accts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zeros_not_pfl hP
    · exact (by decide : systemProgId ≠ concreteTypedWorld.progId) hP.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hP.1
    · exact (by decide : systemProgId ≠ concreteTypedWorld.progId) hP.1
    · exact zeros_not_pfl hP
    · exact zeros_not_pfl hP
    · exact zeros_not_pfl hP
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hP.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hP.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hP.1
    · exact (by decide : splTokenProgId ≠ concreteTypedWorld.progId) hP.1

def initMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wPayer, true⟩, ⟨wMint, false⟩,
   ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨systemProgId, false⟩]

def initIx : ByteArray :=
  ByteArray.mk #[0, 255, 0, 0] ++ encU64 2_039_280

def createMktMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wMint, false⟩, ⟨wOracle, false⟩]

def createMktIx : ByteArray :=
  ByteArray.mk #[1] ++ encU64 1000 ++ encU64 7200 ++ encU64 6200 ++ encU64 0 ++ encU64 0 ++
    encU64 1000 ++ encU64 10_000_000 ++ encU64 0 ++ encU64 100 ++ encU64 1 ++ zeros 32 ++
    encU64 0 ++ encU16 5000

def depInsMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wInsAuth, false⟩, ⟨wTokIns, true⟩,
   ⟨wMint, false⟩, ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩]

def depInsIx : ByteArray := ByteArray.mk #[8] ++ encU64 2000

def initPflMetas (pfl owner : Pubkey) : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, false⟩, ⟨pfl, true⟩, ⟨owner, false⟩]

def initPflIx : ByteArray := ByteArray.mk #[5]

def depColMetas (pfl owner tok : Pubkey) : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨tok, true⟩,
   ⟨wMint, false⟩, ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩]

def depColIx (amt : UInt64) : ByteArray := ByteArray.mk #[6] ++ encU64 amt

def tradeMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wPflW, true⟩, ⟨wOwnerW, false⟩,
   ⟨wPflL, true⟩, ⟨wOwnerL, false⟩]

def tradeIx : ByteArray :=
  ByteArray.mk #[11, 0] ++ encU64 POS_SCALE ++ encU64 1000

def oracleMetas : List TxAccMeta :=
  [⟨wMkt, true⟩, ⟨wOracle, false⟩]

def oracleIx (px : UInt64) : ByteArray :=
  ByteArray.mk #[4] ++ encU64 px ++ ByteArray.mk #[0] ++ encU64 0

def refreshWMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wPflW, true⟩]

def refreshWIx : ByteArray := ByteArray.mk #[10, 0]

def liqLMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wPflL, true⟩, ⟨wTokLiq, true⟩,
   ⟨wMint, false⟩, ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩]

def liqLIx : ByteArray := ByteArray.mk #[12, 0] ++ encU64 0

def clearWMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩, ⟨wPflW, true⟩]

def clearWIx : ByteArray := ByteArray.mk #[13]

def resolveMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨wMkt, true⟩]

def resolveIx : ByteArray := ByteArray.mk #[16]

/-- Concrete 19-step plan from post-`InitDex` `c1` to pre-`ResolveMarket` `cN`. -/
inductive PlanStep where
  | tick (slot : UInt64)
  | live (op : LiveOp) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)

def concretePlan : List PlanStep :=
  [ .live .createMarket createMktMetas [] createMktIx,
    .live .depositInsurance depInsMetas [wInsAuth] depInsIx,
    .live .initPortfolio (initPflMetas wPflW wOwnerW) [wOwnerW] initPflIx,
    .live .initPortfolio (initPflMetas wPflL wOwnerL) [wOwnerL] initPflIx,
    .live .depositCollateral (depColMetas wPflW wOwnerW wTokW) [wOwnerW] (depColIx 800),
    .live .depositCollateral (depColMetas wPflL wOwnerL wTokL) [wOwnerL] (depColIx 720),
    .live .trade tradeMetas [wOwnerW, wOwnerL] tradeIx,
    .tick 3, .live .updateOracle oracleMetas [wOracle] (oracleIx 1100),
    .tick 5, .live .updateOracle oracleMetas [wOracle] (oracleIx 1210),
    .tick 7, .live .updateOracle oracleMetas [wOracle] (oracleIx 1331),
    .tick 9, .live .updateOracle oracleMetas [wOracle] (oracleIx 1464),
    .tick 11, .live .updateOracle oracleMetas [wOracle] (oracleIx 1610),
    .tick 13, .live .updateOracle oracleMetas [wOracle] (oracleIx 1771),
    .live .refreshLeg refreshWMetas [] refreshWIx,
    .live .liquidate liqLMetas [] liqLIx,
    .live .clearDeadLeg clearWMetas [] clearWIx ]

#print axioms wC0_cleanGenesis

end Percolator.Verify.TypedResolveDebtWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessFixture."
