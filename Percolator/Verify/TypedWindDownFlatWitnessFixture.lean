import Percolator.Verify.TypedWindDownGenesisFull

/-!
# Concrete 5-Account Fixture for Issue #146 Non-Vacuity Witness

Defines `wfChain` on `concreteTypedWorld` with:
- `wfDexAcct`: `vaultBalance = 450`, `totalCapital = 300`, `totalResidual = 150`, `nextMarketId = 2`.
- `wfVaultAcct`: initialized SPL Token V1 vault holding `450`.
- `wfMktAcct`: wind-down market (`marketId = 1`, `realizedPool = 150`, `totalPosPnl = 150`,
  `oiLong = rawBasisLong = POS_SCALE`, `activeLegs = 1`).
- `wfOpenPflAcct`: open long leg (`rawBasis = POS_SCALE`, `posPnl = 50`, `capital = 100`).
- `wfFlatPflAcct`: flat winner (`side = SIDE_FLAT`, `rawBasis = 0`, `posPnl = 100`, `capital = 200`).
-/

namespace Percolator.Verify.TypedWindDownFlatWitnessFixture

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedPoolBucketBase
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace

abbrev wfW : TypedWorld := concreteTypedWorld
def wfSlot : UInt64 := 100
def wfMintKey : Pubkey := ⟨1, 0, 0, 0⟩
def wfMktKey : Pubkey := ⟨2, 0, 0, 0⟩
def wfOpenPflKey : Pubkey := ⟨3, 0, 0, 0⟩
def wfFlatPflKey : Pubkey := ⟨4, 0, 0, 0⟩
def wfOwnerKey : Pubkey := ⟨5, 0, 0, 0⟩
def wfAuthKey : Pubkey := ⟨6, 0, 0, 0⟩

private def wfSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private theorem wfSparse_size (n : Nat) (cells : List (Nat × UInt8)) :
    (wfSparse n cells).size = n := by
  simp [wfSparse, ByteArray.size]

private def wfU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def wfU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8),
   (off + 3, (v >>> 24).toUInt8), (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

private def wfPub (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wfU64 off k.w0 ++ wfU64 (off + 8) k.w1 ++ wfU64 (off + 16) k.w2 ++ wfU64 (off + 24) k.w3

private def wfDexData : ByteArray :=
  wfSparse 136 (
    wfU32 Dex.magicOff.toNat MAGIC_DEX ++ [(Dex.vaultBumpOff.toNat, wfW.vaultBump)] ++
    wfPub Dex.quoteMintOff.toNat wfMintKey ++ wfPub Dex.vaultPdaOff.toNat wfW.vaultKey ++
    wfU64 Dex.nextMarketIdOff.toNat 2 ++ wfU64 Dex.vaultBalanceOff.toNat 450 ++
    wfU64 Dex.totalCapitalOff.toNat 300 ++ wfU64 Dex.totalResidualOff.toNat 150)

private def wfVaultData : ByteArray :=
  wfSparse 165 (wfPub 0 wfMintKey ++ wfPub 32 wfW.vaultKey ++ wfU64 64 450 ++ [(108, 1)])

private def wfMktData : ByteArray :=
  wfSparse 464 (
    wfU32 Market.magicOff.toNat MAGIC_MARKET ++ [(Market.statusOff.toNat, STATUS_WINDDOWN)] ++
    wfU64 Market.marketIdOff.toNat 1 ++ wfPub Market.dexOff.toNat wfW.dexKey ++
    wfU64 Market.markPriceOff.toNat 10000 ++ wfU64 Market.lastOracleSlotOff.toNat wfSlot ++
    wfU64 Market.maxStalenessOff.toNat 10 ++ wfU64 Market.imBpsOff.toNat 200 ++
    wfU64 Market.mmBpsOff.toNat 100 ++ wfU64 Market.maxOiOff.toNat POS_SCALE ++
    wfU64 Market.realizedPoolOff.toNat 150 ++
    wfU64 Market.totalPosPnlOff.toNat 150 ++ wfU64 Market.oiLongOff.toNat POS_SCALE ++
    wfU64 Market.rawBasisLongOff.toNat POS_SCALE ++ wfU64 Market.adlLongOff.toNat ADL_ONE ++
    wfU64 Market.adlShortOff.toNat ADL_ONE ++ wfU64 Market.kLongOff.toNat K_SCALE ++
    wfU64 Market.kShortOff.toNat K_SCALE ++ wfU64 Market.activeLegsOff.toNat 1 ++
    wfU64 Market.minMmOff.toNat 100 ++ wfPub Market.insuranceAuthOff.toNat wfAuthKey ++
    wfPub Market.bufferAuthOff.toNat wfAuthKey)

private def wfOpenPflData : ByteArray :=
  wfSparse 976 (
    wfU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 1)] ++ wfU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    wfPub PortfolioHeader.dexOff.toNat wfW.dexKey ++ wfPub PortfolioHeader.ownerOff.toNat wfOwnerKey ++
    wfU64 PortfolioHeader.capitalOff.toNat 100 ++ wfU64 PortfolioHeader.totalMmOff.toNat 100 ++
    wfU64 PortfolioHeader.totalImOff.toNat 200 ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++ wfU64 (144 + Leg.marketIdOff.toNat) 1 ++
    wfPub (144 + Leg.marketOff.toNat) wfMktKey ++ wfU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    wfU64 (144 + Leg.entryKOff.toNat) K_SCALE ++ wfU64 (144 + Leg.posPnlOff.toNat) 50 ++
    wfU64 (144 + Leg.cachedMmOff.toNat) 100 ++ wfU64 (144 + Leg.cachedImOff.toNat) 200 ++
    wfU64 (144 + Leg.lastRefreshSlotOff.toNat) wfSlot)

private def wfFlatPflData : ByteArray :=
  wfSparse 976 (
    wfU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 1)] ++ wfU64 PortfolioHeader.portfolioIdOff.toNat 2 ++
    wfPub PortfolioHeader.dexOff.toNat wfW.dexKey ++ wfPub PortfolioHeader.ownerOff.toNat wfOwnerKey ++
    wfU64 PortfolioHeader.capitalOff.toNat 200 ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_FLAT),
     (144 + Leg.postOracleOff.toNat, 1)] ++ wfU64 (144 + Leg.marketIdOff.toNat) 1 ++
    wfPub (144 + Leg.marketOff.toNat) wfMktKey ++ wfU64 (144 + Leg.entryKOff.toNat) K_SCALE ++
    wfU64 (144 + Leg.posPnlOff.toNat) 100 ++ wfU64 (144 + Leg.lastRefreshSlotOff.toNat) wfSlot)

def wfDexAcct : ChainAcct := ⟨wfW.dexKey, wfW.progId, 1, wfDexData, false⟩
def wfVaultAcct : ChainAcct := ⟨wfW.vaultKey, splTokenProgId, 1, wfVaultData, false⟩
def wfMktAcct : ChainAcct := ⟨wfMktKey, wfW.progId, 1, wfMktData, false⟩
def wfOpenPflAcct : ChainAcct := ⟨wfOpenPflKey, wfW.progId, 1, wfOpenPflData, false⟩
def wfFlatPflAcct : ChainAcct := ⟨wfFlatPflKey, wfW.progId, 1, wfFlatPflData, false⟩

def wfChain : AccountDb where
  slot := wfSlot
  accts := fun k =>
    if k = wfW.dexKey then some wfDexAcct
    else if k = wfW.vaultKey then some wfVaultAcct
    else if k = wfMktKey then some wfMktAcct
    else if k = wfOpenPflKey then some wfOpenPflAcct
    else if k = wfFlatPflKey then some wfFlatPflAcct
    else none
  keysConsistent := by
    intro k a h
    split at h
    · cases Option.some.inj h
      exact ‹k = wfW.dexKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wfW.vaultKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wfMktKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wfOpenPflKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wfFlatPflKey›.symm
    cases h

def wfOpenJ : Jb := ⟨wfOpenPflKey, wfOpenPflAcct, 0⟩
def wfFlatJ : Jb := ⟨wfFlatPflKey, wfFlatPflAcct, 0⟩

theorem wf_dex_facts :
    IsDexAcct wfW.progId wfDexAcct ∧ (dexOf wfDexAcct).vaultPda = wfW.vaultKey ∧
    DexBucketsConserved (dexOf wfDexAcct) ∧ (dexOf wfDexAcct).quoteMint = wfMintKey ∧
    (dexOf wfDexAcct).vaultBalance = 450 ∧ (dexOf wfDexAcct).totalCapital = 300 ∧
    (dexOf wfDexAcct).totalResidual = 150 ∧ (dexOf wfDexAcct).totalInsurance = 0 ∧
    (dexOf wfDexAcct).totalBuffer = 0 ∧ (dexOf wfDexAcct).nextMarketId = 2 := by
  dsimp only [IsDexAcct, DexBucketsConserved]
  decide +kernel

theorem wf_dex_bump : (dexOf wfDexAcct).vaultBump = wfW.vaultBump := by decide +kernel

theorem wf_vault_facts :
    wfVaultAcct.isInitSplTokenV1 ∧ wfVaultAcct.splMint = wfMintKey ∧
    wfVaultAcct.splOwner = wfW.vaultKey ∧ wfVaultAcct.splDelegateOpt = 0 ∧
    wfVaultAcct.splAmount = 450 := by
  dsimp only [ChainAcct.isInitSplTokenV1]
  decide +kernel

theorem wf_mkt_facts :
    IsMktAcct wfW.progId wfMktAcct ∧ (mktOf wfMktAcct).dex = wfW.dexKey ∧
    MktGlobalInv (mktOf wfMktAcct) ∧ OiLeRawMkt (mktOf wfMktAcct) ∧
    (mktOf wfMktAcct).status = STATUS_WINDDOWN ∧ (mktOf wfMktAcct).marketId = 1 ∧
    (mktOf wfMktAcct).realizedPool = 150 ∧ (mktOf wfMktAcct).totalPosPnl = 150 ∧
    (mktOf wfMktAcct).insurance = 0 ∧ (mktOf wfMktAcct).buffer = 0 ∧
    (mktOf wfMktAcct).rawBasisLong = POS_SCALE ∧ (mktOf wfMktAcct).rawBasisShort = 0 ∧
    (mktOf wfMktAcct).activeLegs = 1 ∧ (mktOf wfMktAcct).insuranceAuth ≠ Pubkey.zero ∧
    (mktOf wfMktAcct).bufferAuth ≠ Pubkey.zero := by
  dsimp only [IsMktAcct, MktGlobalInv, OiLeRawMkt]
  decide +kernel

theorem wf_open_facts :
    IsPflAcct wfW.progId wfOpenPflAcct ∧ (pflOf wfOpenPflAcct).dex = wfW.dexKey ∧
    PflMmExact wfOpenPflAcct ∧ portfolioCredit wfOpenPflAcct = 100 ∧
    (pflOf wfOpenPflAcct).capital = 100 ∧
    (legOf wfOpenPflAcct 0).active ≠ 0 ∧ (legOf wfOpenPflAcct 0).marketId = 1 ∧
    (legOf wfOpenPflAcct 0).market = wfMktKey ∧ (legOf wfOpenPflAcct 0).side = SIDE_LONG ∧
    (legOf wfOpenPflAcct 0).rawBasis = POS_SCALE ∧ (legOf wfOpenPflAcct 0).posPnl = 50 ∧
    (legOf wfOpenPflAcct 0).entryK ≤
      TypedGeneralLiveness.kSideOf (legOf wfOpenPflAcct 0) (mktOf wfMktAcct) ∧
    RawMarginFits (legOf wfOpenPflAcct 0) (mktOf wfMktAcct) (pflOf wfOpenPflAcct) ∧
    pflMktLong wfMktKey wfOpenPflAcct = POS_SCALE.toNat ∧
    pflMktShort wfMktKey wfOpenPflAcct = 0 ∧
    pflMktActive wfMktKey wfOpenPflAcct = 1 ∧
    pflMktPosPnl wfMktKey wfOpenPflAcct = 50 := by
  dsimp only [IsPflAcct, PflMmExact, RawMarginFits]
  decide +kernel

theorem wf_flat_facts :
    IsPflAcct wfW.progId wfFlatPflAcct ∧ (pflOf wfFlatPflAcct).dex = wfW.dexKey ∧
    PflMmExact wfFlatPflAcct ∧ portfolioCredit wfFlatPflAcct = 200 ∧
    (pflOf wfFlatPflAcct).capital = 200 ∧
    (legOf wfFlatPflAcct 0).active ≠ 0 ∧ (legOf wfFlatPflAcct 0).marketId = 1 ∧
    (legOf wfFlatPflAcct 0).market = wfMktKey ∧ (legOf wfFlatPflAcct 0).side = SIDE_FLAT ∧
    (legOf wfFlatPflAcct 0).rawBasis = 0 ∧ (legOf wfFlatPflAcct 0).lockedMm = 0 ∧
    (legOf wfFlatPflAcct 0).posPnl = 100 ∧
    pflMktLong wfMktKey wfFlatPflAcct = 0 ∧
    pflMktShort wfMktKey wfFlatPflAcct = 0 ∧
    pflMktActive wfMktKey wfFlatPflAcct = 0 ∧
    pflMktPosPnl wfMktKey wfFlatPflAcct = 100 := by
  dsimp only [IsPflAcct, PflMmExact]
  decide +kernel

theorem wf_slots_empty :
    (∀ j < 8, j ≠ 0 → (legOf wfOpenPflAcct j).active = 0) ∧
    (∀ j < 8, j ≠ 0 → (legOf wfFlatPflAcct j).active = 0) := by
  have h : (List.range 8).all (fun j =>
      j == 0 || ((legOf wfOpenPflAcct j).active == 0 && (legOf wfFlatPflAcct j).active == 0)) = true := by
    decide +kernel
  refine ⟨fun j hj hne => ?_, fun j hj hne => ?_⟩
  · have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at this
    exact this.1
  · have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at this
    exact this.2

theorem wf_lookup_dex : wfChain.accts wfW.dexKey = some wfDexAcct := by simp [wfChain]
theorem wf_lookup_vault : wfChain.accts wfW.vaultKey = some wfVaultAcct := by
  simp [wfChain, show wfW.vaultKey ≠ wfW.dexKey by decide]
theorem wf_lookup_mkt : wfChain.accts wfMktKey = some wfMktAcct := by
  simp [wfChain, show wfMktKey ≠ wfW.dexKey by decide, show wfMktKey ≠ wfW.vaultKey by decide]
theorem wf_lookup_open : wfChain.accts wfOpenPflKey = some wfOpenPflAcct := by
  simp [wfChain, show wfOpenPflKey ≠ wfW.dexKey by decide, show wfOpenPflKey ≠ wfW.vaultKey by decide,
    show wfOpenPflKey ≠ wfMktKey by decide]
theorem wf_lookup_flat : wfChain.accts wfFlatPflKey = some wfFlatPflAcct := by
  simp [wfChain, show wfFlatPflKey ≠ wfW.dexKey by decide, show wfFlatPflKey ≠ wfW.vaultKey by decide,
    show wfFlatPflKey ≠ wfMktKey by decide, show wfFlatPflKey ≠ wfOpenPflKey by decide]

private theorem wf_spl_ne_prog : splTokenProgId ≠ wfW.progId := by decide

private theorem wf_accts_cases {k : Pubkey} {a : ChainAcct} (h : wfChain.accts k = some a) :
    (k = wfW.dexKey ∧ a = wfDexAcct) ∨ (k = wfW.vaultKey ∧ a = wfVaultAcct) ∨
    (k = wfMktKey ∧ a = wfMktAcct) ∨ (k = wfOpenPflKey ∧ a = wfOpenPflAcct) ∨
    (k = wfFlatPflKey ∧ a = wfFlatPflAcct) := by
  simp only [wfChain] at h
  split at h
  · exact Or.inl ⟨‹_›, (Option.some.inj h).symm⟩
  split at h
  · exact Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩)
  split at h
  · exact Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩)))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, (Option.some.inj h).symm⟩)))
  cases h

theorem wf_only_mkt {k : Pubkey} {a : ChainAcct}
    (h : wfChain.accts k = some a) (hm : IsMktAcct wfW.progId a) :
    k = wfMktKey ∧ a = wfMktAcct := by
  have hsz := hm.2.1
  have hMs : Market.size.toNat = 464 := rfl
  rcases wf_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h3 | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : wfDexAcct.data.size = 136 := wfSparse_size 136 _
    omega
  · exact absurd hm.1 wf_spl_ne_prog
  · exact h3
  · have : wfOpenPflAcct.data.size = 976 := wfSparse_size 976 _
    omega
  · have : wfFlatPflAcct.data.size = 976 := wfSparse_size 976 _
    omega

theorem wf_only_pfl {k : Pubkey} {a : ChainAcct}
    (h : wfChain.accts k = some a) (hp : IsPflAcct wfW.progId a) :
    (k = wfOpenPflKey ∧ a = wfOpenPflAcct) ∨ (k = wfFlatPflKey ∧ a = wfFlatPflAcct) := by
  have hsz := hp.2.1
  have hPs : portfolioLayout.totalSize.toNat = 976 := rfl
  rcases wf_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h4 | h5
  · have : wfDexAcct.data.size = 136 := wfSparse_size 136 _
    omega
  · exact absurd hp.1 wf_spl_ne_prog
  · have : wfMktAcct.data.size = 464 := wfSparse_size 464 _
    omega
  · exact Or.inl h4
  · exact Or.inr h5

theorem wf_cdb : ChainDataBounded wfChain := by
  intro k a h
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  rw [hMax]
  rcases wf_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : wfDexAcct.data.size = 136 := wfSparse_size 136 _
    omega
  · have : wfVaultAcct.data.size = 165 := wfSparse_size 165 _
    omega
  · have : wfMktAcct.data.size = 464 := wfSparse_size 464 _
    omega
  · have : wfOpenPflAcct.data.size = 976 := wfSparse_size 976 _
    omega
  · have : wfFlatPflAcct.data.size = 976 := wfSparse_size 976 _
    omega

end Percolator.Verify.TypedWindDownFlatWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownFlatWitnessFixture."
