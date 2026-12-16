import Percolator.Verify.AbstractWindDownGenesisFull

/-!
Concrete 5-account resolved two-claimant fixture (`5 / 8` pro-rata ratio) for Issue #193:
- `rgDexAcct`: `vaultBalance = 305`, `totalCapital = 300`, `totalResidual = 5`, `nextMarketId = 2`.
- `rgVaultAcct`: initialized SPL Token V1 vault holding `305`.
- `rgMktAcct`: `STATUS_RESOLVED` market (`marketId = 1`, `realizedPool = 5`, `totalPosPnl = 8`,
  `resolvedNum = 5`, `resolvedDen = 8`, zero open OI/legs).
- `rgAliceAcct`: flat winner (`capital = 100`, `posPnl = 3`, `pay = 1`).
- `rgBobAcct`: flat winner (`capital = 200`, `posPnl = 5`, `pay = 3`).
-/

namespace Percolator.Verify.AbstractResolvedExitFixture

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator TypedChainComposition TypedChainSums AbstractWindDownComplete
  TypedGeneralLiveness AbstractOiLeRawBase AbstractWindDownBookBase

abbrev rgW : TypedWorld := concreteTypedWorld
def rgSlot : UInt64 := 100
def rgMintKey : Pubkey := ⟨1, 0, 0, 0⟩
def rgMktKey : Pubkey := ⟨2, 0, 0, 0⟩
def rgAliceKey : Pubkey := ⟨3, 0, 0, 0⟩
def rgBobKey : Pubkey := ⟨4, 0, 0, 0⟩
def rgOwnerKey : Pubkey := ⟨5, 0, 0, 0⟩
def rgAuthKey : Pubkey := ⟨6, 0, 0, 0⟩

private def rgSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private theorem rgSparse_size (n : Nat) (cells : List (Nat × UInt8)) : (rgSparse n cells).size = n := by
  simp [rgSparse, ByteArray.size]

private def rgU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def rgU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8),
   (off + 3, (v >>> 24).toUInt8), (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

private def rgPub (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  rgU64 off k.w0 ++ rgU64 (off + 8) k.w1 ++ rgU64 (off + 16) k.w2 ++ rgU64 (off + 24) k.w3

private def rgDexData : ByteArray :=
  rgSparse 136 (
    rgU32 Dex.magicOff.toNat MAGIC_DEX ++ [(Dex.vaultBumpOff.toNat, rgW.vaultBump)] ++
    rgPub Dex.quoteMintOff.toNat rgMintKey ++ rgPub Dex.vaultPdaOff.toNat rgW.vaultKey ++
    rgU64 Dex.nextMarketIdOff.toNat 2 ++ rgU64 Dex.vaultBalanceOff.toNat 305 ++
    rgU64 Dex.totalCapitalOff.toNat 300 ++ rgU64 Dex.totalResidualOff.toNat 5)

private def rgVaultData : ByteArray :=
  rgSparse 165 (rgPub 0 rgMintKey ++ rgPub 32 rgW.vaultKey ++ rgU64 64 305 ++ [(108, 1)])

private def rgMktData : ByteArray :=
  rgSparse 464 (
    rgU32 Market.magicOff.toNat MAGIC_MARKET ++ [(Market.statusOff.toNat, STATUS_RESOLVED)] ++
    rgU64 Market.marketIdOff.toNat 1 ++ rgPub Market.dexOff.toNat rgW.dexKey ++
    rgU64 Market.markPriceOff.toNat 10000 ++ rgU64 Market.lastOracleSlotOff.toNat rgSlot ++
    rgU64 Market.maxStalenessOff.toNat 10 ++ rgU64 Market.imBpsOff.toNat 200 ++
    rgU64 Market.mmBpsOff.toNat 100 ++ rgU64 Market.maxOiOff.toNat POS_SCALE ++
    rgU64 Market.realizedPoolOff.toNat 5 ++ rgU64 Market.totalPosPnlOff.toNat 8 ++
    rgU64 Market.adlLongOff.toNat ADL_ONE ++ rgU64 Market.adlShortOff.toNat ADL_ONE ++
    rgU64 Market.kLongOff.toNat K_SCALE ++ rgU64 Market.kShortOff.toNat K_SCALE ++
    rgU64 Market.resolvedNumOff.toNat 5 ++ rgU64 Market.resolvedDenOff.toNat 8 ++
    rgU64 Market.minMmOff.toNat 100 ++ rgPub Market.insuranceAuthOff.toNat rgAuthKey ++
    rgPub Market.bufferAuthOff.toNat rgAuthKey)

private def rgFlatPflData (pid cap pnl : UInt64) : ByteArray :=
  rgSparse 976 (
    rgU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 1)] ++ rgU64 PortfolioHeader.portfolioIdOff.toNat pid ++
    rgPub PortfolioHeader.dexOff.toNat rgW.dexKey ++ rgPub PortfolioHeader.ownerOff.toNat rgOwnerKey ++
    rgU64 PortfolioHeader.capitalOff.toNat cap ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_FLAT),
     (144 + Leg.postOracleOff.toNat, 1)] ++ rgU64 (144 + Leg.marketIdOff.toNat) 1 ++
    rgPub (144 + Leg.marketOff.toNat) rgMktKey ++ rgU64 (144 + Leg.entryKOff.toNat) K_SCALE ++
    rgU64 (144 + Leg.posPnlOff.toNat) pnl ++ rgU64 (144 + Leg.lastRefreshSlotOff.toNat) rgSlot)

def rgDexAcct : ChainAcct := ⟨rgW.dexKey, rgW.progId, 1, rgDexData, false⟩
def rgVaultAcct : ChainAcct := ⟨rgW.vaultKey, splTokenProgId, 1, rgVaultData, false⟩
def rgMktAcct : ChainAcct := ⟨rgMktKey, rgW.progId, 1, rgMktData, false⟩
def rgAliceAcct : ChainAcct := ⟨rgAliceKey, rgW.progId, 1, rgFlatPflData 1 100 3, false⟩
def rgBobAcct : ChainAcct := ⟨rgBobKey, rgW.progId, 1, rgFlatPflData 2 200 5, false⟩

def rgChain : AccountDb where
  slot := rgSlot
  accts := fun k =>
    if k = rgW.dexKey then some rgDexAcct
    else if k = rgW.vaultKey then some rgVaultAcct
    else if k = rgMktKey then some rgMktAcct
    else if k = rgAliceKey then some rgAliceAcct
    else if k = rgBobKey then some rgBobAcct
    else none
  keysConsistent := by
    intro k a h
    split at h
    · cases Option.some.inj h
      exact ‹k = rgW.dexKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = rgW.vaultKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = rgMktKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = rgAliceKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = rgBobKey›.symm
    cases h

def rgAliceJ : Jb := ⟨rgAliceKey, rgAliceAcct, 0⟩
def rgBobJ : Jb := ⟨rgBobKey, rgBobAcct, 0⟩

theorem rg_dex_facts :
    IsDexAcct rgW.progId rgDexAcct ∧ (dexOf rgDexAcct).vaultPda = rgW.vaultKey ∧
    DexBucketsConserved (dexOf rgDexAcct) ∧ (dexOf rgDexAcct).quoteMint = rgMintKey ∧
    (dexOf rgDexAcct).vaultBalance = 305 ∧ (dexOf rgDexAcct).totalCapital = 300 ∧
    (dexOf rgDexAcct).totalResidual = 5 ∧ (dexOf rgDexAcct).totalInsurance = 0 ∧
    (dexOf rgDexAcct).totalBuffer = 0 ∧ (dexOf rgDexAcct).nextMarketId = 2 := by
  dsimp only [IsDexAcct, DexBucketsConserved]
  decide +kernel

theorem rg_vault_facts :
    rgVaultAcct.isInitSplTokenV1 ∧ rgVaultAcct.splMint = rgMintKey ∧
    rgVaultAcct.splOwner = rgW.vaultKey ∧ rgVaultAcct.splDelegateOpt = 0 ∧
    rgVaultAcct.splAmount = 305 := by
  dsimp only [ChainAcct.isInitSplTokenV1]
  decide +kernel

theorem rg_mkt_facts :
    IsMktAcct rgW.progId rgMktAcct ∧ (mktOf rgMktAcct).dex = rgW.dexKey ∧
    MktGlobalInv (mktOf rgMktAcct) ∧ OiLeRawMkt (mktOf rgMktAcct) ∧
    (mktOf rgMktAcct).status = STATUS_RESOLVED ∧ (mktOf rgMktAcct).marketId = 1 ∧
    (mktOf rgMktAcct).realizedPool = 5 ∧ (mktOf rgMktAcct).totalPosPnl = 8 ∧
    (mktOf rgMktAcct).insurance = 0 ∧ (mktOf rgMktAcct).buffer = 0 ∧
    (mktOf rgMktAcct).rawBasisLong = 0 ∧ (mktOf rgMktAcct).rawBasisShort = 0 ∧
    (mktOf rgMktAcct).activeLegs = 0 ∧ ResolvedMktInv (mktOf rgMktAcct) := by
  dsimp only [IsMktAcct, MktGlobalInv, OiLeRawMkt, ResolvedMktInv]
  decide +kernel

theorem rg_alice_facts :
    IsPflAcct rgW.progId rgAliceAcct ∧ (pflOf rgAliceAcct).dex = rgW.dexKey ∧
    PflMmExact rgAliceAcct ∧ portfolioCredit rgAliceAcct = 100 ∧
    (pflOf rgAliceAcct).capital = 100 ∧
    (legOf rgAliceAcct 0).active ≠ 0 ∧ (legOf rgAliceAcct 0).marketId = 1 ∧
    (legOf rgAliceAcct 0).market = rgMktKey ∧ (legOf rgAliceAcct 0).side = SIDE_FLAT ∧
    (legOf rgAliceAcct 0).rawBasis = 0 ∧ (legOf rgAliceAcct 0).lockedMm = 0 ∧
    (legOf rgAliceAcct 0).posPnl = 3 ∧
    pflMktLong rgMktKey rgAliceAcct = 0 ∧ pflMktShort rgMktKey rgAliceAcct = 0 ∧
    pflMktActive rgMktKey rgAliceAcct = 0 ∧ pflMktPosPnl rgMktKey rgAliceAcct = 3 := by
  dsimp only [IsPflAcct, PflMmExact]
  decide +kernel

theorem rg_bob_facts :
    IsPflAcct rgW.progId rgBobAcct ∧ (pflOf rgBobAcct).dex = rgW.dexKey ∧
    PflMmExact rgBobAcct ∧ portfolioCredit rgBobAcct = 200 ∧
    (pflOf rgBobAcct).capital = 200 ∧
    (legOf rgBobAcct 0).active ≠ 0 ∧ (legOf rgBobAcct 0).marketId = 1 ∧
    (legOf rgBobAcct 0).market = rgMktKey ∧ (legOf rgBobAcct 0).side = SIDE_FLAT ∧
    (legOf rgBobAcct 0).rawBasis = 0 ∧ (legOf rgBobAcct 0).lockedMm = 0 ∧
    (legOf rgBobAcct 0).posPnl = 5 ∧
    pflMktLong rgMktKey rgBobAcct = 0 ∧ pflMktShort rgMktKey rgBobAcct = 0 ∧
    pflMktActive rgMktKey rgBobAcct = 0 ∧ pflMktPosPnl rgMktKey rgBobAcct = 5 := by
  dsimp only [IsPflAcct, PflMmExact]
  decide +kernel

theorem rg_slots_empty :
    (∀ j < 8, j ≠ 0 → (legOf rgAliceAcct j).active = 0) ∧
    (∀ j < 8, j ≠ 0 → (legOf rgBobAcct j).active = 0) := by
  have h : (List.range 8).all (fun j =>
      j == 0 || ((legOf rgAliceAcct j).active == 0 && (legOf rgBobAcct j).active == 0)) = true := by
    decide +kernel
  refine ⟨fun j hj hne => ?_, fun j hj hne => ?_⟩
  · have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at this
    exact this.1
  · have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at this
    exact this.2

theorem rg_lookup_dex : rgChain.accts rgW.dexKey = some rgDexAcct := by simp [rgChain]
theorem rg_lookup_vault : rgChain.accts rgW.vaultKey = some rgVaultAcct := by
  simp [rgChain, show rgW.vaultKey ≠ rgW.dexKey by decide]
theorem rg_lookup_mkt : rgChain.accts rgMktKey = some rgMktAcct := by
  simp [rgChain, show rgMktKey ≠ rgW.dexKey by decide, show rgMktKey ≠ rgW.vaultKey by decide]
theorem rg_lookup_alice : rgChain.accts rgAliceKey = some rgAliceAcct := by
  simp [rgChain, show rgAliceKey ≠ rgW.dexKey by decide, show rgAliceKey ≠ rgW.vaultKey by decide,
    show rgAliceKey ≠ rgMktKey by decide]
theorem rg_lookup_bob : rgChain.accts rgBobKey = some rgBobAcct := by
  simp [rgChain, show rgBobKey ≠ rgW.dexKey by decide, show rgBobKey ≠ rgW.vaultKey by decide,
    show rgBobKey ≠ rgMktKey by decide, show rgBobKey ≠ rgAliceKey by decide]

private theorem rg_spl_ne_prog : splTokenProgId ≠ rgW.progId := by decide

private theorem rg_accts_cases {k : Pubkey} {a : ChainAcct} (h : rgChain.accts k = some a) :
    (k = rgW.dexKey ∧ a = rgDexAcct) ∨ (k = rgW.vaultKey ∧ a = rgVaultAcct) ∨
    (k = rgMktKey ∧ a = rgMktAcct) ∨ (k = rgAliceKey ∧ a = rgAliceAcct) ∨
    (k = rgBobKey ∧ a = rgBobAcct) := by
  simp only [rgChain] at h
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

theorem rg_only_mkt {k : Pubkey} {a : ChainAcct}
    (h : rgChain.accts k = some a) (hm : IsMktAcct rgW.progId a) :
    k = rgMktKey ∧ a = rgMktAcct := by
  have hsz := hm.2.1
  have hMs : Market.size.toNat = 464 := rfl
  rcases rg_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h3 | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : rgDexAcct.data.size = 136 := rgSparse_size 136 _
    omega
  · exact absurd hm.1 rg_spl_ne_prog
  · exact h3
  · have : rgAliceAcct.data.size = 976 := rgSparse_size 976 _
    omega
  · have : rgBobAcct.data.size = 976 := rgSparse_size 976 _
    omega

theorem rg_only_pfl {k : Pubkey} {a : ChainAcct}
    (h : rgChain.accts k = some a) (hp : IsPflAcct rgW.progId a) :
    (k = rgAliceKey ∧ a = rgAliceAcct) ∨ (k = rgBobKey ∧ a = rgBobAcct) := by
  have hsz := hp.2.1
  have hPs : portfolioLayout.totalSize.toNat = 976 := rfl
  rcases rg_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | h4 | h5
  · have : rgDexAcct.data.size = 136 := rgSparse_size 136 _
    omega
  · exact absurd hp.1 rg_spl_ne_prog
  · have : rgMktAcct.data.size = 464 := rgSparse_size 464 _
    omega
  · exact Or.inl h4
  · exact Or.inr h5

theorem rg_cdb : ChainDataBounded rgChain := by
  intro k a h
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  rcases rg_accts_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : rgDexAcct.data.size = 136 := rgSparse_size 136 _
    omega
  · have : rgVaultAcct.data.size = 165 := rgSparse_size 165 _
    omega
  · have : rgMktAcct.data.size = 464 := rgSparse_size 464 _
    omega
  · have : rgAliceAcct.data.size = 976 := rgSparse_size 976 _
    omega
  · have : rgBobAcct.data.size = 976 := rgSparse_size 976 _
    omega

end Percolator.Verify.AbstractResolvedExitFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitFixture."
