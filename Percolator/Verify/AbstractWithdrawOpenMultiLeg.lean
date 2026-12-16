/-
  Percolator.Verify.AbstractWithdrawOpenMultiLeg -- Issues #110, #171:
  concrete two-market witness of the live multi-leg Op 7 withdrawal, through real dispatch.
-/
import Percolator.Verify.AbstractWithdrawOpenLive

namespace Percolator.Verify.AbstractWithdrawOpenMultiLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify ConstructiveChainAuto
open Percolator.Verify.AbstractLiqMultiExistsJ (witSparseBytes witSparseBytes_size witU32 witU64 witPubkey)

/-! A concrete long/short cross with two live markets. Token amounts are in the mint's
smallest unit. Slots 0 and 2 hold market IDs 1 and 2, slot 1 is closed, and the
trailing accounts list market 2 before market 1. The vault PDA is the SHA-256 derivation
at bump 254, checked by the kernel. -/

private def twoPid : Pubkey := ⟨10, 0, 0, 0⟩
private def twoDex : Pubkey := ⟨1, 0, 0, 0⟩
private def twoPfl : Pubkey := ⟨2, 0, 0, 0⟩
private def twoOwner : Pubkey := ⟨3, 0, 0, 0⟩
private def twoDest : Pubkey := ⟨4, 0, 0, 0⟩
private def twoMint : Pubkey := ⟨5, 0, 0, 0⟩
private def twoVault : Pubkey :=
  ⟨0x3ffd13eaa3485ed9, 0xc83130eb0316a5b3, 0xc3d9fabf0407cf2e, 0x1cda065669377044⟩
private def twoM0 : Pubkey := ⟨7, 0, 0, 0⟩
private def twoM1 : Pubkey := ⟨8, 0, 0, 0⟩
private def twoMarkets : List Pubkey := [twoM1, twoM0]

private def twoDexData : ByteArray :=
  witSparseBytes 136 (witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat twoMint ++ witPubkey Dex.vaultPdaOff.toNat twoVault ++
    [(Dex.vaultBumpOff.toNat, 254)] ++ witU64 Dex.vaultBalanceOff.toNat 200 ++
    witU64 Dex.totalCapitalOff.toNat 100)

private def twoMarketData (marketId price : UInt64) : ByteArray :=
  witSparseBytes 464 (witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witPubkey Market.dexOff.toNat twoDex ++ witU64 Market.marketIdOff.toNat marketId ++
    witU64 Market.markPriceOff.toNat price ++
    witU64 Market.lastOracleSlotOff.toNat 100 ++ witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++ witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++ witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++ witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.kLongOff.toNat K_ZERO ++ witU64 Market.kShortOff.toNat K_ZERO ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++ witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.activeLegsOff.toNat 1 ++ witU64 Market.minMmOff.toNat 1)

private def twoLegCells (base : Nat) (key : Pubkey) (marketId : UInt64) (side : UInt8) (mm im : UInt64) :
    List (Nat × UInt8) :=
  [(base + Leg.activeOff.toNat, 1), (base + Leg.sideOff.toNat, side),
    (base + Leg.postOracleOff.toNat, 1)] ++ witPubkey (base + Leg.marketOff.toNat) key ++
    witU64 (base + Leg.marketIdOff.toNat) marketId ++ witU64 (base + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (base + Leg.entryKOff.toNat) K_ZERO ++
    witU64 (base + Leg.cachedMmOff.toNat) mm ++ witU64 (base + Leg.cachedImOff.toNat) im ++
    witU64 (base + Leg.lockedMmOff.toNat) mm ++ witU64 (base + Leg.lastRefreshSlotOff.toNat) 100

private def twoPortfolioData : ByteArray :=
  witSparseBytes 976 (witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++ witPubkey PortfolioHeader.dexOff.toNat twoDex ++
    witPubkey PortfolioHeader.ownerOff.toNat twoOwner ++ witU64 PortfolioHeader.capitalOff.toNat 100 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 30 ++ witU64 PortfolioHeader.totalMmOff.toNat 30 ++
    witU64 PortfolioHeader.totalImOff.toNat 60 ++ twoLegCells 144 twoM0 1 SIDE_LONG 10 20 ++
    twoLegCells 352 twoM1 2 SIDE_SHORT 20 40)

private def twoTokenData (auth : Pubkey) (amount : UInt64) : ByteArray :=
  witSparseBytes 165 (witPubkey 0 twoMint ++ witPubkey 32 auth ++ witU64 64 amount ++ [(108, 1)])

private def twoMintData : ByteArray := witSparseBytes 82 [(45, 1)]

private def twoAccount (key : Pubkey) : ChainAcct :=
  WitnessAuto.mkAcct key
    (if key = twoDex ∨ key = twoPfl ∨ key = twoM0 ∨ key = twoM1 then twoPid else splTokenProgId) 1
    (if key = twoDex then twoDexData
     else if key = twoPfl then twoPortfolioData
     else if key = twoDest then twoTokenData twoOwner 10
     else if key = twoMint then twoMintData
     else if key = twoVault then twoTokenData twoVault 200
     else if key = twoM0 then twoMarketData 1 1000
     else if key = twoM1 then twoMarketData 2 2000
     else ByteArray.empty)

private def twoKeys : List Pubkey :=
  [twoDex, twoPfl, twoOwner, twoDest, twoMint, twoVault, splTokenProgId, twoM0, twoM1]
private def twoChain : Chain :=
  { slot := 100
    accts := fun key => if key ∈ twoKeys then some (twoAccount key) else none
    keysConsistent := by
      intro key a h
      split at h
      · cases Option.some.inj h
        rfl
      · cases h }
private def twoMetas :=
  withdrawMultiMetas twoDex twoPfl twoOwner twoDest twoMint twoVault splTokenProgId twoMarkets
private def twoIx : ByteArray := ⟨#[7, 5, 0, 0, 0, 0, 0, 0, 0]⟩
private def twoMktAcct (j : Nat) := twoAccount (if j = 0 then twoM1 else twoM0)

private theorem twoLookup (key : Pubkey) (h : key ∈ twoKeys) :
    twoChain.accts key = some (twoAccount key) := by simp [twoChain, h]

private theorem twoSetup : LocalTxSetup twoChain twoMetas [twoOwner] twoIx twoPid := by
  have dataBound (key : Pubkey) : (twoAccount key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    dsimp only [twoAccount, WitnessAuto.mkAcct]
    repeat' split
    all_goals simp [twoDexData, twoPortfolioData, twoTokenData, twoMintData,
      twoMarketData, witSparseBytes_size, MAX_PERMITTED_DATA_LENGTH]
  refine LocalTxSetup.ofLookups ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro m _ a ha
  dsimp only [twoChain] at ha
  split at ha
  · cases Option.some.inj ha
    exact dataBound m.key
  · cases ha

private theorem twoBump : (Dex.readBytes (twoAccount twoDex).data).vaultBump = 254 := by decide +kernel
private theorem twoPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT twoDex 254)
    (pubkeyToBytes twoPid) = pubkeyToBytes twoVault := by decide +kernel
private theorem twoOffCurve : ConcreteIsOffCurvePda twoVault := by
  change ed25519IsOffCurve twoVault = true
  decide +kernel

/-- Non-vacuity through the general constructive theorem and real Op 7 dispatch:
    nine accounts, two non-contiguous refreshed live legs with reversed trailing markets,
    distinct nonzero market IDs, nonzero OI and basis, non-floor MM and IM,
    and an exact five-unit SPL payment. -/
theorem op7_withdraw_two_leg_live_witness :
    twoMetas.length = 9 ∧
    (portfolioLayout.readSlotBytes (twoAccount twoPfl).data 1).active = 0 ∧
    (∀ j : Fin 2, let M := Market.readBytes (twoMktAcct j.val).data
      let L := portfolioLayout.readSlotBytes (twoAccount twoPfl).data (if j.val = 0 then 2 else 0)
      0 < M.oiLong ∧ 0 < M.oiShort ∧ 0 < M.rawBasisLong ∧ 0 < M.rawBasisShort ∧
      M.marketId = (if j.val = 0 then 2 else 1) ∧ L.marketId = M.marketId ∧
      L.market = (if j.val = 0 then twoM1 else twoM0) ∧ 0 < L.rawBasis ∧ M.status = STATUS_ACTIVE ∧
      M.lastOracleSlot = twoChain.slot ∧
      L.lastRefreshSlot = twoChain.slot ∧ M.minMm < L.cachedMm ∧ M.minMm < L.cachedIm) ∧
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      (let post := commitTx twoChain twoMetas [twoOwner] t
      (PortfolioHeader.readBytes (post.acctOrEmpty twoPfl).data).capital = 95 ∧
      (post.acctOrEmpty twoVault).splAmount = 195 ∧ (post.acctOrEmpty twoDest).splAmount = 15 ∧
      ∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes (post.acctOrEmpty twoPfl).data j.toNat =
        portfolioLayout.readSlotBytes (twoAccount twoPfl).data j.toNat) := by
  have r2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ r, r < twoMarkets.length → P r := fun r hr => by
    change r < 2 at hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  have result := op7_withdraw_open_multiLeg_live_constructive twoChain twoPid twoDex twoPfl twoOwner
    twoDest twoMint twoVault splTokenProgId twoMarkets (twoAccount twoDex) (twoAccount twoPfl)
    (twoAccount twoDest) (twoAccount twoMint) (twoAccount twoVault) twoMktAcct twoIx 5
    twoSetup.bounds (by decide +kernel) (twoLookup _ (by decide +kernel))
    (twoLookup _ (by decide +kernel)) (twoLookup _ (by decide +kernel))
    (twoLookup _ (by decide +kernel)) (twoLookup _ (by decide +kernel))
    (fun r hr => by
      change r < 2 at hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      all_goals
        simp only [twoMarkets, List.getElem_cons_zero, List.getElem_cons_succ]
        exact twoLookup _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (r2 (by decide +kernel) (by decide +kernel))
    (r2 (by decide +kernel) (by decide +kernel)) (r2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine Or.inr (Or.inr ⟨⟨1, by decide⟩, ?_⟩)
        unfold LiveMarginFits
        decide +kernel
      · exact Or.inl (by decide +kernel)
      · refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ?_⟩)
        unfold LiveMarginFits
        decide +kernel
      all_goals exact Or.inl (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by
      rw [twoBump]
      exact twoPda)
    twoOffCurve (by decide +kernel)
  obtain ⟨t, dispatch, handler, _, _, d, f, v, u, hd, hf, hv, hu, _, _, _, _, _, _, _, _, _, _, cap,
    vault, user, legs⟩ := result
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, t, dispatch, handler, ?_⟩
  dsimp only
  simp only [Chain.acctOrEmpty, twoMetas, hf, hv, hu]
  exact ⟨cap.trans (by decide +kernel), vault.trans (by decide +kernel),
    user.trans (by decide +kernel), legs⟩

end Percolator.Verify.AbstractWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWithdrawOpenMultiLeg."
