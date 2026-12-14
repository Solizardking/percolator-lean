import Percolator.Verify.TypedRewardOpenTrace
import Percolator.Verify.TypedRewardOpenWitnessCpi
import Percolator.Verify.TypedWinnerPayoutBytes

/-!
Core+Reward-consistent concrete witness keys, byte images, and initial database `wDb0`
(`DexBucketsConserved`: `totalCapital 1000 = vaultBalance 1000 = wDexVault 1000`, `tradeFeeBps = 500`,
`markPrice = 5000`, two flat 500-capital portfolios, and bidder accounts) for Issue `#151`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessData

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedWinnerPayoutBytes

def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

def wProgId : Pubkey := wk 2
def wCfgKey : Pubkey := wk 1
def wEpKey : Pubkey := wk 7
def wDexKey : Pubkey := wk 9
def wMktKey : Pubkey := wk 10
def wQuoteMint : Pubkey := wk 11
def wQuoteVault : Pubkey := wk 8
def wTargetMint : Pubkey := wk 5
def wTargetEscrow : Pubkey := wk 4
def wCoreProg : Pubkey := wk 14
def wBidRec : Pubkey := wk 15
def wBidder : Pubkey := wk 16
def wBidderTargetTok : Pubkey := wk 17
def wBidderQuoteTok : Pubkey := wk 18
def wOracle : Pubkey := wk 20
def wOwnerL : Pubkey := wk 21
def wPflS : Pubkey := wk 22
def wOwnerS : Pubkey := wk 23
def wForeignKey : Pubkey := wk 99
def wPflL : Pubkey := wForeignKey
def wForeignOwner : Pubkey := wCoreProg

def wRewAuth : Pubkey :=
  ⟨8858623963306406749, 624070775545099096, 16225979175004707140, 3546346270162539590⟩

def wDexVault : Pubkey :=
  ⟨2066099715004439527, 588167382605463398, 9117612801216099487, 8981074805420991563⟩

def baOfFn (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n) fun i => f i.1)

theorem baOfFn_size (n : Nat) (f : Nat → UInt8) : (baOfFn n f).size = n := by
  simp [baOfFn, ByteArray.size]

theorem baOfFn_read (n : Nat) (f : Nat → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (baOfFn n f) i = f i := by
  have hSz : i < (baOfFn n f).size := (baOfFn_size n f).symm ▸ hi
  unfold byteArrayRead
  simp only [hSz, ↓reduceDIte]
  change (Array.ofFn (n := n) fun j => f j.1)[i]'(by simpa using hi) = f i
  simp

def fnU32 (f : Nat → UInt8) (off : Nat) : UInt32 :=
  (f off).toUInt32 ||| ((f (off + 1)).toUInt32 <<< 8) |||
  ((f (off + 2)).toUInt32 <<< 16) ||| ((f (off + 3)).toUInt32 <<< 24)

def fnU64 (f : Nat → UInt8) (off : Nat) : UInt64 :=
  (fnU32 f off).toUInt64 ||| ((fnU32 f (off + 4)).toUInt64 <<< 32)

theorem baOfFn_readU32 (n : Nat) (f : Nat → UInt8) (off : Nat) (h : off + 3 < n) :
    byteArrayReadU32 (baOfFn n f) off = fnU32 f off := by
  unfold byteArrayReadU32 fnU32
  rw [baOfFn_read n f off (by omega), baOfFn_read n f (off + 1) (by omega),
    baOfFn_read n f (off + 2) (by omega), baOfFn_read n f (off + 3) (by omega)]

theorem baOfFn_readU64 (n : Nat) (f : Nat → UInt8) (off : Nat) (h : off + 7 < n) :
    byteArrayReadU64 (baOfFn n f) off = fnU64 f off := by
  unfold byteArrayReadU64 fnU64
  rw [baOfFn_readU32 n f off (by omega), baOfFn_readU32 n f (off + 4) (by omega)]

def putU8Fn (off : Nat) (v : UInt8) (f : Nat → UInt8) : Nat → UInt8 :=
  fun i => if i = off then v else f i

def putU32Fn (off : Nat) (v : UInt32) (f : Nat → UInt8) : Nat → UInt8 :=
  fun i => if off ≤ i ∧ i < off + 4 then (v >>> UInt32.ofNat (8 * (i - off))).toUInt8 else f i

def putU64Fn (off : Nat) (v : UInt64) (f : Nat → UInt8) : Nat → UInt8 :=
  fun i => if off ≤ i ∧ i < off + 8 then (v >>> UInt64.ofNat (8 * (i - off))).toUInt8 else f i

def putPkFn (off : Nat) (pk : Pubkey) (f : Nat → UInt8) : Nat → UInt8 :=
  putU64Fn (off + 24) pk.w3 (putU64Fn (off + 16) pk.w2 (putU64Fn (off + 8) pk.w1 (putU64Fn off pk.w0 f)))

def wCfgFn : Nat → UInt8 :=
  putU64Fn 368 10 (putU64Fn 344 1000000 (putU64Fn 336 100 (putU64Fn 328 11
    (putPkFn 232 splTokenProgId (putPkFn 200 wTargetEscrow (putPkFn 168 wTargetMint
    (putPkFn 136 wQuoteVault (putPkFn 104 wQuoteMint (putPkFn 72 wMktKey
    (putPkFn 40 wDexKey (putPkFn 8 wCoreProg (putU8Fn 7 6 (putU8Fn 6 6
    (putU32Fn 0 MAGIC_REWARD (fun _ => 0)))))))))))))))

def wMintFn (supply : UInt64) : Nat → UInt8 :=
  putU8Fn 45 1 (putU8Fn 44 6 (putU64Fn 36 supply (fun _ => 0)))

def wSplFn (mint owner : Pubkey) (amt : UInt64) : Nat → UInt8 :=
  putU8Fn 108 1 (putU64Fn 64 amt (putPkFn 32 owner (putPkFn 0 mint (fun _ => 0))))

def wCfgData : ByteArray := baOfFn 400 wCfgFn
def wEpData : ByteArray := baOfFn 112 (fun _ => 0)
def wBidRecData : ByteArray := baOfFn 120 (fun _ => 0)
def wQuoteMintData : ByteArray := baOfFn 82 (wMintFn 1010)
def wTargetMintData : ByteArray := baOfFn 82 (wMintFn 1000)
def wSplAcctData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  baOfFn 165 (wSplFn mint owner amt)

def wDexData0 : ByteArray :=
  wSparse 136 (wU32 Dex.magicOff.toNat MAGIC_DEX ++ [(Dex.versionOff.toNat, 2),
    (Dex.vaultBumpOff.toNat, 2), (Dex.decimalsOff.toNat, 6)] ++
    wPk Dex.quoteMintOff.toNat wQuoteMint ++ wPk Dex.vaultPdaOff.toNat wDexVault ++
    wU64 Dex.vaultBalanceOff.toNat 1000 ++ wU64 Dex.totalCapitalOff.toNat 1000)

def wMktData0 : ByteArray :=
  wSparse 464 (wU32 Market.magicOff.toNat MAGIC_MARKET ++ wU64 Market.marketIdOff.toNat 1 ++
    wPk Market.dexOff.toNat wDexKey ++ wPk Market.oracleAuthOff.toNat wOracle ++
    wU64 Market.markPriceOff.toNat 5000 ++ wU64 Market.lastOracleSlotOff.toNat 10 ++
    wU64 Market.maxStalenessOff.toNat 10 ++ wU64 Market.imBpsOff.toNat 400 ++
    wU64 Market.mmBpsOff.toNat 200 ++ wU64 Market.tradeFeeBpsOff.toNat 500 ++
    wU64 Market.maxMoveBpsOff.toNat 5000 ++ wU64 Market.maxOiOff.toNat 10000000 ++
    wU64 Market.adlLongOff.toNat ADL_ONE ++ wU64 Market.adlShortOff.toNat ADL_ONE ++
    wU64 Market.kLongOff.toNat K_ZERO ++ wU64 Market.kShortOff.toNat K_ZERO ++
    wU64 Market.minMmOff.toNat 1 ++ wPk Market.rewardRecipientOff.toNat wRewAuth)

def wPflData0 (owner : Pubkey) (cap : UInt64) : ByteArray :=
  wSparse 976 (wPflCells wDexKey owner cap)

def mkAcct (k owner : Pubkey) (data : ByteArray) : ChainAcct :=
  { key := k, owner := owner, lamports := 1, data := data, executable := false }

def mkAcctLam (k owner : Pubkey) (lam : UInt64) (data : ByteArray) : ChainAcct :=
  { key := k, owner := owner, lamports := lam, data := data, executable := false }

def wAccts0 (k : Pubkey) : Option ChainAcct :=
  if k = wCfgKey then some (mkAcct wCfgKey wProgId wCfgData)
  else if k = wEpKey then some (mkAcct wEpKey wProgId wEpData)
  else if k = wBidRec then some (mkAcctLam wBidRec wProgId 100 wBidRecData)
  else if k = wDexKey then some (mkAcct wDexKey wCoreProg wDexData0)
  else if k = wMktKey then some (mkAcct wMktKey wCoreProg wMktData0)
  else if k = wPflL then some (mkAcct wPflL wCoreProg (wPflData0 wOwnerL 500))
  else if k = wPflS then some (mkAcct wPflS wCoreProg (wPflData0 wOwnerS 500))
  else if k = wQuoteMint then some (mkAcct wQuoteMint splTokenProgId wQuoteMintData)
  else if k = wTargetMint then some (mkAcct wTargetMint splTokenProgId wTargetMintData)
  else if k = wDexVault then
    some (mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000))
  else if k = wQuoteVault then
    some (mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10))
  else if k = wTargetEscrow then
    some (mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0))
  else if k = wBidder then some (mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty)
  else if k = wBidderTargetTok then
    some (mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510))
  else if k = wBidderQuoteTok then
    some (mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0))
  else none

private theorem dite_step {P : Prop} [Decidable P] {a b : Option ChainAcct}
    (C : Option ChainAcct → Prop) (h1 : P → C a) (h2 : ¬ P → C b) :
    C (if P then a else b) := by
  by_cases h : P
  · exact (ite_eq_left h).symm ▸ h1 h
  · exact (ite_eq_right h).symm ▸ h2 h

private theorem wAccts0_elim (k : Pubkey) (C : Option ChainAcct → Prop)
    (h1 : k = wCfgKey → C (some (mkAcct wCfgKey wProgId wCfgData)))
    (h2 : k = wEpKey → C (some (mkAcct wEpKey wProgId wEpData)))
    (h3 : k = wBidRec → C (some (mkAcctLam wBidRec wProgId 100 wBidRecData)))
    (h4 : k = wDexKey → C (some (mkAcct wDexKey wCoreProg wDexData0)))
    (h5 : k = wMktKey → C (some (mkAcct wMktKey wCoreProg wMktData0)))
    (h6 : k = wPflL → C (some (mkAcct wPflL wCoreProg (wPflData0 wOwnerL 500))))
    (h7 : k = wPflS → C (some (mkAcct wPflS wCoreProg (wPflData0 wOwnerS 500))))
    (h8 : k = wQuoteMint → C (some (mkAcct wQuoteMint splTokenProgId wQuoteMintData)))
    (h9 : k = wTargetMint → C (some (mkAcct wTargetMint splTokenProgId wTargetMintData)))
    (h10 : k = wDexVault →
      C (some (mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000))))
    (h11 : k = wQuoteVault →
      C (some (mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10))))
    (h12 : k = wTargetEscrow →
      C (some (mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0))))
    (h13 : k = wBidder → C (some (mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty)))
    (h14 : k = wBidderTargetTok →
      C (some (mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510))))
    (h15 : k = wBidderQuoteTok →
      C (some (mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0))))
    (hN : C none) : C (wAccts0 k) :=
  dite_step C h1 fun _ => dite_step C h2 fun _ => dite_step C h3 fun _ =>
  dite_step C h4 fun _ => dite_step C h5 fun _ => dite_step C h6 fun _ =>
  dite_step C h7 fun _ => dite_step C h8 fun _ => dite_step C h9 fun _ =>
  dite_step C h10 fun _ => dite_step C h11 fun _ => dite_step C h12 fun _ =>
  dite_step C h13 fun _ => dite_step C h14 fun _ => dite_step C h15 fun _ => hN

private theorem key_of_some {k k' : Pubkey} {a x : ChainAcct}
    (hx : x.key = k') (hk : k = k') (h : some x = some a) : a.key = k :=
  (congrArg ChainAcct.key (Option.some.inj h)).symm.trans (hx.trans hk.symm)

private theorem wAccts0_keys (k : Pubkey) (a : ChainAcct) : wAccts0 k = some a → a.key = k :=
  wAccts0_elim k (fun o => o = some a → a.key = k)
    (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl)
    (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl)
    (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl) (key_of_some rfl)
    (fun h => nomatch h)

def wDb0 : AccountDb :=
  { accts := wAccts0, slot := 10, keysConsistent := wAccts0_keys }

def wLayout0 : RewardDbLayout :=
  { progId := wProgId, cfgKey := wCfgKey, quoteVaultKey := wQuoteVault, targetEscrowKey := wTargetEscrow,
    activeEpoch? := none, activeReceipts := [], settledEpochs := [] }

def wStartTx : RewardDbTxn :=
  { metas :=
      [ ⟨wCfgKey, true⟩, ⟨wEpKey, true⟩, ⟨wDexKey, true⟩, ⟨wMktKey, true⟩, ⟨wRewAuth, false⟩,
        ⟨wQuoteMint, false⟩, ⟨wDexVault, true⟩, ⟨wQuoteVault, true⟩, ⟨splTokenProgId, false⟩,
        ⟨wCoreProg, false⟩ ]
    signers := []
    ix := ByteArray.mk #[1] }

theorem wIdsDistinct : CoreProgramIdsDistinct wLayout0 wCoreProg := by
  unfold CoreProgramIdsDistinct
  decide

theorem wRewAuthPda :
    pdaDerive (pda3SeedsBytes TAG_REW_AUTH wCfgKey 0) (pubkeyToBytes wProgId) = pubkeyToBytes wRewAuth := by
  decide +kernel

theorem wRewAuthOffCurve : ConcreteIsOffCurvePda wRewAuth := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem wDexVaultPda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT wDexKey 2) (pubkeyToBytes wCoreProg) = pubkeyToBytes wDexVault := by
  decide +kernel

theorem wDexVaultOffCurve : ConcreteIsOffCurvePda wDexVault := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

private theorem dbOwner_eq_map (c : AccountDb) (k : Pubkey) :
    dbOwner c k = ((c.accts k).map ChainAcct.owner).getD Pubkey.zero := by
  unfold dbOwner Chain.acctOrEmpty
  cases c.accts k
  · rfl
  · rfl

private theorem acctSize_of_match (c : AccountDb) (k : Pubkey)
    (h : match c.accts k with | some a => a.data.size ≤ 976 | none => True) :
    (c.acctOrEmpty k).data.size ≤ 976 := by
  unfold Chain.acctOrEmpty
  cases hk : c.accts k with
  | none => exact Nat.zero_le _
  | some a =>
    rw [hk] at h
    exact h

theorem wDb0_owner_cases (k : Pubkey) :
    dbOwner wDb0 k = wProgId → k = wCfgKey ∨ k = wEpKey ∨ k = wBidRec := by
  rw [dbOwner_eq_map]
  exact wAccts0_elim k (fun o => (o.map ChainAcct.owner).getD Pubkey.zero = wProgId →
      k = wCfgKey ∨ k = wEpKey ∨ k = wBidRec)
    (fun hk _ => Or.inl hk) (fun hk _ => Or.inr (Or.inl hk)) (fun hk _ => Or.inr (Or.inr hk))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun h => absurd h (by decide))

theorem wDb0_size_le (k : Pubkey) : (wDb0.acctOrEmpty k).data.size ≤ 976 := by
  apply acctSize_of_match wDb0 k
  have hS {ba : ByteArray} {n : Nat} (he : ba.size = n) (hn : n ≤ 976) : ba.size ≤ 976 := he ▸ hn
  have hCfg : wCfgData.size = 400 := baOfFn_size 400 wCfgFn
  have hEp : wEpData.size = 112 := baOfFn_size 112 _
  have hBr : wBidRecData.size = 120 := baOfFn_size 120 _
  have hQm : wQuoteMintData.size = 82 := baOfFn_size 82 _
  have hTm : wTargetMintData.size = 82 := baOfFn_size 82 _
  have hSp (m o : Pubkey) (a : UInt64) : (wSplAcctData m o a).size = 165 := baOfFn_size 165 _
  have hDx : wDexData0.size = 136 := wSparse_size 136 _
  have hMk : wMktData0.size = 464 := wSparse_size 464 _
  have hPf (o : Pubkey) (c : UInt64) : (wPflData0 o c).size = 976 := wSparse_size 976 _
  exact wAccts0_elim k (fun o => match o with | some a => a.data.size ≤ 976 | none => True)
    (fun _ => hS hCfg (by decide)) (fun _ => hS hEp (by decide)) (fun _ => hS hBr (by decide))
    (fun _ => hS hDx (by decide)) (fun _ => hS hMk (by decide))
    (fun _ => hS (hPf _ _) (by decide)) (fun _ => hS (hPf _ _) (by decide))
    (fun _ => hS hQm (by decide)) (fun _ => hS hTm (by decide))
    (fun _ => hS (hSp _ _ _) (by decide)) (fun _ => hS (hSp _ _ _) (by decide))
    (fun _ => hS (hSp _ _ _) (by decide)) (fun _ => Nat.zero_le _)
    (fun _ => hS (hSp _ _ _) (by decide)) (fun _ => hS (hSp _ _ _) (by decide)) trivial

end Percolator.Verify.TypedRewardOpenWitnessData

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessData."
