import Percolator.Verify.AbstractRewardOpenTrace
import Percolator.Verify.TypedWinnerPayoutBytes

/-!
Concrete witness keys, byte images, `wAccts0List`/`wDb0`, layout `wLayout0`, and PDA checks
for the Core+Reward-consistent Percolator Issue `#151` real-funding witness.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessData

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.TypedWinnerPayoutBytes
open Percolator.Verify.AbstractRewardOpenDefs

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

def wAccts0List : List ChainAcct :=
  [ mkAcct wCfgKey wProgId wCfgData
  , mkAcct wEpKey wProgId wEpData
  , mkAcctLam wBidRec wProgId 100 wBidRecData
  , mkAcct wDexKey wCoreProg wDexData0
  , mkAcct wMktKey wCoreProg wMktData0
  , mkAcct wPflL wCoreProg (wPflData0 wOwnerL 500)
  , mkAcct wPflS wCoreProg (wPflData0 wOwnerS 500)
  , mkAcct wQuoteMint splTokenProgId wQuoteMintData
  , mkAcct wTargetMint splTokenProgId wTargetMintData
  , mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000)
  , mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10)
  , mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0)
  , mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty
  , mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510)
  , mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0) ]

def wAccts0 (k : Pubkey) : Option ChainAcct := wAccts0List.find? (·.key == k)

private theorem wAccts0_keys (k : Pubkey) (a : ChainAcct) : wAccts0 k = some a → a.key = k :=
  fun h => beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h)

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

private theorem acct_list_cons {P : ChainAcct → Prop} {x : ChainAcct} {xs : List ChainAcct}
    (hx : P x) (hxs : ∀ a ∈ xs, P a) : ∀ a ∈ x :: xs, P a :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ hx) (hxs _)

private theorem acct_ok_prog {k owner : Pubkey} {lam : UInt64} {d : ByteArray} {n : Nat}
    (hk : k = wCfgKey ∨ k = wEpKey ∨ k = wBidRec) (hd : d.size = n) (hn : n ≤ 976) :
    let a : ChainAcct := { key := k, owner := owner, lamports := lam, data := d, executable := false }
    (a.owner = wProgId → a.key = wCfgKey ∨ a.key = wEpKey ∨ a.key = wBidRec) ∧ a.data.size ≤ 976 :=
  ⟨fun _ => hk, hd.symm ▸ hn⟩

private theorem acct_ok_other {k owner : Pubkey} {lam : UInt64} {d : ByteArray} {n : Nat}
    (ho : owner ≠ wProgId) (hd : d.size = n) (hn : n ≤ 976) :
    let a : ChainAcct := { key := k, owner := owner, lamports := lam, data := d, executable := false }
    (a.owner = wProgId → a.key = wCfgKey ∨ a.key = wEpKey ∨ a.key = wBidRec) ∧ a.data.size ≤ 976 :=
  ⟨fun h => False.elim (ho h), hd.symm ▸ hn⟩

private theorem wAccts0_props : ∀ a ∈ wAccts0List,
    (a.owner = wProgId → a.key = wCfgKey ∨ a.key = wEpKey ∨ a.key = wBidRec) ∧ a.data.size ≤ 976 := by
  have hSp (m o : Pubkey) (amt : UInt64) : (wSplAcctData m o amt).size = 165 := baOfFn_size 165 _
  dsimp only [wAccts0List, mkAcct, mkAcctLam]
  refine acct_list_cons (acct_ok_prog (.inl rfl) (baOfFn_size 400 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_prog (.inr (.inl rfl)) (baOfFn_size 112 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_prog (.inr (.inr rfl)) (baOfFn_size 120 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (wSparse_size 136 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (wSparse_size 464 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (wSparse_size 976 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (wSparse_size 976 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (baOfFn_size 82 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (baOfFn_size 82 _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (hSp _ _ _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (hSp _ _ _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (hSp _ _ _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) rfl (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (hSp _ _ _) (by decide)) ?_
  refine acct_list_cons (acct_ok_other (by decide) (hSp _ _ _) (by decide)) ?_
  exact fun _ h => False.elim (List.not_mem_nil h)

theorem wDb0_owner_cases (k : Pubkey) :
    dbOwner wDb0 k = wProgId → k = wCfgKey ∨ k = wEpKey ∨ k = wBidRec := by
  intro h
  unfold dbOwner Chain.acctOrEmpty wDb0 at h
  dsimp only at h
  cases hk : wAccts0 k with
  | none =>
    rw [hk] at h
    dsimp only at h
    exact absurd h (by decide)
  | some a =>
    rw [hk] at h
    dsimp only at h
    rw [← wAccts0_keys k a hk]
    exact (wAccts0_props a (List.mem_of_find?_eq_some hk)).1 h

theorem wDb0_size_le (k : Pubkey) : (wDb0.acctOrEmpty k).data.size ≤ 976 := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  cases hk : wAccts0 k with
  | none => exact Nat.zero_le _
  | some a => exact (wAccts0_props a (List.mem_of_find?_eq_some hk)).2

end Percolator.Verify.AbstractRewardOpenWitnessData

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessData."
