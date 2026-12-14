import Percolator.Verify.TypedRewardOpenTrace
import Percolator.Verify.TypedRewardOpenWitnessCpi

/-!
Concrete witness keys, byte-function account images, and persistent databases `wDb0` / `wDb1`
for the Percolator Issue `#151` real-funding open-world non-vacuity witness.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessData

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs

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
def wForeignKey : Pubkey := wk 99
def wForeignOwner : Pubkey := wk 77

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

def wDexFn (vBal totRew : UInt64) : Nat → UInt8 :=
  putU64Fn 120 totRew (putU64Fn 88 vBal (putPkFn 40 wDexVault (putPkFn 8 wQuoteMint
    (putU8Fn 6 6 (putU8Fn 5 2 (putU8Fn 4 2 (putU32Fn 0 MAGIC_DEX (fun _ => 0))))))))

def wMktFn (rewAcc : UInt64) : Nat → UInt8 :=
  putPkFn 312 wRewAuth (putU64Fn 304 rewAcc (putPkFn 16 wDexKey (putU32Fn 0 MAGIC_MARKET (fun _ => 0))))

def wMintFn : Nat → UInt8 :=
  putU8Fn 45 1 (putU8Fn 44 6 (fun _ => 0))

def wSplFn (mint owner : Pubkey) (amt : UInt64) : Nat → UInt8 :=
  putU8Fn 108 1 (putU64Fn 64 amt (putPkFn 32 owner (putPkFn 0 mint (fun _ => 0))))

def wCfgData : ByteArray := baOfFn 400 wCfgFn
def wEpData : ByteArray := baOfFn 112 (fun _ => 0)
def wDexData (vBal totRew : UInt64) : ByteArray := baOfFn 136 (wDexFn vBal totRew)
def wMktData (rewAcc : UInt64) : ByteArray := baOfFn 464 (wMktFn rewAcc)
def wMintData : ByteArray := baOfFn 82 wMintFn
def wSplAcctData (mint owner : Pubkey) (amt : UInt64) : ByteArray := baOfFn 165 (wSplFn mint owner amt)

def mkAcct (k owner : Pubkey) (data : ByteArray) : ChainAcct :=
  { key := k, owner := owner, lamports := 1, data := data, executable := false }

def wAccts (vBal totRew rewAcc : UInt64) (fd : ByteArray) (k : Pubkey) : Option ChainAcct :=
  if k == wCfgKey then some (mkAcct wCfgKey wProgId wCfgData)
  else if k == wEpKey then some (mkAcct wEpKey wProgId wEpData)
  else if k == wDexKey then some (mkAcct wDexKey wCoreProg (wDexData vBal totRew))
  else if k == wMktKey then some (mkAcct wMktKey wCoreProg (wMktData rewAcc))
  else if k == wQuoteMint then some (mkAcct wQuoteMint splTokenProgId wMintData)
  else if k == wDexVault then some (mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault vBal))
  else if k == wQuoteVault then some (mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10))
  else if k == wTargetEscrow then some (mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0))
  else if k == wForeignKey then some (mkAcct wForeignKey wForeignOwner fd)
  else none

private theorem wAccts_cases (v t r : UInt64) (fd : ByteArray) (k : Pubkey) :
    (k = wCfgKey ∧ wAccts v t r fd k = some (mkAcct wCfgKey wProgId wCfgData)) ∨
    (k = wEpKey ∧ wAccts v t r fd k = some (mkAcct wEpKey wProgId wEpData)) ∨
    (k = wDexKey ∧ wAccts v t r fd k = some (mkAcct wDexKey wCoreProg (wDexData v t))) ∨
    (k = wMktKey ∧ wAccts v t r fd k = some (mkAcct wMktKey wCoreProg (wMktData r))) ∨
    (k = wQuoteMint ∧ wAccts v t r fd k = some (mkAcct wQuoteMint splTokenProgId wMintData)) ∨
    (k = wDexVault ∧ wAccts v t r fd k = some (mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault v))) ∨
    (k = wQuoteVault ∧
      wAccts v t r fd k = some (mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10))) ∨
    (k = wTargetEscrow ∧
      wAccts v t r fd k = some (mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0))) ∨
    (k = wForeignKey ∧ wAccts v t r fd k = some (mkAcct wForeignKey wForeignOwner fd)) ∨
    wAccts v t r fd k = none := by
  unfold wAccts
  cases h1 : (k == wCfgKey)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : (k == wEpKey)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : (k == wDexKey)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : (k == wMktKey)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h5 : (k == wQuoteMint)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h6 : (k == wDexVault)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases h7 : (k == wQuoteVault)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h8 : (k == wTargetEscrow)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases h9 : (k == wForeignKey)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))))))
                  · simp only [↓reduceIte]
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl ⟨beq_iff_eq.mp h9, trivial⟩))))))))
                · simp only [↓reduceIte]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨beq_iff_eq.mp h8, trivial⟩)))))))
              · simp only [↓reduceIte]
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h7, trivial⟩))))))
            · simp only [↓reduceIte]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h6, trivial⟩)))))
          · simp only [↓reduceIte]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h5, trivial⟩))))
        · simp only [↓reduceIte]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h4, trivial⟩)))
      · simp only [↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h3, trivial⟩))
    · simp only [↓reduceIte]
      exact Or.inr (Or.inl ⟨beq_iff_eq.mp h2, trivial⟩)
  · simp only [↓reduceIte]
    exact Or.inl ⟨beq_iff_eq.mp h1, trivial⟩

private theorem wAccts_keys (v t r : UInt64) (fd : ByteArray) (k : Pubkey) (a : ChainAcct) :
    wAccts v t r fd k = some a → a.key = k := by
  intro h
  rcases wAccts_cases v t r fd k with ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ |
    ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | hE
  all_goals rw [hE] at h
  all_goals cases h
  all_goals rfl

def mkWDb (vBal totRew rewAcc : UInt64) (fd : ByteArray) : AccountDb :=
  { accts := wAccts vBal totRew rewAcc fd
    slot := 10
    keysConsistent := wAccts_keys vBal totRew rewAcc fd }

def wDb0 : AccountDb := mkWDb 500 0 0 (ByteArray.mk #[1])
def wDb1 : AccountDb := mkWDb 1000 500 500 (ByteArray.mk #[2, 3, 4])

def wLayout0 : RewardDbLayout :=
  { progId := wProgId, cfgKey := wCfgKey, quoteVaultKey := wQuoteVault, targetEscrowKey := wTargetEscrow,
    activeEpoch? := none, activeReceipts := [], settledEpochs := [] }

def wStartTx : RewardDbTxn :=
  { metas :=
      [ { key := wCfgKey, isWritable := true },
        { key := wEpKey, isWritable := true },
        { key := wDexKey, isWritable := true },
        { key := wMktKey, isWritable := true },
        { key := wRewAuth, isWritable := false },
        { key := wQuoteMint, isWritable := false },
        { key := wDexVault, isWritable := true },
        { key := wQuoteVault, isWritable := true },
        { key := splTokenProgId, isWritable := false },
        { key := wCoreProg, isWritable := false } ]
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

theorem wForeignMutated : dbData wDb1 wForeignKey ≠ dbData wDb0 wForeignKey := by
  have hF (v t r : UInt64) (fd : ByteArray) :
      (mkWDb v t r fd).acctOrEmpty wForeignKey = mkAcct wForeignKey wForeignOwner fd := by
    unfold Chain.acctOrEmpty mkWDb wAccts
    simp [show (wForeignKey == wCfgKey) = false by decide, show (wForeignKey == wEpKey) = false by decide,
      show (wForeignKey == wDexKey) = false by decide, show (wForeignKey == wMktKey) = false by decide,
      show (wForeignKey == wQuoteMint) = false by decide, show (wForeignKey == wDexVault) = false by decide,
      show (wForeignKey == wQuoteVault) = false by decide, show (wForeignKey == wTargetEscrow) = false by decide]
  intro h
  have hSz := congrArg ByteArray.size h
  unfold dbData wDb1 wDb0 at hSz
  rw [hF, hF] at hSz
  change (ByteArray.mk #[2, 3, 4]).size = (ByteArray.mk #[1]).size at hSz
  exact absurd hSz (by decide)

theorem wDb_owner_cases (v t r : UInt64) (fd : ByteArray) (k : Pubkey) :
    dbOwner (mkWDb v t r fd) k = wProgId → k = wCfgKey ∨ k = wEpKey := by
  intro hOwn
  unfold dbOwner Chain.acctOrEmpty mkWDb at hOwn
  dsimp only at hOwn
  rcases wAccts_cases v t r fd k with ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ |
    ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | hE
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals
    rw [hE] at hOwn
    dsimp only [mkAcct] at hOwn
    exact absurd hOwn (by decide)

end Percolator.Verify.TypedRewardOpenWitnessData

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessData."
