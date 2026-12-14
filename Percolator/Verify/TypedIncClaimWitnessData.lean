import Percolator.Verify.TypedIncClaimStory

/-!
# Concrete Keys, Account Data, and Chain Fixtures for Two-LP Witness (Issue #156)

Defines concrete keys (including canonical bump-`255` PDAs for `incAuth`, `target`, `pool`,
`chkA`, `chkB`, and genuine on-curve Ed25519 LP signer keys `wOwnerA`, `wOwnerB`), serialized
account payloads, and the concrete chains `wCInit → wC0 → wC0S → wC1 → wC2 → wC3`.
-/

namespace Percolator.Verify.TypedIncClaimWitnessData

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimLayout

def wProg : Pubkey := ⟨4369, 0, 0, 0⟩
def wCfgKey : Pubkey := ⟨8197, 0, 0, 0⟩
def wAuthKey : Pubkey := ⟨4500585867866943620, 17429684433323531533, 13929857618175798871, 8437743438892061585⟩
def wTgtUnd : Pubkey := ⟨12291, 0, 0, 0⟩
def wTgtKey : Pubkey := ⟨11545391494940895658, 1455597240701186274, 3101388273005338989, 18441652427868983737⟩
def wPoolKey : Pubkey := ⟨546552255030810707, 10230075417705403983, 3593666993457704688, 3790229413939059310⟩
def wRecA : Pubkey := ⟨16387, 0, 0, 0⟩
def wChkA : Pubkey := ⟨671351008030806851, 7766339289659235901, 3688271754618667108, 2793117827139962824⟩
def wRecB : Pubkey := ⟨16393, 0, 0, 0⟩
def wChkB : Pubkey := ⟨3863006560359824358, 11245913722329635965, 17042656660858242275, 4514860806658303410⟩
def wRecProg : Pubkey := ⟨0x5001, 0, 0, 0⟩
def wOwnerA : Pubkey :=
  ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩
def wOwnerB : Pubkey :=
  ⟨6523820202207428669, 13582323546524923794, 10130500117139855516, 893670041354358208⟩
def wMintKey : Pubkey := ⟨0x7001, 0, 0, 0⟩
def wDestA : Pubkey := ⟨0x8001, 0, 0, 0⟩
def wDestB : Pubkey := ⟨0x8002, 0, 0, 0⟩

def wCfg : IncPoolCfg :=
  { incProg := wProg, cfgKey := wCfgKey, targetKey := wTgtKey, poolKey := wPoolKey,
    mintKey := wMintKey, incAuthKey := wAuthKey, epoch := 0, bump := 255 }

private def setU8 (b : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if h : off < b.size then b.set off v h else b

private def setU32 (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let b := setU8 b off v.toUInt8
  let b := setU8 b (off + 1) (v >>> 8).toUInt8
  let b := setU8 b (off + 2) (v >>> 16).toUInt8
  setU8 b (off + 3) (v >>> 24).toUInt8

private def setU64 (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let b := setU32 b off v.toUInt32
  setU32 b (off + 4) (v >>> 32).toUInt32

private def setPk (b : ByteArray) (off : Nat) (k : Pubkey) : ByteArray :=
  let b := setU64 b off k.w0
  let b := setU64 b (off + 8) k.w1
  let b := setU64 b (off + 16) k.w2
  setU64 b (off + 24) k.w3

def wCfgData : ByteArray :=
  let b := ByteArray.mk (Array.replicate 208 0)
  let b := setU32 b 0 INC_CFG_MAGIC
  let b := setU8 b 5 255
  let b := setPk b 8 wMintKey
  let b := setU64 b 104 100
  let b := setU64 b 120 1000
  let b := setU64 b 128 10
  let b := setU64 b 136 100
  setU64 b 160 BPS_DEN

def wTgtData : ByteArray :=
  let b := ByteArray.mk (Array.replicate 144 0)
  let b := setU32 b 0 INC_TARGET_MAGIC
  let b := setU8 b 4 0
  let b := setPk b 8 wCfgKey
  let b := setPk b 40 wTgtUnd
  let b := setPk b 72 wRecProg
  setU64 b 104 BPS_DEN

def wEmptyPoolData : ByteArray := ByteArray.mk (Array.replicate 104 0)

def wPoolData (totalScore : UInt64) : ByteArray :=
  let b := ByteArray.mk (Array.replicate 104 0)
  let b := setU32 b 0 INC_POOL_MAGIC
  let b := setPk b 8 wCfgKey
  let b := setU64 b 40 0
  let b := setU64 b 48 100
  let b := setU64 b 56 totalScore
  let b := setU64 b 64 0
  setPk b 72 wTgtKey

def wEmptyChkData : ByteArray := ByteArray.mk (Array.replicate 160 0)

def wChkData (recKey ownerKey : Pubkey) (score : UInt64) : ByteArray :=
  let b := ByteArray.mk (Array.replicate 160 0)
  let b := setU32 b 0 INC_CHK_MAGIC
  let b := setU8 b 4 0
  let b := setPk b 8 wCfgKey
  let b := setPk b 40 wTgtKey
  let b := setPk b 72 recKey
  let b := setPk b 104 ownerKey
  let b := setU64 b 136 0
  let b := setU64 b 144 110
  setU64 b 152 score

def wRecData (owner : Pubkey) (shares : UInt64) : ByteArray :=
  let b := ByteArray.mk (Array.replicate 152 0)
  let b := setU32 b 0 VAULT_RECEIPT_MAGIC
  let b := setPk b 8 wTgtUnd
  let b := setPk b 40 owner
  let b := setU64 b 72 shares
  setU64 b 104 100

def wMintData : ByteArray :=
  let b := ByteArray.mk (Array.replicate 82 0)
  let b := setU32 b 0 1
  let b := setPk b 4 wAuthKey
  setU8 b 45 1

def wTokData (owner : Pubkey) : ByteArray :=
  let b := ByteArray.mk (Array.replicate 165 0)
  let b := setPk b 0 wMintKey
  let b := setPk b 32 owner
  setU8 b 108 1

def wAcctsOf (pData chkAData chkBData : ByteArray) (k : Pubkey) : Option ChainAcct :=
  if k = wCfgKey then some ⟨wCfgKey, wProg, 1, wCfgData, false⟩
  else if k = wTgtKey then some ⟨wTgtKey, wProg, 1, wTgtData, false⟩
  else if k = wPoolKey then some ⟨wPoolKey, wProg, 1, pData, false⟩
  else if k = wChkA then some ⟨wChkA, wProg, 1, chkAData, false⟩
  else if k = wChkB then some ⟨wChkB, wProg, 1, chkBData, false⟩
  else if k = wRecA then some ⟨wRecA, wRecProg, 1, wRecData wOwnerA 100, false⟩
  else if k = wRecB then some ⟨wRecB, wRecProg, 1, wRecData wOwnerB 200, false⟩
  else if k = wMintKey then some ⟨wMintKey, splTokenProgId, 1, wMintData, false⟩
  else if k = wDestA then some ⟨wDestA, splTokenProgId, 1, wTokData wOwnerA, false⟩
  else if k = wDestB then some ⟨wDestB, splTokenProgId, 1, wTokData wOwnerB, false⟩
  else none

theorem wAcctsOf_cases {pD cAD cBD : ByteArray} {k : Pubkey} {a : ChainAcct}
    (h : wAcctsOf pD cAD cBD k = some a) :
    (k = wCfgKey ∧ a = ⟨wCfgKey, wProg, 1, wCfgData, false⟩) ∨
    (k = wTgtKey ∧ a = ⟨wTgtKey, wProg, 1, wTgtData, false⟩) ∨
    (k = wPoolKey ∧ a = ⟨wPoolKey, wProg, 1, pD, false⟩) ∨
    (k = wChkA ∧ a = ⟨wChkA, wProg, 1, cAD, false⟩) ∨
    (k = wChkB ∧ a = ⟨wChkB, wProg, 1, cBD, false⟩) ∨
    (k = wRecA ∧ a = ⟨wRecA, wRecProg, 1, wRecData wOwnerA 100, false⟩) ∨
    (k = wRecB ∧ a = ⟨wRecB, wRecProg, 1, wRecData wOwnerB 200, false⟩) ∨
    (k = wMintKey ∧ a = ⟨wMintKey, splTokenProgId, 1, wMintData, false⟩) ∨
    (k = wDestA ∧ a = ⟨wDestA, splTokenProgId, 1, wTokData wOwnerA, false⟩) ∨
    (k = wDestB ∧ a = ⟨wDestB, splTokenProgId, 1, wTokData wOwnerB, false⟩) := by
  unfold wAcctsOf at h
  by_cases h1 : k = wCfgKey
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨h1, h.symm⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : k = wTgtKey
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inl ⟨h2, h.symm⟩)
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : k = wPoolKey
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨h3, h.symm⟩))
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : k = wChkA
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h.symm⟩)))
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : k = wChkB
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h.symm⟩))))
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : k = wRecA
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, h.symm⟩)))))
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : k = wRecB
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, h.symm⟩))))))
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : k = wMintKey
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, h.symm⟩)))))))
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : k = wDestA
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, h.symm⟩))))))))
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : k = wDestB
  · simp only [h10, ↓reduceIte, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10, h.symm⟩))))))))
  simp only [h10, ↓reduceIte] at h
  cases h

def mkWChain (slot : UInt64) (pData chkAData chkBData : ByteArray) : Chain :=
  { accts := wAcctsOf pData chkAData chkBData, slot := slot,
    epochStartTimestamp := 0, epoch := 0, leaderScheduleEpoch := 0, unixTimestamp := 0, rent := {},
    keysConsistent := fun _ _ h => by
      rcases wAcctsOf_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals rfl }

def wCInit : Chain := mkWChain 100 wEmptyPoolData wEmptyChkData wEmptyChkData
def wC0 : Chain := mkWChain 100 (wPoolData 0) wEmptyChkData wEmptyChkData
def wC0S : Chain := { wC0 with slot := 110 }
def wC1 : Chain := mkWChain 110 (wPoolData 100) (wChkData wRecA wOwnerA 100) wEmptyChkData
def wC2 : Chain := mkWChain 110 (wPoolData 300) (wChkData wRecA wOwnerA 100) (wChkData wRecB wOwnerB 200)
def wC3 : Chain := { wC2 with slot := 115 }

def initPoolMetas : List TxAccMeta :=
  mkMetas [(wCfgKey, false), (wTgtKey, false), (wPoolKey, true)]

def initPoolIx : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0]

def subMetas (chkKey recKey ownerKey : Pubkey) : List TxAccMeta :=
  mkMetas [(wCfgKey, false), (wTgtKey, false), (wPoolKey, true), (chkKey, true), (recKey, false), (ownerKey, false)]

def subIx : ByteArray := ByteArray.mk #[2, 0]

end Percolator.Verify.TypedIncClaimWitnessData

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimWitnessData."
