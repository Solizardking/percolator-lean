import Percolator.Verify.TypedInsDelayedExitTxGeom
import Percolator.Verify.TypedInsDelayedExitStepsA
import LeanSVM.Verify.Hygiene

/-!
# Concrete Fixture `ByteArray` Field Readbacks & `FixtureWdInputs` (Issue #148)

Proves all flat `ByteArray` field readbacks on `fPoolData`, `fDexData`, `fMktData`, `fMintData`,
`fTokData`, and `ByteArray.mk #[2] ++ wWord burn`, plus `fInsPool_pda` and `fInsPool_offCurve`,
without ever evaluating `serializeMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCommonBytes

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsDelayedExitFixture

theorem fInsPool_pda :
    pdaDerive (insSeedBytes (poolTag 0) fMktKey 0 2800 1) (pubkeyToBytes fModProg) =
      pubkeyToBytes fInsPool := by decide +kernel

theorem fInsPool_offCurve : ConcreteIsOffCurvePda fInsPool := by
  change ed25519IsOffCurve fInsPool = true
  decide +kernel

theorem fBufPool_tryFindPda :
    tryFindPda (u64ToLeBytes (poolTag 1) ++ pubkeyToBytes fMktKey ++
      u64ToLeBytes 0 ++ u64ToLeBytes 2800) (pubkeyToBytes fModProg) =
      some (pubkeyToBytes fBufPool, 254) := by decide +kernel

theorem fBufPool_offCurve : ConcreteIsOffCurvePda fBufPool := by
  change ed25519IsOffCurve fBufPool = true
  decide +kernel

theorem fOwnerA_onCurve : ¬ ConcreteIsOffCurvePda fOwnerA := by
  change ed25519IsOffCurve fOwnerA ≠ true
  decide +kernel

theorem fOwnerB_onCurve : ¬ ConcreteIsOffCurvePda fOwnerB := by
  change ed25519IsOffCurve fOwnerB ≠ true
  decide +kernel

theorem byteArrayReadU64_ix2_wWord {b : UInt64} (hb : b = 100 ∨ b = 400) :
    byteArrayReadU64 (ByteArray.mk #[2] ++ wWord b) 1 = b := by
  rcases hb with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem fPoolData_fields {totSh : UInt64} (h : totSh = 2000 ∨ totSh = 1900) :
    let d := fPoolData 0 1 totSh
    d.size = 168 ∧
    byteArrayRead d InsPoolOff.bump.toNat = 1 ∧
    byteArrayRead d InsPoolOff.poolKind.toNat = 0 ∧
    byteArrayReadU32 d InsPoolOff.magic.toNat = MAGIC_INS_POOL ∧
    byteArrayReadU64 d InsPoolOff.cooldownSlots.toNat = 0 ∧
    byteArrayReadU64 d InsPoolOff.totalShares.toNat = totSh ∧
    byteArrayReadPubkey d InsPoolOff.percolatorProg.toNat = fCoreProg ∧
    byteArrayReadPubkey d InsPoolOff.dex.toNat = fDexKey ∧
    byteArrayReadPubkey d InsPoolOff.market.toNat = fMktKey ∧
    byteArrayReadPubkey d InsPoolOff.quoteMint.toNat = fMintKey ∧
    byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat = 2800 ∧
    byteArrayReadU64 d InsPoolOff.marketId.toNat = 7 := by
  rcases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem fDexData_fields {dexVlt dexIns : UInt64}
    (hv : dexVlt = 6000 ∨ dexVlt = 5800) (hi : dexIns = 4000 ∨ dexIns = 3800) :
    let d := fDexData dexVlt dexIns
    d.size = 136 ∧
    byteArrayReadU32 d DexOff.magic.toNat = MAGIC_DEX ∧
    byteArrayRead d DexOff.vaultBump.toNat = 255 ∧
    byteArrayRead d DexOff.decimals.toNat = 6 ∧
    byteArrayReadPubkey d DexOff.quoteMint.toNat = fMintKey ∧
    byteArrayReadPubkey d DexOff.vaultPda.toNat = fVaultKey ∧
    byteArrayReadU64 d DexOff.vaultBalance.toNat = dexVlt ∧
    byteArrayReadU64 d DexOff.totalInsurance.toNat = dexIns := by
  rcases hv with rfl | rfl
  · rcases hi with rfl | rfl
    · decide +kernel
    · decide +kernel
  · rcases hi with rfl | rfl
    · decide +kernel
    · decide +kernel

theorem fMktData_fields {insCash : UInt64} (h : insCash = 4000 ∨ insCash = 3800) :
    let d := fMktData insCash
    d.size = 464 ∧
    byteArrayReadU32 d MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadU64 d MktOff.marketId.toNat = 7 ∧
    byteArrayReadPubkey d MktOff.dex.toNat = fDexKey ∧
    byteArrayReadU64 d (poolCashOff 0).toNat = insCash ∧
    byteArrayReadPubkey d (poolAuthOff 0).toNat = fInsPool := by
  rcases h with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem fMintData_fields :
    fMintData.size = 82 ∧
    byteArrayRead fMintData 44 = 6 ∧
    byteArrayRead fMintData 45 = 1 := by decide +kernel

theorem fTokData_fields {auth : Pubkey} {bal : UInt64}
    (ha : auth = fVaultKey ∨ auth = fOwnerA ∨ auth = fOwnerB)
    (hb : bal = 10000 ∨ bal = 9800 ∨ bal = 100 ∨ bal = 5000 ∨ bal = 5200) :
    let d := fTokData auth bal
    d.size = 165 ∧
    byteArrayReadPubkey d 0 = fMintKey ∧
    byteArrayReadPubkey d 32 = auth ∧
    byteArrayReadU64 d 64 = bal ∧
    byteArrayReadU32 d 72 = 0 ∧
    byteArrayRead d 108 = 1 ∧
    byteArrayReadU32 d 109 = 0 := by
  rcases ha with rfl | rfl | rfl
  all_goals
    rcases hb with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

/-- Concrete 10-slot account assumptions for an Insurance Op 2 (`Withdraw`) tx on our fixture. -/
structure FixtureWdInputs (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (recKey ownerKey destKey : Pubkey) (recData : ByteArray)
    (insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64) : Prop where
  bounds : AgaveTxBounds c metas sg ix
  metasEq : metas =
    [⟨fInsPool, true⟩, ⟨recKey, true⟩, ⟨ownerKey, false⟩, ⟨fDexKey, true⟩, ⟨fMktKey, true⟩,
     ⟨destKey, true⟩, ⟨fMintKey, false⟩, ⟨fVaultKey, true⟩, ⟨splTokenProgId, false⟩,
     ⟨fCoreProg, false⟩]
  sgEq : sg = [ownerKey]
  ixEq : ix = ByteArray.mk #[2] ++ wWord burn
  nd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
    rw [txAccSpecs_length, metasEq]
    exact k.isLt)).isDup = false
  keysNodup : [fDexKey, fMktKey, fInsPool, destKey, fMintKey, fVaultKey, splTokenProgId].Nodup
  a0 : c.accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 totSh))
  a1 : c.accts recKey = some (wAcct recKey fModProg recData)
  a2 : c.accts ownerKey = some (wAcct ownerKey systemProgId .empty)
  a3 : c.accts fDexKey = some (wAcct fDexKey fCoreProg (fDexData dexVlt dexIns))
  a4 : c.accts fMktKey = some (wAcct fMktKey fCoreProg (fMktData insCash))
  a5 : c.accts destKey = some (wAcct destKey splTokenProgId (fTokData ownerKey destBal))
  a6 : c.accts fMintKey = some (wAcct fMintKey splTokenProgId fMintData)
  a7 : c.accts fVaultKey = some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal))
  a8 : c.accts splTokenProgId = some (wAcct splTokenProgId systemProgId .empty)
  a9 : c.accts fCoreProg = some (wAcct fCoreProg systemProgId .empty)
  recSz : recData.size = 136
  recMag : byteArrayReadU32 recData InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPool : byteArrayReadPubkey recData InsRecOff.pool.toNat = fInsPool
  recOwner : byteArrayReadPubkey recData InsRecOff.owner.toNat = ownerKey
  burnOk : burn = 100 ∨ burn = 400
  ownerOk : ownerKey = fVaultKey ∨ ownerKey = fOwnerA ∨ ownerKey = fOwnerB
  destBalOk : destBal = 10000 ∨ destBal = 9800 ∨ destBal = 100 ∨ destBal = 5000 ∨ destBal = 5200
  vltSplOk : vltSplBal = 10000 ∨ vltSplBal = 9800 ∨ vltSplBal = 100 ∨ vltSplBal = 5000 ∨ vltSplBal = 5200
  insCashOk : insCash = 4000 ∨ insCash = 3800
  totShOk : totSh = 2000 ∨ totSh = 1900
  dexInsOk : dexIns = 4000 ∨ dexIns = 3800
  dexVltOk : dexVlt = 6000 ∨ dexVlt = 5800
  burnPos : 0 < burn
  curLeTot : byteArrayReadU64 recData InsRecOff.shares.toNat ≤ totSh
  burnLeCur : burn ≤ byteArrayReadU64 recData InsRecOff.shares.toNat
  totPos : 0 < totSh
  payoutPos : 0 < payout
  payoutLeCash : payout.toNat ≤ insCash.toNat
  payoutLeDexIns : payout.toNat ≤ dexIns.toNat
  payoutLeDexVlt : payout.toNat ≤ dexVlt.toNat
  payoutLeVault : payout.toNat ≤ vltSplBal.toNat
  destNoWrap : destBal.toNat + payout.toNat < 2 ^ 64

#print axioms fInsPool_pda
#print axioms fInsPool_offCurve
#print axioms fBufPool_tryFindPda
#print axioms fBufPool_offCurve
#print axioms fOwnerA_onCurve
#print axioms fOwnerB_onCurve
#print axioms fPoolData_fields
#print axioms fDexData_fields
#print axioms fMktData_fields
#print axioms fTokData_fields

end Percolator.Verify.TypedInsDelayedExitCommonBytes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCommonBytes."
