import Percolator.Verify.AbstractGovFreshLockExists
import Percolator.Verify.TypedGovCastVoteExists
import Percolator.Verify.TypedGovFinPropExists

/-!
# Canonical-PDA Governance Witness Fixture & Preservation Helpers

Provides a concrete canonical-bump-`255` governance realm (`witnessCfg`, `witnessChain0`) starting
from genesis with a fresh (`magic = 0`) voter escrow, a live open proposal (`votingEndSlot = 200`),
and canonical vote-record PDA (`bump = 254`), plus small preservation lemmas across `FreshLockPost`.
-/

namespace Percolator.Verify.TypedGovWitnessFixture

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovFreshLockRun
open Percolator.Verify.AbstractGovFreshLockCommit Percolator.Verify.AbstractGovFreshLockExists
open Percolator.Verify.TypedGovCastVoteRun Percolator.Verify.TypedGovFinPropExists

def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1,
    u64Byte v.toUInt64 2, u64Byte v.toUInt64 3]

def wU64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def wPubkey (k : Pubkey) : ByteArray :=
  wU64 k.w0 ++ wU64 k.w1 ++ wU64 k.w2 ++ wU64 k.w3

def witnessGovProg : Pubkey := ⟨1, 0, 0, 0⟩
def witnessRealm : Pubkey := ⟨2, 0, 0, 0⟩
def witnessMint : Pubkey := ⟨3, 0, 0, 0⟩
def witnessVault : Pubkey := ⟨4, 0, 0, 0⟩
def witnessEscrow : Pubkey := ⟨5, 0, 0, 0⟩
def witnessOwner : Pubkey := ⟨6, 0, 0, 0⟩
def witnessOwnerTok : Pubkey := ⟨7, 0, 0, 0⟩
def witnessProp : Pubkey := ⟨8, 0, 0, 0⟩

/-- Canonical PDA of `[TAG_GOV_ESCROW, witnessRealm]` under `witnessGovProg` (`bump = 255`). -/
def witnessEscAuth : Pubkey :=
  ⟨12391180035336799080, 11398721546018556706, 9496050264936303246, 9962452610619498007⟩

/-- Canonical PDA of `[TAG_GOV_VOTE, witnessProp, witnessOwner]` under `witnessGovProg` (`bump = 254`). -/
def witnessVoteRec : Pubkey :=
  ⟨13398024409769707066, 10855125904364143213, 10850215043561083263, 6917431014115497402⟩

def witnessCfg : GovRealmCfg where
  govProg := witnessGovProg
  realmKey := witnessRealm
  mintKey := witnessMint
  vaultKey := witnessVault
  escAuthKey := witnessEscAuth
  decimals := 6
  bump := 255

private def witnessRealmData : ByteArray :=
  wU32 GOV_REALM_MAGIC ++ ByteArray.mk #[1, 255, 0, 0] ++
    wPubkey witnessMint ++ wU64 100 ++ wU64 1 ++ wPubkey witnessVault

private def witnessMintData : ByteArray :=
  wZeros 36 ++ wU64 150 ++ ByteArray.mk #[6, 1] ++ wZeros 36

private def witnessSplTokData (tokOwner : Pubkey) (bal : UInt64) : ByteArray :=
  wPubkey witnessMint ++ wPubkey tokOwner ++ wU64 bal ++
    wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

private def witnessPropData : ByteArray :=
  wU32 GOV_PROP_MAGIC ++ ByteArray.mk #[0, 2, 0, 0] ++ wPubkey witnessRealm ++
    wU64 0 ++ wZeros 64 ++ wU64 5000 ++ wU64 200 ++ wU64 150 ++ wU64 0

private def witnessAccts : List ChainAcct :=
  [⟨witnessRealm, witnessGovProg, 1000000, witnessRealmData, false⟩,
   ⟨witnessMint, splTokenProgId, 1000000, witnessMintData, false⟩,
   ⟨witnessVault, splTokenProgId, 1000000, witnessSplTokData witnessEscAuth 0, false⟩,
   ⟨witnessEscrow, witnessGovProg, 1000000, wZeros 88, false⟩,
   ⟨witnessOwnerTok, splTokenProgId, 1000000, witnessSplTokData witnessOwner 150, false⟩,
   ⟨witnessProp, witnessGovProg, 1000000, witnessPropData, false⟩,
   ⟨witnessVoteRec, witnessGovProg, 1000000, wZeros 80, false⟩]

/-- Concrete genesis chain (`slot = 100`): fresh escrow (`magic = 0`), empty vault (`0`),
    funded `ownerTok` (`150`), and live open proposal (`votingEndSlot = 200`, `yesVotes = 0`). -/
def witnessChain0 : Chain where
  accts := fun k => witnessAccts.find? (fun a => a.key == k)
  slot := 100
  keysConsistent := by
    intro k a h
    simpa only [beq_iff_eq] using List.find?_some h

theorem witnessCfg_wf : witnessCfg.WellFormed := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change ed25519IsOffCurve witnessEscAuth = true
    decide +kernel

theorem witnessVotePda :
    tryFindPda (u32ToLeBytes TAG_GOV_VOTE ++ pubkeyToBytes witnessProp ++ pubkeyToBytes witnessOwner)
      (pubkeyToBytes witnessGovProg) = some (pubkeyToBytes witnessVoteRec, 254) := by
  decide +kernel

theorem witnessRealm_live0 : GovRealmLive witnessCfg witnessChain0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem witnessLockSrc_live0 : GovLockSourceLive witnessCfg witnessOwner witnessOwnerTok witnessChain0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals decide +kernel

theorem witnessLockKeys_distinct :
    LockKeysDistinct witnessCfg witnessEscrow witnessOwner witnessOwnerTok := by
  unfold LockKeysDistinct AbstractGovFreshLockPrefix.lockMetas mkMetas
  decide +kernel

theorem witnessCastKeys_distinct :
    ((castVoteMetas witnessProp witnessEscrow witnessVoteRec witnessOwner).map TxAccMeta.key).Nodup := by
  unfold castVoteMetas mkMetas
  decide +kernel

theorem witnessUnlockKeys_distinct :
    UnlockKeysDistinct witnessCfg witnessEscrow witnessOwner witnessOwnerTok := by
  unfold UnlockKeysDistinct unlockMetas mkMetas
  decide +kernel

theorem witnessFinPropKeys_distinct : FinPropKeysDistinct witnessCfg witnessProp := by
  unfold FinPropKeysDistinct finPropMetas mkMetas
  decide +kernel

private theorem readU32_of_bytes {d1 d2 : ByteArray} {off : Nat}
    (h : ∀ k, k < 4 → byteArrayRead d1 (off + k) = byteArrayRead d2 (off + k)) :
    byteArrayReadU32 d1 off = byteArrayReadU32 d2 off := by
  unfold byteArrayReadU32
  have h0 : byteArrayRead d1 off = byteArrayRead d2 off := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [h0, h1, h2, h3]

private theorem readU64_of_bytes {d1 d2 : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead d1 (off + k) = byteArrayRead d2 (off + k)) :
    byteArrayReadU64 d1 off = byteArrayReadU64 d2 off := by
  unfold byteArrayReadU64
  have h0 := readU32_of_bytes (d1 := d1) (d2 := d2) (off := off) fun k hk => h k (by omega)
  have h1 := readU32_of_bytes (d1 := d1) (d2 := d2) (off := off + 4) fun k hk => by
    have := h (4 + k) (by omega)
    rw [← Nat.add_assoc] at this
    exact this
  rw [h0, h1]

private theorem readPubkey_of_bytes {d1 d2 : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead d1 (off + k) = byteArrayRead d2 (off + k)) :
    byteArrayReadPubkey d1 off = byteArrayReadPubkey d2 off := by
  unfold byteArrayReadPubkey
  have h0 := readU64_of_bytes (d1 := d1) (d2 := d2) (off := off) fun k hk => h k (by omega)
  have h1 := readU64_of_bytes (d1 := d1) (d2 := d2) (off := off + 8) fun k hk => by
    have := h (8 + k) (by omega)
    rw [← Nat.add_assoc] at this
    exact this
  have h2 := readU64_of_bytes (d1 := d1) (d2 := d2) (off := off + 16) fun k hk => by
    have := h (16 + k) (by omega)
    rw [← Nat.add_assoc] at this
    exact this
  have h3 := readU64_of_bytes (d1 := d1) (d2 := d2) (off := off + 24) fun k hk => by
    have := h (24 + k) (by omega)
    rw [← Nat.add_assoc] at this
    exact this
  rw [h0, h1, h2, h3]

/-- `GovRealmLive` is preserved across `FreshLockPost` when `realm` and `mint` are clean. -/
theorem realmLive_of_freshLock {cfg : GovRealmCfg} {e o ot : Pubkey} {amt : UInt64} {c c' : Chain}
    (hR : GovRealmLive cfg c) (hP : FreshLockPost cfg e o ot amt c c')
    (hRe : cfg.realmKey ≠ e) (hRo : cfg.realmKey ≠ ot) (hRv : cfg.realmKey ≠ cfg.vaultKey)
    (hMe : cfg.mintKey ≠ e) (hMo : cfg.mintKey ≠ ot) (hMv : cfg.mintKey ≠ cfg.vaultKey) :
    GovRealmLive cfg c' := by
  have hRc : c'.accts cfg.realmKey = c.accts cfg.realmKey := hP.cleanOther cfg.realmKey hRe hRo hRv
  have hMc : c'.accts cfg.mintKey = c.accts cfg.mintKey := hP.cleanOther cfg.mintKey hMe hMo hMv
  have hRea : c'.acctOrEmpty cfg.realmKey = c.acctOrEmpty cfg.realmKey := by
    unfold Chain.acctOrEmpty
    rw [hRc]
  have hMea : c'.acctOrEmpty cfg.mintKey = c.acctOrEmpty cfg.mintKey := by
    unfold Chain.acctOrEmpty
    rw [hMc]
  refine ⟨hRc ▸ hR.realmExists, hRea ▸ hR.realmOwner, hRea ▸ hR.realmSize, hRea ▸ hR.realmMagic,
    hRea ▸ hR.realmMint, hRea ▸ hR.realmVault, hRea ▸ hR.realmBump, hRea ▸ hR.realmPeriodPos,
    hMc ▸ hR.mintExists, hMea ▸ hR.mintOwner, hMea ▸ hR.mintSize, hMea ▸ hR.mintInit,
    hMea ▸ hR.mintDecimals, hMea ▸ hR.mintNoFreeze, hP.vaultExists, hP.vaultOwner, hP.vaultSize,
    (hP.vaultNonAmt 108 (by decide) (Or.inr (by decide))).trans hR.vaultInit,
    (readPubkey_of_bytes (off := 0) fun k hk => by
      simpa using hP.vaultNonAmt k (by omega) (Or.inl (by omega))).trans hR.vaultMint,
    (readPubkey_of_bytes fun k hk => hP.vaultNonAmt (32 + k) (by omega) (Or.inl (by omega))).trans hR.vaultAuth,
    (readU32_of_bytes fun k hk => hP.vaultNonAmt (72 + k) (by omega) (Or.inr (by omega))).trans hR.vaultNoDelegate,
    (readU32_of_bytes fun k hk => hP.vaultNonAmt (109 + k) (by omega) (Or.inr (by omega))).trans hR.vaultNonNative,
    (readU32_of_bytes fun k hk => hP.vaultNonAmt (129 + k) (by omega) (Or.inr (by omega))).trans hR.vaultNoClose⟩

/-- `GovDestTokenLive` is preserved across `FreshLockPost`. -/
theorem destLive_of_freshLock {cfg : GovRealmCfg} {e o ot : Pubkey} {amt : UInt64} {c c' : Chain}
    (hD : GovDestTokenLive cfg ot c) (hP : FreshLockPost cfg e o ot amt c c') :
    GovDestTokenLive cfg ot c' :=
  ⟨hP.srcExists, hP.srcOwner, hP.srcSize,
   (hP.srcNonAmt 108 (by decide) (Or.inr (by decide))).trans hD.initialized,
   (readPubkey_of_bytes (off := 0) fun k hk => by
     simpa using hP.srcNonAmt k (by omega) (Or.inl (by omega))).trans hD.mint,
   (readU32_of_bytes fun k hk => hP.srcNonAmt (109 + k) (by omega) (Or.inr (by omega))).trans hD.nonNative,
   hD.neVault⟩

/-- `GovRealmLive` is preserved when `realm`, `mint`, and `vault` accounts are untouched. -/
theorem realmLive_of_accts {cfg : GovRealmCfg} {c c' : Chain} (hR : GovRealmLive cfg c)
    (h1 : c'.accts cfg.realmKey = c.accts cfg.realmKey)
    (h2 : c'.accts cfg.mintKey = c.accts cfg.mintKey)
    (h3 : c'.accts cfg.vaultKey = c.accts cfg.vaultKey) : GovRealmLive cfg c' := by
  have he1 : c'.acctOrEmpty cfg.realmKey = c.acctOrEmpty cfg.realmKey := by
    unfold Chain.acctOrEmpty
    rw [h1]
  have he2 : c'.acctOrEmpty cfg.mintKey = c.acctOrEmpty cfg.mintKey := by
    unfold Chain.acctOrEmpty
    rw [h2]
  have he3 : c'.acctOrEmpty cfg.vaultKey = c.acctOrEmpty cfg.vaultKey := by
    unfold Chain.acctOrEmpty
    rw [h3]
  exact ⟨h1 ▸ hR.realmExists, he1 ▸ hR.realmOwner, he1 ▸ hR.realmSize, he1 ▸ hR.realmMagic,
    he1 ▸ hR.realmMint, he1 ▸ hR.realmVault, he1 ▸ hR.realmBump, he1 ▸ hR.realmPeriodPos,
    h2 ▸ hR.mintExists, he2 ▸ hR.mintOwner, he2 ▸ hR.mintSize, he2 ▸ hR.mintInit,
    he2 ▸ hR.mintDecimals, he2 ▸ hR.mintNoFreeze, h3 ▸ hR.vaultExists, he3 ▸ hR.vaultOwner,
    he3 ▸ hR.vaultSize, he3 ▸ hR.vaultInit, he3 ▸ hR.vaultMint, he3 ▸ hR.vaultAuth,
    he3 ▸ hR.vaultNoDelegate, he3 ▸ hR.vaultNonNative, he3 ▸ hR.vaultNoClose⟩

/-- `GovDestTokenLive` is preserved when `ownerTokKey` is untouched. -/
theorem destLive_of_acct {cfg : GovRealmCfg} {ot : Pubkey} {c c' : Chain}
    (hD : GovDestTokenLive cfg ot c) (h : c'.accts ot = c.accts ot) : GovDestTokenLive cfg ot c' := by
  have he : c'.acctOrEmpty ot = c.acctOrEmpty ot := by
    unfold Chain.acctOrEmpty
    rw [h]
  exact ⟨h ▸ hD.exists_, he ▸ hD.ownerProg, he ▸ hD.size, he ▸ hD.initialized,
    he ▸ hD.mint, he ▸ hD.nonNative, hD.neVault⟩

/-- Every key outside the 7 fixture accounts maps to `none` in `witnessChain0`. -/
theorem witnessChain0_other_none {k : Pubkey}
    (h1 : k ≠ witnessRealm) (h2 : k ≠ witnessMint) (h3 : k ≠ witnessVault)
    (h4 : k ≠ witnessEscrow) (h5 : k ≠ witnessOwnerTok)
    (h6 : k ≠ witnessProp) (h7 : k ≠ witnessVoteRec) : witnessChain0.accts k = none := by
  unfold witnessChain0 witnessAccts
  simp [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm h1), beq_eq_false_iff_ne.mpr (Ne.symm h2),
    beq_eq_false_iff_ne.mpr (Ne.symm h3), beq_eq_false_iff_ne.mpr (Ne.symm h4),
    beq_eq_false_iff_ne.mpr (Ne.symm h5), beq_eq_false_iff_ne.mpr (Ne.symm h6),
    beq_eq_false_iff_ne.mpr (Ne.symm h7)]

end Percolator.Verify.TypedGovWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovWitnessFixture."
