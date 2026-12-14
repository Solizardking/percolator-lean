import Percolator.Verify.TypedGovernanceSpecs
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-!
# Governance Unlock Layout, Realm/Escrow Predicates, and Serialized Bundle

Defines pure on-chain account predicates (`GovRealmCfg`, `GovRealmLive`, `GovEscrowLive`,
`GovDestTokenLive`), the canonical 8-account `UnlockVoteCoins` transaction builder
(`unlockMetas`, `unlockIx`, `unlockBundle`), and readback / geometry helpers used by the
constructive `UnlockVoteCoins` liveness proof (`TypedGovUnlockExists`) and the compiled
history `unlockSlot` trace (`TypedGovUnlockSlotTrace`).
-/

namespace Percolator.Verify.TypedGovUnlockLayout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule

/-- Deployment identity of one governance realm and its canonical escrow vault authority PDA. -/
structure GovRealmCfg where
  govProg : Pubkey
  realmKey : Pubkey
  mintKey : Pubkey
  vaultKey : Pubkey
  escAuthKey : Pubkey
  decimals : UInt8
  bump : UInt8

/-- Pure deployment facts for a governance realm (program isolation + off-curve escrow PDA). -/
structure GovRealmCfg.WellFormed (cfg : GovRealmCfg) : Prop where
  govNeSpl : cfg.govProg ≠ splTokenProgId
  govNeSys : cfg.govProg ≠ systemProgId
  pdaMatch : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW cfg.realmKey cfg.bump)
    (pubkeyToBytes cfg.govProg) = pubkeyToBytes cfg.escAuthKey
  offCurve : ConcreteIsOffCurvePda cfg.escAuthKey

/-- Read a `VoteEscrow` record directly from chain account bytes. -/
def escrowRecord (c : Chain) (escrowKey : Pubkey) : VoteEscrow :=
  VoteEscrow.readBytes (c.acctOrEmpty escrowKey).data

/-- Current escrowed balance stored in `escrowKey`. -/
def escrowAmount (c : Chain) (escrowKey : Pubkey) : UInt64 :=
  (escrowRecord c escrowKey).amount

/-- Current lock expiry slot stored in `escrowKey`. -/
def escrowUnlockSlot (c : Chain) (escrowKey : Pubkey) : UInt64 :=
  (escrowRecord c escrowKey).unlockSlot

/-- Read a classic SPL Token v1 balance (`amount` at offset 64) from chain account bytes. -/
def splTokenAmount (c : Chain) (tokKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty tokKey).data 64

/-- On-chain live state of a governance realm, its unfreezable mint, and its pinned escrow vault. -/
structure GovRealmLive (cfg : GovRealmCfg) (c : Chain) : Prop where
  realmExists : (c.accts cfg.realmKey).isSome = true
  realmOwner : (c.acctOrEmpty cfg.realmKey).owner = cfg.govProg
  realmSize : (c.acctOrEmpty cfg.realmKey).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).magic = GOV_REALM_MAGIC
  realmMint : (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).mint = cfg.mintKey
  realmVault : (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).escrowVault = cfg.vaultKey
  realmBump : (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).escAuthBump = cfg.bump
  realmPeriodPos : 0 < (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat
  mintExists : (c.accts cfg.mintKey).isSome = true
  mintOwner : (c.acctOrEmpty cfg.mintKey).owner = splTokenProgId
  mintSize : (c.acctOrEmpty cfg.mintKey).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty cfg.mintKey).data 45 = 1
  mintDecimals : byteArrayRead (c.acctOrEmpty cfg.mintKey).data 44 = cfg.decimals
  mintNoFreeze : byteArrayReadU32 (c.acctOrEmpty cfg.mintKey).data 46 = 0
  vaultExists : (c.accts cfg.vaultKey).isSome = true
  vaultOwner : (c.acctOrEmpty cfg.vaultKey).owner = splTokenProgId
  vaultSize : (c.acctOrEmpty cfg.vaultKey).data.size = 165
  vaultInit : byteArrayRead (c.acctOrEmpty cfg.vaultKey).data 108 = 1
  vaultMint : byteArrayReadPubkey (c.acctOrEmpty cfg.vaultKey).data 0 = cfg.mintKey
  vaultAuth : byteArrayReadPubkey (c.acctOrEmpty cfg.vaultKey).data 32 = cfg.escAuthKey
  vaultNoDelegate : byteArrayReadU32 (c.acctOrEmpty cfg.vaultKey).data 72 = 0
  vaultNonNative : byteArrayReadU32 (c.acctOrEmpty cfg.vaultKey).data 109 = 0
  vaultNoClose : byteArrayReadU32 (c.acctOrEmpty cfg.vaultKey).data 129 = 0

/-- On-chain live state of an initialized voter escrow bound to `(cfg.realmKey, ownerKey)`. -/
structure GovEscrowLive (cfg : GovRealmCfg) (escrowKey ownerKey : Pubkey) (c : Chain) : Prop where
  exists_ : (c.accts escrowKey).isSome = true
  ownerProg : (c.acctOrEmpty escrowKey).owner = cfg.govProg
  size : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat
  magic : (escrowRecord c escrowKey).magic = GOV_ESCROW_MAGIC
  realm : (escrowRecord c escrowKey).realm = cfg.realmKey
  owner : (escrowRecord c escrowKey).owner = ownerKey

/-- On-chain live state of the voter's destination SPL Token account (distinct from the vault). -/
structure GovDestTokenLive (cfg : GovRealmCfg) (ownerTokKey : Pubkey) (c : Chain) : Prop where
  exists_ : (c.accts ownerTokKey).isSome = true
  ownerProg : (c.acctOrEmpty ownerTokKey).owner = splTokenProgId
  size : (c.acctOrEmpty ownerTokKey).data.size = 165
  initialized : byteArrayRead (c.acctOrEmpty ownerTokKey).data 108 = 1
  mint : byteArrayReadPubkey (c.acctOrEmpty ownerTokKey).data 0 = cfg.mintKey
  nonNative : byteArrayReadU32 (c.acctOrEmpty ownerTokKey).data 109 = 0
  neVault : ownerTokKey ≠ cfg.vaultKey

/-- Canonical 8-account meta list for `UnlockVoteCoins` (op 2). -/
def unlockMetas (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) : List TxAccMeta :=
  mkMetas [
    (cfg.realmKey, false),
    (escrowKey, true),
    (ownerKey, false),
    (ownerTokKey, true),
    (cfg.mintKey, false),
    (cfg.vaultKey, true),
    (cfg.escAuthKey, false),
    (splTokenProgId, false)
  ]

/-- Canonical 9-byte instruction data `[2, amount : u64]` for `UnlockVoteCoins`. -/
def unlockIx (amount : UInt64) : ByteArray :=
  mkIxU8U64 2 amount

/-- All 8 account keys in `unlockMetas` are pairwise distinct. -/
def UnlockKeysDistinct (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) : Prop :=
  ((unlockMetas cfg escrowKey ownerKey ownerTokKey).map TxAccMeta.key).Nodup

/-- Data size bounds for the three non-data-checked accounts (`owner`, `escAuth`, `tokProg`). -/
structure UnlockSizeBounds (cfg : GovRealmCfg) (ownerKey : Pubkey) (c : Chain) : Prop where
  ownerSize : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  escAuthSize : (c.acctOrEmpty cfg.escAuthKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  tokProgSize : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH

theorem unlockMetas_length (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) :
    (unlockMetas cfg escrowKey ownerKey ownerTokKey).length = 8 := rfl

theorem unlockIx_size (amount : UInt64) : (unlockIx amount).size = 9 := by
  simp [unlockIx, mkIxU8U64_size]

theorem unlockBounds {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain}
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c) (hSz : UnlockSizeBounds cfg ownerKey c)
    (amount : UInt64) :
    AgaveTxBounds c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey] (unlockIx amount) := by
  refine agaveTxBounds_of_slot_sizes ?_ ?_ ?_
  · rw [unlockMetas_length]
    decide
  · rw [unlockIx_size]
    decide
  · intro m hm
    simp only [unlockMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hR.realmSize]
      decide
    · rw [hE.size]
      decide
    · exact hSz.ownerSize
    · rw [hD.size]
      decide
    · rw [hR.mintSize]
      decide
    · rw [hR.vaultSize]
      decide
    · exact hSz.escAuthSize
    · exact hSz.tokProgSize

/-- Verified 8-slot `TxSlotBundle` for the canonical `UnlockVoteCoins` transaction. -/
noncomputable def unlockBundle {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c) (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c) (amount : UInt64) :
    TxSlotBundle c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) cfg.govProg 8 :=
  mkBundle hDist
    (by
      rw [unlockMetas_length]
      decide)
    (by
      rw [unlockIx_size]
      decide)
    (by
    intro m hm
    simp only [unlockMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hR.realmSize]
      decide
    · rw [hE.size]
      decide
    · exact hSz.ownerSize
    · rw [hD.size]
      decide
    · rw [hR.mintSize]
      decide
    · rw [hR.vaultSize]
      decide
    · exact hSz.escAuthSize
    · exact hSz.tokProgSize)

theorem unlockBundle_nonDup {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c) (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c) (amount : UInt64) (i : Fin 8) :
    (unlockBundle hR hE hD hDist hSz amount).nonDup i = true := rfl

theorem bundle_callerAccount {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) : CallerAccount b.sPre (b.slotPtr i.val) := by
  have info := b.slot_info nd
  refine ⟨info.1, by
    have := info.2.1
    omega, ?_⟩
  rw [b.bundle_callerSlotPrivileges_at nd]
  simp

theorem bundle_callerWritable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true) :
    accCallerWritable b.sPre (b.slotPtr i.val) = true :=
  (accCallerWritable_iff_metaIsWritable c metas sg ix pid b.hB rfl
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr wr

theorem bundle_inAccMem {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {sz : Nat} (hSz : sz ≤ (b.acct i).data.size) :
    WireAuto.CpiBufAuto.inAccMem (b.slotPtr i.val) (88 + sz) := by
  have info := b.slot_info nd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo := info.1
  have hHi := info.2.1
  exact ⟨Nat.le_trans hSt hLo, by omega⟩

theorem bundle_readDataU8 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {off : Nat} (hOff : off < (b.acct i).data.size) :
    b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) = byteArrayRead (b.acct i).data off := by
  have h := (b.slot_info nd).2.2.2.2.2.2.2.2.2 off hOff
  simpa [TxSlotBundle.dataPtr] using h

theorem bundle_readDataU32 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {off : Nat} (hOff : off + 4 ≤ (b.acct i).data.size) :
    b.sPre.readU32 (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU32 (b.acct i).data off := by
  have hB (k : Nat) (hk : k < 4) :
      b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead (b.acct i).data (off + k) := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact bundle_readDataU8 b nd (by omega)
  have h0 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) = byteArrayRead (b.acct i).data off := by
    simpa [u64_add_0] using hB 0 (by decide)
  have h1 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off + 1) =
      byteArrayRead (b.acct i).data (off + 1) := hB 1 (by decide)
  have h2 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off + 2) =
      byteArrayRead (b.acct i).data (off + 2) := hB 2 (by decide)
  have h3 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off + 3) =
      byteArrayRead (b.acct i).data (off + 3) := hB 3 (by decide)
  unfold SvmState.readU32 byteArrayReadU32
  dsimp only
  rw [h0, h1, h2, h3]

theorem bundle_readDataU64 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {off : Nat} (hOff : off + 8 ≤ (b.acct i).data.size) :
    b.sPre.readU64 (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU64 (b.acct i).data off := by
  have h4 : b.dataPtr i.val + UInt64.ofNat off + 4 = b.dataPtr i.val + UInt64.ofNat (off + 4) := by
    rw [UInt64.add_assoc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, ← UInt64.ofNat_add]
  unfold SvmState.readU64 byteArrayReadU64
  rw [bundle_readDataU32 b nd (by omega), h4, bundle_readDataU32 b nd (by omega)]

theorem bundle_readDataPubkey {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {off : Nat} (hOff : off + 32 ≤ (b.acct i).data.size) :
    readPubkey b.sPre (b.dataPtr i.val + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  have h8 : b.dataPtr i.val + UInt64.ofNat off + 8 = b.dataPtr i.val + UInt64.ofNat (off + 8) := by
    rw [UInt64.add_assoc, show (8 : UInt64) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
  have h16 : b.dataPtr i.val + UInt64.ofNat off + 16 = b.dataPtr i.val + UInt64.ofNat (off + 16) := by
    rw [UInt64.add_assoc, show (16 : UInt64) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
  have h24 : b.dataPtr i.val + UInt64.ofNat off + 24 = b.dataPtr i.val + UInt64.ofNat (off + 24) := by
    rw [UInt64.add_assoc, show (24 : UInt64) = UInt64.ofNat 24 from rfl, ← UInt64.ofNat_add]
  unfold readPubkey byteArrayReadPubkey
  rw [bundle_readDataU64 b nd (by omega), h8, bundle_readDataU64 b nd (by omega),
    h16, bundle_readDataU64 b nd (by omega), h24, bundle_readDataU64 b nd (by omega)]

theorem bundle_splBalance {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (hSz : 72 ≤ (b.acct i).data.size) :
    splBalance b.sPre (b.slotPtr i.val) = splTokenAmount c (b.key i) := by
  unfold splBalance splTokenAmount
  simpa [TxSlotBundle.dataPtr, TxSlotBundle.acct] using bundle_readDataU64 b nd (off := 64) (by omega)

theorem bundle_slot_disj_span {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (hne : i ≠ j)
    {wi wj : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size)
    (hwj : wj.toNat ≤ 88 + (b.acct j).data.size) :
    spansDisjoint (b.slotPtr i.val) wi (b.slotPtr j.val) wj := by
  have hi : WithinSlot b i (b.slotPtr i.val) wi :=
    slot_base_span (by
      unfold slotSize
      omega)
  have hj : WithinSlot b j (b.slotPtr j.val) wj :=
    slot_base_span (by
      unfold slotSize
      omega)
  exact slots_disjoint hi hj hne ndi ndj

end Percolator.Verify.TypedGovUnlockLayout

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockLayout."
