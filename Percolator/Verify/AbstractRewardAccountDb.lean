import Percolator.Verify.AbstractRewardFullTraceD
import LeanSVM.Verify.Hygiene

/-!
Persistent reward accounting and ownership over a public-key account database.
-/
namespace Percolator.Verify.AbstractRewardAccountDb

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.AbstractRewardTraceInv

/-- `Chain` is LeanSVM's persistent account database, including the clock and key consistency. -/
abbrev AccountDb := Chain

/-- Persistent identities only. Transaction-local account views never occur in this layout. -/
structure RewardDbLayout where
  progId : Pubkey
  cfgKey : Pubkey
  quoteVaultKey : Pubkey
  targetEscrowKey : Pubkey
  activeEpoch? : Option Pubkey
  activeReceipts : List Pubkey
  settledEpochs : List (Pubkey × List Pubkey)

/-- Total byte lookup with the same absent-account convention as transaction serialization. -/
def dbData (c : AccountDb) (key : Pubkey) : ByteArray :=
  (c.acctOrEmpty key).data

def dbWord (c : AccountDb) (key : Pubkey) (off : UInt64) : UInt64 :=
  byteArrayReadU64 (dbData c key) off.toNat

def dbByte (c : AccountDb) (key : Pubkey) (off : UInt64) : UInt8 :=
  byteArrayRead (dbData c key) off.toNat

def dbEpoch (c : AccountDb) (key : Pubkey) (receipts : List Pubkey) : Epoch :=
  ⟨(dbWord c key EpochOff.quotePot).toNat, (dbWord c key EpochOff.totalBids).toNat,
    (dbWord c key EpochOff.virtBids).toNat, (dbWord c key EpochOff.quotePaid).toNat,
    (dbWord c key EpochOff.claimedBids).toNat, (dbWord c key EpochOff.claimedQuote).toNat,
    receipts.map (fun r => (dbWord c r BidOff.amount).toNat)⟩

theorem dbEpoch_congr {c d : AccountDb} {ep : Pubkey} {rs : List Pubkey}
    (epoch : dbData d ep = dbData c ep) (receipts : ∀ rc ∈ rs, dbData d rc = dbData c rc) :
    dbEpoch d ep rs = dbEpoch c ep rs := by
  unfold dbEpoch
  simp only [dbWord, epoch]
  congr 1
  exact List.map_congr_left fun rc hr => by rw [receipts rc hr]

def RewardDbLayout.epochs (L : RewardDbLayout) (c : AccountDb) : List Epoch :=
  L.settledEpochs.map (fun p => dbEpoch c p.1 p.2)

def RewardDbLayout.liability (L : RewardDbLayout) (c : AccountDb) : Nat :=
  ((L.epochs c).map Epoch.remaining).sum

/-- All currently tracked receipt identities, across the active and settled epochs. -/
def RewardDbLayout.receipts (L : RewardDbLayout) : List Pubkey :=
  L.activeReceipts ++ L.settledEpochs.flatMap Prod.snd

/-- Persistent owner observations use the same absent-account convention as serialization. -/
def dbOwner (c : AccountDb) (key : Pubkey) : Pubkey :=
  (c.acctOrEmpty key).owner

/-- A full on-chain public key, rather than just its first word. -/
def dbPubkey (c : AccountDb) (key : Pubkey) (off : UInt64) : Pubkey :=
  ⟨dbWord c key off, dbWord c key (off + 8), dbWord c key (off + 16), dbWord c key (off + 24)⟩

/-- Ownership separates reward state from token accounts. Config bytes pin both vault identities. -/
structure RewardDbBinding (L : RewardDbLayout) (c : AccountDb) : Prop where
  notToken : L.progId ≠ splTokenProgId
  notToken2022 : L.progId ≠ splToken2022ProgId
  cfgOwner : dbOwner c L.cfgKey = L.progId
  quoteOwner : dbOwner c L.quoteVaultKey = splTokenProgId
  targetOwner : dbOwner c L.targetEscrowKey = splTokenProgId ∨
    dbOwner c L.targetEscrowKey = splToken2022ProgId
  activeOwner : ∀ ep, L.activeEpoch? = some ep → dbOwner c ep = L.progId
  settledOwner : ∀ p ∈ L.settledEpochs, dbOwner c p.1 = L.progId
  receiptOwner : ∀ rc ∈ L.receipts, dbOwner c rc = L.progId
  quoteKey : dbPubkey c L.cfgKey RewOff.quoteVault = L.quoteVaultKey
  targetKey : dbPubkey c L.cfgKey RewOff.targetEscrow = L.targetEscrowKey

/-- Agave ownership prevents reward-owned state from aliasing either token vault. -/
theorem RewardDbBinding.not_vault {L : RewardDbLayout} {c : AccountDb}
    (binding : RewardDbBinding L c) {key : Pubkey} (owner : dbOwner c key = L.progId) :
    key ≠ L.quoteVaultKey ∧ key ≠ L.targetEscrowKey := by
  refine ⟨fun same => binding.notToken ((same ▸ binding.quoteOwner).symm.trans owner).symm, fun same => ?_⟩
  rw [same] at owner
  exact binding.targetOwner.elim (fun h => binding.notToken (owner.symm.trans h))
    (fun h => binding.notToken2022 (owner.symm.trans h))

/-- Accounting is read directly from persistent bytes, independently of any transaction layout. -/
structure RewardDbInv (L : RewardDbLayout) (c : AccountDb) : Prop where
  quoteBacking :
    (dbWord c L.cfgKey RewOff.activeQuote).toNat + (dbWord c L.cfgKey RewOff.rolloverQuote).toNat +
      (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤ (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat
  targetBacking : ∀ ep, L.activeEpoch? = some ep →
    (dbWord c ep EpochOff.totalBids).toNat ≤ (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat
  activeOpen : ∀ ep, L.activeEpoch? = some ep → dbByte c ep EpochOff.settled = 0
  activeAccounting : ∀ ep, L.activeEpoch? = some ep →
    let e := dbEpoch c ep L.activeReceipts
    e.quotePot = (dbWord c L.cfgKey RewOff.activeQuote).toNat ∧
      e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
  inactive : L.activeEpoch? = none → dbWord c L.cfgKey RewOff.activeQuote = 0
  epochs : ∀ p ∈ L.settledEpochs, (dbEpoch c p.1 p.2).Inv ∧ dbByte c p.1 EpochOff.settled = 1
  pendingBacking : L.liability c ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat
  epochDistinct : (L.activeEpoch?.toList ++ L.settledEpochs.map Prod.fst).Nodup
  receiptDistinct : L.receipts.Nodup
  inactiveReceipts : L.activeEpoch? = none → L.activeReceipts = []
  binding : RewardDbBinding L c

private theorem member_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

theorem RewardDbInv.epoch_backing {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {p : Pubkey × List Pubkey} (hp : p ∈ L.settledEpochs) :
    (dbEpoch c p.1 p.2).remaining ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat := by
  have mem : dbEpoch c p.1 p.2 ∈ L.epochs c := List.mem_map_of_mem hp
  exact Nat.le_trans (member_le_sum (List.mem_map_of_mem mem)) h.pendingBacking

/-- The persistent invariant supplies the claim arithmetic without serializing any other receipt. -/
theorem RewardDbInv.claim_bounds {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {ep rc : Pubkey} {rs : List Pubkey} (hp : (ep, rs) ∈ L.settledEpochs) (hr : rc ∈ rs) :
    let e := dbEpoch c ep rs
    let b := (dbWord c rc BidOff.amount).toNat
    e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
      e.payout b ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat ∧
      e.payout b ≤ (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat := by
  have bounds := (h.epochs (ep, rs) hp).1.claim_bounds (List.mem_map_of_mem hr)
  have backing := h.epoch_backing hp
  have vault := h.quoteBacking
  dsimp only at bounds backing
  dsimp only
  exact ⟨bounds.1, bounds.2.1, by omega, by omega⟩

/-- Backing supplies both settlement bucket bounds and the target-token debit bound. -/
theorem RewardDbInv.settle_bounds {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c)
    {ep : Pubkey} (active : L.activeEpoch? = some ep) :
    let e := dbEpoch c ep L.activeReceipts
    let paid := epochQuotePaidNat e.quotePot e.totalBids e.virtBids
    (dbWord c L.cfgKey RewOff.rolloverQuote).toNat + (e.quotePot - paid) < 2 ^ 64 ∧
      (dbWord c L.cfgKey RewOff.pendingClaims).toNat + paid < 2 ^ 64 ∧
      e.totalBids ≤ (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat := by
  have pot := (h.activeAccounting ep active).1
  have paid := (epochQuotePaid_le_pot (dbEpoch c ep L.activeReceipts).quotePot
    (dbEpoch c ep L.activeReceipts).totalBids (dbEpoch c ep L.activeReceipts).virtBids).1
  have backing := h.quoteBacking
  have fit := (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat_lt
  exact ⟨by omega, by omega, h.targetBacking ep active⟩

/-- Slot changes cannot affect byte-based reward accounting. -/
theorem RewardDbInv.slot {L : RewardDbLayout} {c : AccountDb} (h : RewardDbInv L c) (next : UInt64) :
    RewardDbInv L { c with slot := next } :=
  ⟨h.quoteBacking, h.targetBacking, h.activeOpen, h.activeAccounting, h.inactive,
    h.epochs, h.pendingBacking, h.epochDistinct, h.receiptDistinct, h.inactiveReceipts,
    ⟨h.binding.notToken, h.binding.notToken2022, h.binding.cfgOwner, h.binding.quoteOwner,
      h.binding.targetOwner, h.binding.activeOwner, h.binding.settledOwner, h.binding.receiptOwner,
      h.binding.quoteKey, h.binding.targetKey⟩⟩

def RewardDbLayout.init (L : RewardDbLayout) : RewardDbLayout :=
  { L with activeEpoch? := none, activeReceipts := [], settledEpochs := [] }

def RewardDbLayout.start (L : RewardDbLayout) (ep : Pubkey) : RewardDbLayout :=
  { L with activeEpoch? := some ep, activeReceipts := [] }

def RewardDbLayout.bid (L : RewardDbLayout) (rc : Pubkey) : RewardDbLayout :=
  { L with activeReceipts := if rc ∈ L.activeReceipts then L.activeReceipts else rc :: L.activeReceipts }

def RewardDbLayout.settle (L : RewardDbLayout) (ep : Pubkey) : RewardDbLayout :=
  { L with activeEpoch? := none, activeReceipts := [], settledEpochs := (ep, L.activeReceipts) :: L.settledEpochs }

/-- The config can never be either token vault under the tightened ownership facts. -/
theorem rewardDbInv_cfg_not_vault {L : RewardDbLayout} {c : AccountDb} (inv : RewardDbInv L c) :
    L.cfgKey ≠ L.quoteVaultKey ∧ L.cfgKey ≠ L.targetEscrowKey :=
  inv.binding.not_vault inv.binding.cfgOwner

/-- In particular, the original active-epoch/quote-vault alias is excluded. -/
theorem rewardDbInv_active_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {ep : Pubkey} (active : L.activeEpoch? = some ep) :
    ep ≠ L.quoteVaultKey ∧ ep ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.activeOwner ep active)

/-- Settled epochs have the same ownership separation as the active epoch. -/
theorem rewardDbInv_settled_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {p : Pubkey × List Pubkey} (member : p ∈ L.settledEpochs) :
    p.1 ≠ L.quoteVaultKey ∧ p.1 ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.settledOwner p member)

/-- Receipt accounting bytes cannot be changed by writing either token vault. -/
theorem rewardDbInv_receipt_not_vault {L : RewardDbLayout} {c : AccountDb}
    (inv : RewardDbInv L c) {rc : Pubkey} (member : rc ∈ L.receipts) :
    rc ≠ L.quoteVaultKey ∧ rc ≠ L.targetEscrowKey :=
  inv.binding.not_vault (inv.binding.receiptOwner rc member)

end Percolator.Verify.AbstractRewardAccountDb

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountDb."
