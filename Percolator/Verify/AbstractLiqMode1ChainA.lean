import Percolator.Verify.AbstractLiqMode1ExistsC
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.AbstractGovernanceSpecsStory
import Percolator.Verify.TypedLiqId
namespace Percolator.Verify.AbstractLiqMode1ChainA
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator
  Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1ExistsA Percolator.Verify.AbstractLiqMode1ExistsB
  Percolator.Verify.AbstractLiqMode1ExistsC Percolator.Verify.TypedLiqChainCommit LeanSVM.Verify.TxBuilderAuto
  LeanSVM.Verify.TxCommitFrame Percolator.Verify.AbstractGovernanceSpecs LeanSVM.Verify.WireAuto
  LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.AbstractLiqMode1HelpersA
  Percolator.Verify.AbstractLiqMode1HelpersB Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedLiquidationExists
/-- The nine accounts of a keeper-signed Mode 1 liquidation transaction. -/
structure Mode1Keys where
  dex : Pubkey
  mkt : Pubkey
  tgt : Pubkey
  liqTok : Pubkey
  mint : Pubkey
  vault : Pubkey
  tokProg : Pubkey
  kp : Pubkey
  ko : Pubkey
/-- Canonical account table: target portfolio, then the keeper portfolio and its signing owner. -/
def Mode1Keys.metas (K : Mode1Keys) : List TxAccMeta :=
  [⟨K.dex, true⟩, ⟨K.mkt, true⟩, ⟨K.tgt, true⟩, ⟨K.liqTok, true⟩, ⟨K.mint, false⟩, ⟨K.vault, true⟩,
    ⟨K.tokProg, false⟩, ⟨K.kp, true⟩, ⟨K.ko, false⟩]
theorem Mode1Keys.metas_length (K : Mode1Keys) : K.metas.length = 9 := rfl
/-- Instruction data: opcode 12, mode 1, requested quantity 0. -/
def liqMode1Ix : ByteArray := ⟨#[12, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
/-- Pure arithmetic and state premises of the Mode 1 liquidation. -/
structure Mode1Data (M : Market) (H : PortfolioHeader) (L : Leg) (HK : PortfolioHeader) (LK : Leg)
    (slot : UInt64) : Prop where
  activeMarket : M.status = STATUS_ACTIVE
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  entry : L.entryK = kSideOf L M
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  unhealthy : 0 < newMarginNat L M M.mmBps
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  dropMm : 0 < L.cachedMm.toNat ∧ L.cachedMm.toNat ≤ H.totalMm.toNat
  dropIm : 0 < L.cachedIm.toNat ∧ L.cachedIm.toNat ≤ H.totalIm.toNat
  kfree : LK.active = 0
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
/-- Nine pairwise-distinct transaction keys, six present writable accounts (`dex`, `mkt`, `tgt`, `liqTok`,
`vault`, `kp`), and chain-level state preconditions for the Mode 1 transaction (zero `SvmState` premises). -/
structure Mode1ChainConditions (c : Chain) (pid : Pubkey) (K : Mode1Keys) where
  bounds : AgaveTxBounds c K.metas [K.ko] liqMode1Ix
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  q : ChainAcct
  v : ChainAcct
  kpA : ChainAcct
  hd : c.accts K.dex = some d
  hm : c.accts K.mkt = some m
  hf : c.accts K.tgt = some f
  hq : c.accts K.liqTok = some q
  hv : c.accts K.vault = some v
  hk : c.accts K.kp = some kpA
  keys : [K.dex, K.mkt, K.tgt, K.liqTok, K.mint, K.vault, K.tokProg, K.kp, K.ko].Nodup
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid ∧ kpA.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
    f.data.size = portfolioLayout.totalSize.toNat ∧ kpA.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes kpA.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = K.dex ∧ (PortfolioHeader.readBytes f.data).dex = K.dex ∧
    (PortfolioHeader.readBytes kpA.data).dex = K.dex ∧ (PortfolioHeader.readBytes kpA.data).owner = K.ko
  vault : (Dex.readBytes d.data).quoteMint = K.mint ∧ (Dex.readBytes d.data).vaultPda = K.vault ∧
    K.tokProg = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
  mintOwner : (c.acctOrEmpty K.mint).owner = K.tokProg
  vaultOwner : v.owner = K.tokProg
  i : UInt64
  k : UInt64
  idx : i.toNat < 8
  kidx : k.toNat < 8
  first : ∀ j < i.toNat, let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data i.toNat
    l.marketId = (Market.readBytes m.data).marketId ∧ l.market = K.mkt
  other : ∀ j < 8, j ≠ i.toNat → let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.side = SIDE_FLAT
  kocc : ∀ j < k.toNat, (portfolioLayout.readSlotBytes kpA.data j).active ≠ 0
  kmiss : ∀ j < 8, let l := portfolioLayout.readSlotBytes kpA.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  kother : ∀ j < 8, j ≠ k.toNat → let l := portfolioLayout.readSlotBytes kpA.data j
    l.active = 0 ∨ l.side = SIDE_FLAT
  data : Mode1Data (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (PortfolioHeader.readBytes kpA.data)
    (portfolioLayout.readSlotBytes kpA.data k.toNat) c.slot
/-- Handler swap on a successful state-preserving program. -/
theorem cpi_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {s : SvmState} {a : α}
    (h : m s = .ok a s) (hc : VerifyCpiHandler) :
    m { s with cpiHandler := hc } = .ok a { s with cpiHandler := hc } := hf hc s s a h
attribute [local irreducible] serializeTx
/-- The 88-byte header of a canonical slot avoids every data-slot dirty footprint. -/
theorem hdr_disj_dirty {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) (dirty : List Nat) :
    ∀ x, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hJ := b.slot_info hjNd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hx
  unfold TxSlotBundle.dataPtr inSpanNat at hjIn
  rw [hPD] at hjIn
  by_cases hEq : j = i
  · subst hEq
    omega
  · have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint TxSlotBundle.dataPtr at hd
    rw [hPD] at hd
    have hNoWJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
      have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hNoWJ] at hd
    omega
/-- Committed-chain postcondition: the target leg is closed, the keeper holds the taken-over leg, the DEX
account is byte-for-byte unchanged (`d' = d`), the decoded `Market` record is preserved (`Market.readBytes
m'.data = M`, covering every live protocol field), and every account outside `{mkt, tgt, kp}` is
byte-for-byte unchanged. -/
def Mode1ChainPost (c : Chain) (K : Mode1Keys) (d m f kp : ChainAcct) (i k : Nat) (cOut : Chain) : Prop :=
  let H := PortfolioHeader.readBytes f.data
  let L := portfolioLayout.readSlotBytes f.data i
  let M := Market.readBytes m.data
  let kl := creditedLeg (keeperSettled (portfolioLayout.readSlotBytes kp.data k) M L.market c.slot) M
    L.side L.rawBasis
  (∃ d' m' f' kp', cOut.accts K.dex = some d' ∧ cOut.accts K.mkt = some m' ∧ cOut.accts K.tgt = some f' ∧
    cOut.accts K.kp = some kp' ∧ d' = d ∧ Market.readBytes m'.data = M ∧
    PortfolioHeader.readBytes f'.data =
      { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
               totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
    (PortfolioHeader.readBytes f'.data).totalMm.toNat < H.totalMm.toNat ∧
    (PortfolioHeader.readBytes f'.data).totalIm.toNat < H.totalIm.toNat ∧
    portfolioLayout.readSlotBytes f'.data i = zeroLeg ∧
    (∀ j, j < 8 → j ≠ i → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
    (∃ nM nI : UInt64, nM.toNat = newMarginNat kl (bumped M) (bumped M).mmBps ∧
      nI.toNat = newMarginNat kl (bumped M) (bumped M).imBps ∧
      portfolioLayout.readSlotBytes kp'.data k =
        { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := c.slot, bankruptMark := 0,
                  postOracle := if M.lastOracleSlot == c.slot then 1 else 0, lockedMm := nM }) ∧
    (∀ j, j < 8 → j ≠ k →
      portfolioLayout.readSlotBytes kp'.data j = portfolioLayout.readSlotBytes kp.data j)) ∧
  ∀ key, key ≠ K.mkt → key ≠ K.tgt → key ≠ K.kp → cOut.accts key = c.accts key
abbrev B9 (c : Chain) (pid : Pubkey) (K : Mode1Keys) := TxSlotBundle c K.metas [K.ko] liqMode1Ix pid 9
theorem sizes {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K) :
    Dex.size.toNat ≤ (b.acct 0).data.size ∧ Market.size.toNat ≤ (b.acct 1).data.size ∧
      PflOff.size.toNat ≤ (b.acct 2).data.size ∧ PflOff.size.toNat ≤ (b.acct 7).data.size :=
  ⟨by simp only [slot_acct b (i := 0) h.hd, h.size.1, Nat.le_refl],
    by simp only [slot_acct b (i := 1) h.hm, h.size.2.1, Nat.le_refl],
    by simp only [slot_acct b (i := 2) h.hf, h.size.2.2.1, portfolioLayout_totalSize, Nat.le_refl],
    by simp only [slot_acct b (i := 7) h.hk, h.size.2.2.2, portfolioLayout_totalSize, Nat.le_refl]⟩
theorem wr9 {c pid K} (b : B9 c pid K) (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :
    metaIsWritable K.metas (b.key j) = true := by
  apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
  match j with
  | 0 | 1 | 2 | 3 | 5 | 7 => rfl
  | 4 | 6 | 8 => exact absurd hj (by decide)
/-- A span inside the data buffer of a listed slot is dirty. -/
theorem dd {c pid K} {b : B9 c pid K} (nd : ∀ j, b.nonDup j = true) {l : List Nat} (n : Fin 9)
    (hn : n.val ∈ l) {w x : UInt64} (le : w.toNat ≤ (b.acct n).data.size) (hx : inSpan (b.dataPtr n.val) w x) :
    b.inDirtyDataSlots l x :=
  let ⟨i, hi, r⟩ := in_dirtyData_base (dirty := [n]) (List.mem_singleton.mpr rfl) (nd n)
    (Nat.le_trans le (Nat.le_add_right ..)) hx
  ⟨i, List.mem_singleton.mp hi ▸ hn, r⟩
theorem pre {c pid K} {α : Type} (codec : TypedStructCodec α) (b : B9 c pid K)
    (nd : ∀ j, b.nonDup j = true) (n : Fin 9) {a : ChainAcct} (ha : c.accts (b.key n) = some a)
    (le : codec.size.toNat ≤ (b.acct n).data.size) : codec.read b.sPre (b.dataPtr n.val) = codec.readBytes a.data := by
  rw [← slot_acct b ha]
  exact (ConstructiveChainAuto.slotFacts b n.isLt (nd n)).readStruct codec le
/-- Leg readback at any state reached from the serialized one by stack-only writes. -/
theorem legAt {c pid K} (b : B9 c pid K) (nd : ∀ j, b.nonDup j = true) {s : SvmState}
    (cf : MemStackOr b.sPre s (fun _ => False)) (n : Fin 9) {a : ChainAcct} (ha : c.accts (b.key n) = some a)
    (vp : SpanValid (b.dataPtr n.val) PflOff.size) (sz : PflOff.size.toNat ≤ (b.acct n).data.size) (j : UInt64)
    (hj : j.toNat < 8) : Leg.read s (legPtrAt (b.dataPtr n.val) j) = portfolioLayout.readSlotBytes a.data j.toNat := by
  refine (leg_read_of_frame vp hj cf).trans ?_
  rw [← slot_acct b ha]
  simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
    TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
      (nd n) sz (by decide) hj
theorem ctxAt {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K) (nd : ∀ j, b.nonDup j = true)
    {s : SvmState} (cf : MemStackOr b.sPre s (fun _ => False)) (n : Fin 9) {a : ChainAcct}
    (ha : c.accts (b.key n) = some a) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr n.val))
    (sz : PflOff.size.toNat ≤ (b.acct n).data.size) {i : UInt64} (hi : i.toNat < 8) :
    Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr n.val) (legPtrAt (b.dataPtr n.val) i) (Dex.readBytes h.d.data)
      (Market.readBytes h.m.data) (PortfolioHeader.readBytes a.data)
      (portfolioLayout.readSlotBytes a.data i.toNat) := by
  obtain ⟨ds, ms, -, -⟩ := sizes h b
  have c0 := (show Ctx b.sPre b.sPre _ _ _ (legPtrAt (b.dataPtr n.val) i) _ _ _ _ from
    ⟨pre (svm_codec Dex) b nd 0 h.hd ds, pre (svm_codec Market) b nd 1 h.hm ms,
      pre portfolioLayout.hdr b nd n ha (Nat.le_trans (by decide) sz),
      legAt b nd (MemStackOr.refl _ _) n ha pf.vp sz i hi, MemStackOr.refl _ _⟩).stackOnly (pf.leg hi) cf
  exact ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
theorem quad9 {c pid K} (h : Mode1ChainConditions c pid K) (b : B9 c pid K) (nd : ∀ j, b.nonDup j = true) :
    AbstractTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) := by
  obtain ⟨ds, ms, fs, ks⟩ := sizes h b
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have pfr (n : Fin 9) (h0 : (0 : Fin 9) ≠ n) (h1 : (1 : Fin 9) ≠ n)
      (sz : PflOff.size.toNat ≤ (b.acct n).data.size) : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr n.val) :=
    ⟨(facts 0).spanValid ds, (facts 1).spanValid ms, (facts n).spanValid sz,
      b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) ds ms, b.lift_disj_data h0 (nd 0) (nd n) ds sz,
      b.lift_disj_data h1 (nd 1) (nd n) ms sz⟩
  exact ⟨pfr 2 (by decide) (by decide) fs, pfr 7 (by decide) (by decide) ks,
    b.lift_disj_data (i := 2) (j := 7) (by decide) (nd 2) (nd 7) fs ks⟩
/-- Sibling legs: committed bytes, post-state read, pre-state read and chain bytes agree off slot `i`. -/
theorem sib {A B : Nat → Leg} {R S : UInt64 → Leg} {i : UInt64}
    (fr : ∀ j : UInt64, j.toNat < 8 → A j.toNat = R j) (p : ∀ j : UInt64, j.toNat < 8 → j ≠ i → R j = S j)
    (l : ∀ j : UInt64, j.toNat < 8 → S j = B j.toNat) :
    ∀ j, j < 8 → j ≠ i.toNat → A j = B j := fun j hj ne => by
  have e : (UInt64.ofNat j).toNat = j := legLayout.ofNat_toNat_of_lt hj
  have hj' : (UInt64.ofNat j).toNat < 8 := e.symm ▸ hj
  exact e ▸ (fr _ hj').trans ((p _ hj' fun eq => ne (e.symm.trans (congrArg UInt64.toNat eq))).trans (l _ hj'))
end Percolator.Verify.AbstractLiqMode1ChainA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ChainA."
