import Percolator.Verify.AbstractLiqMultiExistsI

namespace Percolator.Verify.AbstractLiqMultiExistsJ
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness
  AbstractKernelInvPfl LeanSVM.Verify.ConstructiveChainAuto TypedLiqChainCommit AbstractLiqMode1ChainA
  AbstractLiqMultiExistsA AbstractLiqMultiExistsI
open LeanSVM.Verify.FrameAuto (slotSize)

def witSparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩
theorem witSparseBytes_size (n : Nat) (cells : List (Nat × UInt8)) : (witSparseBytes n cells).size = n := by
  simp [witSparseBytes, ByteArray.size]
def witU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]
def witU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8), (off + 6, (v >>> 48).toUInt8),
   (off + 7, (v >>> 56).toUInt8)]
def witPubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  witU64 off k.w0 ++ witU64 (off + 8) k.w1 ++ witU64 (off + 16) k.w2 ++ witU64 (off + 24) k.w3
def witDexData : ByteArray :=
  witSparseBytes 136 (witU32 Dex.magicOff.toNat MAGIC_DEX ++ witPubkey Dex.quoteMintOff.toNat witMintKey ++
    witPubkey Dex.vaultPdaOff.toNat witVaultKey ++ witU64 Dex.totalCapitalOff.toNat 200 ++
    witU64 Dex.totalBufferOff.toNat 10)
def witMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (witU32 Market.magicOff.toNat MAGIC_MARKET ++ witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat witDexKey ++ witU64 Market.markPriceOff.toNat 10000 ++
    witU64 Market.lastOracleSlotOff.toNat witSlot ++ witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++ witU64 Market.mmBpsOff.toNat 100 ++ witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++ witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++ witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++ witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++ witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++ witU64 Market.bufferOff.toNat 10)
private def witLegBytes (off : Nat) (side : UInt8) (mid : UInt64) (mk : Pubkey) (ek lock : UInt64) :
    List (Nat × UInt8) :=
  [(off + Leg.activeOff.toNat, 1), (off + Leg.sideOff.toNat, side), (off + Leg.postOracleOff.toNat, 1)] ++
  witU64 (off + Leg.marketIdOff.toNat) mid ++ witPubkey (off + Leg.marketOff.toNat) mk ++
  witU64 (off + Leg.rawBasisOff.toNat) POS_SCALE ++ witU64 (off + Leg.entryKOff.toNat) ek ++
  witU64 (off + Leg.cachedMmOff.toNat) 100 ++ witU64 (off + Leg.cachedImOff.toNat) 200 ++
  witU64 (off + Leg.lastRefreshSlotOff.toNat) witSlot ++ witU64 (off + Leg.lockedMmOff.toNat) lock
def witPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++ [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++ witU64 PortfolioHeader.totalLockedMmOff.toNat 150 ++
    witPubkey PortfolioHeader.dexOff.toNat witDexKey ++ witPubkey PortfolioHeader.ownerOff.toNat witOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 0 ++ witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 400 ++ witLegBytes 144 SIDE_LONG 1 witM0Key (1001 * K_SCALE) 50 ++
    witLegBytes 248 SIDE_SHORT 2 witM1Key K_SCALE 100)
def witDexAcct : ChainAcct := WitnessAuto.mkAcct witDexKey witPid 1 witDexData
def witM0Acct : ChainAcct := WitnessAuto.mkAcct witM0Key witPid 1 (witMktData 1)
def witM1Acct : ChainAcct := WitnessAuto.mkAcct witM1Key witPid 1 (witMktData 2)
def witPflAcct : ChainAcct := WitnessAuto.mkAcct witPflKey witPid 1 witPflData
private def witEmptyAcct (k : Pubkey) : ChainAcct := WitnessAuto.mkAcct k splTokenProgId 1 ByteArray.empty
abbrev witMetas : List TxAccMeta :=
  [⟨witDexKey, true⟩, ⟨witM0Key, true⟩, ⟨witPflKey, true⟩, ⟨witLiqTokKey, true⟩,
   ⟨witMintKey, false⟩, ⟨witVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨witM1Key, false⟩]
def witChain : Chain :=
  WitnessAuto.mkChain witSlot [witDexAcct, witM0Acct, witPflAcct, witEmptyAcct witLiqTokKey,
    witEmptyAcct witMintKey, witEmptyAcct witVaultKey, witEmptyAcct splTokenProgId, witM1Acct]
theorem witDex_size : witDexData.size = Dex.size.toNat := by
  simp [witDexData, witSparseBytes_size, Dex.size]
theorem witMkt_size (mid : UInt64) : (witMktData mid).size = Market.size.toNat := by
  simp [witMktData, witSparseBytes_size, Market.size]
theorem witPfl_size : witPflData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl
/-- Generic `LocalTxSetup` builder for a `WitnessAuto.mkChain` fixture. -/
theorem mkChain_localTxSetup {slot : UInt64} {accts : List ChainAcct} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hSz : ∀ a ∈ accts, a.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hLen : metas.length ≤ MAX_TX_ACCOUNTS) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hNodup : (metas.map TxAccMeta.key).Nodup) :
    LocalTxSetup (WitnessAuto.mkChain slot accts) metas sg ix pid :=
  LocalTxSetup.ofLookups (fun _ _ a ha => hSz a (List.mem_of_find?_eq_some ha)) hLen hIx hNodup
theorem witSetup : LocalTxSetup witChain witMetas [] liqMode0Ix witPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq witDex_size) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq (witMkt_size 1)) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq witPfl_size) (by decide)
    iterate 4 decide
    exact Nat.le_trans (Nat.le_of_eq (witMkt_size 2)) (by decide)) (by decide) (by decide) (by decide)
/-- Generic header-field `SpanValid` for any non-duplicate slot in a `TxSlotBundle`. -/
theorem slotHdrSpan {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt) (j : Fin n)
    {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88) : SpanValid (b.slotPtr j.val + off) w := by
  have hf := (facts j).fits
  have ha := (facts j).above
  have hnw : (b.slotPtr j.val + off).toNat = (b.slotPtr j.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩
/-- Generic dirty-slot progId disjointness. -/
theorem bundle_dirty_disj_progId {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) {dirty : List Nat} {x : Ptr} (hx : inSpan b.progIdPtr 32 x) :
    ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, _, nj, hj⟩
  have bj := b.disj_progId nj
  have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  change b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hj
  change (b.dataPtr j.val).toNat = _ at dp
  have := b.slot_info hnd
  omega
/-- Generic dirty-slot header-field disjointness. -/
theorem bundle_dirty_disj_slotField {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88) {x : Ptr}
    (hx : inSpan (b.slotPtr k.val + off) w x) : ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hnw : (b.slotPtr k.val + off).toNat = (b.slotPtr k.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine hdr_disj_dirty b hnd dirty x ?_
  change (b.slotPtr k.val + off).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr k.val + off).toNat + w.toNat at hx
  change (b.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr k.val).toNat + 88
  omega
/-- Generic dirty-slot non-dirty data disjointness. -/
theorem bundle_dirty_disj_data {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {k : Fin n} (hnd : b.nonDup k = true) {dirty : List Nat} (hk : k.val ∉ dirty) {w : UInt64}
    (hw : w.toNat ≤ (b.acct k).data.size) {x : Ptr} (hx : inSpan (b.dataPtr k.val) w x) :
    ¬ b.inDirtyDataSlots dirty x := by
  rintro ⟨j, hjd, hjnd, hjIn⟩
  have hd := b.disj_data (fun (e : k = j) => hk (e ▸ hjd)) hnd hjnd
  have hJ := b.slot_info hjnd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have nw (i : Fin n) : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + 10240 := by
    have hSz : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hof : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
      UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
    rw [u64_add_toNat_noWrap (by omega), hof, hMax]
  unfold spansDisjoint at hd
  rw [nw j, nw k] at hd
  change (b.dataPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr k.val).toNat + w.toNat at hx
  change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hjIn
  omega
/-- Generic `Op17Wall` containment in `b.inDirtyDataSlots [0, 1, 2]`. -/
theorem op17Wall_sub_dirty012 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (h3 : 3 ≤ n)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true) (nd1 : b.nonDup ⟨1, by omega⟩ = true) (nd2 : b.nonDup ⟨2, by omega⟩ = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size) {x : Ptr}
    (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  have mk (j : Fin n) (hj : j.val ∈ [0, 1, 2]) (hnd : b.nonDup j = true) {w : UInt64}
      (hw : w.toNat ≤ (b.acct j).data.size) (hin : inSpan (b.dataPtr j.val) w x) : b.inDirtyDataSlots [0, 1, 2] x :=
    ⟨j, hj, hnd, hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_trans hw (Nat.le_add_right ..)) _)⟩
  rcases hx with hd | hm | hp | hl
  · exact mk ⟨0, by omega⟩ (by simp) nd0 ds hd
  · exact mk ⟨1, by omega⟩ (by simp) nd1 ms hm
  · exact mk ⟨2, by omega⟩ (by simp) nd2 (Nat.le_trans (by decide) fs) hp
  · apply mk ⟨2, by omega⟩ (by simp) nd2 fs
    change (legPtrAt (b.dataPtr 2) 0).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt (b.dataPtr 2) 0).toNat + 104 at hl
    rw [legPtrAt_toNat pf (by decide : (0 : UInt64).toNat < 8)] at hl
    change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
    have h0n : (0 : UInt64).toNat = 0 := rfl
    omega
/-- Evaluate any 8-slot leg sum when legs 0 and 1 are concrete and slots 2..7 are `zeroLeg`. -/
theorem legSum_two {s : SvmState} {p : Ptr} {L0 L1 : Leg}
    (h0 : Leg.read s (legPtrAt p 0) = L0) (h1 : Leg.read s (legPtrAt p 1) = L1)
    (hZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read s (legPtrAt p j) = zeroLeg) (f : Leg → Nat) :
    ((List.range 8).map fun j => f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).sum = f L0 + f L1 + 6 * f zeroLeg := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, h0, h1,
    hZ (UInt64.ofNat 2) (by decide) (by decide), hZ (UInt64.ofNat 3) (by decide) (by decide),
    hZ (UInt64.ofNat 4) (by decide) (by decide), hZ (UInt64.ofNat 5) (by decide) (by decide),
    hZ (UInt64.ofNat 6) (by decide) (by decide), hZ (UInt64.ofNat 7) (by decide) (by decide)]
  omega
/-- Generic `PortfolioMarginCoherent` for a two-leg portfolio with slots 2..7 equal to `zeroLeg`. -/
theorem portfolioMarginCoherent_two {s : SvmState} {p : Ptr} {H : PortfolioHeader} {L0 L1 : Leg}
    (rh : PortfolioHeader.read s p = H) (h0 : Leg.read s (legPtrAt p 0) = L0) (h1 : Leg.read s (legPtrAt p 1) = L1)
    (hZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read s (legPtrAt p j) = zeroLeg)
    (hLock : H.totalLockedMm.toNat = L0.lockedMm.toNat + L1.lockedMm.toNat)
    (hMm : H.totalMm.toNat = L0.cachedMm.toNat + L1.cachedMm.toNat)
    (hIm : H.totalIm.toNat = L0.cachedIm.toNat + L1.cachedIm.toNat)
    (hOpen0 : ¬ (L0.active = 0 ∨ L0.side = SIDE_FLAT ∨ L0.rawBasis = 0))
    (hOpen1 : ¬ (L1.active = 0 ∨ L1.side = SIDE_FLAT ∨ L1.rawBasis = 0)) : PortfolioMarginCoherent s p := by
  refine ⟨?_, ?_, ?_, fun j hj hdisj => ?_⟩
  · unfold PflMmExactRead legSumRead sumLockedMm Specs.legSum
    exact rh ▸ hLock.trans (legSum_two h0 h1 hZ fun L => L.lockedMm.toNat).symm
  · unfold sumCachedMm Specs.legSum
    exact rh ▸ hMm.trans (legSum_two h0 h1 hZ fun L => L.cachedMm.toNat).symm
  · unfold sumCachedIm Specs.legSum
    exact rh ▸ hIm.trans (legSum_two h0 h1 hZ fun L => L.cachedIm.toNat).symm
  · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (h0 ▸ hdisj) hOpen0
    · exact absurd (h1 ▸ hdisj) hOpen1
    all_goals
      rw [hZ _ (by decide) (by decide)]
      decide

end Percolator.Verify.AbstractLiqMultiExistsJ

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsJ."
