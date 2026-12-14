import Percolator.Verify.TypedVaultLpOpenWdBridge
import Percolator.Verify.TypedVaultLpWitnessFixture
import Percolator.Verify.TypedVaultLpCompiledWitness
import LeanSVM.Verify.Hygiene
/-!
Concrete 14-account nonzero-IM (`totalIm = 100000 > 0`, `slot = 10`) fixture, header proof, and
SPL facts for atomic linked-CPI open withdrawal under `vaultLinkedPre` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpWdNonZeroImFixture
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpFlatWdBridge
open Percolator.Verify.TypedVaultLpOpenWdBridge Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpCompiledWitness

/-- 976-byte open `PortfolioHeader` bound to `sampleAmmCtxKey` with **NONZERO IM**
(`capital = 1000000`, `totalLockedMm = 0`, `totalIm = imVal`). -/
def samplePflDataWithIm (imVal : UInt64) : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord imVal ++ wPub sampleAmmCtxKey ++ wZeros 832

/-- 464-byte live `Market` in `STATUS_WINDDOWN (1)` (`marketId = 1`, `dex = concreteTypedWorld.dexKey`). -/
def sampleMktWinddownData : ByteArray :=
  wWord (MAGIC_MARKET.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++
    wPub concreteTypedWorld.dexKey ++ wZeros 416

def sampleAcctsIm (imVal : UInt64) : List ChainAcct :=
  [wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm imVal),
   sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
   sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
   sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct,
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 sampleMktWinddownData,
   wAcct sampleFeedKey systemProgId 1000000 (wZeros 64)]

def sampleDbIm (imVal : UInt64) : AccountDb where
  slot := 10
  accts := fun k => (sampleAcctsIm imVal).find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

/-- 14-account withdrawal tx (`11` base + `1` market + `1` ammCtx + `1` feed) for nonzero IM. -/
def wdrImMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩,
   ⟨sampleVaultAuthPda, false⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩,
   ⟨sampleMktKey, false⟩, ⟨sampleAmmCtxKey, false⟩, ⟨sampleFeedKey, false⟩]

def wdrImSigners : List Pubkey := [sampleUser2Key]
def wdrImIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000

def wdrCoreImMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨sampleMktKey, false⟩]

def wdrCoreImSigners : List Pubkey := [sampleVaultAuthPda]
def wdrCoreImIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

def wdrImS0 : SvmState :=
  vaultLinkedPre sampleVaultLpConfig (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx

private theorem sampleAcctsIm100k_stride_all :
    (sampleAcctsIm 100000).all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

theorem sampleDbIm100k_stride_bound (k : Pubkey) :
    ((sampleDbIm 100000).acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbIm
  dsimp only
  cases h : (sampleAcctsIm 100000).find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleAcctsIm100k_stride_all a (List.mem_of_find?_eq_some h))

theorem wdrIm_bounds :
    AgaveTxBounds (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx :=
  ⟨by decide, fun m _ => sampleDbIm100k_stride_bound m.key, by decide +kernel⟩

theorem wdrIm_next0 (v nxt : UInt64)
    (nd : wdrImS0.readU8 v = ABI.nonDupMarker := by decide +kernel)
    (eqN : v + ((wdrImS0.readU64 (v + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
      nxt := by decide +kernel) :
    AccountView.nextCursor v wdrImS0 = .ok nxt wdrImS0 := by
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
    nd, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, eqN]

private theorem wdrIm_cursors :
    (wdrImS0.readU8 sampleWdrAccs.vault = ABI.nonDupMarker ∧
      sampleWdrAccs.vault + ((wdrImS0.readU64 (sampleWdrAccs.vault + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.receipt) ∧
    (wdrImS0.readU8 sampleWdrAccs.receipt = ABI.nonDupMarker ∧
      sampleWdrAccs.receipt + ((wdrImS0.readU64 (sampleWdrAccs.receipt + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.owner) ∧
    (wdrImS0.readU8 sampleWdrAccs.owner = ABI.nonDupMarker ∧
      sampleWdrAccs.owner + ((wdrImS0.readU64 (sampleWdrAccs.owner + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.destTok) ∧
    (wdrImS0.readU8 sampleWdrAccs.destTok = ABI.nonDupMarker ∧
      sampleWdrAccs.destTok + ((wdrImS0.readU64 (sampleWdrAccs.destTok + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.dex) ∧
    (wdrImS0.readU8 sampleWdrAccs.dex = ABI.nonDupMarker ∧
      sampleWdrAccs.dex + ((wdrImS0.readU64 (sampleWdrAccs.dex + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.vaultPfl) ∧
    (wdrImS0.readU8 sampleWdrAccs.vaultPfl = ABI.nonDupMarker ∧
      sampleWdrAccs.vaultPfl + ((wdrImS0.readU64 (sampleWdrAccs.vaultPfl + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.vaultAuthPda) ∧
    (wdrImS0.readU8 sampleWdrAccs.vaultAuthPda = ABI.nonDupMarker ∧
      sampleWdrAccs.vaultAuthPda + ((wdrImS0.readU64 (sampleWdrAccs.vaultAuthPda + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.mint) ∧
    (wdrImS0.readU8 sampleWdrAccs.mint = ABI.nonDupMarker ∧
      sampleWdrAccs.mint + ((wdrImS0.readU64 (sampleWdrAccs.mint + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.dexVault) ∧
    (wdrImS0.readU8 sampleWdrAccs.dexVault = ABI.nonDupMarker ∧
      sampleWdrAccs.dexVault + ((wdrImS0.readU64 (sampleWdrAccs.dexVault + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.tokProg) ∧
    (wdrImS0.readU8 sampleWdrAccs.tokProg = ABI.nonDupMarker ∧
      sampleWdrAccs.tokProg + ((wdrImS0.readU64 (sampleWdrAccs.tokProg + ABI.accDataLenOffset) +
        ABI.accStrideRoundAdd) &&& ABI.align8Mask) = sampleWdrAccs.percProg) := by
  decide +kernel

private theorem wdrIm_hdr_gates :
    (decide ((14 : UInt64) ≥ 11) && decide (sampleOpenIxS.len ≥ 9)) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.vault == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.receipt == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.owner == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.destTok == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.dex == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.vaultPfl == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.vaultAuthPda == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.mint == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.dexVault == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.tokProg == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 sampleWdrAccs.percProg == ABI.nonDupMarker) = true ∧
    (wdrImS0.readU8 (sampleWdrAccs.owner + ABI.accIsSignerOffset) != 0) = true ∧
    (wdrImS0.readU8 (sampleWdrAccs.vault + ABI.accIsWritableOffset) != 0) = true ∧
    (wdrImS0.readU8 (sampleWdrAccs.receipt + ABI.accIsWritableOffset) != 0) = true ∧
    (wdrImS0.readU8 (sampleWdrAccs.owner + ABI.accIsWritableOffset) != 0) = true ∧
    (!decide (readPubkey wdrImS0 sampleWdrAccs.receipt.keyPtr =
      readPubkey wdrImS0 sampleWdrAccs.owner.keyPtr)) = true ∧
    decide (readPubkey wdrImS0 sampleWdrAccs.vault.ownerPtr = readPubkey wdrImS0 sampleOpenPid) = true ∧
    (wdrImS0.readU64 (sampleWdrAccs.vault + ABI.accDataLenOffset) == PvOff.size) = true ∧
    (wdrImS0.readU32 (sampleWdrAccs.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true ∧
    decide (readPubkey wdrImS0 sampleWdrAccs.percProg.keyPtr =
      readPubkey wdrImS0 (sampleWdrAccs.vault.dataPtr + PvOff.percProg)) = true ∧
    decide (readPubkey wdrImS0 sampleWdrAccs.dex.keyPtr =
      readPubkey wdrImS0 (sampleWdrAccs.vault.dataPtr + PvOff.dex)) = true ∧
    (wdrImS0.readU64 (sampleWdrAccs.tokProg.keyPtr + 0) == SPL_TOK_W0 &&
      wdrImS0.readU64 (sampleWdrAccs.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
      wdrImS0.readU64 (sampleWdrAccs.tokProg.keyPtr + 16) == SPL_TOK_W2 &&
      wdrImS0.readU64 (sampleWdrAccs.tokProg.keyPtr + 24) == SPL_TOK_W3) = true ∧
    decide (readPubkey wdrImS0 sampleWdrAccs.receipt.ownerPtr = readPubkey wdrImS0 sampleOpenPid) = true ∧
    (wdrImS0.readU64 (sampleWdrAccs.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true ∧
    (wdrImS0.readU32 (sampleWdrAccs.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true ∧
    decide (readPubkey wdrImS0 (sampleWdrAccs.receipt.dataPtr + PvRecOff.vault) =
      readPubkey wdrImS0 sampleWdrAccs.vault.keyPtr) = true ∧
    decide (readPubkey wdrImS0 (sampleWdrAccs.receipt.dataPtr + PvRecOff.owner) =
      readPubkey wdrImS0 sampleWdrAccs.owner.keyPtr) = true := by
  decide +kernel

theorem wdrIm_hdr :
    HdrN 14 ACC_MEM_LO sampleWdrAccs sampleOpenIxS sampleOpenPid wdrImS0 := by
  have hVal : ValidSerializedInput wdrImS0 ACC_MEM_LO
      (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) sampleOpenIxS.len := by
    have h0 := validSerializedInput_vaultLinkedPre (cfg := sampleVaultLpConfig) wdrIm_bounds
    have hL : UInt64.ofNat wdrImIx.size = sampleOpenIxS.len := by decide
    rw [hL] at h0
    exact h0
  have hP := hVal.parseIxOnly_valid
  have hL14 : UInt64.ofNat (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners).length = 14 := by
    decide +kernel
  have hA0 : accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 0 =
      sampleWdrAccs.vault := by decide +kernel
  have hIxP : afterAccsPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) + 8 =
      sampleOpenIxS.ptr := by decide +kernel
  have hPid : afterAccsPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) + 8 +
      sampleOpenIxS.len = sampleOpenPid := by decide +kernel
  rw [hL14, hA0, hPid, hIxP] at hP
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := wdrIm_cursors
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27⟩ := wdrIm_hdr_gates
  exact ⟨hP, wdrIm_next0 _ _ c1.1 c1.2, wdrIm_next0 _ _ c2.1 c2.2, wdrIm_next0 _ _ c3.1 c3.2,
    wdrIm_next0 _ _ c4.1 c4.2, wdrIm_next0 _ _ c5.1 c5.2, wdrIm_next0 _ _ c6.1 c6.2,
    wdrIm_next0 _ _ c7.1 c7.2, wdrIm_next0 _ _ c8.1 c8.2, wdrIm_next0 _ _ c9.1 c9.2,
    wdrIm_next0 _ _ c10.1 c10.2, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
    g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩

private theorem wdrIm_spl_geom :
    inAccMem sampleWdrAccs.dex 224 ∧ inAccMem sampleWdrAccs.tokProg 88 ∧
    inAccMem sampleWdrAccs.dexVault 253 ∧ inAccMem sampleWdrAccs.mint 170 ∧
    inAccMem sampleWdrAccs.destTok 253 ∧
    spansDisjoint sampleWdrAccs.dex 224 sampleWdrAccs.dexVault 253 ∧
    spansDisjoint sampleWdrAccs.dex 224 sampleWdrAccs.mint 170 ∧
    spansDisjoint sampleWdrAccs.dex 224 sampleWdrAccs.destTok 253 ∧
    spansDisjoint sampleWdrAccs.dex 224 sampleWdrAccs.tokProg 88 ∧
    spansDisjoint sampleWdrAccs.dexVault 253 sampleWdrAccs.destTok 253 ∧
    spansDisjoint sampleWdrAccs.dexVault 253 sampleWdrAccs.mint 170 ∧
    spansDisjoint sampleWdrAccs.destTok 253 sampleWdrAccs.mint 170 ∧
    spansDisjoint (AccountView.dataPtr sampleWdrAccs.dexVault + 64) 8
      (AccountView.dataPtr sampleWdrAccs.destTok + 64) 8 := by
  decide

private def wdrImSplS : SvmState :=
  { wdrImS0 with
    slot := 0
    cpiHandler := defaultCpiHandler
    callerProgramId := pubkeyToBytes concreteTypedWorld.progId
    linkedCalleeProgs := [] }

private theorem wdrIm_spl_mem :
    wdrImSplS.mem sampleWdrAccs.tokProg = ABI.nonDupMarker ∧
    wdrImSplS.mem sampleWdrAccs.mint = ABI.nonDupMarker ∧
    wdrImSplS.mem sampleWdrAccs.dexVault = ABI.nonDupMarker ∧
    accKey wdrImSplS sampleWdrAccs.tokProg = splTokenProgId ∧
    accKey wdrImSplS sampleWdrAccs.mint = readPubkey wdrImSplS (sampleWdrAccs.dex.dataPtr + DexOff.quoteMint) ∧
    accKey wdrImSplS sampleWdrAccs.dexVault = readPubkey wdrImSplS (sampleWdrAccs.dex.dataPtr + DexOff.vaultPda) ∧
    accKey wdrImSplS sampleWdrAccs.destTok ≠ accKey wdrImSplS sampleWdrAccs.dexVault ∧
    accKey wdrImSplS sampleWdrAccs.mint ≠ accKey wdrImSplS sampleWdrAccs.destTok ∧
    accKey wdrImSplS sampleWdrAccs.dexVault ≠ accKey wdrImSplS sampleWdrAccs.mint ∧
    accOwner wdrImSplS sampleWdrAccs.dexVault = splTokenProgId ∧
    accOwner wdrImSplS sampleWdrAccs.mint = splTokenProgId ∧
    accOwner wdrImSplS sampleWdrAccs.destTok = splTokenProgId ∧
    wdrImSplS.readU64 (sampleWdrAccs.dexVault + ABI.accDataLenOffset) = 165 ∧
    wdrImSplS.readU64 (sampleWdrAccs.mint + ABI.accDataLenOffset) = 82 ∧
    wdrImSplS.readU64 (sampleWdrAccs.destTok + ABI.accDataLenOffset) = 165 ∧
    SplTokenSpecs.accCallerWritable wdrImSplS sampleWdrAccs.dexVault = true ∧
    SplTokenSpecs.accCallerWritable wdrImSplS sampleWdrAccs.destTok = true ∧
    wdrImSplS.mem (sampleWdrAccs.mint.dataPtr + 45) = 1 ∧
    wdrImSplS.mem (sampleWdrAccs.mint.dataPtr + 44) = wdrImSplS.mem (sampleWdrAccs.dex.dataPtr + DexOff.decimals) ∧
    wdrImSplS.mem (sampleWdrAccs.dexVault.dataPtr + 108) = 1 ∧
    wdrImSplS.mem (sampleWdrAccs.destTok.dataPtr + 108) = 1 ∧
    readPubkey wdrImSplS sampleWdrAccs.dexVault.dataPtr = accKey wdrImSplS sampleWdrAccs.mint ∧
    readPubkey wdrImSplS sampleWdrAccs.destTok.dataPtr = accKey wdrImSplS sampleWdrAccs.mint ∧
    wdrImSplS.readU32 (sampleWdrAccs.dexVault.dataPtr + 109) = 0 ∧
    wdrImSplS.readU32 (sampleWdrAccs.destTok.dataPtr + 109) = 0 ∧
    readPubkey wdrImSplS (sampleWdrAccs.dexVault.dataPtr + 32) = accKey wdrImSplS sampleWdrAccs.dexVault ∧
    (wdrImSplS.readU32 (sampleWdrAccs.dexVault.dataPtr + 72) ≠ 1 ∨
      readPubkey wdrImSplS (sampleWdrAccs.dexVault.dataPtr + 76) ≠ accKey wdrImSplS sampleWdrAccs.dexVault) ∧
    (200000 : UInt64).toNat ≤ (splBalance wdrImSplS sampleWdrAccs.dexVault).toNat ∧
    (splBalance wdrImSplS sampleWdrAccs.destTok).toNat + (200000 : UInt64).toNat < 2 ^ 64 ∧
    (CallerAccount wdrImSplS sampleWdrAccs.dexVault ∧
      CallerAccount wdrImSplS sampleWdrAccs.mint ∧
      CallerAccount wdrImSplS sampleWdrAccs.destTok) ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey wdrImSplS sampleWdrAccs.dex)
      (wdrImSplS.mem (sampleWdrAccs.dex.dataPtr + DexOff.vaultBump)))
      wdrImSplS.callerProgramId =
        pubkeyToBytes (accKey wdrImSplS sampleWdrAccs.dexVault) ∧
    ConcreteIsOffCurvePda (accKey wdrImSplS sampleWdrAccs.dexVault) := by
  decide +kernel

theorem wdrIm_spl :
    TypedCoreCpiDischarge.CoreSplFacts
      { withSlot0Handler wdrImS0 sampleWdrAccs.percProg defaultCpiHandler with
        cpiHandler := defaultCpiHandler
        callerProgramId := pubkeyToBytes (accKey wdrImS0 sampleWdrAccs.percProg)
        linkedCalleeProgs := [] }
      sampleWdrAccs.dex sampleWdrAccs.tokProg sampleWdrAccs.dexVault sampleWdrAccs.mint
      sampleWdrAccs.destTok 200000 := by
  have hCaller : accKey wdrImS0 sampleWdrAccs.percProg = concreteTypedWorld.progId := by decide +kernel
  change TypedCoreCpiDischarge.CoreSplFacts
    { wdrImS0 with
      slot := 0
      cpiHandler := defaultCpiHandler
      callerProgramId := pubkeyToBytes (accKey wdrImS0 sampleWdrAccs.percProg)
      linkedCalleeProgs := [] } _ _ _ _ _ _
  rw [hCaller]
  change TypedCoreCpiDischarge.CoreSplFacts wdrImSplS _ _ _ _ _ _
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := wdrIm_spl_geom
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19,
    m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, ⟨s1, s2, s3⟩, m31, m32⟩ := wdrIm_spl_mem
  refine ⟨rfl, by decide, by decide, by decide,
    g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13,
    m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19,
    m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, ?_, m31, m32⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact s1
  · exact s2
  · exact s3

#print axioms wdrIm_bounds
#print axioms wdrIm_hdr
#print axioms wdrIm_spl
end Percolator.Verify.TypedVaultLpWdNonZeroImFixture
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdNonZeroImFixture."
