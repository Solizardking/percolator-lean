import Percolator.Verify.AbstractVaultPackCompiled
import Percolator.Verify.AbstractVaultLpFlatWdBridge
import Percolator.Verify.AbstractVaultLpWdAuthGate
import LeanSVM.Verify.Hygiene
/-!
Collapsed positive-payout `VaultLpStep.vaultWithdrawCpi` (`sampleDb0`), shared CPI-auth witness helper,
and over-cap nonzero-IM rejection (`sampleDbIm 170000`) witness (#150, #171).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultPackLpWithdraw
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.PercolatorVault
open Percolator.Core.VaultOps TypedChainComposition TypedCoreOwnerScopedNi AbstractOpenOwnerBase
open AbstractShareLedgerTrace AbstractVaultLpNavMath AbstractVaultLpReceiptNi AbstractVaultLpDelta AbstractVaultLpStep
open AbstractVaultLpWithdrawPre AbstractVaultLpWitnessFixture AbstractVaultWithdrawExists AbstractVaultWithdrawCpi
open AbstractVaultWithdrawFinal AbstractVaultCpiDischarge AbstractVaultLpFlatWdBridge AbstractVaultPackCompiled

def wdrPvMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, true⟩, ⟨sampleUser2TokKey, true⟩,
   ⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def wdrPvSigners : List Pubkey := [sampleUser2Key]
def wdrPvIx : ByteArray := ByteArray.mk #[3] ++ wWord 200000
private def wdrS0 : SvmState := vaultLinkedPre sampleVaultLpConfig sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx
private abbrev A := sampleWdrAccs
private abbrev k0 (v : AccountView) := accKey wdrS0 v
private abbrev o0 (v : AccountView) := accOwner wdrS0 v
private abbrev pk0 (p : Ptr) := readPubkey wdrS0 p
private abbrev r64 (p : Ptr) := wdrS0.readU64 p
private abbrev r32 (p : Ptr) := wdrS0.readU32 p
private abbrev m0 (p : Ptr) := wdrS0.mem p

private theorem wdr_core_d :
    o0 A.dex = k0 A.percProg ∧ r64 (A.dex + ABI.accDataLenOffset) = DexOff.size ∧
    r32 (A.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧ k0 A.mint = pk0 (A.dex.dataPtr + DexOff.quoteMint) ∧
    k0 A.dexVault = pk0 (A.dex.dataPtr + DexOff.vaultPda) ∧ o0 A.vaultPfl = k0 A.percProg ∧
    r64 (A.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    r32 (A.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧ k0 A.dex = pk0 (A.vaultPfl.dataPtr + PflOff.dex) ∧
    k0 A.vaultAuthPda = pk0 (A.vaultPfl.dataPtr + PflOff.owner) ∧ (200000 : UInt64) > 0 ∧
    (200000 : UInt64).toNat ≤ (r64 (A.vaultPfl.dataPtr + PflOff.capital)).toNat ∧
    (200000 : UInt64).toNat ≤ (r64 (A.dex.dataPtr + DexOff.totalCapital)).toNat ∧
    (∀ j : Fin 8, m0 (A.vaultPfl.dataPtr + 144 + UInt64.ofNat j.val * 104) = 0) ∧
    r64 (A.vaultPfl.dataPtr + PflOff.totalIm) = 0 ∧ r64 (A.vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 ∧
    (200000 : UInt64).toNat ≤ (r64 (A.dex.dataPtr + DexOff.vaultBalance)).toNat := by decide +kernel

private theorem wdr_core_s :
    k0 A.tokProg = splTokenProgId ∧ r64 (A.dexVault + ABI.accDataLenOffset) = 165 ∧
    r64 (A.mint + ABI.accDataLenOffset) = 82 ∧ r64 (A.destTok + ABI.accDataLenOffset) = 165 ∧
    o0 A.dexVault = splTokenProgId ∧ o0 A.mint = splTokenProgId ∧ o0 A.destTok = splTokenProgId ∧
    m0 (A.mint.dataPtr + 45) = 1 ∧ m0 (A.mint.dataPtr + 44) = m0 (A.dex.dataPtr + DexOff.decimals) ∧
    m0 (A.dexVault.dataPtr + 108) = 1 ∧ m0 (A.destTok.dataPtr + 108) = 1 ∧
    pk0 A.dexVault.dataPtr = k0 A.mint ∧ pk0 A.destTok.dataPtr = k0 A.mint ∧
    r32 (A.dexVault.dataPtr + 109) = 0 ∧ r32 (A.destTok.dataPtr + 109) = 0 ∧
    pk0 (A.dexVault.dataPtr + 32) = k0 A.dexVault ∧
    (r32 (A.dexVault.dataPtr + 72) ≠ 1 ∨ pk0 (A.dexVault.dataPtr + 76) ≠ k0 A.dexVault) ∧
    (200000 : UInt64).toNat ≤ (splBalance wdrS0 A.dexVault).toNat ∧
    (splBalance wdrS0 A.destTok).toNat + (200000 : UInt64).toNat < 2 ^ 64 := by decide +kernel

private theorem wdr_coreFacts :
    CoreVaultCpiPremises wdrS0 A.percProg A.dex A.vaultPfl A.vaultAuthPda A.destTok A.mint A.dexVault A.tokProg
      200000 := by
  have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := wdr_core_d
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := wdr_core_s
  refine ⟨by decide, ?_, by decide +kernel, ?_, by decide +kernel, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
    d12, d13, d14, d15, d16, d17, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
    s19, by decide +kernel, by decide +kernel⟩
  all_goals
    try dsimp only [Seven]
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem wdr_pay : PayHyps A sampleWdrIxS wdrS0 := by
  refine ⟨sampleWdr_hdr_mem, ?_, ⟨wdr_coreFacts.nodup, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨?_, ?_, by decide +kernel,
        by decide +kernel, by decide +kernel⟩⟩,
    by decide +kernel, rfl, sampleWdr_hdr_avoids, sampleWdr_cpiAvoid wdrS0⟩
  all_goals
    try dsimp only [Seven]
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private abbrev sp0 := txAccSpecs sampleDb0 wdrPvMetas wdrPvSigners
private abbrev ap (i : Nat) : Ptr := accPtr ACC_MEM_LO sp0 i
private theorem wdr_ptrs :
    sp0.length = 11 ∧ ap 0 = A.vault ∧ ap 1 = A.receipt ∧ ap 2 = A.owner ∧ ap 3 = A.destTok ∧ ap 4 = A.dex ∧
    ap 5 = A.vaultPfl ∧ ap 6 = A.vaultAuthPda ∧ ap 7 = A.mint ∧ ap 8 = A.dexVault ∧ ap 9 = A.tokProg ∧
    ap 10 = A.percProg ∧ afterAccsPtr ACC_MEM_LO sp0 + 8 = sampleWdrIxS.ptr ∧
    UInt64.ofNat wdrPvIx.size = sampleWdrIxS.len ∧
    afterAccsPtr ACC_MEM_LO sp0 + 8 + UInt64.ofNat wdrPvIx.size = sampleWdrPid := by decide +kernel
private theorem wdrPv_bounds : AgaveTxBounds sampleDb0 wdrPvMetas wdrPvSigners wdrPvIx :=
  ⟨by decide, fun m _ => sampleDb0_stride_bound m.key, by decide +kernel⟩
private theorem wdr_checks : VaultHeaderChecks A sampleWdrIxS sampleWdrPid wdrS0 := by
  constructor
  all_goals decide +kernel
private theorem wdr_end_to_end : EndToEndVaultHyps ACC_MEM_LO A sampleWdrIxS sampleWdrPid wdrS0 := by
  have ⟨pL, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, pIx, pLen, pPid⟩ := wdr_ptrs
  have hVal : ValidSerializedInput wdrS0 ACC_MEM_LO sp0 sampleWdrIxS.len :=
    pLen ▸ validSerializedInput_vaultLinkedPre (cfg := sampleVaultLpConfig) wdrPv_bounds
  refine ⟨⟨sp0, hVal, pL, p0.symm, p1.symm, p2.symm, p3.symm, p4.symm, p5.symm, p6.symm, p7.symm, p8.symm, p9.symm,
      p10.symm, pIx.symm, (pLen ▸ pPid).symm⟩, wdr_checks, by decide, by decide, sampleWdr_lay,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun j hj => by
      have fin : ∀ k : Fin 8, wdrS0.readU8 (A.vaultPfl.dataPtr + PflOff.headerSize +
          UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
      simpa only [UInt64.ofNat_toNat] using fin ⟨j.toNat, hj⟩⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩,
    sampleWdr_bal, wdr_pay, sampleWdr_clear, ⟨defaultCpiHandler, by
      have hk : accKey wdrS0 A.percProg = concreteTypedWorld.progId := by decide +kernel
      rw [hk]
      rfl⟩,
    fun _ => (show payoutOf A sampleWdrIxS wdrS0 = 200000 from by decide +kernel) ▸ wdr_coreFacts⟩

private theorem wdrPv_run_ok :
    ∃ a mk u t, pvWithdrawPreCpi ACC_MEM_LO wdrS0 = .ok (a, (200000 : UInt64), mk, 0) u ∧
      1265 ≤ u.stackSp.toNat ∧ AbstractVaultWithdrawExists.hwCpi a 200000 mk 0 u = .ok () t :=
  flat_wd_linked_of_end_to_end wdr_end_to_end (by decide +kernel)

/-- Shared `VaultLpStep.vaultWithdrawCpi` + authentic post-gate witness builder for 11- and 14-account paths. -/
theorem withdraw_cpi_auth_step {db : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a : Accs} {mk nm : UInt64} {uB2 tPv : SvmState} {oldPfl : ChainAcct}
    (hB : AgaveTxBounds db metas sg ix) (hLen : 11 ≤ metas.length)
    (hIx : ix = wdrPvIx) (hPref : metas.take 11 = wdrPvMetas)
    (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ sampleOtherRecKey)
    (hNd : (txAccSpecs db metas sg).all (fun s => !s.isDup) = true)
    (hLive : VaultLiveAt sampleVaultProgId sampleVaultKey db) (hPflLk : db.accts sampleLpPflKey = some oldPfl)
    (hPflOwn : oldPfl.owner = concreteTypedWorld.progId) (hPflSz : oldPfl.data.size = PflOff.size.toNat)
    (hPflMag : byteArrayReadU32 oldPfl.data 0 = MAGIC_PORTFOLIO) (hOldReal : VaultRealizedEquity oldPfl = 1000000)
    (hTot0 : vaultTotalShares db sampleVaultKey = 1000000) (hRoom : 1265 ≤ uB2.stackSp.toNat)
    (hFit : 11 + nm.toNat ≤ metas.length) (hNmLe : nm.toNat ≤ 8)
    (hMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs db metas sg) 11)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre sampleVaultLpConfig db metas sg ix) =
      .ok (a, 200000, mk, nm) uB2) (hCpi : AbstractVaultWithdrawExists.hwCpi a 200000 mk nm uB2 = .ok () tPv) :
    ∃ postPfl, VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow db
        (commitTx db metas sg tPv) ∧ vaultTotalShares (commitTx db metas sg tPv) sampleVaultKey = 800000 ∧
      (commitTx db metas sg tPv).accts sampleLpPflKey = some postPfl ∧ VaultRealizedEquity postPfl = 800000 ∧
      (pflOf postPfl).totalIm = (pflOf oldPfl).totalIm := by
  have hAt (i : Nat) (hi : i < 11) : metas[i]? = wdrPvMetas[i]? :=
    (List.getElem?_take_of_lt hi).symm.trans (congrArg (·[i]?) hPref)
  have km (i : Nat) (hi : i < 11) := congrArg (Option.map TxAccMeta.key) (hAt i hi)
  have hK0 : metas[0]?.map TxAccMeta.key = some sampleVaultKey := (km 0 (by decide)).trans rfl
  have hK5 : metas[5]?.map TxAccMeta.key = some sampleLpPflKey := (km 5 (by decide)).trans rfl
  have hK10 : metas[10]?.map TxAccMeta.key = some concreteTypedWorld.progId := (km 10 (by decide)).trans rfl
  have hWr5 : ∀ m5, metas[5]? = some m5 → m5.isWritable = true := fun _ hm => by
    rw [hAt 5 (by decide)] at hm
    cases Option.some.inj hm
    rfl
  let bPv := mkNonDupBundle (progId := sampleVaultLpConfig.vaultProgId) (n := 11) hB hLen hNd
  have hBk (i : Fin 11) : bPv.key i = (wdrPvMetas[i.val]'i.isLt).key := by
    have hEq := hAt i.val i.isLt
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt hLen), List.getElem?_eq_getElem i.isLt] at hEq
    exact congrArg TxAccMeta.key (Option.some.inj hEq)
  have hTrailNd : ∀ j : Fin metas.length, 11 ≤ j.val → j.val < 11 + nm.toNat →
      ((txAccSpecs db metas sg)[j.val]'(by
        rw [txAccSpecs_length]
        exact j.isLt)).isDup = false := fun j _ _ => by
    simpa using List.all_eq_true.mp hNd _ (List.getElem_mem (l := txAccSpecs db metas sg) (n := j.val)
      (by rw [txAccSpecs_length]
          exact j.isLt))
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow db
      (commitTx db metas sg tPv) := .vaultWithdrawCpi metas sg ix a 200000 mk nm uB2 tPv bPv
    (hIx ▸ by decide) (hIx ▸ by decide) (hBk 0) (hBk 5) (hBk 10) hWr5 hRecRO hRoom hFit hNmLe hTrailNd hMk hPre
    hCpi
  obtain ⟨postPfl, hPostPfl, hZeroOrDeb, hEqPost, _, _, _, _, _, hTotPost, _, _, _⟩ :=
    AbstractVaultLpWdAuthGate.withdraw_authentic_pos_post_gate hB hK0 hK5 hK10 hWr5 hLive hPflLk
      hPflOwn hPflSz hPflMag hRoom hFit hNmLe hTrailNd hMk hPre hCpi
  have hBurn : (byteArrayReadU64 ix 1).toNat = 200000 := hIx ▸ (by decide +kernel)
  have hImEq : (pflOf postPfl).totalIm = (pflOf oldPfl).totalIm := by
    rcases hZeroOrDeb with ⟨hZ, _, _⟩ | ⟨_, hNeg⟩
    · exact absurd hZ (by decide)
    · rw [congrArg PortfolioHeader.totalIm hNeg.2.2.2.2.1]
  exact ⟨postPfl, hStep, by rw [show sampleVaultKey = sampleVaultLpConfig.vaultKey from rfl, hTotPost,
      show sampleVaultLpConfig.vaultKey = sampleVaultKey from rfl, hTot0, hBurn],
    hPostPfl, by
      rw [hEqPost, hOldReal]
      decide, hImEq⟩

/-- Closed atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` with positive payout (`200000`). -/
theorem witness_vaultWithdrawCpi_positive_step :
    ∃ c' postPfl, VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow sampleDb0 c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧ VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hRoom, hCpi⟩ := wdrPv_run_ok
  have hTot0 : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [sample_vault_lk]
    decide +kernel
  obtain ⟨postPfl, hStep, hTot, hPfl, hReal, _⟩ := withdraw_cpi_auth_step wdrPv_bounds (by decide) rfl rfl
    (ro_of_all (by decide +kernel : wdrPvMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true))
    (by decide +kernel) ⟨sample_vault_live.1.1, hTot0.symm ▸ by decide⟩ sample_pfl_lk rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hTot0 hRoom (by decide) (by decide)
    (fun h => by cases h) hPre hCpi
  exact ⟨_, postPfl, hStep, hTot, hPfl, hReal⟩

def samplePflDataWithIm (imVal : UInt64) : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++ wPub concreteTypedWorld.dexKey ++
    wPub sampleVaultAuthPda ++ wWord 1000000 ++ wWord 0 ++ wWord imVal ++ wPub sampleAmmCtxKey ++ wZeros 832
def sampleMktWinddownData : ByteArray :=
  wWord (MAGIC_MARKET.toUInt64 ||| ((1 : UInt64) <<< 32)) ++ wWord 1 ++ wPub concreteTypedWorld.dexKey ++ wZeros 416
def sampleAcctsIm (imVal : UInt64) : List ChainAcct :=
  [wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm imVal), sampleVaultAcct,
   sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct, sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct,
   sampleDexVaultAcct, sampleVaultAuthAcct, sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct,
   wAcct sampleMktKey concreteTypedWorld.progId 1000000 sampleMktWinddownData,
   wAcct sampleFeedKey systemProgId 1000000 (wZeros 64)]
def sampleDbIm (imVal : UInt64) : AccountDb :=
  { slot := 10, accts := fun k => (sampleAcctsIm imVal).find? (fun a => a.key == k),
    keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h }
def wdrImMetas : List TxAccMeta :=
  wdrPvMetas ++ [⟨sampleMktKey, false⟩, ⟨sampleAmmCtxKey, false⟩, ⟨sampleFeedKey, false⟩]
def wdrImSigners : List Pubkey := [sampleUser2Key]
def wdrImIx : ByteArray := wdrPvIx
def wdrCoreImMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩, ⟨sampleUser2TokKey, true⟩,
   ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨sampleMktKey, false⟩]
def wdrCoreImSigners : List Pubkey := [sampleVaultAuthPda]
def wdrCoreImIx : ByteArray := ByteArray.mk #[7] ++ wWord 200000

/-- Negative witness: `pvRequireExitGate` rejects over-cap nonzero IM (`170000 > 160000`). -/
theorem witness_nonzero_im_over_cap_rejected :
    ∃ tCore sErr,
      handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx sampleVaultLpConfig.w.progId) =
        .ok () tCore ∧
      pvRequireExitGate (AccountView.dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners) 1)) 200000 tCore =
        .err VErr.imCapExceeded sErr := by
  let s0 := serializeTx (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners wdrCoreImIx sampleVaultLpConfig.w.progId
  let p := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 170000) wdrCoreImMetas wdrCoreImSigners) 1)
  have h : (match handleWithdrawCollateral ACC_MEM_LO s0 with
      | .ok () t => match pvRequireExitGate p 200000 t with
        | .err c _ => c == VErr.imCapExceeded | .ok () _ => false
      | .err _ _ => false) = true := by decide +kernel
  cases hCore : handleWithdrawCollateral ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hCore] at h
    cases h
  | ok u tCore =>
    cases u
    rw [hCore] at h
    dsimp only at h
    obtain ⟨sErr, hGate⟩ := of_svm_err h
    exact ⟨tCore, sErr, rfl, hGate⟩

end Percolator.Verify.AbstractVaultPackLpWithdraw
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultPackLpWithdraw."