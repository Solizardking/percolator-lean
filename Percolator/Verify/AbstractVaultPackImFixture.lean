import Percolator.Verify.AbstractVaultPackOpenWdBridge
import Percolator.Verify.AbstractVaultPackLpWithdraw
import LeanSVM.Verify.Hygiene
/-! Collapsed 14-account nonzero-IM fixture, header, SPL, and `PayHypsTrail` proofs (#150, #171). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultPackImFixture
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault TypedChainComposition
open AbstractVaultWithdrawExists AbstractVaultWithdrawCpi AbstractVaultWithdrawFinal AbstractVaultWithdrawFull
open AbstractVaultOpenTrailBase AbstractVaultLpDelta AbstractVaultLpWithdrawPre AbstractVaultLpWitnessFixture
open AbstractVaultLpFlatWdBridge AbstractVaultPackOpenWdBridge AbstractVaultPackLpWithdraw

def wdrImS0 : SvmState := vaultLinkedPre sampleVaultLpConfig (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx
theorem wdrIm_bounds : AgaveTxBounds (sampleDbIm 100000) wdrImMetas wdrImSigners wdrImIx :=
  have hAll : (sampleAcctsIm 100000).all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) =
      true := by decide +kernel
  ⟨by decide, fun m _ => by
    unfold Chain.acctOrEmpty sampleDbIm
    dsimp only
    cases h : (sampleAcctsIm 100000).find? (fun a => a.key == m.key) with
    | none =>
      dsimp only
      decide
    | some a => exact of_decide_eq_true (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h)), by decide +kernel⟩
theorem wdrIm_next0 (v nxt : UInt64) (nd : wdrImS0.readU8 v = ABI.nonDupMarker := by decide +kernel)
    (eqN : v + ((wdrImS0.readU64 (v + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
      nxt := by decide +kernel) : AccountView.nextCursor v wdrImS0 = .ok nxt wdrImS0 := by
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, nd, beq_self_eq_true,
    ↓reduceIte, Pure.pure, SolanaM.pure, eqN]

private abbrev A := sampleWdrAccs
private abbrev S0 := wdrImS0
private abbrev nx (v nxt : UInt64) := @wdrIm_next0 v nxt
private abbrev mkC (a b : AccountView) : Prop := S0.readU8 a = ABI.nonDupMarker ∧
  a + ((S0.readU64 (a + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = b
private abbrev ndB (a : AccountView) : Prop := (S0.readU8 a == ABI.nonDupMarker) = true
private abbrev wrB (a : AccountView) : Prop := (S0.readU8 (a + ABI.accIsWritableOffset) != 0) = true
private abbrev pkB (p q : Ptr) : Prop := decide (readPubkey S0 p = readPubkey S0 q) = true
private theorem wdrIm_hdr_eqs : UInt64.ofNat (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners).length = 14 ∧
    accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 0 = A.vault ∧
    afterAccsPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) + 8 = sampleOpenIxS.ptr ∧
    afterAccsPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) + 8 +
      sampleOpenIxS.len = sampleOpenPid := by decide +kernel
private theorem wdrIm_hdr_checks :
    mkC A.vault A.receipt ∧ mkC A.receipt A.owner ∧ mkC A.owner A.destTok ∧ mkC A.destTok A.dex ∧
    mkC A.dex A.vaultPfl ∧ mkC A.vaultPfl A.vaultAuthPda ∧ mkC A.vaultAuthPda A.mint ∧ mkC A.mint A.dexVault ∧
    mkC A.dexVault A.tokProg ∧ mkC A.tokProg A.percProg ∧
    (decide ((14 : UInt64) ≥ 11) && decide (sampleOpenIxS.len ≥ 9)) = true ∧
    ndB A.vault ∧ ndB A.receipt ∧ ndB A.owner ∧ ndB A.destTok ∧ ndB A.dex ∧ ndB A.vaultPfl ∧
    ndB A.vaultAuthPda ∧ ndB A.mint ∧ ndB A.dexVault ∧ ndB A.tokProg ∧ ndB A.percProg ∧
    (S0.readU8 (A.owner + ABI.accIsSignerOffset) != 0) = true ∧ wrB A.vault ∧ wrB A.receipt ∧ wrB A.owner ∧
    (!decide (readPubkey S0 A.receipt.keyPtr = readPubkey S0 A.owner.keyPtr)) = true ∧
    pkB A.vault.ownerPtr sampleOpenPid ∧ (S0.readU64 (A.vault + ABI.accDataLenOffset) == PvOff.size) = true ∧
    (S0.readU32 (A.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true ∧
    pkB A.percProg.keyPtr (A.vault.dataPtr + PvOff.percProg) ∧ pkB A.dex.keyPtr (A.vault.dataPtr + PvOff.dex) ∧
    (S0.readU64 (A.tokProg.keyPtr + 0) == SPL_TOK_W0 && S0.readU64 (A.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
      S0.readU64 (A.tokProg.keyPtr + 16) == SPL_TOK_W2 && S0.readU64 (A.tokProg.keyPtr + 24) == SPL_TOK_W3) = true ∧
    pkB A.receipt.ownerPtr sampleOpenPid ∧ (S0.readU64 (A.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true ∧
    (S0.readU32 (A.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true ∧
    pkB (A.receipt.dataPtr + PvRecOff.vault) A.vault.keyPtr ∧
    pkB (A.receipt.dataPtr + PvRecOff.owner) A.owner.keyPtr := by decide +kernel
theorem wdrIm_hdr : HdrN 14 ACC_MEM_LO A sampleOpenIxS sampleOpenPid wdrImS0 := by
  have hVal : ValidSerializedInput wdrImS0 ACC_MEM_LO
      (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) sampleOpenIxS.len :=
    (by decide : UInt64.ofNat wdrImIx.size = sampleOpenIxS.len) ▸
      validSerializedInput_vaultLinkedPre (cfg := sampleVaultLpConfig) wdrIm_bounds
  have hP := hVal.parseIxOnly_valid
  have hS := wdrIm_hdr_eqs
  rw [hS.1, hS.2.1, hS.2.2.2, hS.2.2.1] at hP
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13,
    g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := wdrIm_hdr_checks
  exact ⟨hP, nx _ _ c1.1 c1.2, nx _ _ c2.1 c2.2, nx _ _ c3.1 c3.2, nx _ _ c4.1 c4.2, nx _ _ c5.1 c5.2,
    nx _ _ c6.1 c6.2, nx _ _ c7.1 c7.2, nx _ _ c8.1 c8.2, nx _ _ c9.1 c9.2, nx _ _ c10.1 c10.2, g0, g1, g2, g3,
    g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26,
    g27⟩

private def Sp : SvmState :=
  { wdrImS0 with
    slot := 0
    cpiHandler := defaultCpiHandler
    callerProgramId := pubkeyToBytes concreteTypedWorld.progId
    linkedCalleeProgs := [] }
private abbrev sk (v : AccountView) := accKey Sp v
private abbrev so (v : AccountView) := accOwner Sp v
private abbrev spk (p : Ptr) := readPubkey Sp p
private abbrev sr64 (p : Ptr) := Sp.readU64 p
private abbrev sr32 (p : Ptr) := Sp.readU32 p
private abbrev sm (p : Ptr) := Sp.mem p
private theorem wdrIm_spl_mem :
    sm A.tokProg = ABI.nonDupMarker ∧ sm A.mint = ABI.nonDupMarker ∧ sm A.dexVault = ABI.nonDupMarker ∧
    sk A.tokProg = splTokenProgId ∧ sk A.mint = spk (A.dex.dataPtr + DexOff.quoteMint) ∧
    sk A.dexVault = spk (A.dex.dataPtr + DexOff.vaultPda) ∧ sk A.destTok ≠ sk A.dexVault ∧
    sk A.mint ≠ sk A.destTok ∧ sk A.dexVault ≠ sk A.mint ∧ so A.dexVault = splTokenProgId ∧
    so A.mint = splTokenProgId ∧ so A.destTok = splTokenProgId ∧ sr64 (A.dexVault + ABI.accDataLenOffset) = 165 ∧
    sr64 (A.mint + ABI.accDataLenOffset) = 82 ∧ sr64 (A.destTok + ABI.accDataLenOffset) = 165 ∧
    SplTokenSpecs.accCallerWritable Sp A.dexVault = true ∧
    SplTokenSpecs.accCallerWritable Sp A.destTok = true ∧ sm (A.mint.dataPtr + 45) = 1 ∧
    sm (A.mint.dataPtr + 44) = sm (A.dex.dataPtr + DexOff.decimals) ∧ sm (A.dexVault.dataPtr + 108) = 1 ∧
    sm (A.destTok.dataPtr + 108) = 1 ∧ spk A.dexVault.dataPtr = sk A.mint ∧ spk A.destTok.dataPtr = sk A.mint ∧
    sr32 (A.dexVault.dataPtr + 109) = 0 ∧ sr32 (A.destTok.dataPtr + 109) = 0 ∧
    spk (A.dexVault.dataPtr + 32) = sk A.dexVault ∧
    (sr32 (A.dexVault.dataPtr + 72) ≠ 1 ∨ spk (A.dexVault.dataPtr + 76) ≠ sk A.dexVault) ∧
    (200000 : UInt64).toNat ≤ (splBalance Sp A.dexVault).toNat ∧
    (splBalance Sp A.destTok).toNat + (200000 : UInt64).toNat < 2 ^ 64 ∧
    (CallerAccount Sp A.dexVault ∧ CallerAccount Sp A.mint ∧ CallerAccount Sp A.destTok) ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (sk A.dex) (sm (A.dex.dataPtr + DexOff.vaultBump)))
      Sp.callerProgramId = pubkeyToBytes (sk A.dexVault) ∧ ConcreteIsOffCurvePda (sk A.dexVault) := by
  decide +kernel
theorem wdrIm_spl :
    AbstractCoreCpiDischarge.CoreSplFacts { withSlot0Handler wdrImS0 A.percProg defaultCpiHandler with
      cpiHandler := defaultCpiHandler
      callerProgramId := pubkeyToBytes (accKey wdrImS0 A.percProg)
      linkedCalleeProgs := [] } A.dex A.tokProg A.dexVault A.mint A.destTok 200000 := by
  have hCaller : accKey wdrImS0 A.percProg = concreteTypedWorld.progId := by decide +kernel
  change AbstractCoreCpiDischarge.CoreSplFacts { wdrImS0 with
    slot := 0
    cpiHandler := defaultCpiHandler
    callerProgramId := pubkeyToBytes (accKey wdrImS0 A.percProg)
    linkedCalleeProgs := [] } _ _ _ _ _ _
  rw [hCaller]
  change AbstractCoreCpiDischarge.CoreSplFacts Sp _ _ _ _ _ _
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22,
    m23, m24, m25, m26, m27, m28, m29, ⟨s1, s2, s3⟩, m31, m32⟩ := wdrIm_spl_mem
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, m1, m2, m3, m4, m5, m6, m7, m8,
    m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, ?_,
    m31, m32⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  all_goals first | exact s1 | exact s2 | exact s3

theorem wdrIm_pay : PayHypsTrail A [sampleOpenMkt] wdrImS0 := by
  refine ⟨by decide, ?_, ?_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
    by decide +kernel, rfl, fun x hx => by
      simp only [WHdrs, WViews, vtViewsTrail, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact avoids_wall (by decide) (by decide) (by decide) (by decide)
                      | exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail]),
    sampleOpen_cpiAvoid wdrImS0⟩
  all_goals
    try dsimp only [WHdrs, WViews, vtViewsTrail]
    try simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

end Percolator.Verify.AbstractVaultPackImFixture
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultPackImFixture."