import Percolator.Verify.TypedVaultLpPosPnlFixture
import Percolator.Verify.TypedVaultLpFlatWdBridge
import Percolator.Verify.TypedCoreCpiDischarge
import LeanSVM.Verify.Hygiene

/-!
Symbolic Core Op 7 flat-leg discharge for `TypedVaultLpPosPnlWitness` (`active = 1`,
`side = SIDE_FLAT`, `posPnl = 200000 > 0`) via `core_dispatch_withdrawCollateral_flat` (Issue #150).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpPosPnlCore

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpFlatWdBridge
open Percolator.Verify.TypedVaultLpFlatCpiBridge Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultLpPosPnlFixture

private theorem validSerializedInput_flat {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (flatCalleeState c metas sg ix progId) ACC_MEM_LO
      (txAccSpecs c metas sg) (UInt64.ofNat ix.size) := by
  have hV := hB.valid_input progId
  have hm : (serializeTx c metas sg ix progId).mem = (flatCalleeState c metas sg ix progId).mem := rfl
  exact ⟨hV.aboveAccLo, hV.noWrap, hV.lenLt64,
    by simpa only [SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, hm]
      using hV.numAccsEq,
    fun k hk => by
      have hk' := hV.slotsValid k hk
      unfold ValidAccSlot at hk' ⊢
      cases hD : ((txAccSpecs c metas sg)[k]'hk).isDup with
      | true =>
        simp only [hD, ↓reduceIte, SvmState.readU8, hm] at hk' ⊢
        exact hk'
      | false =>
        simp only [hD, Bool.false_eq_true, ↓reduceIte, SvmState.readU8, SvmState.readU64,
          SvmState.readU32, readPubkey, hm] at hk' ⊢
        exact hk',
    by simpa only [SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, hm]
      using hV.ixLenEq⟩

private theorem wdrPosCore_valid : ValidSerializedInput wdrPosFlatPre ACC_MEM_LO wdrPosSpecs 9 := by
  have hB : AgaveTxBounds wdrPosCoreDb wdrPosCoreMetas wdrPosCoreSigners wdrPosCoreIx :=
    ⟨by decide, fun m _ => sampleDbPosPnl_stride_bound m.key, by decide +kernel⟩
  have hV := validSerializedInput_flat (progId := sampleVaultLpConfig.w.progId) hB
  have hIxLen : UInt64.ofNat wdrPosCoreIx.size = 9 := by decide +kernel
  rw [hIxLen] at hV
  exact hV

private theorem wdrPosFlat_parse :
    Input.parseIxOnly ACC_MEM_LO wdrPosFlatPre =
      .ok (7, wdrPosSlot 0, ⟨afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8, 9⟩,
        afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 9) wdrPosFlatPre ∧
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts wdrPosFlatPre =
      .ok (wdrPosSlot 0, wdrPosSlot 1, wdrPosSlot 2, wdrPosSlot 3, wdrPosSlot 4, wdrPosSlot 5,
        wdrPosSlot 6, wdrPosSlot 7, 0, ⟨afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8, 9⟩,
        afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 9) wdrPosFlatPre := by
  obtain ⟨hPix, _, hUnp⟩ := valid7_parse_and_unpack wdrPosCore_valid (by decide) (by decide +kernel)
  exact ⟨hPix, hUnp⟩

private theorem wdrPosFlat_spl_g :
    wdrPosFlatPre.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    ¬ wdrPosFlatPre.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) ∧
    wdrPosFlatPre.callerProgramId.length = 32 ∧
    inAccMem (wdrPosSlot 0) 224 ∧ inAccMem (wdrPosSlot 6) 88 ∧ inAccMem (wdrPosSlot 5) 253 ∧
    inAccMem (wdrPosSlot 4) 170 ∧ inAccMem (wdrPosSlot 3) 253 ∧
    spansDisjoint (wdrPosSlot 0) 224 (wdrPosSlot 5) 253 ∧
    spansDisjoint (wdrPosSlot 0) 224 (wdrPosSlot 4) 170 ∧
    spansDisjoint (wdrPosSlot 0) 224 (wdrPosSlot 3) 253 ∧
    spansDisjoint (wdrPosSlot 0) 224 (wdrPosSlot 6) 88 ∧
    spansDisjoint (wdrPosSlot 5) 253 (wdrPosSlot 3) 253 ∧
    spansDisjoint (wdrPosSlot 5) 253 (wdrPosSlot 4) 170 ∧
    spansDisjoint (wdrPosSlot 3) 253 (wdrPosSlot 4) 170 ∧
    spansDisjoint ((wdrPosSlot 5).dataPtr + 64) 8 ((wdrPosSlot 3).dataPtr + 64) 8 := by decide +kernel

private theorem wdrPosFlat_spl_d :
    wdrPosFlatPre.mem (wdrPosSlot 6) = ABI.nonDupMarker ∧
    wdrPosFlatPre.mem (wdrPosSlot 4) = ABI.nonDupMarker ∧
    wdrPosFlatPre.mem (wdrPosSlot 5) = ABI.nonDupMarker ∧
    accKey wdrPosFlatPre (wdrPosSlot 6) = splTokenProgId ∧
    accKey wdrPosFlatPre (wdrPosSlot 4) = readPubkey wdrPosFlatPre ((wdrPosSlot 0).dataPtr + DexOff.quoteMint) ∧
    accKey wdrPosFlatPre (wdrPosSlot 5) = readPubkey wdrPosFlatPre ((wdrPosSlot 0).dataPtr + DexOff.vaultPda) ∧
    accKey wdrPosFlatPre (wdrPosSlot 3) ≠ accKey wdrPosFlatPre (wdrPosSlot 5) ∧
    accKey wdrPosFlatPre (wdrPosSlot 4) ≠ accKey wdrPosFlatPre (wdrPosSlot 3) ∧
    accKey wdrPosFlatPre (wdrPosSlot 5) ≠ accKey wdrPosFlatPre (wdrPosSlot 4) ∧
    accOwner wdrPosFlatPre (wdrPosSlot 5) = splTokenProgId ∧
    accOwner wdrPosFlatPre (wdrPosSlot 4) = splTokenProgId ∧
    accOwner wdrPosFlatPre (wdrPosSlot 3) = splTokenProgId ∧
    wdrPosFlatPre.readU64 (wdrPosSlot 5 + ABI.accDataLenOffset) = 165 ∧
    wdrPosFlatPre.readU64 (wdrPosSlot 4 + ABI.accDataLenOffset) = 82 ∧
    wdrPosFlatPre.readU64 (wdrPosSlot 3 + ABI.accDataLenOffset) = 165 ∧
    SplTokenSpecs.accCallerWritable wdrPosFlatPre (wdrPosSlot 5) = true ∧
    SplTokenSpecs.accCallerWritable wdrPosFlatPre (wdrPosSlot 3) = true := by decide +kernel

private theorem wdrPosFlat_spl_s :
    wdrPosFlatPre.mem ((wdrPosSlot 4).dataPtr + 45) = 1 ∧
    wdrPosFlatPre.mem ((wdrPosSlot 4).dataPtr + 44) = wdrPosFlatPre.mem ((wdrPosSlot 0).dataPtr + DexOff.decimals) ∧
    wdrPosFlatPre.mem ((wdrPosSlot 5).dataPtr + 108) = 1 ∧ wdrPosFlatPre.mem ((wdrPosSlot 3).dataPtr + 108) = 1 ∧
    readPubkey wdrPosFlatPre (wdrPosSlot 5).dataPtr = accKey wdrPosFlatPre (wdrPosSlot 4) ∧
    readPubkey wdrPosFlatPre (wdrPosSlot 3).dataPtr = accKey wdrPosFlatPre (wdrPosSlot 4) ∧
    wdrPosFlatPre.readU32 ((wdrPosSlot 5).dataPtr + 109) = 0 ∧
    wdrPosFlatPre.readU32 ((wdrPosSlot 3).dataPtr + 109) = 0 ∧
    readPubkey wdrPosFlatPre ((wdrPosSlot 5).dataPtr + 32) = accKey wdrPosFlatPre (wdrPosSlot 5) ∧
    (wdrPosFlatPre.readU32 ((wdrPosSlot 5).dataPtr + 72) ≠ 1 ∨
      readPubkey wdrPosFlatPre ((wdrPosSlot 5).dataPtr + 76) ≠ accKey wdrPosFlatPre (wdrPosSlot 5)) ∧
    (200000 : UInt64).toNat ≤ (splBalance wdrPosFlatPre (wdrPosSlot 5)).toNat ∧
    (splBalance wdrPosFlatPre (wdrPosSlot 3)).toNat + (200000 : UInt64).toNat < 2 ^ 64 := by decide +kernel

private theorem wdrPosFlat_spl :
    CoreSplFacts wdrPosFlatPre (wdrPosSlot 0) (wdrPosSlot 6) (wdrPosSlot 5) (wdrPosSlot 4) (wdrPosSlot 3) 200000 := by
  have ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := wdrPosFlat_spl_g
  have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := wdrPosFlat_spl_d
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := wdrPosFlat_spl_s
  refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16,
    d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, ?_, by decide +kernel, by decide +kernel⟩
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem wdrPosFlat_baseOk :
    CoreBaselineOk wdrPosFlatPre (wdrPosSlot 0) (wdrPosSlot 1) PflOff.size := by
  intro _
  have hLenAll : wdrPosFlatPre.cpiBaselineSlots.all (fun p =>
      decide ((memReadU64 wdrPosFlatPre.mem (p.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)) =
      true := by decide +kernel
  refine ⟨wdrPosFlatPre.mem, rfl, cpiDirectDiffValid_self (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hLenAll p hp)), ?_⟩
  intro sl hsl
  have hAll : wdrPosFlatPre.cpiBaselineSlots.all (fun s =>
    decide (STACK_MEM_HI.toNat ≤ s.1.toNat) &&
    decide (s.1.toNat + 88 + (memReadU64 wdrPosFlatPre.mem (s.1 + 80)).toNat < 2 ^ 64) &&
    ((s.2 && (memReadBytes wdrPosFlatPre.mem (s.1 + 40) 32 == wdrPosFlatPre.callerProgramId) &&
      decide (spansDisjoint (s.1 + 80) 8 ((wdrPosSlot 0).dataPtr + 88) 48) &&
      decide (spansDisjoint (s.1 + 80) 8 ((wdrPosSlot 1).dataPtr + 88) 320)) ||
     (decide (spansDisjoint s.1 (88 + memReadU64 wdrPosFlatPre.mem (s.1 + 80)) (wdrPosSlot 0) 224) &&
      decide (spansDisjoint s.1 (88 + memReadU64 wdrPosFlatPre.mem (s.1 + 80)) (wdrPosSlot 1)
        (88 + PflOff.size))))) = true := by decide +kernel
  have hS := List.all_eq_true.mp hAll sl hsl
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hS
  refine ⟨hS.1.1, hS.1.2, ?_⟩
  rcases hS.2 with ⟨⟨⟨hW, hOwn⟩, hD0⟩, hD1⟩ | ⟨hD0, hD1⟩
  · left
    refine ⟨hW, hOwn, fun x hx hw => ?_⟩
    rcases hw with hw0 | hw1
    · exact not_inSpan_of_spansDisjoint hD0 hw0 hx
    · exact not_inSpan_of_spansDisjoint hD1 hw1 hx
  · exact Or.inr ⟨hD0, hD1⟩

private theorem wdrPosFlat_hyps :
    CoreCollateralHyps wdrPosFlatPre ACC_MEM_LO (wdrPosSlot 0) (wdrPosSlot 1) (wdrPosSlot 2) (wdrPosSlot 3)
      (wdrPosSlot 4) (wdrPosSlot 5) (wdrPosSlot 6) (wdrPosSlot 7) 0
      ⟨afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 9) 200000 := by
  have h1 : inAccMem (wdrPosSlot 1) (88 + PflOff.size.toNat) ∧
      spansDisjoint (wdrPosSlot 0) 224 (wdrPosSlot 1) (88 + PflOff.size) ∧
      spansDisjoint (wdrPosSlot 1) (88 + PflOff.size) (wdrPosSlot 5) 253 ∧
      spansDisjoint (wdrPosSlot 1) (88 + PflOff.size) (wdrPosSlot 4) 170 ∧
      spansDisjoint (wdrPosSlot 1) (88 + PflOff.size) (wdrPosSlot 3) 253 ∧
      spansDisjoint (wdrPosSlot 1) (88 + PflOff.size) (wdrPosSlot 6) 88 ∧
      wdrPosFlatPre.readU64 (afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 1) = 200000 ∧
      wdrPosFlatPre.mem (wdrPosSlot 2 + ABI.accIsSignerOffset) ≠ 0 ∧
      wdrPosFlatPre.mem (wdrPosSlot 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      wdrPosFlatPre.mem (wdrPosSlot 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner wdrPosFlatPre (wdrPosSlot 0) = readPubkey wdrPosFlatPre (afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 9) ∧
      wdrPosFlatPre.readU64 (wdrPosSlot 0 + ABI.accDataLenOffset) = DexOff.size ∧
      wdrPosFlatPre.readU32 ((wdrPosSlot 0).dataPtr + DexOff.magic) = MAGIC_DEX ∧
      accOwner wdrPosFlatPre (wdrPosSlot 1) = readPubkey wdrPosFlatPre (afterAccsPtr ACC_MEM_LO wdrPosSpecs + 8 + 9) ∧
      wdrPosFlatPre.readU64 (wdrPosSlot 1 + ABI.accDataLenOffset) = PflOff.size ∧
      wdrPosFlatPre.readU32 ((wdrPosSlot 1).dataPtr + PflOff.magic) = MAGIC_PORTFOLIO := by decide +kernel
  have h2 : accKey wdrPosFlatPre (wdrPosSlot 0) = readPubkey wdrPosFlatPre ((wdrPosSlot 1).dataPtr + PflOff.dex) ∧
      accKey wdrPosFlatPre (wdrPosSlot 2) = readPubkey wdrPosFlatPre ((wdrPosSlot 1).dataPtr + PflOff.owner) ∧
      (200000 : UInt64).toNat ≤ (wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.capital)).toNat ∧
      ((wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat) +
        (wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      (wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalIm)).toNat ≤
        ((wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat) +
          (wdrPosFlatPre.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalLockedMm)).toNat ∧
      (200000 : UInt64).toNat ≤ (wdrPosFlatPre.readU64 ((wdrPosSlot 0).dataPtr + DexOff.totalCapital)).toNat ∧
      (200000 : UInt64).toNat ≤ (wdrPosFlatPre.readU64 ((wdrPosSlot 0).dataPtr + DexOff.vaultBalance)).toNat := by
    decide +kernel
  exact ⟨wdrPosFlat_spl, wdrPosFlat_parse.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
    h1.2.2.2.2.2.1, by decide, h1.2.2.2.2.2.2.1, by decide, h1.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h2.1, h2.2.1, wdrPosFlat_spl.tokNonDup, wdrPosFlat_spl.mintNonDup, wdrPosFlat_spl.vaultNonDup,
    wdrPosFlat_spl.tokKey, wdrPosFlat_spl.dexMint, wdrPosFlat_spl.dexVault,
    wdrPosFlat_spl.destNeVault, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2,
    by decide, by decide, wdrPosFlat_baseOk⟩

/-- Symbolic Core Op 7 execution on `wdrPosFlatPre` (`active = 1`, `side = SIDE_FLAT`,
`posPnl = 200000 > 0`) with exact post-state balances, headers, and baseline diff validity. -/
theorem wdrPosFlat_core_ok :
    ∃ flatPost,
      Percolator.Core.dispatch ACC_MEM_LO wdrPosFlatPre = .ok () flatPost ∧
      cpiDirectDiffValid (flatPost.cpiBaselineMem.getD wdrPosFlatPre.mem) flatPost.mem
        (pubkeyToBytes sampleVaultLpConfig.w.progId) (cpiBaselineSlotsOf wdrPosSpecs) = true ∧
      (∀ i, i < wdrPosSpecs.length →
        let slot := accPtr ACC_MEM_LO wdrPosSpecs i
        flatPost.readU64 (slot + ABI.accLamportsOffset) = wdrPosFlatPre.readU64 (slot + ABI.accLamportsOffset) ∧
        flatPost.readU64 (slot + ABI.accDataLenOffset) = wdrPosFlatPre.readU64 (slot + ABI.accDataLenOffset) ∧
        ∀ k < 32, flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
          wdrPosFlatPre.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k)) ∧
      flatPost.readU64 ((wdrPosSlot 1).dataPtr + PflOff.capital) = 800000 ∧
      flatPost.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalLockedMm) = 0 ∧
      flatPost.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalIm) = 0 ∧
      splBalance flatPost (wdrPosSlot 3) = splBalance wdrPosFlatPre (wdrPosSlot 3) + 200000 ∧
      splBalance flatPost (wdrPosSlot 5) = splBalance wdrPosFlatPre (wdrPosSlot 5) - 200000 := by
  have hFlatLegs : ∀ j : UInt64, j.toNat < 8 →
      wdrPosFlatPre.mem (Core.Kernels.legPtrAt (wdrPosSlot 1).dataPtr j + LegOff.active) = 0 ∨
      wdrPosFlatPre.mem (Core.Kernels.legPtrAt (wdrPosSlot 1).dataPtr j + LegOff.side) = SIDE_FLAT := fun j hj => by
    have hFin : ∀ k : Fin 8,
        wdrPosFlatPre.mem (Core.Kernels.legPtrAt (wdrPosSlot 1).dataPtr (UInt64.ofNat k.val) + LegOff.active) = 0 ∨
        wdrPosFlatPre.mem (Core.Kernels.legPtrAt (wdrPosSlot 1).dataPtr (UInt64.ofNat k.val) + LegOff.side) =
          SIDE_FLAT := by decide +kernel
    simpa only [UInt64.ofNat_toNat] using hFin ⟨j.toNat, hj⟩
  obtain ⟨flatPost, hRun, hCapEq, _, _, hVBal, hDBal, hFr, hBase⟩ :=
    core_dispatch_withdrawCollateral_flat wdrPosFlat_parse.1 (by decide +kernel) wdrPosFlat_hyps hFlatLegs
  have hBaseEq : flatPost.cpiBaselineMem = some flatPost.mem := hBase rfl
  have hMemEq : ∀ p len, inAccMem p len →
      spansDisjoint p (UInt64.ofNat len) ((wdrPosSlot 1).dataPtr + PflOff.capital) 8 →
      spansDisjoint p (UInt64.ofNat len) ((wdrPosSlot 0).dataPtr + DexOff.totalCapital) 8 →
      spansDisjoint p (UInt64.ofNat len) ((wdrPosSlot 0).dataPtr + DexOff.vaultBalance) 8 →
      spansDisjoint p (UInt64.ofNat len) ((wdrPosSlot 5).dataPtr + 64) 8 →
      spansDisjoint p (UInt64.ofNat len) ((wdrPosSlot 3).dataPtr + 64) 8 →
      ∀ k < len, flatPost.mem (p + UInt64.ofNat k) = wdrPosFlatPre.mem (p + UInt64.ofNat k) := by
    intro p len hIn d1 d2 d3 d4 d5 k hk
    have h2 := hIn.2
    have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := by
      rw [u64_add_toNat_noWrap (by omega), hK]
    have hx : inSpan p (UInt64.ofNat len) (p + UInt64.ofNat k) := by
      have hLen : (UInt64.ofNat len).toNat = len := Nat.mod_eq_of_lt (by omega)
      exact ⟨by omega, by omega⟩
    apply hFr (p + UInt64.ofNat k)
    rintro (hSt | hW)
    · have := hIn.1
      omega
    · rcases hW with h1 | h2 | h3 | h4 | h5
      · exact not_inSpan_of_spansDisjoint d1 h1 hx
      · exact not_inSpan_of_spansDisjoint d2 h2 hx
      · exact not_inSpan_of_spansDisjoint d3 h3 hx
      · exact not_inSpan_of_spansDisjoint d4 h4 hx
      · exact not_inSpan_of_spansDisjoint d5 h5 hx
  have hHdrByte : ∀ i < 7, ∀ k < 88,
      flatPost.mem (wdrPosSlot i + UInt64.ofNat k) = wdrPosFlatPre.mem (wdrPosSlot i + UInt64.ofNat k) :=
    fun i hi k hk => by
      have hFin : ∀ j : Fin 7, inAccMem (wdrPosSlot j.val) 88 ∧
          spansDisjoint (wdrPosSlot j.val) 88 ((wdrPosSlot 1).dataPtr + PflOff.capital) 8 ∧
          spansDisjoint (wdrPosSlot j.val) 88 ((wdrPosSlot 0).dataPtr + DexOff.totalCapital) 8 ∧
          spansDisjoint (wdrPosSlot j.val) 88 ((wdrPosSlot 0).dataPtr + DexOff.vaultBalance) 8 ∧
          spansDisjoint (wdrPosSlot j.val) 88 ((wdrPosSlot 5).dataPtr + 64) 8 ∧
          spansDisjoint (wdrPosSlot j.val) 88 ((wdrPosSlot 3).dataPtr + 64) 8 := by decide +kernel
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hFin ⟨i, hi⟩
      exact hMemEq _ 88 h1 h2 h3 h4 h5 h6 k hk
  have hHdrEq : ∀ i, i < wdrPosSpecs.length →
      let slot := accPtr ACC_MEM_LO wdrPosSpecs i
      flatPost.readU64 (slot + ABI.accLamportsOffset) = wdrPosFlatPre.readU64 (slot + ABI.accLamportsOffset) ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = wdrPosFlatPre.readU64 (slot + ABI.accDataLenOffset) ∧
      ∀ k < 32, flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        wdrPosFlatPre.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) := fun i hi => by
    have hi7 : i < 7 := hi
    refine ⟨memReadU64_eq_of_8bytes fun j hj => ?_, memReadU64_eq_of_8bytes fun j hj => ?_, fun k hk => ?_⟩
    · simpa only [ABI.accLamportsOffset, u64_add_assoc, show (72 : UInt64) = UInt64.ofNat 72 from rfl,
        ← UInt64.ofNat_add] using hHdrByte i hi7 (72 + j) (by omega)
    · simpa only [ABI.accDataLenOffset, u64_add_assoc, show (80 : UInt64) = UInt64.ofNat 80 from rfl,
        ← UInt64.ofNat_add] using hHdrByte i hi7 (80 + j) (by omega)
    · simpa only [ABI.accOwnerOffset, u64_add_assoc, show (40 : UInt64) = UInt64.ofNat 40 from rfl,
        ← UInt64.ofNat_add] using hHdrByte i hi7 (40 + k) (by omega)
  have hDiff : cpiDirectDiffValid (flatPost.cpiBaselineMem.getD wdrPosFlatPre.mem) flatPost.mem
      (pubkeyToBytes sampleVaultLpConfig.w.progId) (cpiBaselineSlotsOf wdrPosSpecs) = true := by
    rw [hBaseEq, Option.getD_some]
    apply cpiDirectDiffValid_self
    intro p hp
    have hMemIdx : (cpiBaselineSlotsOf wdrPosSpecs).all (fun q =>
        (List.range 7).any fun i => q.1 == wdrPosSlot i) = true := by decide +kernel
    obtain ⟨i, hiR, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hMemIdx p hp)
    have hi7 : i < 7 := List.mem_range.mp hiR
    rw [beq_iff_eq.mp hEq, show memReadU64 flatPost.mem (wdrPosSlot i + 80) =
        wdrPosFlatPre.readU64 (wdrPosSlot i + ABI.accDataLenOffset) from (hHdrEq i hi7).2.1]
    have hAll : ∀ j : Fin 7, (wdrPosFlatPre.readU64 (wdrPosSlot j.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by decide +kernel
    exact hAll ⟨i, hi7⟩
  have hLock : flatPost.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalLockedMm) = 0 :=
    (memReadU64_eq_of_8bytes (hMemEq _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).trans (by decide +kernel)
  have hIm : flatPost.readU64 ((wdrPosSlot 1).dataPtr + PflOff.totalIm) = 0 :=
    (memReadU64_eq_of_8bytes (hMemEq _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).trans (by decide +kernel)
  exact ⟨flatPost, hRun, hDiff, hHdrEq, hCapEq.trans (by decide +kernel), hLock, hIm, hDBal, hVBal⟩

#print axioms wdrPosFlat_core_ok
end Percolator.Verify.TypedVaultLpPosPnlCore
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpPosPnlCore."
