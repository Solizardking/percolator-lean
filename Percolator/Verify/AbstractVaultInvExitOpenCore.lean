import Percolator.Verify.AbstractVaultInvExitOpenHdr
import Percolator.Verify.AbstractVaultInvExitOpenSpot
import Percolator.Verify.AbstractVaultOpenTrailFinal

/-!
# Post-Fill Linked Core Read Facts and the Open-Leg Gate (Issue #195)

`post_core_facts` discharges the stable linked Core Op 7 (`WithdrawCollateral`) read facts of the
post-fill state for the full `960000` payout (SPL geometry, canonical PDA, the active leg's live
margin, and the real `5 * totalIm <= capital - payout + totalLockedMm` gate). `raw2_gate` assembles
`ConcOp3Open raw2`: every premise of the compiled open-leg `WithdrawVault` holds on the post-fill
state, so the compiled Op 3 pays the queued LP while `totalIm = 5000 > 0`.
The proofs follow `AbstractVaultOpenDelayedFinal` on the same 14-account pointer layout.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitOpenCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DoStep
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenCompose
open Percolator.Verify.AbstractVaultOpenTrailGeom
open Percolator.Verify.AbstractVaultOpenTrailAccess Percolator.Verify.AbstractVaultOpenTrailCallee
open Percolator.Verify.AbstractVaultOpenTrailFinal Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignOpenDispatch Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.AbstractVaultInvExitStates Percolator.Verify.AbstractVaultInvExitOpenHdr
open Percolator.Verify.AbstractVaultInvExitOpenSpot

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance
private instance (l : Leg) (m : Market) : Decidable (AbstractWithdrawOpenMultiLeg.LiveMarginFits l m) := by
  unfold AbstractWithdrawOpenMultiLeg.LiveMarginFits
  infer_instance
private abbrev sSpl : SvmState := { s0 with
  callerProgramId := pubkeyToBytes (accKey s0 a.percProg), cpiHandler := defaultCpiHandler,
  linkedCalleeProgs := [] }

private theorem spl_geom : sSpl.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧ inAccMem a.dex 224 ∧ inAccMem a.tokProg 88 ∧
    inAccMem a.dexVault 253 ∧ inAccMem a.mint 170 ∧ inAccMem a.destTok 253 ∧
    spansDisjoint a.dex 224 a.dexVault 253 ∧ spansDisjoint a.dex 224 a.mint 170 ∧
    spansDisjoint a.dex 224 a.destTok 253 ∧ spansDisjoint a.dex 224 a.tokProg 88 ∧
    spansDisjoint a.dexVault 253 a.destTok 253 ∧ spansDisjoint a.dexVault 253 a.mint 170 ∧
    spansDisjoint a.destTok 253 a.mint 170 ∧
    spansDisjoint (a.dexVault.dataPtr + 64) 8 (a.destTok.dataPtr + 64) 8 := by decide +kernel

private theorem spl_hdrs : sSpl.mem a.tokProg = ABI.nonDupMarker ∧ sSpl.mem a.mint = ABI.nonDupMarker ∧
    sSpl.mem a.dexVault = ABI.nonDupMarker ∧ accKey sSpl a.tokProg = splTokenProgId ∧
    accKey sSpl a.mint = readPubkey sSpl (a.dex.dataPtr + DexOff.quoteMint) ∧
    accKey sSpl a.dexVault = readPubkey sSpl (a.dex.dataPtr + DexOff.vaultPda) ∧
    accKey sSpl a.destTok ≠ accKey sSpl a.dexVault ∧ accKey sSpl a.mint ≠ accKey sSpl a.destTok ∧
    accKey sSpl a.dexVault ≠ accKey sSpl a.mint ∧ accOwner sSpl a.dexVault = splTokenProgId ∧
    accOwner sSpl a.mint = splTokenProgId ∧ accOwner sSpl a.destTok = splTokenProgId ∧
    sSpl.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 ∧ sSpl.readU64 (a.mint + ABI.accDataLenOffset) = 82 ∧
    sSpl.readU64 (a.destTok + ABI.accDataLenOffset) = 165 ∧ SplTokenSpecs.accCallerWritable sSpl a.dexVault = true ∧
    SplTokenSpecs.accCallerWritable sSpl a.destTok = true ∧ sSpl.mem (a.mint.dataPtr + 45) = 1 ∧
    sSpl.mem (a.mint.dataPtr + 44) = sSpl.mem (a.dex.dataPtr + DexOff.decimals) ∧
    sSpl.mem (a.dexVault.dataPtr + 108) = 1 ∧ sSpl.mem (a.destTok.dataPtr + 108) = 1 ∧
    readPubkey sSpl a.dexVault.dataPtr = accKey sSpl a.mint ∧ readPubkey sSpl a.destTok.dataPtr = accKey sSpl a.mint ∧
    sSpl.readU32 (a.dexVault.dataPtr + 109) = 0 ∧ sSpl.readU32 (a.destTok.dataPtr + 109) = 0 ∧
    readPubkey sSpl (a.dexVault.dataPtr + 32) = accKey sSpl a.dexVault ∧
    (sSpl.readU32 (a.dexVault.dataPtr + 72) ≠ 1 ∨ readPubkey sSpl (a.dexVault.dataPtr + 76) ≠ accKey sSpl a.dexVault) ∧
    (960000 : UInt64).toNat ≤ (splBalance sSpl a.dexVault).toNat ∧
    (splBalance sSpl a.destTok).toNat + (960000 : UInt64).toNat < 2 ^ 64 := by decide +kernel

/-- The Core token vault is the canonical off-curve PDA of the `Dex` (kernel-evaluated derivation). -/
private theorem spl_pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sSpl a.dex)
      (sSpl.mem (a.dex.dataPtr + DexOff.vaultBump))) sSpl.callerProgramId = pubkeyToBytes (accKey sSpl a.dexVault) ∧
    ConcreteIsOffCurvePda (accKey sSpl a.dexVault) := by decide +kernel

/-- The fixture installs the linked compiled Core at the current slot. -/
theorem post_handler : s0.cpiHandler = calleeLinkedProgramCpiHandler (accKey s0 a.percProg)
    (coreDispatchAtSlot s0.slot) defaultCpiHandler := by
  have key : accKey s0 a.percProg = concreteTypedWorld.progId := by decide +kernel
  rw [key]
  rfl

private theorem fixture_spl : CoreSplFacts sSpl a.dex a.tokProg a.dexVault a.mint a.destTok 960000 := by
  obtain ⟨hPda, hOff⟩ := spl_pda
  obtain ⟨b, s1, s2, s3, s4, s5, d1, d2, d3, d4, d5, d6, d7, d8⟩ := spl_geom
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29⟩ := spl_hdrs
  exact {
    handler := rfl, budget := b, directMode := by decide, callerLen := by simp [pubkeyToBytes, u64ToLeBytes],
    dexSpan := s1, tokSpan := s2, vaultSpan := s3, mintSpan := s4, destSpan := s5, disjDV := d1, disjDM := d2,
    disjDD := d3, disjDT := d4, disjVD := d5, disjVM := d6, disjDMt := d7, disjBal := d8, tokNonDup := f1,
    mintNonDup := f2, vaultNonDup := f3, tokKey := f4, dexMint := f5, dexVault := f6, destNeVault := f7,
    mintNeDest := f8, vaultNeMint := f9, vaultOwn := f10, mintOwn := f11, destOwn := f12, vaultSz := f13,
    mintSz := f14, destSz := f15, vaultWritable := f16, destWritable := f17, mintInit := f18, mintDec := f19,
    vaultInit := f20, destInit := f21, vaultMint := f22, destMint := f23, vaultNN := f24, destNN := f25,
    vaultAuth := f26, noDel := f27, debit := f28, credit := f29, pda := hPda, offCurve := hOff,
    slots := by
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel }

private theorem trail_ser : SerializedTrail s0 (WViews a mkts) := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_⟩
  all_goals try
    simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  intro i j hi hj ne
  have all : ∀ i j : Fin 8, i ≠ j →
      ((WViews a mkts)[i.val].toNat + 88 + (s0.readU64 ((WViews a mkts)[i.val] + ABI.accDataLenOffset)).toNat ≤
        (WViews a mkts)[j.val].toNat ∨ (WViews a mkts)[j.val].toNat + 88 +
        (s0.readU64 ((WViews a mkts)[j.val] + ABI.accDataLenOffset)).toNat ≤ (WViews a mkts)[i.val].toNat) := by
    decide +kernel
  exact all ⟨i, hi⟩ ⟨j, hj⟩ (fun h => ne (congrArg Fin.val h))

private theorem trail_hdClr : ∀ v ∈ a.percProg :: WViews a mkts, spansDisjoint v 88 a.receipt 240 ∧
    spansDisjoint v 88 a.owner 88 ∧ spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalShares) 8 ∧
    spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
  simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem trail_dtClr : ∀ v ∈ WViews a mkts,
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.receipt 240 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.owner 88 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) (a.vault.dataPtr + PvOff.totalShares) 8 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset))
      (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
  simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem trail_fresh : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s0.slot mkts s0 :=
  fun j hj => by
    by_cases zero : j = 0
    · rw [zero]
      exact Or.inr (Or.inr ⟨mkts.head (by decide), by simp [mkts], by decide +kernel⟩)
    · left
      have inact : ∀ k : Fin 7,
          (Leg.read s0 (Core.Kernels.legPtrAt a.vaultPfl.dataPtr (UInt64.ofNat (k.val + 1)))).active = 0 := by
        decide +kernel
      have pos : 0 < j.toNat := Nat.pos_of_ne_zero fun eq => zero (UInt64.toNat_inj.mp eq)
      have fact := inact ⟨j.toNat - 1, by omega⟩
      rwa [show j.toNat - 1 + 1 = j.toNat from by omega, UInt64.ofNat_toNat] at fact

private theorem trail_sc : StackRoom s0 2000 ∧ inAccMem a.percProg 88 ∧ accOwner s0 a.dex = accKey s0 a.percProg ∧
    s0.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size ∧ s0.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accOwner s0 a.vaultPfl = accKey s0 a.percProg ∧ s0.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s0.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧ accKey s0 a.dex =
      readPubkey s0 (a.vaultPfl.dataPtr + PflOff.dex) ∧ accKey s0 a.vaultAuthPda =
      readPubkey s0 (a.vaultPfl.dataPtr + PflOff.owner) ∧ (960000 : UInt64).toNat ≤
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat ∧ (960000 : UInt64).toNat ≤
      (s0.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat ∧ (960000 : UInt64).toNat ≤
      (s0.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat ∧ (s0.readU64 (a.vaultPfl.dataPtr +
      PflOff.capital)).toNat - (960000 : UInt64).toNat +
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat <
      2 ^ 64 ∧ 5 * (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤ (s0.readU64 (a.vaultPfl.dataPtr +
      PflOff.capital)).toNat - (960000 : UInt64).toNat +
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    s0.readU64 (mkts.head (by decide) + ABI.accDataLenOffset) = Market.size := by decide +kernel

private theorem fixture_general_hyps : GeneralOp7TrailHyps s0 a mkts 960000 := by
  obtain ⟨r0, p0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := trail_sc
  exact {
    nonempty := by decide
    eight := by decide
    room := r0, serialized := trail_ser, program := p0,
    linked := ⟨defaultCpiHandler, post_handler⟩,
    headerClear := fun v hv => avoids_wall (trail_hdClr v hv).1 (trail_hdClr v hv).2.1
      (trail_hdClr v hv).2.2.1 (trail_hdClr v hv).2.2.2,
    dataClear := fun v hv => avoids_wall (trail_dtClr v hv).1 (trail_dtClr v hv).2.1
      (trail_dtClr v hv).2.2.1 (trail_dtClr v hv).2.2.2,
    spl := fixture_spl, positive := by decide, dexOwner := k1, dexLength := k2, dexMagic := k3,
    portfolioOwner := k4, portfolioLength := k5, portfolioMagic := k6, portfolioDex := k7,
    portfolioAuthority := k8, capital := k9, totalCapital := k10, vaultBalance := k11, noOverflow := k12,
    five := k13, fresh := trail_fresh,
    marketLengths := fun m hm => by
      simp only [mkts, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm ▸ k14 }

/-- The post-fill state supplies every stable linked Core opcode-7 read fact for the `960000` payout,
    including the real `5 * totalIm <= capital - 960000 + totalLockedMm` gate (`25000 <= 40000`). -/
theorem post_core_facts : StableCoreOp7TrailReadFacts s0 a mkts 960000 :=
  stable_core_op7_of_general fixture_general_hyps defaultCpiHandler post_handler (by decide +kernel)

/-- **The open-leg Op 3 gate of the post-fill state**: every premise of the compiled open-leg
    `WithdrawVault` holds on `raw2` (`totalIm = 5000 > 0`). -/
theorem raw2_gate : ConcOp3Open raw2 := by
  obtain ⟨hdr, lay, nav, shares, payout⟩ := post_dispatch_inputs
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, post_withdrawSafety, hdr, by decide +kernel,
    by decide +kernel, lay, nav, post_fresh, shares, post_balances, post_payment,
    fun _ => payout ▸ post_core_facts⟩

end Percolator.Verify.AbstractVaultInvExitOpenCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitOpenCore."
