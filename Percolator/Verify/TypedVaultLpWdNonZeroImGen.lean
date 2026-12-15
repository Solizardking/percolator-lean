import Percolator.Verify.TypedVaultLpWdNonZeroImFixture
import LeanSVM.Verify.Hygiene
/-!
`PayHypsTrail` and `GeneralOp7TrailHyps` for the 14-account nonzero-IM open-LP withdrawal
at positive caller slot (`slot = 10`, `totalIm = 100000 > 0`) under `vaultLinkedPre` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpWdNonZeroImGen
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFull Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailGeom Percolator.Verify.AbstractVaultOpenTrailAccess
open Percolator.Verify.TypedVaultLpFlatWdBridge Percolator.Verify.TypedVaultLpOpenWdBridge
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpWdNonZeroImFixture

theorem wdrIm_pay : PayHypsTrail sampleWdrAccs [sampleOpenMkt] wdrImS0 := by
  refine ⟨by decide, by
      simp only [WHdrs, WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide,
    by
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
         decide +kernel,
      rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by simp only [vtViewsTrail, List.cons_append, List.nil_append,
            List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          decide +kernel,
       by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          decide +kernel,
       by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
    by decide +kernel, rfl,
    fun x hx => by
      simp only [WHdrs, WViews, vtViewsTrail, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail])
      · exact avoids_wall (by decide) (by decide) (by decide) (by decide)
      · exact sampleOpen_headerClear _ (by simp [WViews, vtViewsTrail]),
    sampleOpen_cpiAvoid wdrImS0⟩

private theorem withSlot0Handler_cpiHandler (s : SvmState) (p : AccountView) (fb : VerifyCpiHandler) :
    (withSlot0Handler s p fb).cpiHandler =
      calleeLinkedProgramCpiHandler (accKey (withSlot0Handler s p fb) p)
        (coreDispatchAtSlot (withSlot0Handler s p fb).slot) fb := by
  cases s
  rfl

private theorem withSlot0Handler_accKey (s : SvmState) (p q : AccountView) (fb : VerifyCpiHandler) :
    accKey (withSlot0Handler s p fb) q = accKey s q := by
  cases s
  rfl

abbrev wdrImAt0 : SvmState :=
  withSlot0Handler wdrImS0 sampleWdrAccs.percProg defaultCpiHandler

private theorem wdrIm_general_ser :
    SerializedTrail wdrImAt0 (WViews sampleWdrAccs [sampleOpenMkt]) :=
  ⟨by simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide,
   by decide +kernel,
   by simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel,
   by simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel,
   fun i j hi hj hne => by
     have hAll : ∀ a b : Fin 8, a.val ≠ b.val →
         ((WViews sampleWdrAccs [sampleOpenMkt])[a.val].toNat + 88 +
           (wdrImAt0.readU64 ((WViews sampleWdrAccs [sampleOpenMkt])[a.val] + ABI.accDataLenOffset)).toNat ≤
           (WViews sampleWdrAccs [sampleOpenMkt])[b.val].toNat ∨
          (WViews sampleWdrAccs [sampleOpenMkt])[b.val].toNat + 88 +
           (wdrImAt0.readU64 ((WViews sampleWdrAccs [sampleOpenMkt])[b.val] + ABI.accDataLenOffset)).toNat ≤
           (WViews sampleWdrAccs [sampleOpenMkt])[a.val].toNat) := by decide +kernel
     exact hAll ⟨i, hi⟩ ⟨j, hj⟩ hne⟩

private theorem wdrIm_general_core :
    accOwner wdrImAt0 sampleWdrAccs.dex = accKey wdrImAt0 sampleWdrAccs.percProg ∧
    wdrImAt0.readU64 (sampleWdrAccs.dex + ABI.accDataLenOffset) = DexOff.size ∧
    wdrImAt0.readU32 (sampleWdrAccs.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accOwner wdrImAt0 sampleWdrAccs.vaultPfl = accKey wdrImAt0 sampleWdrAccs.percProg ∧
    wdrImAt0.readU64 (sampleWdrAccs.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    wdrImAt0.readU32 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey wdrImAt0 sampleWdrAccs.dex = readPubkey wdrImAt0 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.dex) ∧
    accKey wdrImAt0 sampleWdrAccs.vaultAuthPda = readPubkey wdrImAt0 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.owner) ∧
    (200000 : UInt64).toNat ≤ (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital)).toNat ∧
    (200000 : UInt64).toNat ≤ (wdrImAt0.readU64 (sampleWdrAccs.dex.dataPtr + DexOff.totalCapital)).toNat ∧
    (200000 : UInt64).toNat ≤ (wdrImAt0.readU64 (sampleWdrAccs.dex.dataPtr + DexOff.vaultBalance)).toNat ∧
    (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat +
      (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    5 * (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
      (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat +
        (wdrImAt0.readU64 (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    wdrImAt0.readU64 (sampleOpenMkt + ABI.accDataLenOffset) = Market.size ∧
    (∀ k : Fin 8, (Leg.read wdrImAt0 (Core.Kernels.legPtrAt sampleWdrAccs.vaultPfl.dataPtr
      (UInt64.ofNat k.val))).active = 0) := by
  decide +kernel

theorem wdrIm_general :
    GeneralOp7TrailHyps wdrImAt0 sampleWdrAccs [sampleOpenMkt] 200000 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := wdrIm_general_core
  refine ⟨by decide, by decide,
    ⟨defaultCpiHandler, withSlot0Handler_cpiHandler wdrImS0 sampleWdrAccs.percProg defaultCpiHandler⟩,
    ⟨by decide, by decide⟩, wdrIm_general_ser, by decide, sampleOpen_headerClear,
    by
      intro v hv
      have hS : ∀ x ∈ WViews sampleWdrAccs [sampleOpenMkt],
          spansDisjoint x.dataPtr (wdrImAt0.readU64 (x + ABI.accDataLenOffset)) sampleWdrAccs.receipt 240 ∧
          spansDisjoint x.dataPtr (wdrImAt0.readU64 (x + ABI.accDataLenOffset)) sampleWdrAccs.owner 88 ∧
          spansDisjoint x.dataPtr (wdrImAt0.readU64 (x + ABI.accDataLenOffset))
            (sampleWdrAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
          spansDisjoint x.dataPtr (wdrImAt0.readU64 (x + ABI.accDataLenOffset))
            (sampleWdrAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
        simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        decide +kernel
      obtain ⟨r, o, t, q⟩ := hS v hv
      exact avoids_wall r o t q,
    by
      rw [withSlot0Handler_accKey]
      exact wdrIm_spl,
    by decide, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
    fun m hm => (List.mem_singleton.mp hm) ▸ c14,
    fun j hj => Or.inl (by simpa only [UInt64.ofNat_toNat] using c15 ⟨j.toNat, hj⟩)⟩

#print axioms wdrIm_pay
#print axioms wdrIm_general
end Percolator.Verify.TypedVaultLpWdNonZeroImGen
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdNonZeroImGen."
