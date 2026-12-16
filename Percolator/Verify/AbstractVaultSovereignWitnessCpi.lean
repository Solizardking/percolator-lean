import Percolator.Verify.AbstractVaultSovereignWitnessCore

/-!
`CoreVaultCpiPremises`, `FlatPaymentHyps`, `B1HypFull`, and `ConcOp3Base` transport to `s3Cap`
(`depositCap = 2000`, `slot = 20`, `userPending = 500`, `vaultNav = 1000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitnessCpi

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultQueueNiFixture Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultCpiDischarge
open Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractVaultQueueLiveCfg Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultQueueLiveWdCore
open Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignWitnessHdr Percolator.Verify.AbstractVaultSovereignWitnessCore

theorem s3Cap_core : CoreVaultCpiPremises s3Cap wdAccs.percProg wdAccs.dex wdAccs.vaultPfl wdAccs.vaultAuthPda
    wdAccs.destTok wdAccs.mint wdAccs.dexVault wdAccs.tokProg 249 := by
  have H := wd_corePremises
  have c : ∀ (v : AccountView), v ∈ Seven wdAccs ++ [wdAccs.percProg] → ∀ (off len : UInt64),
      off.toNat + len.toNat ≤ 1064 → inAccMem (v + off) len.toNat ∧ Avoids (v + off) len WCap := by
    intro v hv off len fit
    have hm := (wd_coreClear v hv).1
    have hGe := ge_of_mem_seven hv
    have hAdd := hm.add_toNat (off := off) (by omega)
    exact ⟨inAccMem_sub hm (off := off) (w := len.toNat) fit, s3Cap_av_ge (by omega)⟩
  have r64 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64)
      (fit : off.toNat + 8 ≤ 1064) : s3Cap.readU64 (v + off) = wWdS0Flat.readU64 (v + off) :=
    s3Cap_r64 (c v hv off 8 fit).1 (c v hv off 8 fit).2
  have r32 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64)
      (fit : off.toNat + 4 ≤ 1064) : s3Cap.readU32 (v + off) = wWdS0Flat.readU32 (v + off) :=
    s3Cap_r32 (c v hv off 4 fit).1 (c v hv off 4 fit).2
  have r8 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64)
      (fit : off.toNat + 1 ≤ 1064) : s3Cap.mem (v + off) = wWdS0Flat.mem (v + off) :=
    s3Cap_r8 (c v hv off 1 fit).1 (c v hv off 1 fit).2
  have rpk (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64)
      (fit : off.toNat + 32 ≤ 1064) : readPubkey s3Cap (v + off) = readPubkey wWdS0Flat (v + off) :=
    s3Cap_pk (c v hv off 32 fit).1 (c v hv off 32 fit).2
  have key (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) :
      accKey s3Cap v = accKey wWdS0Flat v := rpk v hv ABI.accKeyOffset (by decide)
  have own (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) :
      accOwner s3Cap v = accOwner wWdS0Flat v := rpk v hv ABI.accOwnerOffset (by decide)
  have bal (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) :
      splBalance s3Cap v = splBalance wWdS0Flat v := by
    simpa only [splBalance, dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] using
      r64 v hv (88 + SPL_TOKEN_AMOUNT_OFF) (by decide)
  have fit88 (off : UInt64) (w : Nat) (fit : off.toNat + w ≤ 976) : (88 + off).toNat + w ≤ 1064 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have d64 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      s3Cap.readU64 (dataPtr v + off) = wWdS0Flat.readU64 (dataPtr v + off) := by
    simpa only [dataPtr, ABI.accDataOffset, u64_add_assoc] using r64 v hv (88 + off) (fit88 off 8 fit)
  have d32 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64) (fit : off.toNat + 4 ≤ 976) :
      s3Cap.readU32 (dataPtr v + off) = wWdS0Flat.readU32 (dataPtr v + off) := by
    simpa only [dataPtr, ABI.accDataOffset, u64_add_assoc] using r32 v hv (88 + off) (fit88 off 4 fit)
  have d8 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64) (fit : off.toNat + 1 ≤ 976) :
      s3Cap.mem (dataPtr v + off) = wWdS0Flat.mem (dataPtr v + off) := by
    simpa only [dataPtr, ABI.accDataOffset, u64_add_assoc] using r8 v hv (88 + off) (fit88 off 1 fit)
  have dpk (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) (off : UInt64) (fit : off.toNat + 32 ≤ 976) :
      readPubkey s3Cap (dataPtr v + off) = readPubkey wWdS0Flat (dataPtr v + off) := by
    simpa only [dataPtr, ABI.accDataOffset, u64_add_assoc] using rpk v hv (88 + off) (fit88 off 32 fit)
  have dpk0 (v : AccountView) (hv : v ∈ Seven wdAccs ++ [wdAccs.percProg]) :
      readPubkey s3Cap (dataPtr v) = readPubkey wWdS0Flat (dataPtr v) := rpk v hv ABI.accDataOffset (by decide)
  have keys : (Seven wdAccs).map (accKey s3Cap) = (Seven wdAccs).map (accKey wWdS0Flat) :=
    List.map_congr_left (fun x hx => key x (List.mem_append_left _ hx))
  exact ⟨H.txAlloc, H.mems, keys.symm ▸ H.nodup,
    fun v hv => by
      rw [r64 v (List.mem_append_left _ hv) _ (by decide)]
      exact H.lens v hv,
    H.slotsDisj.imp_of_mem fun {x y} hx hy h => by
      rw [r64 x (List.mem_append_left _ hx) _ (by decide), r64 y (List.mem_append_left _ hy) _ (by decide)]
      exact h,
    (own wdAccs.dex (by simp)).trans (H.dexOwn.trans (key wdAccs.percProg (by simp)).symm),
    (r64 wdAccs.dex (by simp) _ (by decide)).trans H.dexLen,
    (d32 wdAccs.dex (by simp) _ (by decide)).trans H.dexMagic,
    (key wdAccs.mint (by simp)).trans (H.dexMint.trans (dpk wdAccs.dex (by simp) _ (by decide)).symm),
    (key wdAccs.dexVault (by simp)).trans (H.dexVault.trans (dpk wdAccs.dex (by simp) _ (by decide)).symm),
    (own wdAccs.vaultPfl (by simp)).trans (H.mktOwn.trans (key wdAccs.percProg (by simp)).symm),
    (r64 wdAccs.vaultPfl (by simp) _ (by decide)).trans H.mktLen,
    (d32 wdAccs.vaultPfl (by simp) _ (by decide)).trans H.mktMagic,
    (key wdAccs.dex (by simp)).trans (H.mktDex.trans (dpk wdAccs.vaultPfl (by simp) _ (by decide)).symm),
    (key wdAccs.vaultAuthPda (by simp)).trans (H.authEq.trans (dpk wdAccs.vaultPfl (by simp) _ (by decide)).symm),
    H.amtPos, (d64 wdAccs.vaultPfl (by simp) PflOff.capital (by decide)).symm ▸ H.capGe,
    (d64 wdAccs.dex (by simp) DexOff.totalCapital (by decide)).symm ▸ H.totGe,
    fun j => by
      have hj := j.isLt
      have fit : (144 + UInt64.ofNat j.val * 104 : UInt64).toNat + 1 ≤ 976 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j.val * 104 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
        omega
      simpa only [u64_add_assoc] using
        (d8 wdAccs.vaultPfl (by simp) (144 + UInt64.ofNat j.val * 104) fit).trans
          (by simpa only [u64_add_assoc] using H.flat j),
    (d64 wdAccs.vaultPfl (by simp) _ (by decide)).trans H.imZero,
    (d64 wdAccs.vaultPfl (by simp) _ (by decide)).trans H.lockedZero,
    (d64 wdAccs.dex (by simp) DexOff.vaultBalance (by decide)).symm ▸ H.vBalGe,
    (key wdAccs.tokProg (by simp)).trans H.tokId,
    (r64 wdAccs.dexVault (by simp) _ (by decide)).trans H.vaultSz,
    (r64 wdAccs.mint (by simp) _ (by decide)).trans H.mintSz,
    (r64 wdAccs.destTok (by simp) _ (by decide)).trans H.destSz,
    (own wdAccs.dexVault (by simp)).trans H.vaultOwn,
    (own wdAccs.mint (by simp)).trans H.mintOwn, (own wdAccs.destTok (by simp)).trans H.destOwn,
    (d8 wdAccs.mint (by simp) _ (by decide)).trans H.mintInit,
    (d8 wdAccs.mint (by simp) _ (by decide)).trans
      (H.mintDec.trans (d8 wdAccs.dex (by simp) _ (by decide)).symm),
    (d8 wdAccs.dexVault (by simp) _ (by decide)).trans H.vaultInit,
    (d8 wdAccs.destTok (by simp) _ (by decide)).trans H.destInit,
    (dpk0 wdAccs.dexVault (by simp)).trans (H.vaultMint.trans (key wdAccs.mint (by simp)).symm),
    (dpk0 wdAccs.destTok (by simp)).trans (H.destMint.trans (key wdAccs.mint (by simp)).symm),
    (d32 wdAccs.dexVault (by simp) _ (by decide)).trans H.vaultNN,
    (d32 wdAccs.destTok (by simp) _ (by decide)).trans H.destNN,
    (dpk wdAccs.dexVault (by simp) _ (by decide)).trans
      (H.vaultAuth.trans (key wdAccs.dexVault (by simp)).symm),
    by
      rw [d32 wdAccs.dexVault (by simp) _ (by decide), dpk wdAccs.dexVault (by simp) _ (by decide),
        key wdAccs.dexVault (by simp)]
      exact H.noDel,
    (bal wdAccs.dexVault (by simp)).symm ▸ H.debit,
    (bal wdAccs.destTok (by simp)).symm ▸ H.credit,
    by
      rw [key wdAccs.dex (by simp), d8 wdAccs.dex (by simp) _ (by decide), key wdAccs.percProg (by simp),
        key wdAccs.dexVault (by simp)]
      exact H.pda,
    (key wdAccs.dexVault (by simp)).symm ▸ H.offCurve⟩

theorem s3Cap_room : StackRoom s3Cap 2000 := by
  have hSp : s3Cap.stackSp = wWdS0Flat.stackSp := rfl
  unfold StackRoom
  rw [hSp]
  exact (by decide +kernel : StackRoom wWdS0Flat 2000)

theorem s3Cap_hnd : s3Cap.cpiHandler = calleeLinkedProgramCpiHandler (accKey s3Cap wdAccs.percProg)
    Core.dispatch defaultCpiHandler := by
  have hPk : accKey s3Cap wdAccs.percProg = vPercProg := by
    unfold accKey
    rw [s3Cap_pk (by decide +kernel : inAccMem wdAccs.percProg.keyPtr 32) (s3Cap_av_ge (by decide +kernel))]
    exact wd_key 10 (by decide)
  obtain ⟨_, _, hEq⟩ := hPlCap
  rw [hPk, hEq]
  rfl

theorem s3Cap_flatPay : FlatPaymentHyps wdAccs (payoutOfFull wdAccs wdIxSlice s3Cap) s3Cap := by
  rw [s3Cap_payoutEq]
  have hClr := wd_coreClear wdAccs.percProg (by simp)
  have hP1 := hClr.1.1
  have hP2 := hClr.1.2
  have hPercMem : inAccMem wdAccs.percProg 88 := ⟨hP1, by
    generalize wdAccs.percProg.toNat = p at hP2 ⊢
    omega⟩
  exact ⟨wd_coreClear, hPercMem, s3Cap_room, ⟨defaultCpiHandler, s3Cap_hnd⟩, s3Cap_core⟩

end Percolator.Verify.AbstractVaultSovereignWitnessCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignWitnessCpi."
