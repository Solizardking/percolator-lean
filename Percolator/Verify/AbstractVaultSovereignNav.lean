import Percolator.Verify.AbstractVaultSovereignModel
import Percolator.Verify.AbstractInsAndVaultDelayedExit
import Percolator.Verify.AbstractVaultQueueCpiTransfer

/-!
Portfolio NAV (`capOf a s = capital + totalLockedMm`) framing and authentic linked-CPI decrement
lemmas for `PercolatorVault.handleWithdrawVault` (Op 3), proving `(capOf a v).toNat =
(capOf a s).toNat - pay.toNat` directly via `authentic_cpi_of_wire`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignNav

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultCpiDischarge Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractVaultQueueCpiBind Percolator.Verify.AbstractVaultQueueCpiTransfer

private theorem vaultPfl_field_avoids_wall (a : Accs) (ix : LeanSVM.ByteSlice) (lay : Lay a ix)
    {off len : UInt64} (ho : off.toNat + len.toNat ≤ PflOff.size.toNat) :
    Avoids (dataPtr a.vaultPfl + off) len (Wall a) := by
  intro x hx hw
  have h1 : inAccMem a.receipt 240 := by
    have h2 := lay.mR.2
    have h3 : (dataPtr a.receipt).toNat = a.receipt.toNat + ABI.accDataOffset.toNat :=
      lay.mHr.add_toNat (off := ABI.accDataOffset) (by decide)
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [h3, h88] at h2
    exact ⟨lay.mHr.1, by omega⟩
  have hP := lay.mP.add_toNat (off := off) (by omega)
  have dRP := lay.dRP
  have dOP := lay.dOP
  have dVP := lay.dVP
  unfold inSpan at hx
  rcases hw with ((hR | hO) | hTs) | hTp
  · have := lay.mP.2
    have := h1.2
    unfold inSpan at hR
    unfold spansDisjoint at dRP
    omega
  · have := lay.mP.2
    have := lay.mHo.2
    unfold inSpan at hO
    unfold spansDisjoint at dOP
    omega
  · have hS := lay.mV.add_toNat (off := PvOff.totalShares) (by decide)
    have := lay.mP.2
    have := lay.mV.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPvSz : PvOff.size.toNat = 304 := rfl
    have hPfSz : PflOff.size.toNat = 976 := rfl
    have hOffTs : PvOff.totalShares.toNat = 152 := rfl
    unfold inSpan at hTs
    unfold spansDisjoint at dVP
    omega
  · have hPnd := lay.mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have := lay.mP.2
    have := lay.mV.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPvSz : PvOff.size.toNat = 304 := rfl
    have hPfSz : PflOff.size.toNat = 976 := rfl
    have hOffTp : PvOff.totalPendingShares.toNat = 296 := rfl
    unfold inSpan at hTp
    unfold spansDisjoint at dVP
    omega

theorem capOf_frame_wall {a : Accs} {ix : LeanSVM.ByteSlice} {s u : SvmState} (lay : Lay a ix)
    (hFr : MemStackOr s u (Wall a)) :
    u.readU64 (dataPtr a.vaultPfl + PflOff.capital) = s.readU64 (dataPtr a.vaultPfl + PflOff.capital) ∧
    u.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm) =
      s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm) ∧
    capOf a u = capOf a s := by
  have hC := CpiBufAuto.readU64_outside_writes hFr
    (inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide))
    (vaultPfl_field_avoids_wall a ix lay (by decide))
  have hL := CpiBufAuto.readU64_outside_writes hFr
    (inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
    (vaultPfl_field_avoids_wall a ix lay (by decide))
  have hCap : capOf a u = capOf a s := by
    unfold capOf
    rw [hC, hL]
  exact ⟨hC, hL, hCap⟩

private noncomputable def cpi7Layout (a : Accs) (s : SvmState) (pay : UInt64)
    (hCore : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok
      a.mint a.dexVault a.tokProg pay)
    (hDisj : ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]).Pairwise fun x y =>
      x.toNat + 88 + (s.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
      y.toNat + 88 + (s.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat) :
    OriginalSlotLayout (Fin 7) where
  slotPtr i := [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg][i.val]'(by simp [i.isLt])
  origLen i :=
    (s.readU64 ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault,
      a.tokProg][i.val]'(by simp [i.isLt]) + ABI.accDataLenOffset)).toNat
  above i := (hCore.mems _ (List.getElem_mem (l := [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok,
    a.mint, a.dexVault, a.tokProg]) (n := i.val) (h := by simp [i.isLt]))).1
  fits i := by
    have hMem : ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault,
        a.tokProg][i.val]'(by simp [i.isLt])) ∈
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] :=
      List.getElem_mem _
    have hL := (hCore.lens _ hMem).1
    have hM := (hCore.mems _ hMem).2
    have hD : (dataPtr ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault,
        a.tokProg][i.val]'(by simp [i.isLt]))).toNat =
        ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault,
          a.tokProg][i.val]'(by simp [i.isLt])).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    rw [hD] at hL
    have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    omega
  disjoint i j hij := by
    have hPw := List.pairwise_iff_getElem.mp hDisj
    rcases Nat.lt_trichotomy i.val j.val with hLt | hEq | hGt
    · exact hPw i.val j.val (by simp [i.isLt]) (by simp [j.isLt]) hLt
    · exact absurd (Fin.ext hEq) hij
    · exact (hPw j.val i.val (by simp [j.isLt]) (by simp [i.isLt]) hGt).symm

theorem hwCpi_nav_decrement {a : Accs} {ix : LeanSVM.ByteSlice} {s u v P t : SvmState} {pay : UInt64}
    (lay : Lay a ix) (hClear : CoreClear a) (hPercMem : inAccMem a.percProg 88)
    (hFit : (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch defaultCpiHandler)
    (hDisj : ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]).Pairwise fun x y =>
      x.toNat + 88 + (s.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
      y.toNat + 88 + (s.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat)
    (hCore : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok
      a.mint a.dexVault a.tokProg pay)
    (hFrSU : MemStackOr s u (Wall a)) (hPlSU : Plain s u)
    (hFrUP : MemStackOr u P (fun _ => False)) (hPlUP : Plain u P) (hSpP : P.stackSp = u.stackSp - 56)
    (hRoomU : StackRoom u 1300)
    (hBytesT : memReadBytes t.mem ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg []).call.inv t).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (spec : CpiForwardSpec P t v (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg []).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg []).entries
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg []).views 1208) :
    pay.toNat ≤ (capOf a s).toNat ∧ (capOf a v).toNat = (capOf a s).toNat - pay.toNat := by
  let L := cpi7Layout a s pay hCore hDisj
  have hFrSP : MemStackOr s P (Wall a) := (hFrSU.trans hFrUP).weaken fun _ hx => hx.elim id False.elim
  have hPlSP : Plain s P := hPlSU.trans hPlUP
  have hHndP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch defaultCpiHandler :=
    hPlSP.elim fun _ ⟨_, h⟩ => h ▸ hAuth
  have hSpP_hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hRoomU.1
    have := hRoomU.2
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [hSpP, u64_sub_toNat_noWrap (by omega)]
    omega
  have hSpP_lo : 1209 ≤ P.stackSp.toNat := by
    have := hRoomU.1
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [hSpP, u64_sub_toNat_noWrap (by omega)]
    omega
  have hDataNW : (P.stackSp - 1208 + 1120).toNat + 9 ≤ 2 ^ 64 := by
    have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h1208 : (1208 : UInt64).toNat = 1208 := rfl
    have h1120 : (1120 : UInt64).toNat = 1120 := rfl
    have := u64_sub_toNat_noWrap (a := P.stackSp) (b := 1208) (by omega)
    have := u64_add_toNat_noWrap (a := P.stackSp - 1208) (b := 1120) (by omega)
    omega
  have hOpAmt := op_and_u64_of_memReadBytes (spec.wire.dataPtr ▸ hDataNW) hBytesT
  have hKeyFrame : ∀ x ∈ Seven a ++ [a.percProg], accKey P x = accKey s x := fun x hx =>
    let hm : inAccMem x 88 := by
      rcases List.mem_append.mp hx with hS | hP
      · exact hCore.mems x hS
      · rw [List.mem_singleton.mp hP]
        exact hPercMem
    let hc := (hClear x hx).sub ABI.accKeyOffset 32 (by decide)
    readPubkey_outside_writes hFrSP (inAccMem_sub hm (off := ABI.accKeyOffset) (w := 32) (by decide)) hc.2
  have hKeyNd : readPubkey P (keyPtr a.dex) ≠ readPubkey P (keyPtr a.vaultPfl) := by
    change accKey P a.dex ≠ accKey P a.vaultPfl
    rw [hKeyFrame a.dex (by simp [Seven]), hKeyFrame a.vaultPfl (by simp [Seven])]
    have hNd := hCore.nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact hNd.1.1
  have hLensP : ∀ k : Fin 7, (P.readU64 (L.lamportsPtr k + 8)).toNat = L.origLen k := fun k => by
    let x := L.slotPtr k
    have hx7 : x ∈ Seven a := List.getElem_mem (by simp [Seven, k.isLt])
    have hm : inAccMem x 88 := hCore.mems x hx7
    have hc := (hClear x (List.mem_append_left _ hx7)).sub ABI.accDataLenOffset 8 (by decide)
    have heq : L.lamportsPtr k + 8 = x + ABI.accDataLenOffset := by
      simp [OriginalSlotLayout.lamportsPtr, u64_add_assoc,
        show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
      rfl
    rw [heq, readU64_outside_writes hFrSP (inAccMem_sub hm (off := ABI.accDataLenOffset) (w := 8) (by decide)) hc.2]
    rfl
  have hMapV : ∀ w ∈ (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg []).views,
      ∃ k : Fin 7, w = L.slotPtr k := by
    intro w hw
    change w ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  have hNdV : (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg []).views.Nodup := by
    have hMapNd := hCore.nodup
    have hEqViews : (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg []).views =
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] := rfl
    rw [hEqViews]
    exact List.Pairwise.of_map (accKey s) (fun _ _ hne h => hne (congrArg (accKey s) h)) hMapNd
  have hPerc2 := hPercMem.2
  have hRes := authentic_cpi_of_wire (L := L) (isWithdraw := true) (amt := pay) (iPfl := ⟨1, by decide⟩)
    hHndP spec.wire spec.ok hSpP_hi ⟨hPercMem.1, by omega⟩
    (hKeyFrame a.percProg (by simp [Seven])) rfl hDataNW hOpAmt.1 hOpAmt.2
    ⟨a.dex, 1, 0, 1, 0, _, _, rfl, rfl, hKeyNd⟩ hMapV hNdV hLensP
  have hCapP := hRes.2.2.1
  simp only [↓reduceIte] at hCapP
  have hWallCap := capOf_frame_wall lay hFrSP
  have hCapV : v.readU64 (dataPtr a.vaultPfl + PflOff.capital) =
      s.readU64 (dataPtr a.vaultPfl + PflOff.capital) - pay := by
    change v.readU64 (L.dataPtr ⟨1, by decide⟩ + PflOff.capital) = _
    rw [hCapP.2, ← hWallCap.1]
    rfl
  have hLockV : v.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm) =
      s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm) := by
    rw [← hWallCap.2.1]
    have hL1 : L.dataPtr ⟨1, by decide⟩ = dataPtr a.vaultPfl := rfl
    change v.readU64 (L.dataPtr ⟨1, by decide⟩ + PflOff.totalLockedMm) =
      P.readU64 (L.dataPtr ⟨1, by decide⟩ + PflOff.totalLockedMm)
    have hLMem := inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide)
    have hLBound : (L.dataPtr ⟨1, by decide⟩ + PflOff.totalLockedMm).toNat + 8 ≤ 2 ^ 64 := by
      rw [hL1]
      exact Nat.le_of_lt hLMem.2
    apply readU64_eq_of_memEqRange hLBound
    intro x hx
    unfold inSpan at hx
    rw [hL1] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSzP : PflOff.size.toNat = 976 := rfl
    have hOff16 : PflOff.totalLockedMm.toNat = 16 := rfl
    have hOff88 : PflOff.capital.toNat = 88 := rfl
    have hOffNW : (dataPtr a.vaultPfl + PflOff.totalLockedMm).toNat = (dataPtr a.vaultPfl).toNat + 16 :=
      u64_add_toNat_noWrap (by have := lay.mP.2
                               omega)
    have hxOff : x.toNat - (dataPtr a.vaultPfl).toNat < PflOff.size.toNat ∧
        (x.toNat - (dataPtr a.vaultPfl).toNat < PflOff.capital.toNat ∨
         PflOff.capital.toNat + 8 ≤ x.toNat - (dataPtr a.vaultPfl).toNat) := by
      omega
    have hxEq : dataPtr a.vaultPfl + UInt64.ofNat (x.toNat - (dataPtr a.vaultPfl).toNat) = x := by
      apply UInt64.toNat_inj.mp
      have hP2 := lay.mP.2
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [← hxEq]
    exact hRes.2.2.2.1 (x.toNat - (dataPtr a.vaultPfl).toNat) hxOff.1 hxOff.2
  have hPayLeCap : pay.toNat ≤ (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat := by
    have h1 := hCapP.1
    rw [← hWallCap.1]
    exact h1
  have hCapS_nat : (capOf a s).toNat = (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat := by
    unfold capOf
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hFit]
  have hSubNW : (s.readU64 (dataPtr a.vaultPfl + PflOff.capital) - pay).toNat =
      (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat - pay.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLeCap)
  have hCapV_nat : (capOf a v).toNat = (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat - pay.toNat +
      (s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat := by
    unfold capOf
    rw [hCapV, hLockV, UInt64.toNat_add, hSubNW, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

end Percolator.Verify.AbstractVaultSovereignNav

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignNav."
