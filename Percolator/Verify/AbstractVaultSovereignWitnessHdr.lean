import Percolator.Verify.AbstractVaultSovereignExit
import Percolator.Verify.AbstractVaultQueueLiveWdCore

/-!
Concrete Op 3 (`WithdrawVault`) witness transaction `s3Cap` (derived from `wWdS0Flat` by
patching only `PvOff.depositCap := 2000`), memory framing outside `WCap`, and `Hdr` transport.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitnessHdr

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultCpiDischarge Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractVaultQueueLiveCfg Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultQueueLiveWdCore

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

def s3Cap : SvmState := wWdS0Flat.writeU64 (dataPtr wdAccs.vault + PvOff.depositCap) 2000

def WCap : Ptr → Prop := fun x => inSpan (dataPtr wdAccs.vault + PvOff.depositCap) 8 x

theorem hCapMem : inAccMem (dataPtr wdAccs.vault + PvOff.depositCap) 8 :=
  inAccMem_sub wd_lay.mV (off := PvOff.depositCap) (w := 8) (by decide)

theorem hFrCap : MemStackOr wWdS0Flat s3Cap WCap :=
  memStackOr_writeU64 _ hCapMem.noWrap

theorem hPlCap : Plain wWdS0Flat s3Cap := ⟨s3Cap.mem, s3Cap.stackSp, rfl⟩

theorem av_of_disj {p n : UInt64}
    (hd : p.toNat + n.toNat ≤ (dataPtr wdAccs.vault + PvOff.depositCap).toNat ∨
      (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ p.toNat) : Avoids p n WCap := by
  intro x hx hW
  unfold inSpan at hx
  unfold WCap inSpan at hW
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem s3Cap_r8 {p : Ptr} (hm : inAccMem p 1) (ha : Avoids p 1 WCap) :
    s3Cap.readU8 p = wWdS0Flat.readU8 p := readU8_outside_writes hFrCap hm ha

theorem s3Cap_r32 {p : Ptr} (hm : inAccMem p 4) (ha : Avoids p 4 WCap) :
    s3Cap.readU32 p = wWdS0Flat.readU32 p := readU32_outside_writes hFrCap hm ha

theorem s3Cap_r64 {p : Ptr} (hm : inAccMem p 8) (ha : Avoids p 8 WCap) :
    s3Cap.readU64 p = wWdS0Flat.readU64 p := readU64_outside_writes hFrCap hm ha

theorem s3Cap_pk {p : Ptr} (hm : inAccMem p 32) (ha : Avoids p 32 WCap) :
    readPubkey s3Cap p = readPubkey wWdS0Flat p := readPubkey_outside_writes hFrCap hm ha

theorem wdAcc_mem88 (j : Nat) (hj : j < 11) : inAccMem (wdAcc j) 88 := by
  have hAll : (List.range 11).all (fun k => decide (inAccMem (wdAcc k) 88)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hAll j (List.mem_range.mpr hj))

theorem wdAcc_ge_vaultEnd (j : Nat) (hj1 : 1 ≤ j) (hj : j < 11) :
    (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ (wdAcc j).toNat := by
  have hAll : (List.range 11).all (fun k =>
      decide (k = 0 ∨ (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ (wdAcc k).toNat)) = true := by
    decide +kernel
  have hDisj := of_decide_eq_true (List.all_eq_true.mp hAll j (List.mem_range.mpr hj))
  exact hDisj.elim (fun h0 => absurd h0 (by omega)) id

theorem s3Cap_av_ge {p len : UInt64}
    (hGe : (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ p.toNat) : Avoids p len WCap :=
  av_of_disj (Or.inr hGe)

theorem s3Cap_av_acc (j : Nat) (hj : j < 11) : Avoids (wdAcc j) 88 WCap := by
  by_cases hj0 : j = 0
  · subst hj0
    exact av_of_disj (Or.inl (by decide +kernel))
  · exact s3Cap_av_ge (wdAcc_ge_vaultEnd j (Nat.pos_of_ne_zero hj0) hj)

theorem s3Cap_av_acc_sub (j : Nat) (hj : j < 11) (off len : UInt64)
    (ho : off.toNat + len.toNat ≤ 88) : Avoids (wdAcc j + off) len WCap := by
  have hm := wdAcc_mem88 j hj
  have hAdd := hm.add_toNat (off := off) (by omega)
  by_cases hj0 : j = 0
  · subst hj0
    have hV : (wdAcc 0).toNat + 88 ≤ (dataPtr wdAccs.vault + PvOff.depositCap).toNat := by decide +kernel
    exact av_of_disj (Or.inl (by omega))
  · have hGe := wdAcc_ge_vaultEnd j (Nat.pos_of_ne_zero hj0) hj
    exact av_of_disj (Or.inr (by omega))

private theorem bind_ok_h {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem nextCursor_congr_u {a p : Ptr} {s t : SvmState}
    (h8 : t.readU8 a = s.readU8 a)
    (h64 : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hc : AccountView.nextCursor a s = .ok p s) : AccountView.nextCursor a t = .ok p t := by
  unfold AccountView.nextCursor at hc ⊢
  rw [bind_ok_h (rfl : rawLoadU8 a s = .ok (s.readU8 a) s)] at hc
  rw [bind_ok_h (rfl : rawLoadU8 a t = .ok (t.readU8 a) t), h8]
  dsimp only at hc ⊢
  cases hD : (s.readU8 a == ABI.nonDupMarker)
  · simp only [hD, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hc
    rfl
  · simp only [hD, ↓reduceIte] at hc ⊢
    rw [bind_ok_h (rfl : rawLoadU64 (a + ABI.accDataLenOffset) s =
      .ok (s.readU64 (a + ABI.accDataLenOffset)) s)] at hc
    rw [bind_ok_h (rfl : rawLoadU64 (a + ABI.accDataLenOffset) t =
      .ok (t.readU64 (a + ABI.accDataLenOffset)) t), h64]
    cases hc
    rfl

private theorem s3Cap_nextCursor {j : Nat} (hj : j < 11) {p : Ptr}
    (hc : AccountView.nextCursor (wdAcc j) wWdS0Flat = .ok p wWdS0Flat) :
    AccountView.nextCursor (wdAcc j) s3Cap = .ok p s3Cap := by
  have hm := wdAcc_mem88 j hj
  have hm2 := hm.2
  have h8 : s3Cap.readU8 (wdAcc j) = wWdS0Flat.readU8 (wdAcc j) := by
    have ha := s3Cap_av_acc_sub j hj 0 1 (by decide)
    rw [u64_add_0] at ha
    exact s3Cap_r8 ⟨hm.1, by omega⟩ ha
  have h64 : s3Cap.readU64 (wdAcc j + ABI.accDataLenOffset) =
      wWdS0Flat.readU64 (wdAcc j + ABI.accDataLenOffset) :=
    s3Cap_r64 (inAccMem_sub hm (off := ABI.accDataLenOffset) (w := 8) (by decide))
      (s3Cap_av_acc_sub j hj ABI.accDataLenOffset 8 (by decide))
  exact nextCursor_congr_u h8 h64 hc

private theorem s3Cap_parseIxOnly :
    Input.parseIxOnly ACC_MEM_LO s3Cap = .ok (11, wdAccs.vault, wdIxSlice, wdProgPtr) s3Cap := by
  unfold Input.parseIxOnly Input.numAccounts
  rw [bind_ok_h (rfl : rawLoadU64 ACC_MEM_LO s3Cap = .ok (s3Cap.readU64 ACC_MEM_LO) s3Cap)]
  rw [s3Cap_r64 (by decide) (av_of_disj (Or.inl (by decide +kernel))), wd_valid.numAccsEq]
  have hSk : ∀ (rem : UInt64) (idx : Nat), rem.toNat + idx = 11 →
      Input.skipAccounts (wdAcc idx) rem s3Cap = .ok (afterAccsPtr ACC_MEM_LO wdSpecs) s3Cap := by
    intro rem
    induction hK : rem.toNat generalizing rem with
    | zero =>
      intro idx hIdx
      have hr0 : rem = 0 := UInt64.toNat_inj.mp hK
      subst hr0
      unfold Input.skipAccounts
      simp only [↓reduceDIte, Pure.pure, SolanaM.pure]
      have h11 : idx = 11 := by omega
      subst h11
      rfl
    | succ k ih =>
      intro idx hIdx
      have hNe : rem ≠ 0 := fun h0 => by
        subst h0
        simp at hK
      unfold Input.skipAccounts
      simp only [hNe, ↓reduceDIte]
      have hSpecs : wdSpecs.length = 11 := by decide
      have hNc := wd_valid.nextCursor_at (k := idx) (by omega)
      rw [bind_ok_h (s3Cap_nextCursor (by omega) hNc)]
      have hSub : (rem - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, hK]
        omega
      exact ih (rem - 1) hSub (idx + 1) (by omega)
  have hLen11 : UInt64.ofNat wdSpecs.length = 11 := by decide
  have hFst : Input.firstAccount ACC_MEM_LO = wdAcc 0 := by decide
  dsimp only
  rw [hLen11, hFst, bind_ok_h (hSk 11 0 (by decide))]
  rw [bind_ok_h (rfl : rawLoadU64 (afterAccsPtr ACC_MEM_LO wdSpecs) s3Cap =
    .ok (s3Cap.readU64 (afterAccsPtr ACC_MEM_LO wdSpecs)) s3Cap)]
  rw [s3Cap_r64 (by decide +kernel) (s3Cap_av_ge (by decide +kernel)), wd_valid.ixLenEq]
  rfl

theorem s3Cap_hdr : Hdr ACC_MEM_LO wdAccs wdIxSlice wdProgPtr s3Cap := by
  have hd := wd_hdr
  have haV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ 144 →
      Avoids (dataPtr wdAccs.vault + off) len WCap := fun {off len} ho =>
    av_of_disj (Or.inl (by
      have hAdd := wd_lay.mV.add_toNat (off := off) (by have h144 : (144 : Nat) ≤ PvOff.size.toNat := by decide
                                                        omega)
      have hV144 : (dataPtr wdAccs.vault).toNat + 144 ≤ (dataPtr wdAccs.vault + PvOff.depositCap).toNat := by
        decide +kernel
      omega))
  have hK1 : ∀ j : Nat, (hj : j < 11) → s3Cap.readU8 (wdAcc j) = wWdS0Flat.readU8 (wdAcc j) := fun j hj => by
    have ha := s3Cap_av_acc_sub j hj 0 1 (by decide)
    have hm := wdAcc_mem88 j hj
    have hm2 := hm.2
    rw [u64_add_0] at ha
    exact s3Cap_r8 ⟨hm.1, by omega⟩ ha
  have hW : ∀ j : Nat, (hj : j < 11) → s3Cap.readU8 (wdAcc j + ABI.accIsWritableOffset) =
      wWdS0Flat.readU8 (wdAcc j + ABI.accIsWritableOffset) := fun j hj =>
    s3Cap_r8 (inAccMem_sub (wdAcc_mem88 j hj) (off := ABI.accIsWritableOffset) (w := 1) (by decide))
      (s3Cap_av_acc_sub j hj ABI.accIsWritableOffset 1 (by decide))
  have hKeyEq : ∀ j : Nat, (hj : j < 11) →
      readPubkey s3Cap (wdAcc j).keyPtr = readPubkey wWdS0Flat (wdAcc j).keyPtr := fun j hj =>
    s3Cap_pk (inAccMem_sub (wdAcc_mem88 j hj) (off := ABI.accKeyOffset) (w := 32) (by decide))
      (s3Cap_av_acc_sub j hj ABI.accKeyOffset 32 (by decide))
  have hOwnEq : ∀ j : Nat, (hj : j < 11) →
      readPubkey s3Cap (wdAcc j).ownerPtr = readPubkey wWdS0Flat (wdAcc j).ownerPtr := fun j hj =>
    s3Cap_pk (inAccMem_sub (wdAcc_mem88 j hj) (off := ABI.accOwnerOffset) (w := 32) (by decide))
      (s3Cap_av_acc_sub j hj ABI.accOwnerOffset 32 (by decide))
  have hProg := s3Cap_pk (by decide +kernel : inAccMem wdProgPtr 32) (s3Cap_av_ge (by decide +kernel))
  have hVLen := s3Cap_r64 (inAccMem_sub (wdAcc_mem88 0 (by decide)) (off := ABI.accDataLenOffset) (w := 8)
    (by decide)) (s3Cap_av_acc_sub 0 (by decide) ABI.accDataLenOffset 8 (by decide))
  have hVMag := s3Cap_r32 (inAccMem_sub wd_lay.mV (off := PvOff.magic) (w := 4) (by decide)) (haV (by decide))
  have hVPp := s3Cap_pk (inAccMem_sub wd_lay.mV (off := PvOff.percProg) (w := 32) (by decide)) (haV (by decide))
  have hVDex := s3Cap_pk (inAccMem_sub wd_lay.mV (off := PvOff.dex) (w := 32) (by decide)) (haV (by decide))
  have hRLen := s3Cap_r64 (by decide +kernel : inAccMem (wdAccs.receipt + ABI.accDataLenOffset) 8)
    (s3Cap_av_ge (by decide +kernel))
  have hRMag := s3Cap_r32 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.magic) 4)
    (s3Cap_av_ge (by decide +kernel))
  have hRVlt := s3Cap_pk (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.vault) 32)
    (s3Cap_av_ge (by decide +kernel))
  have hROwn := s3Cap_pk (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.owner) 32)
    (s3Cap_av_ge (by decide +kernel))
  have hTok : ∀ off : UInt64, off.toNat + 8 ≤ 32 →
      s3Cap.readU64 (wdAccs.tokProg.keyPtr + off) = wWdS0Flat.readU64 (wdAccs.tokProg.keyPtr + off) := fun off ho =>
    s3Cap_r64 (inAccMem_sub (by decide +kernel : inAccMem wdAccs.tokProg.keyPtr 32) (off := off) (w := 8) ho)
      (s3Cap_av_ge (by have := (by decide +kernel : inAccMem wdAccs.tokProg.keyPtr 32).add_toNat (off := off)
                         (by omega)
                       have : (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ wdAccs.tokProg.keyPtr.toNat := by
                         decide +kernel
                       omega))
  refine ⟨s3Cap_parseIxOnly, s3Cap_nextCursor (by decide) hd.c1, s3Cap_nextCursor (by decide) hd.c2,
    s3Cap_nextCursor (by decide) hd.c3, s3Cap_nextCursor (by decide) hd.c4,
    s3Cap_nextCursor (by decide) hd.c5, s3Cap_nextCursor (by decide) hd.c6,
    s3Cap_nextCursor (by decide) hd.c7, s3Cap_nextCursor (by decide) hd.c8,
    s3Cap_nextCursor (by decide) hd.c9, s3Cap_nextCursor (by decide) hd.c10, hd.g0,
    (hK1 0 (by decide)).symm ▸ hd.g1, (hK1 1 (by decide)).symm ▸ hd.g2, (hK1 2 (by decide)).symm ▸ hd.g3,
    (hK1 3 (by decide)).symm ▸ hd.g4, (hK1 4 (by decide)).symm ▸ hd.g5, (hK1 5 (by decide)).symm ▸ hd.g6,
    (hK1 6 (by decide)).symm ▸ hd.g7, (hK1 7 (by decide)).symm ▸ hd.g8, (hK1 8 (by decide)).symm ▸ hd.g9,
    (hK1 9 (by decide)).symm ▸ hd.g10, (hK1 10 (by decide)).symm ▸ hd.g11,
    by change (s3Cap.readU8 (wdAcc 2 + ABI.accIsSignerOffset) != 0) = true
       rw [s3Cap_r8 (by decide +kernel : inAccMem (wdAcc 2 + ABI.accIsSignerOffset) 1)
         (s3Cap_av_ge (by decide +kernel))]
       exact hd.g12,
    (hW 0 (by decide)).symm ▸ hd.g13, (hW 1 (by decide)).symm ▸ hd.g14, (hW 2 (by decide)).symm ▸ hd.g15,
    by change (!decide (readPubkey s3Cap (wdAcc 1).keyPtr = readPubkey s3Cap (wdAcc 2).keyPtr)) = true
       rw [hKeyEq 1 (by decide), hKeyEq 2 (by decide)]
       exact hd.g16,
    by change decide (readPubkey s3Cap (wdAcc 0).ownerPtr = readPubkey s3Cap wdProgPtr) = true
       rw [hOwnEq 0 (by decide), hProg]
       exact hd.g17,
    hVLen.symm ▸ hd.g18, hVMag.symm ▸ hd.g19,
    by change decide (readPubkey s3Cap (wdAcc 10).keyPtr = readPubkey s3Cap (dataPtr wdAccs.vault + PvOff.percProg)) =
         true
       rw [hKeyEq 10 (by decide), hVPp]
       exact hd.g20,
    by change decide (readPubkey s3Cap (wdAcc 4).keyPtr = readPubkey s3Cap (dataPtr wdAccs.vault + PvOff.dex)) = true
       rw [hKeyEq 4 (by decide), hVDex]
       exact hd.g21,
    by change (s3Cap.readU64 ((wdAcc 9).keyPtr + 0) == SPL_TOK_W0 && s3Cap.readU64 ((wdAcc 9).keyPtr + 8) ==
         SPL_TOK_W1 && s3Cap.readU64 ((wdAcc 9).keyPtr + 16) == SPL_TOK_W2 &&
         s3Cap.readU64 ((wdAcc 9).keyPtr + 24) == SPL_TOK_W3) = true
       dsimp only [wdAccs] at hTok
       rw [hTok 0 (by decide), hTok 8 (by decide), hTok 16 (by decide), hTok 24 (by decide)]
       exact hd.g22,
    by change decide (readPubkey s3Cap (wdAcc 1).ownerPtr = readPubkey s3Cap wdProgPtr) = true
       rw [hOwnEq 1 (by decide), hProg]
       exact hd.g23,
    hRLen.symm ▸ hd.g24, hRMag.symm ▸ hd.g25,
    by change decide (readPubkey s3Cap (dataPtr wdAccs.receipt + PvRecOff.vault) =
         readPubkey s3Cap (wdAcc 0).keyPtr) = true
       rw [hRVlt, hKeyEq 0 (by decide)]
       exact hd.g26,
    by change decide (readPubkey s3Cap (dataPtr wdAccs.receipt + PvRecOff.owner) =
         readPubkey s3Cap (wdAcc 2).keyPtr) = true
       rw [hROwn, hKeyEq 2 (by decide)]
       exact hd.g27⟩

end Percolator.Verify.AbstractVaultSovereignWitnessHdr

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignWitnessHdr."
