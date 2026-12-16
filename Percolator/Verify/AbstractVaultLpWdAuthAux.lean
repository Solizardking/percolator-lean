import Percolator.Verify.AbstractVaultLpWithdrawPreProof
import Percolator.Verify.AbstractVaultLpVaultLink
import Percolator.Verify.AbstractVaultQueueCpiTransfer
import Percolator.Verify.AbstractVaultQueueCpiWdStage
import Percolator.Verify.AbstractVaultQueueCpiDepFrame
import Percolator.Verify.AbstractVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas for authentic linked-CPI `WithdrawVault` refinement (Issue #150, Astra 6.3 P1 #1):
restricted slot layout, slot-pointer monotonicity, trail-path transfer, and slot-0 liveness commit.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWdAuthAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultQueueNiReadback

def restrictLayout {ι : Type} (L : OriginalSlotLayout ι) (P : ι → Prop) :
    OriginalSlotLayout { i : ι // P i } where
  slotPtr := fun i => L.slotPtr i.val
  origLen := fun i => L.origLen i.val
  above := fun i => L.above i.val
  fits := fun i => L.fits i.val
  disjoint := fun i j hne => L.disjoint i.val j.val (fun h => hne (Subtype.ext h))

theorem accPtr_le_of_le {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i j : Nat} (hij : i ≤ j) (hj : j < accs.length) :
    (accPtr input accs i).toNat ≤ (accPtr input accs j).toNat := by
  rw [hv.accPtr_toNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hij hj)), hv.accPtr_toNat (Nat.le_of_lt hj)]
  have := accOffsetNat_mono (accs := accs) hij (Nat.le_of_lt hj)
  omega

theorem trailPath_of_suffix {s0 s1 : SvmState} {lo : Nat} {cur : AccountView}
    {ts : List AccountView} (hP : TakeoverTrailPath s0 cur ts)
    (hAg : ∀ x : Ptr, lo ≤ x.toNat → s1.mem x = s0.mem x)
    (hBnd : ∀ v ∈ ts, lo ≤ v.toNat ∧ v.toNat + 88 < 2 ^ 64) :
    TakeoverTrailPath s1 cur ts := by
  induction hP with
  | nil c0 => exact .nil c0
  | last c0 hW => exact .last c0 hW
  | @step cur0 nxt0 rest0 hW hCur _ ih =>
    have h0 := hBnd cur0 List.mem_cons_self
    have h80 : (cur0 + ABI.accDataLenOffset).toNat = cur0.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    exact .step hW (LinkedCpiAuto.nextCursor_of_hdr_agree (hAg cur0 h0.1) (fun _ =>
      readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [h80] at hx
        exact hAg x (by omega))) hCur) (ih (fun v hv => hBnd v (List.mem_cons_of_mem _ hv)))

theorem commit_slot0_live {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {uB2 post : SvmState}
    {burn : UInt64} (b : TxSlotBundle c metas sg ix vaultProgId 11)
    (hNd0 : b.nonDup 0 = true) (hWr0 : WritableSlot b 0) (hK0 : b.key 0 = vaultKey)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hBurnLe : burn.toNat ≤ vaultTotalShares c vaultKey)
    (hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c vaultKey - burn.toNat)
    (hHdr0 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92)
    (hSh2 : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn)
    (hPost0 : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 →
      post.mem x = uB2.mem x) :
    let c' := commitTx c metas sg post
    VaultLiveAt vaultProgId vaultKey c' ∧
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey - burn.toNat := by
  intro c'
  obtain ⟨va, hva, _, vSz, _⟩ := hLive.1
  have hA0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have hHi0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info hNd0).2.1
  rw [hA0, vSz] at hHi0
  have hSz : PvOff.size.toNat = 304 := rfl
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hOff : (b.dataPtr 0 + PvOff.totalShares).toNat = (b.dataPtr 0).toNat + 152 :=
    u64_add_toNat_noWrap (by change _ + 152 < 2 ^ 64
                             omega)
  have hPost (x : Ptr) (hLo : (b.slotPtr 0).toNat ≤ x.toNat)
      (hHi : x.toNat < (b.slotPtr 0).toNat + 88 + 304) : post.mem x = uB2.mem x :=
    hPost0 x hLo (by rw [hA0, vSz]
                     omega)
  obtain ⟨hRb, hMag⟩ := slot_readback_and_magic_of_unchanged92 (b := b) (i := 0) hWr0 hK0 hLive.1
    (fun x hx => (hHdr0 x hx).trans (hPost x hx.1 (by have hLt : x.toNat < (b.slotPtr 0).toNat + 92 := hx.2
                                                      omega)).symm)
  obtain ⟨hLive', hTot⟩ := slotReadback_isLiveVault hRb hK0 hLive.1 hMag
  have hTotPre : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey := bundle_pre_vaultTotalShares b 0 hNd0 hK0 hLive.1
  have hShPost : post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hOff] at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact hPost x (by omega) (by omega))
  have hTot' : vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey - burn.toNat := by
    rw [hTot]
    change (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat = _
    rw [hShPost, hSh2, u64_sub_toNat_noWrap (hTotPre.symm ▸ hBurnLe), hTotPre]
  refine ⟨⟨hLive', ?_⟩, hTot'⟩
  rw [hTot']
  have : 0 < DEAD_PV_SHARES.toNat := by decide
  omega

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp_of_mem (fun hx hy hne hEq => hne (hinj _ hx _ hy hEq)))

#print axioms commit_slot0_live

end Percolator.Verify.AbstractVaultLpWdAuthAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWdAuthAux."
