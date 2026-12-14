import Percolator.Verify.TypedVaultQueueCpiTransfer
import Percolator.Verify.TypedVaultQueueCpiWdStage
import Percolator.Verify.TypedVaultQueueCpiWdTrail
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import Percolator.Verify.TypedSameSlotPoolVaultWdCpi
import LeanSVM.Verify.Hygiene

/-!
Authentic-CPI theorem for compiled `PercolatorVault` Op 3 (`WithdrawVault`) `hwCpi`
with `0 ≤ nm ≤ 8` trailing read-only markets, in BOTH `.direct` and `.committed` modes
— ZERO `VaultWithdrawCpiContract` assumption!
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdAuth

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedSameSlotPoolVaultWdCpi
open Percolator.Verify.TypedVaultQueueCpiTransfer Percolator.Verify.TypedVaultQueueCpiWdStage
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiWdTrail
open Percolator.Verify.TypedVaultQueueCpiCommitAux

/-- Authentic-CPI postcondition for Op 3 (`WithdrawVault`) `hwCpi` with `payout > 0`
and `0 ≤ nm ≤ 8` trailing read-only markets, in BOTH `.direct` and `.committed` modes
— ZERO `VaultWithdrawCpiContract` assumption! -/
theorem withdraw_cpi_authentic_trail {progId percProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {u post : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    (b : TxSlotBundle c metas sg ix progId 11) (hNd : ∀ i, b.nonDup i = true)
    (hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (hFr : MemStackOr b.sPre u (withdrawFootprint b))
    (hAuth : u.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hPrivEq : u.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hK10 : b.key 10 = percProgId)
    (hFit : 11 + nm.toNat ≤ metas.length) (hTrailEq : 0 < nm → mk = b.slotPtr 11)
    (hRoom : 1265 ≤ u.stackSp.toNat) (hHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPos : payout > 0)
    (hRun : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () post) :
    let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
    let L := txSlotLayout c metas sg ix progId hCpi b.hB
    let i0 : OriginalSlotIndex b.specs :=
      ⟨⟨0, by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        exact Nat.lt_of_lt_of_le (by decide) b.hLen⟩, b.hNonDup 0 (hNd 0)⟩
    WritableSlot b 5 ∧
    (let cap := u.readU64 (b.dataPtr 5 + PflOff.capital)
     payout.toNat ≤ cap.toNat ∧
     post.readU64 (b.dataPtr 5 + PflOff.capital) = cap - payout) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      post.mem (b.dataPtr 5 + UInt64.ofNat off) = u.mem (b.dataPtr 5 + UInt64.ofNat off)) ∧
    readPubkey post (b.slotPtr 5 + ABI.accOwnerOffset) = percProgId ∧
    post.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size ∧
    (∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + L.origLen i0 + 10240 → post.mem x = u.mem x) := by
  let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
  let L := txSlotLayout c metas sg ix progId hCpi b.hB
  let idx (k : Fin 11) : OriginalSlotIndex b.specs :=
    ⟨⟨k.val, by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k (hNd k)⟩
  have hBindE : a.vault = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧
      a.destTok = b.slotPtr 3 ∧ a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧
      a.vaultAuthPda = b.slotPtr 6 ∧ a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧
      a.tokProg = b.slotPtr 9 ∧ a.percProg = b.slotPtr 10 := by
    simpa only [List.cons.injEq, and_true] using hBind
  obtain ⟨hNmLe, trails, hTrLen, hTrPath, hTrMap⟩ :=
    withdraw_trail_checked (hCpi := hCpi) b hNd hBind hFr hFit hTrailEq hRoom hHi hPos hRun
  obtain ⟨hTrGe11, hTrNd⟩ := trail_indices_ge (hCpi := hCpi) b hNd hFr hTrPath (by decide)
    (by rw [TxSlotBundle.specs, txAccSpecs_length, hTrLen]
        exact hFit)
    (fun hNe => hTrailEq (UInt64.lt_iff_toNat_lt.mpr (by
      cases trails with
      | nil => exact absurd rfl hNe
      | cons _ _ =>
          simp only [List.length_cons] at hTrLen
          change 0 < nm.toNat
          omega))) hTrMap
  obtain ⟨accs, bump, staged, hPrepFr, hPrepSt, hPtrs, hTrRun, hStPriv⟩ :=
    wd_pos_payout_priv hPos (by omega) hHi hRun
  have hStFr : MemStackOr b.sPre staged (withdrawFootprint b) :=
    hFr.trans_same (hPrepFr.weaken (fun _ h => h.elim))
  have hSufSt := withdraw_suffix_frame b hNd hStFr
  have hStAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → staged.mem x = u.mem x :=
    fun x hx => hPrepFr x (by rintro (hs | hf)
                              · omega
                              · exact hf)
  have hPtrsE : staged.readU64 (accs + 0) = b.slotPtr 4 ∧ staged.readU64 (accs + 8) = b.slotPtr 5 ∧
      staged.readU64 (accs + 16) = b.slotPtr 6 ∧ staged.readU64 (accs + 24) = b.slotPtr 3 ∧
      staged.readU64 (accs + 32) = b.slotPtr 7 ∧ staged.readU64 (accs + 40) = b.slotPtr 8 ∧
      staged.readU64 (accs + 48) = b.slotPtr 9 := by
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hBindE] using hPtrs
  have hWin (k : Fin 11) : AccWindow (b.slotPtr k.val) := by
    have hF : (b.slotPtr k.val).toNat + 88 + L.origLen (idx k) + 10240 < 2 ^ 64 := L.fits (idx k)
    exact ⟨L.above (idx k), by omega⟩
  have hWindows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (staged.readU64 (accs + k)) := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPtrsE.1 ▸ hWin 4
    · exact hPtrsE.2.1 ▸ hWin 5
    · exact hPtrsE.2.2.1 ▸ hWin 6
    · exact hPtrsE.2.2.2.1 ▸ hWin 3
    · exact hPtrsE.2.2.2.2.1 ▸ hWin 7
    · exact hPtrsE.2.2.2.2.2.1 ▸ hWin 8
    · exact hPtrsE.2.2.2.2.2.2 ▸ hWin 9
  obtain ⟨buf, uCpi, wire, call, _, hOp, hAmt, hDPNW⟩ :=
    wd_cpi_stage_full (by have := hPrepSt.1
                          omega) (Nat.le_trans hPrepSt.2 hHi) hWindows hNmLe hTrLen
      (trailPath_of_mem_above hStAbove hTrPath) hTrRun
  have hKeyEq (k : Fin 11) (hk : 3 ≤ k.val) :
      readPubkey staged (AccountView.keyPtr (b.slotPtr k.val)) = b.key k := by
    have hGe : (b.slotPtr 3).toNat ≤ (b.slotPtr k.val).toNat := by
      by_cases h3 : k.val = 3
      · rw [h3]
        exact Nat.le_refl _
      · exact Nat.le_of_lt (accPtr_lt_of_lt b.validInput (by omega)
          (by rw [TxSlotBundle.specs, txAccSpecs_length]
              exact Nat.lt_of_lt_of_le k.isLt b.hLen))
    have hF : (b.slotPtr k.val).toNat + 88 + L.origLen (idx k) + 10240 < 2 ^ 64 := L.fits (idx k)
    have hK8 : (AccountView.keyPtr (b.slotPtr k.val)).toNat = (b.slotPtr k.val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (by change (b.slotPtr k.val).toNat + 8 < 2 ^ 64
                                     omega)
    exact (readPubkey_eq_of_memEqRange (by omega) (fun x hx => hSufSt x (by
      unfold inSpan at hx
      rw [hK8] at hx
      omega))).trans (b.slot_info (hNd k)).2.2.2.1
  have hBaseEq : wdBaseViews staged accs =
      [b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 3, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9] := by
    simp only [wdBaseViews, List.map_cons, List.map_nil, hPtrsE]
  have hBaseMap : ∀ v ∈ wdBaseViews staged accs, ∃ i, v = L.slotPtr i ∧ i.val.val < 11 := by
    rw [hBaseEq]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨idx 4, rfl, (4 : Fin 11).isLt⟩
    · exact ⟨idx 5, rfl, (5 : Fin 11).isLt⟩
    · exact ⟨idx 6, rfl, (6 : Fin 11).isLt⟩
    · exact ⟨idx 3, rfl, (3 : Fin 11).isLt⟩
    · exact ⟨idx 7, rfl, (7 : Fin 11).isLt⟩
    · exact ⟨idx 8, rfl, (8 : Fin 11).isLt⟩
    · exact ⟨idx 9, rfl, (9 : Fin 11).isLt⟩
  have hAllMap : ∀ v ∈ wdBaseViews staged accs ++ trails, ∃ i, v = L.slotPtr i := fun v hv => by
    rcases List.mem_append.mp hv with hb | ht
    · obtain ⟨i, hi, _⟩ := hBaseMap v hb
      exact ⟨i, hi⟩
    · exact hTrMap v ht
  have hSlotNe (i j : Fin 11) (hij : i ≠ j) : b.slotPtr i.val ≠ b.slotPtr j.val := fun heq =>
    hij (Fin.ext (congrArg (fun z => z.val.val) (slotPtr_inj (L := L) (i := idx i) (j := idx j) heq)))
  have hBaseNd : (wdBaseViews staged accs).Nodup := by
    rw [hBaseEq]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hSlotNe 4 5 (by decide), hSlotNe 4 6 (by decide), hSlotNe 4 3 (by decide),
      hSlotNe 4 7 (by decide), hSlotNe 4 8 (by decide), hSlotNe 4 9 (by decide)⟩,
      ⟨hSlotNe 5 6 (by decide), hSlotNe 5 3 (by decide), hSlotNe 5 7 (by decide),
        hSlotNe 5 8 (by decide), hSlotNe 5 9 (by decide)⟩,
      ⟨hSlotNe 6 3 (by decide), hSlotNe 6 7 (by decide), hSlotNe 6 8 (by decide), hSlotNe 6 9 (by decide)⟩,
      ⟨hSlotNe 3 7 (by decide), hSlotNe 3 8 (by decide), hSlotNe 3 9 (by decide)⟩,
      ⟨hSlotNe 7 8 (by decide), hSlotNe 7 9 (by decide)⟩, hSlotNe 8 9 (by decide)⟩
  have hAllNd : (wdBaseViews staged accs ++ trails).Nodup :=
    List.nodup_append.mpr ⟨hBaseNd, hTrNd, fun v hvb w hwt heq => by
      subst heq
      obtain ⟨i, hi, hlt⟩ := hBaseMap v hvb
      obtain ⟨j, hj, hge⟩ := hTrGe11 v hwt
      have hEqIJ := congrArg (fun z => z.val.val) (slotPtr_inj (L := L) (hi.symm.trans hj))
      omega⟩
  have hRes := authentic_cpi_of_wire (L := L) (isWithdraw := true) (amt := payout) (iPfl := idx 5)
    (hStPriv.1.trans hAuth) wire call (Nat.le_trans hPrepSt.2 hHi)
    ⟨hBindE.2.2.2.2.2.2.2.2.2.2 ▸ L.above (idx 10),
      by have hF10 : (b.slotPtr 10).toNat + 88 + L.origLen (idx 10) + 10240 < 2 ^ 64 :=
           L.fits (idx 10)
         rw [hBindE.2.2.2.2.2.2.2.2.2.2]
         omega⟩
    (by rw [hBindE.2.2.2.2.2.2.2.2.2.2]
        exact (hKeyEq 10 (by decide)).trans hK10) rfl hDPNW hOp hAmt
    ⟨b.slotPtr 4, 1, 0, 1, 0, _, _,
      by simp only [wdBaseEntries, hPtrsE, List.cons_append, List.nil_append]
         rfl,
      by simp only [hBaseEq, List.cons_append, List.nil_append]
         rfl,
      by have h4 := hKeyEq 4 (by decide)
         have h5 := hKeyEq 5 (by decide)
         change readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 at h4
         change readPubkey staged (AccountView.keyPtr (b.slotPtr 5)) = b.key 5 at h5
         change readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) ≠
           readPubkey staged (AccountView.keyPtr (b.slotPtr 5))
         rw [h4, h5]
         exact b.key_ne (by decide) (hNd 4) (hNd 5)⟩
    hAllMap hAllNd (wd_entry_lengths hNd hStFr)
  have hWr5 := wd_writable_from_cpiMeta (hCpi := hCpi) b hNd hStFr (hStPriv.2.1.trans hPrivEq)
    (Nat.le_trans hPrepSt.2 hHi) wire hRes.2.1
  have hF5 : (b.slotPtr 5).toNat + 88 + L.origLen (idx 5) + 10240 < 2 ^ 64 := L.fits (idx 5)
  have hAb5 : STACK_MEM_HI.toNat ≤ (b.slotPtr 5).toNat := L.above (idx 5)
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hCapOff : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hCapEq : staged.readU64 (b.dataPtr 5 + PflOff.capital) = u.readU64 (b.dataPtr 5 + PflOff.capital) := by
    have hAdd : (b.dataPtr 5 + PflOff.capital).toNat = (b.dataPtr 5).toNat + PflOff.capital.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hStAbove x (by unfold inSpan at hx
                                                                          omega))
  have h0Out : L.slotPtr (idx 0) ∉ wdBaseViews staged accs ++ trails := fun hMem => by
    rcases List.mem_append.mp hMem with hb | ht
    · rw [hBaseEq] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h | h | h | h | h | h
      · exact hSlotNe 0 4 (by decide) h
      · exact hSlotNe 0 5 (by decide) h
      · exact hSlotNe 0 6 (by decide) h
      · exact hSlotNe 0 3 (by decide) h
      · exact hSlotNe 0 7 (by decide) h
      · exact hSlotNe 0 8 (by decide) h
      · exact hSlotNe 0 9 (by decide) h
    · obtain ⟨j, hj, hge⟩ := hTrGe11 _ ht
      have hi : 0 = j.val.val := congrArg (fun z => z.val.val) (slotPtr_inj (L := L) hj)
      omega
  refine ⟨hWr5, ?_, fun off hOff hDisj => ?_, hRes.2.2.2.2.1, ?_, fun x hLo hHi0 => ?_⟩
  · have hD5 : L.dataPtr (idx 5) = b.dataPtr 5 := rfl
    have hCapRes := hRes.2.2.1
    simp only [↓reduceIte, hD5, hCapEq] at hCapRes
    exact hCapRes
  · have hAdd : (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hEq := hRes.2.2.2.1 off hOff hDisj
    change post.mem (b.dataPtr 5 + UInt64.ofNat off) = staged.mem (b.dataPtr 5 + UInt64.ofNat off) at hEq
    exact hEq.trans (hStAbove _ (by omega))
  · have hAddr : L.lamportsPtr (idx 5) + 8 = b.slotPtr 5 + ABI.accDataLenOffset := by
      unfold OriginalSlotLayout.lamportsPtr
      rw [u64_add_assoc]
      rfl
    rw [← hAddr]
    exact hRes.2.2.2.2.2.1
  · exact (hRes.2.2.2.2.2.2 (idx 0) h0Out x hLo hHi0).trans
      (hStAbove x (Nat.le_trans (L.above (idx 0)) hLo))

#print axioms withdraw_cpi_authentic_trail

end Percolator.Verify.TypedVaultQueueCpiWdAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdAuth."
