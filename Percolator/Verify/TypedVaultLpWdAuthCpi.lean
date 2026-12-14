import Percolator.Verify.TypedVaultLpWdAuthAux
import LeanSVM.Verify.Hygiene

/-!
Authentic linked-CPI Core Op 7 (`WithdrawCollateral`) postcondition for `hwCpi` with `payout > 0`
and `0 ≤ nm ≤ 8` trailing markets under `calleeLinkedProgramCpiHandler percProgId Core.dispatch
defaultCpiHandler` (Issue #150, Astra 6.3 P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWdAuthCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultQueueCpiTransfer Percolator.Verify.TypedVaultQueueCpiWdStage
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiCommitAux
open Percolator.Verify.TypedVaultLpWdAuthAux

/-- Authentic linked-CPI effects of positive-payout `hwCpi` under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`:
exact capital debit on slot 5, preserved `totalLockedMm` and `dataLen = PflOff.size`,
untouched slot 0, and compiled `pvRequireExitGate` on `post`. -/
theorem withdraw_authentic_cpi_pos_effects {vaultProgId percProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 post : SvmState}
    (b : TxSlotBundle c metas sg ix vaultProgId 11) (hNd : ∀ i, b.nonDup i = true)
    (hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (hKey10 : b.key 10 = percProgId)
    (hFr : MemStackOr b.sPre uB2 (BelowSlot3 b))
    (hHdr0 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92)
    (hU2Cpi : uB2.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hRoom : 1265 ≤ uB2.stackSp.toNat) (hHi : uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFit : 11 + nm.toNat ≤ metas.length) (hNmLe : nm.toNat ≤ 8)
    (hTrailNd : ∀ j : Fin metas.length, 11 ≤ j.val → j.val < 11 + nm.toNat →
      ((txAccSpecs c metas sg)[j.val]'(by rw [txAccSpecs_length]
                                          exact j.isLt)).isDup = false)
    (hTrailMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11)
    (hPos : payout > 0)
    (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post) :
    payout.toNat ≤ (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat ∧
    post.readU64 (b.dataPtr 5 + PflOff.capital) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) - payout ∧
    post.readU64 (b.dataPtr 5 + PflOff.totalLockedMm) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm) ∧
    post.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size ∧
    readPubkey post (b.slotPtr 5 + ABI.accOwnerOffset) = percProgId ∧
    (∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 → post.mem x = uB2.mem x) ∧
    pvRequireExitGate (b.dataPtr 5) payout post = .ok () post := by
  let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
  let L0 := txSlotLayout c metas sg ix vaultProgId hCpi b.hB
  let L := restrictLayout L0 (fun i => i.val.val ≠ 1 ∧ i.val.val ≠ 2)
  let idx0 (k : Fin 11) : OriginalSlotIndex b.specs :=
    ⟨⟨k.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k (hNd k)⟩
  let idx (k : Fin 11) (h12 : k.val ≠ 1 ∧ k.val ≠ 2) :
      { i : OriginalSlotIndex b.specs // i.val.val ≠ 1 ∧ i.val.val ≠ 2 } := ⟨idx0 k, h12⟩
  let trIdx (j : Nat) (hLo : 11 ≤ j) (hHiJ : j < 11 + nm.toNat) : OriginalSlotIndex b.specs :=
    ⟨⟨j, by rw [TxSlotBundle.specs, txAccSpecs_length]
            omega⟩, hTrailNd ⟨j, by omega⟩ hLo hHiJ⟩
  have hBE : a.vault = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧
      a.destTok = b.slotPtr 3 ∧ a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧
      a.vaultAuthPda = b.slotPtr 6 ∧ a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧
      a.tokProg = b.slotPtr 9 ∧ a.percProg = b.slotPtr 10 := by
    simpa only [List.cons.injEq, and_true] using hBind
  obtain ⟨accs, bump, staged, hPrepFr, hPrepSt, hPtrs, hStCpi, hTrRun, hGate⟩ :=
    hwCpi_pos_split hPos (by omega) hHi hCpiRun
  have hStAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → staged.mem x = uB2.mem x := fun x hx =>
    hPrepFr x (fun h => h.elim (fun hs => by omega) id)
  have hStSuf : ∀ x : Ptr, (b.slotPtr 3).toNat ≤ x.toNat → staged.mem x = b.sPre.mem x := fun x hx =>
    (hStAbove x (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
      (Nat.le_trans (b.slot_info (hNd 3)).1 hx))).trans (hFr x (by
        rintro (hStk | hB3)
        · have h3 : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := (b.slot_info (hNd 3)).1
          have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          omega
        · exact Nat.not_lt_of_ge hx hB3))
  have hPtrsE : staged.readU64 (accs + 0) = b.slotPtr 4 ∧ staged.readU64 (accs + 8) = b.slotPtr 5 ∧
      staged.readU64 (accs + 16) = b.slotPtr 6 ∧ staged.readU64 (accs + 24) = b.slotPtr 3 ∧
      staged.readU64 (accs + 32) = b.slotPtr 7 ∧ staged.readU64 (accs + 40) = b.slotPtr 8 ∧
      staged.readU64 (accs + 48) = b.slotPtr 9 := by
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hBE] using hPtrs
  have hWin (k : Fin 11) : AccWindow (b.slotPtr k.val) :=
    ⟨L0.above (idx0 k), by have hF : (b.slotPtr k.val).toNat + 88 + L0.origLen (idx0 k) + 10240 < 2 ^ 64 :=
                             L0.fits (idx0 k)
                           omega⟩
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
  let full := mkCanonBundle (progId := vaultProgId) b.hB (Nat.le_refl metas.length)
  have hFullNd (j : Fin metas.length) (hLo : 11 ≤ j.val) (hHiJ : j.val < 11 + nm.toNat) :
      full.nonDup j = true := by
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact hTrailNd j hLo hHiJ
  let trails := (List.range' 11 nm.toNat).map full.slotPtr
  have hTrLen : trails.length = nm.toNat := by simp only [trails, List.length_map, List.length_range']
  have hTrMap : ∀ v ∈ trails, ∃ i, v = L.slotPtr i := fun v hv => by
    obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hv
    obtain ⟨hjLo, hjHi⟩ := range11_mem hjR
    exact ⟨⟨trIdx j hjLo hjHi, show j ≠ 1 from by omega, show j ≠ 2 from by omega⟩, hjEq.symm⟩
  have hMemEq := serializeTxWithCpi_mem c metas sg ix vaultProgId hCpi
  have hTrPath : TakeoverTrailPath staged mk trails := by
    by_cases hNmPos : 0 < nm
    · rw [hTrailMk hNmPos]
      exact trailPath_of_suffix (takeover_bundle_trail_path full hCpi 11 nm.toNat hFit hFullNd)
        (fun x hx => (hStSuf x hx).trans (by simp only [TxSlotBundle.sPreCpi, TxSlotBundle.sPre, hMemEq]))
        (fun v hv => by
          obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hv
          obtain ⟨hjLo, hjHi⟩ := range11_mem hjR
          have hGe3 : (b.slotPtr 3).toNat ≤ (full.slotPtr j).toNat :=
            accPtr_le_of_le b.validInput (by omega) (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                                        omega)
          have hF : (full.slotPtr j).toNat + 88 + L0.origLen (trIdx j hjLo hjHi) + 10240 < 2 ^ 64 :=
            L0.fits (trIdx j hjLo hjHi)
          rw [← hjEq]
          exact ⟨hGe3, by omega⟩)
    · have hNm0 : nm.toNat = 0 := by
        have hLe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNmPos)
        change nm.toNat ≤ 0 at hLe
        omega
      simp only [trails, hNm0, List.range'_zero, List.map_nil]
      exact .nil _
  obtain ⟨buf, uCpi, wire, call, _, hOp, hAmt, hDPNW⟩ :=
    wd_cpi_stage_full (by have := hPrepSt.1
                          omega) (Nat.le_trans hPrepSt.2 hHi) hWindows hNmLe hTrLen hTrPath hTrRun
  have hKeyEq (k : Fin 11) (hk : 3 ≤ k.val) :
      readPubkey staged (AccountView.keyPtr (b.slotPtr k.val)) = b.key k := by
    have hGe : (b.slotPtr 3).toNat ≤ (b.slotPtr k.val).toNat :=
      accPtr_le_of_le b.validInput hk (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                          exact Nat.lt_of_lt_of_le k.isLt b.hLen)
    have hF : (b.slotPtr k.val).toNat + 88 + L0.origLen (idx0 k) + 10240 < 2 ^ 64 := L0.fits (idx0 k)
    have hK8 : (AccountView.keyPtr (b.slotPtr k.val)).toNat = (b.slotPtr k.val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (by change (b.slotPtr k.val).toNat + 8 < 2 ^ 64
                                     omega)
    exact (readPubkey_eq_of_memEqRange (by omega) (fun x hx => hStSuf x (by
      unfold inSpan at hx
      rw [hK8] at hx
      omega))).trans (b.slot_info (hNd k)).2.2.2.1
  have hBaseEq : wdBaseViews staged accs =
      [b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 3, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9] := by
    simp only [wdBaseViews, List.map_cons, List.map_nil, hPtrsE]
  have hBaseMap : ∀ v ∈ wdBaseViews staged accs, ∃ i, v = L.slotPtr i ∧ i.val.val.val < 11 := by
    rw [hBaseEq]
    intro v hv
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hv :
        v = b.slotPtr 4 ∨ v = b.slotPtr 5 ∨ v = b.slotPtr 6 ∨ v = b.slotPtr 3 ∨
        v = b.slotPtr 7 ∨ v = b.slotPtr 8 ∨ v = b.slotPtr 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨idx 4 ⟨by decide, by decide⟩, rfl, (4 : Fin 11).isLt⟩
    · exact ⟨idx 5 ⟨by decide, by decide⟩, rfl, (5 : Fin 11).isLt⟩
    · exact ⟨idx 6 ⟨by decide, by decide⟩, rfl, (6 : Fin 11).isLt⟩
    · exact ⟨idx 3 ⟨by decide, by decide⟩, rfl, (3 : Fin 11).isLt⟩
    · exact ⟨idx 7 ⟨by decide, by decide⟩, rfl, (7 : Fin 11).isLt⟩
    · exact ⟨idx 8 ⟨by decide, by decide⟩, rfl, (8 : Fin 11).isLt⟩
    · exact ⟨idx 9 ⟨by decide, by decide⟩, rfl, (9 : Fin 11).isLt⟩
  have hAllMap : ∀ v ∈ wdBaseViews staged accs ++ trails, ∃ i, v = L.slotPtr i := fun v hv => by
    rcases List.mem_append.mp hv with hb | ht
    · obtain ⟨i, hi, _⟩ := hBaseMap v hb
      exact ⟨i, hi⟩
    · exact hTrMap v ht
  have hSlotNe (i j : Fin 11) (hij : i ≠ j) : b.slotPtr i.val ≠ b.slotPtr j.val := fun heq =>
    hij (Fin.ext (congrArg (fun z => z.val.val) (slotPtr_inj (L := L0) (i := idx0 i) (j := idx0 j) heq)))
  have hBaseNd : (wdBaseViews staged accs).Nodup := by
    have hMap : wdBaseViews staged accs = ([4, 5, 6, 3, 7, 8, 9] : List (Fin 11)).map (fun k => b.slotPtr k.val) := by
      simp only [hBaseEq, List.map_cons, List.map_nil]
      rfl
    rw [hMap]
    exact nodup_map_inj (by decide) (fun i _ j _ hEq =>
      Classical.byContradiction (fun hNe => hSlotNe i j hNe hEq))
  have hTrNd : trails.Nodup := nodup_map_inj List.nodup_range' (fun x hx y hy hEq => by
    obtain ⟨hxLo, hxHi⟩ := range11_mem hx
    obtain ⟨hyLo, hyHi⟩ := range11_mem hy
    exact congrArg (fun z => z.val.val)
      (slotPtr_inj (L := L0) (i := trIdx x hxLo hxHi) (j := trIdx y hyLo hyHi) hEq))
  have hAllNd : (wdBaseViews staged accs ++ trails).Nodup :=
    List.nodup_append.mpr ⟨hBaseNd, hTrNd, fun v hvb w hwt heq => by
      subst heq
      obtain ⟨i, hi, hlt⟩ := hBaseMap v hvb
      obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp hwt
      obtain ⟨hjLo, hjHi⟩ := range11_mem hjR
      have hEqIJ := congrArg (fun z => z.val.val)
        (slotPtr_inj (L := L0) (i := i.val) (j := trIdx j hjLo hjHi) (hi.symm.trans hjEq.symm))
      change i.val.val.val = j at hEqIJ
      omega⟩
  have hLens : ∀ i, (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i :=
    wd_restricted_lens (hCpi := hCpi) b hHdr0 hStAbove hStSuf
  have hRes := authentic_cpi_of_wire (L := L) (isWithdraw := true) (amt := payout)
    (iPfl := idx 5 ⟨by decide, by decide⟩) (hStCpi.trans hU2Cpi) wire call (Nat.le_trans hPrepSt.2 hHi)
    ⟨hBE.2.2.2.2.2.2.2.2.2.2 ▸ L0.above (idx0 10),
      by have hF10 : (b.slotPtr 10).toNat + 88 + L0.origLen (idx0 10) + 10240 < 2 ^ 64 := L0.fits (idx0 10)
         rw [hBE.2.2.2.2.2.2.2.2.2.2]
         omega⟩
    (by rw [hBE.2.2.2.2.2.2.2.2.2.2]
        exact (hKeyEq 10 (by decide)).trans hKey10) rfl hDPNW hOp hAmt
    ⟨b.slotPtr 4, 1, 0, 1, 0, _, _,
      by simp only [wdBaseEntries, hPtrsE, List.cons_append, List.nil_append]
         rfl,
      by simp only [hBaseEq, List.cons_append, List.nil_append]
         rfl,
      by have h4 : readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 := hKeyEq 4 (by decide)
         have h5 : readPubkey staged (AccountView.keyPtr (b.slotPtr 5)) = b.key 5 := hKeyEq 5 (by decide)
         change readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) ≠
           readPubkey staged (AccountView.keyPtr (b.slotPtr 5))
         rw [h4, h5]
         exact b.key_ne (by decide) (hNd 4) (hNd 5)⟩
    hAllMap hAllNd hLens
  have h0Out : L.slotPtr (idx 0 ⟨by decide, by decide⟩) ∉ wdBaseViews staged accs ++ trails := fun hMem => by
    rcases List.mem_append.mp hMem with hb | ht
    · have hMap : wdBaseViews staged accs = ([4, 5, 6, 3, 7, 8, 9] : List (Fin 11)).map (fun k => b.slotPtr k.val) := by
        simp only [hBaseEq, List.map_cons, List.map_nil]
        rfl
      rw [hMap] at hb
      obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hb
      exact hSlotNe 0 k (by intro h0
                            subst h0
                            exact absurd hk (by decide)) hEq.symm
    · obtain ⟨j, hjR, hjEq⟩ := List.mem_map.mp ht
      obtain ⟨hjLo, hjHi⟩ := range11_mem hjR
      have hEq0J := congrArg (fun z => z.val.val)
        (slotPtr_inj (L := L0) (i := idx0 0) (j := trIdx j hjLo hjHi) hjEq.symm)
      change 0 = j at hEq0J
      omega
  have hF5 : (b.slotPtr 5).toNat + 88 + L0.origLen (idx0 5) + 10240 < 2 ^ 64 := L0.fits (idx0 5)
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat :=
    accPtr_le_of_le b.validInput (by decide) (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                                 exact Nat.lt_of_lt_of_le (by decide) b.hLen)
  have hCapSt : staged.readU64 (b.dataPtr 5 + PflOff.capital) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) := by
    have hCapB : PflOff.capital.toNat + 8 ≤ 10240 := by decide
    have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := PflOff.capital) (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hAdd] at hx
      exact hStSuf x (by omega))
  have hLockPost : post.readU64 (b.dataPtr 5 + PflOff.totalLockedMm) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm) := by
    have hLkB : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.size.toNat := by decide
    have hSzB : PflOff.size.toNat ≤ 10240 := by decide
    have hDisj : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.capital.toNat ∨
        PflOff.capital.toNat + 8 ≤ PflOff.totalLockedMm.toNat := by decide
    have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := PflOff.totalLockedMm) (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hAdd] at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      let k := x.toNat - (b.dataPtr 5).toNat
      have hxEq : x = b.dataPtr 5 + UInt64.ofNat k :=
        UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega)]
                                omega)
      exact (hxEq ▸ hRes.2.2.2.1 k (by omega) (by omega)).trans (hStSuf x (by omega)))
  have hD5 : L.dataPtr (idx 5 ⟨by decide, by decide⟩) = b.dataPtr 5 := rfl
  have hCapRes := hRes.2.2.1
  simp only [↓reduceIte, hD5, hCapSt] at hCapRes
  have hPflLen : post.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size := by
    have hAddr : L.lamportsPtr (idx 5 ⟨by decide, by decide⟩) + 8 =
        b.slotPtr 5 + ABI.accDataLenOffset := by
      unfold OriginalSlotLayout.lamportsPtr
      rw [u64_add_assoc]
      rfl
    rw [← hAddr]
    exact hRes.2.2.2.2.2.1
  have hOrig0 : L0.origLen (idx0 0) = (b.acct 0).data.size :=
    slot_origLen_eq_acct_size b 0 (hNd 0)
  exact ⟨hCapRes.1, hCapRes.2, hLockPost, hPflLen, hRes.2.2.2.2.1, fun x hLo hHi0 =>
    (hRes.2.2.2.2.2.2 (idx 0 ⟨by decide, by decide⟩) h0Out x hLo (by
      change x.toNat < (b.slotPtr 0).toNat + 88 + L0.origLen (idx0 0) + 10240
      rw [hOrig0]
      exact hHi0)).trans (hStAbove x (Nat.le_trans (L0.above (idx0 0)) hLo)),
    by change pvRequireExitGate (AccountView.dataPtr (b.slotPtr 5)) payout post = .ok () post
       rw [← hBE.2.2.2.2.2.1]
       exact hGate⟩

#print axioms withdraw_authentic_cpi_pos_effects

end Percolator.Verify.TypedVaultLpWdAuthCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdAuthCpi."
