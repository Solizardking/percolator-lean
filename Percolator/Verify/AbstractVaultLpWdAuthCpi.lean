import Percolator.Verify.AbstractVaultLpWdAuthAux
import Percolator.Verify.AbstractSameSlotPoolVaultWdCpi
import LeanSVM.Verify.Hygiene

/-!
Authentic linked-CPI Core Op 7 (`WithdrawCollateral`) postcondition for `hwCpi` with `payout > 0`
and `0 ≤ nm ≤ 8` trailing markets under `calleeLinkedProgramCpiHandler percProgId Core.dispatch
defaultCpiHandler` (Issue #150, Astra 6.3 P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWdAuthCpi

open LeanSVM LeanSVM.Verify Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit Percolator.Verify.AbstractVaultQueueNiWithdrawAux
open Percolator.Verify.AbstractVaultQueueCpiTransfer Percolator.Verify.AbstractVaultQueueCpiWdStage
open Percolator.Verify.AbstractVaultQueueCpiDepFrame Percolator.Verify.AbstractVaultLpWdAuthAux
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolVaultWdCpi

/-- Authentic linked-CPI effects of positive-payout `hwCpi` under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`:
exact capital debit on slot 5, preserved `totalLockedMm` and `dataLen = PflOff.size`,
untouched slot 0, and compiled `pvRequireExitGate` on `post`. -/
theorem withdraw_authentic_cpi_pos_effects {vaultProgId percProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 post : SvmState}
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
    (hCpiRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post) :
    payout.toNat ≤ (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat ∧
    post.readU64 (b.dataPtr 5 + PflOff.capital) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) - payout ∧
    (∀ off : Nat, off < PflOff.size.toNat →
      (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      post.mem (b.dataPtr 5 + UInt64.ofNat off) = b.sPre.mem (b.dataPtr 5 + UInt64.ofNat off)) ∧
    post.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size ∧
    readPubkey post (b.slotPtr 5 + ABI.accOwnerOffset) = percProgId ∧
    (∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 → post.mem x = uB2.mem x) ∧
    pvRequireExitGate (b.dataPtr 5) payout post = .ok () post := by
  let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
  let L0 := txSlotLayout c metas sg ix vaultProgId hCpi b.hB
  let L := restrictLayout L0 (fun i => i.val.val ≠ 1 ∧ i.val.val ≠ 2)
  have hSL : b.specs.length = metas.length := by rw [TxSlotBundle.specs, txAccSpecs_length]
  let sl (j : Nat) (hj : j < 11 + nm.toNat) : OriginalSlotIndex b.specs :=
    ⟨⟨j, hSL ▸ Nat.lt_of_lt_of_le hj hFit⟩, if h11 : j < 11 then b.hNonDup ⟨j, h11⟩ (hNd _)
      else hTrailNd ⟨j, Nat.lt_of_lt_of_le hj hFit⟩ (Nat.le_of_not_lt h11) hj⟩
  let idxs : List Nat := [4, 5, 6, 3, 7, 8, 9] ++ List.range' 11 nm.toNat
  have hIdx : ∀ j ∈ idxs, 3 ≤ j ∧ j < 11 + nm.toNat := fun j hj => by
    simp only [idxs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hj
    omega
  let rs (j : Nat) (hj : j ∈ idxs) : { i : OriginalSlotIndex b.specs // i.val.val ≠ 1 ∧ i.val.val ≠ 2 } :=
    ⟨sl j (hIdx j hj).2, show j ≠ 1 ∧ j ≠ 2 from by
      have := (hIdx j hj).1
      omega⟩
  have hWin (j : Nat) (hj : j < 11 + nm.toNat) :
      STACK_MEM_HI.toNat ≤ (b.slotPtr j).toNat ∧ (b.slotPtr j).toNat + 88 < 2 ^ 64 :=
    ⟨L0.above (sl j hj), by have hF : (b.slotPtr j).toNat + 88 + L0.origLen (sl j hj) + 10240 < 2 ^ 64 :=
                              L0.fits (sl j hj)
                            omega⟩
  have hGe3 (j : Nat) (h3 : 3 ≤ j) (hj : j < 11 + nm.toNat) : (b.slotPtr 3).toNat ≤ (b.slotPtr j).toNat :=
    accPtr_le_of_le b.validInput h3 (by omega)
  simp only [List.cons.injEq, and_true] at hBind
  have hPerc : a.percProg = b.slotPtr 10 := hBind.2.2.2.2.2.2.2.2.2.2
  obtain ⟨accs, bump, staged, hPrepFr, hPrepSt, hPtrs, hTrRun, hStCpi, _⟩ :=
    withdraw_pos_payout_execution hPos (by omega) hHi hCpiRun
  have hStAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → staged.mem x = uB2.mem x := fun x hx =>
    hPrepFr x (fun h => h.elim (fun hs => by omega) id)
  have hFrSt : MemStackOr b.sPre staged (BelowSlot3 b) := hFr.trans_same (hPrepFr.weaken (fun _ h => h.elim))
  have hStSuf (x : Ptr) := belowSlot3_mem_ge b hNd hFrSt (x := x)
  let full := mkCanonBundle (progId := vaultProgId) b.hB (Nat.le_refl metas.length)
  have hFullNd (j : Fin metas.length) (hLo : 11 ≤ j.val) (hHiJ : j.val < 11 + nm.toNat) :
      full.nonDup j = true := by
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact hTrailNd j hLo hHiJ
  let trails := (List.range' 11 nm.toNat).map b.slotPtr
  have hBaseEq : wdBaseViews staged accs =
      [b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 3, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9] :=
    hPtrs.trans (by simp only [hBind])
  have h04 : staged.readU64 (accs + 0) = b.slotPtr 4 := (List.cons.inj hBaseEq).1
  have h85 : staged.readU64 (accs + 8) = b.slotPtr 5 := (List.cons.inj (List.cons.inj hBaseEq).2).1
  have hViews : wdBaseViews staged accs ++ trails = idxs.map b.slotPtr := by
    rw [hBaseEq]
    rfl
  have hTrPath : TakeoverTrailPath staged mk trails := by
    by_cases hNmPos : 0 < nm
    · rw [hTrailMk hNmPos]
      exact trailPath_of_suffix (takeover_bundle_trail_path full hCpi 11 nm.toNat hFit hFullNd)
        (fun x hx => (hStSuf x hx).trans (by
          simp only [TxSlotBundle.sPreCpi, TxSlotBundle.sPre, serializeTxWithCpi_mem]))
        (fun v hv => by
          obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hv
          have hj := List.mem_range'_1.mp hjR
          exact ⟨hGe3 j (by omega) hj.2, (hWin j hj.2).2⟩)
    · have hNm0 : nm.toNat = 0 := Nat.eq_zero_of_not_pos (fun h => hNmPos (UInt64.lt_iff_toNat_lt.mpr h))
      simp only [trails, hNm0, List.range'_zero, List.map_nil]
      exact .nil _
  obtain ⟨buf, uCpi, wire, call, _, hOp, hAmt, hDPNW⟩ :=
    wd_cpi_stage_full (by have := hPrepSt.1
                          omega) (Nat.le_trans hPrepSt.2 hHi) (fun k hk => by
        obtain ⟨j, hjM, hEq⟩ := List.mem_map.mp
          (hViews ▸ List.mem_append_left trails (List.mem_map_of_mem hk) :
            staged.readU64 (accs + k) ∈ idxs.map b.slotPtr)
        have hW := hWin j (hIdx j hjM).2
        exact hEq ▸ ⟨hW.1, Nat.le_of_lt hW.2⟩) hNmLe
      (by simp only [trails, List.length_map, List.length_range']) hTrPath hTrRun
  have hKeyEq (k : Fin 11) (hk : 3 ≤ k.val) :
      readPubkey staged (AccountView.keyPtr (b.slotPtr k.val)) = b.key k := by
    have hGe := hGe3 k.val hk (by omega)
    have hF := (hWin k.val (by omega)).2
    have hK8 : (AccountView.keyPtr (b.slotPtr k.val)).toNat = (b.slotPtr k.val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (by change (b.slotPtr k.val).toNat + 8 < 2 ^ 64
                                     omega)
    exact (readPubkey_eq_of_memEqRange (by omega) (fun x hx => hStSuf x (by
      unfold inSpan at hx
      rw [hK8] at hx
      omega))).trans (b.slot_info (hNd k)).2.2.2.1
  have hAllMap : ∀ v ∈ wdBaseViews staged accs ++ trails, ∃ i, v = L.slotPtr i := fun v hv => by
    rw [hViews] at hv
    obtain ⟨j, hjM, rfl⟩ := List.mem_map.mp hv
    exact ⟨rs j hjM, rfl⟩
  have hAllNd : (wdBaseViews staged accs ++ trails).Nodup := by
    rw [hViews]
    exact nodup_map_inj (List.nodup_append.mpr ⟨by decide, List.nodup_range', fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hx hy
        omega⟩)
      (fun x hx y hy hEq => congrArg (fun z => z.val.val)
        (slotPtr_inj (L := L0) (i := sl x (hIdx x hx).2) (j := sl y (hIdx y hy).2) hEq))
  have hLens : ∀ i, (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
    intro ⟨i, h1, h2⟩
    change (staged.readU64 (L0.lamportsPtr i + 8)).toNat = L0.origLen i
    have hFitI := L0.fits i
    have h72 := L0.lamportsPtr_toNat i
    have hL8 : (L0.lamportsPtr i + 8).toNat = (L0.slotPtr i).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by change (L0.lamportsPtr i).toNat + 8 < 2 ^ 64
                                   omega), h72]
      rfl
    refine (congrArg UInt64.toNat (readU64_eq_of_memEqRange (by omega) (fun x hx => ?_))).trans
      (wd_entry_lengths (hCpi := hCpi) hNd (fun _ _ => rfl) i)
    unfold inSpan at hx
    rw [hL8] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    by_cases hI3 : 3 ≤ i.val.val
    · have hOrd : (b.slotPtr 3).toNat ≤ (L0.slotPtr i).toNat := accPtr_le_of_le b.validInput hI3 i.val.isLt
      exact hStSuf x (by omega)
    · have hEq0 : L0.slotPtr i = b.slotPtr 0 := by
        change accPtr ACC_MEM_LO b.specs i.val.val = accPtr ACC_MEM_LO b.specs 0
        rw [show i.val.val = 0 from by omega]
      rw [hEq0] at hx
      have h92 : (92 : UInt64).toNat = 92 := rfl
      have hAb0 := (hWin 0 (by omega)).1
      exact (hStAbove x (by omega)).trans (hHdr0 x ⟨by omega, by omega⟩).symm
  have h5In : 5 ∈ idxs := List.mem_append_left _ (by decide)
  have hRes := authentic_cpi_of_wire (L := L) (isWithdraw := true) (amt := payout)
    (iPfl := rs 5 h5In) (hStCpi.trans hU2Cpi) wire call (Nat.le_trans hPrepSt.2 hHi)
    (hPerc ▸ hWin 10 (by omega))
    (by rw [hPerc]
        exact (hKeyEq 10 (by decide)).trans hKey10) rfl hDPNW hOp hAmt
    ⟨b.slotPtr 4, 1, 0, 1, 0, _, _,
      by simp only [wdBaseEntries, h04, h85, List.cons_append, List.nil_append]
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
  have hF5' : (b.slotPtr 5).toNat + 88 + L0.origLen (sl 5 (by omega)) + 10240 < 2 ^ 64 :=
    L0.fits (sl 5 (by omega))
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hGe35 := hGe3 5 (by decide) (by omega)
  have hCapSt : staged.readU64 (b.dataPtr 5 + PflOff.capital) =
      b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) := by
    have hCapB : PflOff.capital.toNat + 8 ≤ 10240 := by decide
    have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := PflOff.capital) (by omega)
    exact belowSlot3_readU64 b hNd hFrSt (by omega) (by omega)
  have hD5 : L.dataPtr (rs 5 h5In) = b.dataPtr 5 := rfl
  have hCapRes := hRes.2.2.1
  simp only [↓reduceIte, hD5, hCapSt] at hCapRes
  refine ⟨hCapRes.1, hCapRes.2, fun off hLt hOut => ?_, ?_, hRes.2.2.2.2.1, fun x hLo hHi0 => ?_, ?_⟩
  · have hSzB : PflOff.size.toNat ≤ 10240 := by decide
    have hAdd : (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact (hD5 ▸ hRes.2.2.2.1 off hLt hOut).trans (hStSuf _ (by omega))
  · have hAddr : L.lamportsPtr (rs 5 h5In) + 8 = b.slotPtr 5 + ABI.accDataLenOffset := by
      unfold OriginalSlotLayout.lamportsPtr
      rw [u64_add_assoc]
      rfl
    rw [← hAddr]
    exact hRes.2.2.2.2.2.1
  · have h0Out : L.slotPtr ⟨sl 0 (by omega), Nat.zero_ne_one, Nat.succ_ne_zero 1 ∘ Eq.symm⟩ ∉
        wdBaseViews staged accs ++ trails := by
      rw [hViews]
      intro hMem
      obtain ⟨j, hjM, hEq⟩ := List.mem_map.mp hMem
      have hJ0 : j = 0 := congrArg (fun z => z.val.val)
        (slotPtr_inj (L := L0) (i := sl j (hIdx j hjM).2) (j := sl 0 (by omega)) hEq)
      have := (hIdx j hjM).1
      omega
    exact (hRes.2.2.2.2.2.2 _ h0Out x hLo (by
      change x.toNat < (b.slotPtr 0).toNat + 88 + L0.origLen (sl 0 (by omega)) + 10240
      rw [show L0.origLen (sl 0 (by omega)) = (b.acct 0).data.size from slot_origLen_eq_acct_size b 0 (hNd 0)]
      exact hHi0)).trans (hStAbove x (Nat.le_trans (hWin 0 (by omega)).1 hLo))
  · unfold AbstractVaultWithdrawExists.hwCpi at hCpiRun
    simp only [hPos, ite_true] at hCpiRun
    iterate 10
      obtain ⟨_, _, _, hCpiRun⟩ := (bind_ok_iff ..).mp hCpiRun
    obtain rfl := vault_withdraw_exit_gate_state hCpiRun
    unfold AbstractVaultWithdrawExists.hwGate at hCpiRun
    rw [hBind.2.2.2.2.2.1] at hCpiRun
    exact hCpiRun

#print axioms withdraw_authentic_cpi_pos_effects

end Percolator.Verify.AbstractVaultLpWdAuthCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWdAuthCpi."
