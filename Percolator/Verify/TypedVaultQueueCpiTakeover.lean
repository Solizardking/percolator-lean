import Percolator.Verify.TypedVaultQueueCpiTakeoverCert
import Percolator.Verify.TypedVaultQueueCpiDepFrame
import LeanSVM.Verify.Hygiene

/-!
Authentic-CPI theorem for compiled `PercolatorVault.dispatch` Op 4 (`VaultTakeoverLiquidate`)
under `executeChainTxnWithLinkedCpi` (`calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch
defaultCpiHandler`, arbitrary `linked`): writable `vaultPfl`, internal Core Op 12 CPI (reading
quantity at offset 2), optional Op 6 keeper-fee sweep, ZERO assumed post-state frames.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeover

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultLpDelta Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiDepKeys Percolator.Verify.TypedVaultQueueCpiTakeoverGeomHelpers
open Percolator.Verify.TypedVaultQueueCpiTakeoverGeom
open Percolator.Verify.TypedVaultQueueCpiTakeoverPre Percolator.Verify.TypedVaultQueueCpiTakeoverReadback
open Percolator.Verify.TypedVaultQueueCpiTakeoverMid Percolator.Verify.TypedVaultQueueCpiTakeoverTrail
open Percolator.Verify.TypedVaultQueueCpiTakeoverCert

/-- Compiled `PercolatorVault.dispatch` Op 4 (`VaultTakeoverLiquidate`) under `AuthenticCpi`
preserves `VaultLiveBound cfg`, preserves any read-only receipt `rKey`, keeps `c'.slot = c.slot`,
preserves `vaultTotalShares c cfg.vaultKey`, and either reverts (`c' = c`) or produces both
`AuthenticTakeoverKeeperDelta` and `VaultTakeoverGateCert` on the committed LP portfolio. -/
theorem vault_takeover_dispatch_authentic {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {linked : List (List UInt8)} {rKey : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false)
    (hLive : VaultLiveBound cfg c) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let c' := executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch
      metas sg ix hCpi linked
    VaultLiveBound cfg c' ∧ c'.accts rKey = c.accts rKey ∧ c'.slot = c.slot ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey ∧
    (c'.accts cfg.lpPflKey = c.accts cfg.lpPflKey ∨
      ∃ prePfl postPfl, c.accts cfg.lpPflKey = some prePfl ∧
        c'.accts cfg.lpPflKey = some postPfl ∧
        AuthenticTakeoverKeeperDelta cfg c c' prePfl postPfl ∧
        TypedVaultQueueCpiTakeoverGate.VaultTakeoverFeeGateCert postPfl) := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  have hRO := executeChainTxnWithLinkedCpi_readOnly_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked (rKey := rKey) (fun m hm hWr hEq =>
      Bool.false_ne_true ((hRecRO m hm hEq).symm.trans hWr))
  have hSlot := executeChainTxnWithLinkedCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked
  unfold executeChainTxnWithLinkedCpi at hRO hSlot ⊢
  dsimp only at hRO hSlot ⊢
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) with
  | err _ _ => exact ⟨hLive, rfl, rfl, rfl, Or.inl rfl⟩
  | ok _ post =>
    simp only [hRun] at hRO hSlot
    let pre := serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked
    have hHand := takeover_dispatch_to_handler bounds hIx hOp hRun
    have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
    have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
      bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
      handler0, _, _, liquidate, feeRun, sweep, finish⟩ :=
      takeover_handler_commit_phases (by change 256 ≤ pre.stackSp.toNat
                                         omega) (Nat.le_of_eq initSp) hHand
    obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle_linked bounds entry
    change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11, b.slotPtr 12] at fixed
    simp only [List.cons.injEq, and_true] at fixed
    obtain ⟨vEq, _, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq,
      percEq, feedEq⟩ := fixed
    have hK0 : b.key 0 = cfg.vaultKey := by
      have hH : metas.head? = some (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) := by
        cases metas with
        | nil => have := b.hLen
                 simp at this
        | cons m ms => rfl
      exact hVaultMeta _ hH
    have hSz0 : (b.acct 0).data.size = PvOff.size.toNat := by
      obtain ⟨va, hva, _, hsz, _⟩ := hLive.1.1
      change (c.acctOrEmpty (b.key 0)).data.size = PvOff.size.toNat
      rw [hK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
      exact hsz
    have hPinned := takeover_handler_pinned_keys entry hHand
    have hK11 : b.key 11 = cfg.w.progId :=
      takeover_key_from_slot0 b nd 11 PvOff.percProg (by decide) hK0 hSz0 hLive.2.2.1 (by
        change readPubkey pre (AccountView.keyPtr (b.slotPtr 11)) =
          readPubkey pre (AccountView.dataPtr (b.slotPtr 0) + PvOff.percProg)
        simpa only [percEq, vEq] using hPinned.1)
    have hK9 : b.key 9 = cfg.lpPflKey :=
      takeover_key_from_slot0 b nd 9 PvOff.vaultPortfolio (by decide) hK0 hSz0 hLive.2.2.2 (by
        change readPubkey pre (AccountView.keyPtr (b.slotPtr 9)) =
          readPubkey pre (AccountView.dataPtr (b.slotPtr 0) + PvOff.vaultPortfolio)
        simpa only [pflEq, vEq] using hPinned.2)
    let L := originalSlotLayoutOfValid b.validInput
    let idx (j : Fin 13) : OriginalSlotIndex b.specs :=
      ⟨⟨j.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                  exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
    have hWin (j : Fin 13) : AccWindow (b.slotPtr j.val) := by
      have hF : (b.slotPtr j.val).toNat + 88 + L.origLen (idx j) + 10240 < 2 ^ 64 := L.fits (idx j)
      exact ⟨L.above (idx j), by omega⟩
    have low0 : pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat := prefixStack.1
    have high0 : s0.stackSp.toNat ≤ pre.stackSp.toNat := prefixStack.2
    have room0 : 1929 ≤ s0.stackSp.toNat := by omega
    have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have hBaseEq : tkBaseViews s0 accs =
        [b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
          b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
      unfold tkBaseViews
      simp only [pointers, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq]
    have hBaseSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
        ∃ i, s0.readU64 (accs + k) = L.slotPtr i := by
      intro k hk
      have hMem : s0.readU64 (accs + k) ∈ tkBaseViews s0 accs := List.mem_map.mpr ⟨k, hk, rfl⟩
      rw [hBaseEq] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with h | h | h | h | h | h | h | h | h
      · exact ⟨idx 2, h⟩
      · exact ⟨idx 3, h⟩
      · exact ⟨idx 4, h⟩
      · exact ⟨idx 5, h⟩
      · exact ⟨idx 6, h⟩
      · exact ⟨idx 7, h⟩
      · exact ⟨idx 8, h⟩
      · exact ⟨idx 9, h⟩
      · exact ⟨idx 10, h⟩
    have hBaseWin : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s0.readU64 (accs + k)) := by
      intro k hk
      obtain ⟨i, hi⟩ := hBaseSlots k hk
      rw [hi]
      have := L.fits i
      exact ⟨L.above i, by omega⟩
    have countNat : count.toNat = metas.length - 13 := by
      rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
      simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
    have countFit : 13 + count.toNat ≤ (txAccSpecs c metas sg).length := by
      rw [countNat, txAccSpecs_length]
      have := b.hLen
      omega
    have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := cfg.vaultProgId) bounds
    have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 13 := by
      intro pos
      rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
      · have h12 : 12 < (txAccSpecs c metas sg).length := by omega
        have hCur := takeover_cursor_stack prep (hWin 12) (hVL.nextCursor_at h12)
        rw [feedEq] at cursor
        exact (SvmStep.ok.inj (cursor.symm.trans hCur)).1
      · exact False.elim (zero pos)
    have checked := takeover_liquidate_trail_checked hVL prep 13 countFit trailEq room0 hi0 hBaseWin liquidate
    let full := mkCanonBundle (progId := cfg.vaultProgId) bounds (Nat.le_refl metas.length)
    have trailNd (j : Fin metas.length) (lo : 13 ≤ j.val) (hi : j.val < 13 + count.toNat) : full.nonDup j = true := by
      simp only [full, mkCanonBundle, Bool.not_eq_true']
      exact checked.2 j.val lo hi
    let trails := (List.range' 13 count.toNat).map full.slotPtr
    have trailLen : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
    have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
      have hLt : 13 + 1 * k < b.specs.length := by
        change 13 + 1 * k < (txAccSpecs c metas sg).length
        omega
      exact ⟨⟨⟨13 + 1 * k, hLt⟩, checked.2 (13 + 1 * k) (by omega) (by omega)⟩, rfl⟩
    have path : TakeoverTrailPath s0 trail trails := by
      by_cases pos : 0 < count
      · rw [trailEq pos]
        have hP := takeover_bundle_trail_path full hCpi 13 count.toNat
          (by simpa only [txAccSpecs_length] using countFit) trailNd
        exact takeover_trail_path_stack prep
          (takeover_trail_path_stack (s := serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) (t := pre)
            (fun _ _ => rfl) hP)
      · have zero : count.toNat = 0 := by
          have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp pos)
          change count.toNat ≤ 0 at le
          omega
        simp only [trails, zero, List.range'_zero, List.map_nil]
        exact .nil _
    have hPreEq (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s0.mem x = b.sPre.mem x :=
      mem_above_of_memStackOr prep x hx
    have hMapAll : ∀ a ∈ tkBaseViews s0 accs ++ trails, ∃ i, a = L.slotPtr i := by
      intro a ha
      rcases List.mem_append.mp ha with hb | ht
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
        exact hBaseSlots k hk
      · exact trailSlots a ht
    obtain ⟨hNdAll, hNot0⟩ := takeover_trail_nodup_and_not0 b nd countFit checked.2 hBaseEq trails rfl
    obtain ⟨hLens0, hDistinctKeys⟩ := takeover_init_lens_and_keys b hPreEq
    have hPflLen : L.origLen (idx 9) = PflOff.size.toNat := by
      obtain ⟨ap, hap, _, hsz, _⟩ := hLive.1.2.1
      exact (TypedVaultQueueCpiDepFrame.slot_origLen_eq_acct_size b 9 (nd 9)).trans (by
        change (c.acctOrEmpty (b.key 9)).data.size = PflOff.size.toNat
        rw [hK9, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
        exact hsz)
    have hPflOwn0 : readPubkey s0 (L.ownerPtr (idx 9)) = cfg.w.progId := by
      obtain ⟨ap, hap, hOwnP, _, _⟩ := hLive.1.2.1
      have hF9 := L.fits (idx 9)
      have hO9 := L.ownerPtr_toNat (idx 9)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPreEq x (by unfold inSpan at hx
                     have := L.above (idx 9)
                     omega)).trans (((b.slot_info (nd 9)).2.2.2.2.1).trans (by
        change (c.acctOrEmpty (b.key 9)).owner = cfg.w.progId
        rw [hK9, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
        exact hOwnP))
    have hProg0 : readPubkey s0 (AccountView.keyPtr (b.slotPtr 11)) = cfg.w.progId := by
      have hF11 := L.fits (idx 11)
      have hLt11 : (L.slotPtr (idx 11)).toNat + 8 < 2 ^ 64 := by omega
      have hKP : (AccountView.keyPtr (b.slotPtr 11)).toNat = (L.slotPtr (idx 11)).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) hLt11
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPreEq x (by unfold inSpan at hx
                     have := L.above (idx 11)
                     omega)).trans (((b.slot_info (nd 11)).2.2.2.1).trans hK11)
    have hPfl56 : s0.readU64 (accs + 56) = L.slotPtr (idx 9) := by
      have hB := hBaseEq
      simp only [tkBaseViews, List.map_cons, List.map_nil, List.cons.injEq] at hB
      exact hB.2.2.2.2.2.2.2.1
    have hWin11 : STACK_MEM_HI.toNat ≤ (b.slotPtr 11).toNat ∧ (b.slotPtr 11).toNat + 88 < 2 ^ 64 := by
      have hF11 : (b.slotPtr 11).toNat + 88 + L.origLen (idx 11) + 10240 < 2 ^ 64 := L.fits (idx 11)
      exact ⟨L.above (idx 11), by omega⟩
    obtain ⟨hLiq0, hLiqOwn, hLiqLen, hLiqMag, hLiqDex, hLiqOwner, hLiqCtx, hLiqCert, hLiqLens,
      hLiqKeys, hLiqStack, hLiqCpi, _⟩ := takeover_liq_cpi_authentic (L := L) (i0 := idx 0) (i9 := idx 9)
      handler0 room0 hi0 (percEq ▸ hWin11) (percEq ▸ hProg0) hPfl56 hPflOwn0 hPflLen hDistinctKeys
      hMapAll hNdAll hNot0 hLens0 checked.1 trailLen path liquidate
    have low1 := hLiqStack.1
    have high1 := hLiqStack.2
    obtain ⟨hS30, hS3Own, hS3Len, hS3Mag, hS3Dex, hS3Owner, hS3Ctx, hS3Cap, hS3Lock⟩ :=
      takeover_sweep_phase b nd (by omega) (by omega) (hLiqCpi.trans handler0) hProg0 hDistinctKeys hLens0
        hLiq0 hLiqOwn hLiqLen hLiqMag hLiqDex hLiqOwner hLiqCtx hLiqLens hLiqKeys
        (by change pvCheckTakeoverFee (b.slotPtr 5) (AccountView.dataPtr (b.slotPtr 4)) _ _ _ _ s1 = _
            rw [← feeEq, ← victimEq]
            exact feeRun)
        (by rw [← dexEq, ← pflEq, ← authEq, ← feeEq, ← mintEq, ← dvEq, ← tokenEq, ← percEq]
            exact sweep)
    have hV0Sz : L.origLen (idx 0) = PvOff.size.toNat :=
      (TypedVaultQueueCpiDepFrame.slot_origLen_eq_acct_size b 0 (nd 0)).trans hSz0
    have hF0 := L.fits (idx 0)
    have hD0 := L.dataPtr_toNat (idx 0)
    have hFinish := takeover_finish_preserves (by
      rw [vEq]
      change (L.dataPtr (idx 0)).toNat + PvOff.size.toNat < 2 ^ 64
      omega) finish
    have hF9 := L.fits (idx 9)
    have hD9 := L.dataPtr_toNat (idx 9)
    have hAb9 := L.above (idx 9)
    have hAb0 : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat := L.above (idx 0)
    have hDisj09 := L.disjoint (idx 0) (idx 9) (by
      intro h
      have hZ := congrArg (fun z => z.val.val) h
      change 0 = 9 at hZ
      omega)
    have hFin9 (x : Ptr) (hx : inSpanNat (L.slotPtr (idx 9)) (88 + L.origLen (idx 9)) x) : post.mem x = s3.mem x := by
      have hO1 : PvOff.totalTakeoverCount.toNat = 288 := rfl
      have hO2 : PvOff.totalTakeoverFees.toNat = 280 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h1 : (AccountView.dataPtr v + PvOff.totalTakeoverCount).toNat = (L.slotPtr (idx 0)).toNat + 88 + 288 := by
        rw [vEq]
        change (L.dataPtr (idx 0) + PvOff.totalTakeoverCount).toNat = _
        rw [u64_add_toNat_noWrap (by omega), hD0, hO1]
      have h2 : (AccountView.dataPtr v + PvOff.totalTakeoverFees).toNat = (L.slotPtr (idx 0)).toNat + 88 + 280 := by
        rw [vEq]
        change (L.dataPtr (idx 0) + PvOff.totalTakeoverFees).toNat = _
        rw [u64_add_toNat_noWrap (by omega), hD0, hO2]
      exact hFinish x (fun h => by unfold inSpan at h
                                   unfold inSpanNat at hx
                                   omega) (fun h => by unfold inSpan at h
                                                       unfold inSpanNat at hx
                                                       omega)
    obtain ⟨hLive0', hPin', hTotEq⟩ := vault_slot0_takeover_readback b (by decide) (nd 0) hK0 hLive.1.1 hLive.2.2
      (fun x hx h1 h2 => (hFinish x (vEq ▸ h1) (vEq ▸ h2)).trans
        ((hS30 x (hV0Sz ▸ hx)).trans (hPreEq x (by unfold inSpanNat at hx
                                                   omega))))
    obtain ⟨hPfl', hOpen'⟩ := takeover_finish_pfl_readback b nd hK9 hLive.2.1 hPflLen hPreEq
      (fun x hx => hFin9 x (hPflLen.symm ▸ hx)) hS3Own hS3Len hS3Mag hS3Dex hS3Owner
    have hEcon := takeover_assemble_econ_cert b nd hK9 hLive entry pflEq hHand
      (TypedVaultQueueCpiTakeoverGate.tail_im_cap finish) hPflLen hPreEq
      (fun x hx => hFin9 x (hPflLen.symm ▸ hx)) hS3Own hS3Len hS3Ctx hS3Cap hS3Lock
      (hLiqCert.imp (fun h x hx => h x (hPflLen.symm ▸ hx)) id) hOpen' hTotEq
    exact ⟨⟨⟨hLive0', hPfl', hTotEq ▸ hLive.1.2.2⟩, hOpen', hPin'⟩, hRO, hSlot, hTotEq, hEcon⟩

end Percolator.Verify.TypedVaultQueueCpiTakeover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeover."
