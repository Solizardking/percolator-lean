import Percolator.Verify.TypedVaultLpVaultLink

/-!
Commit-level outer-Vault takeover linkage under `deferredCoreCpiHandler`, fixing Astra 6.3
Finding #3 (Issue #131).

Derives `VaultLiveAt`, unchanged `vaultTotalShares`, `lpPflKey` preservation (even when WRITABLE
in `pvMetas`!), and preservation of every account `k ≠ vaultKey` directly from compiled
`handleVaultTakeoverLiquidate`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpTakeoverFrame
open Percolator.Verify.TypedVaultLpVaultLink
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Compiled `handleVaultTakeoverLiquidate` under `deferredCoreCpiHandler` preserves `VaultLiveAt`,
`vaultTotalShares`, `lpPflKey` (even when WRITABLE in `pvMetas`!), every present account `k ≠ vaultKey`,
and ensures absent keys `k ≠ vaultKey` never acquire nonzero owner/data. -/
theorem pv_takeover_commit_frame {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true) (hKey0 : bPv.key 0 = vaultKey)
    (hw0 : WritableSlot bPv 0) (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv) :
    let cPv := commitTx c pvMetas pvSigners tPv
    VaultLiveAt vaultProgId vaultKey cPv ∧
    vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey ∧
    (∀ k a, c.accts k = some a → k ≠ vaultKey → cPv.accts k = c.accts k) ∧
    (∀ k a, c.accts k = none → k ≠ vaultKey → cPv.accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have hV := bPv.validInputWithCpi deferredCoreCpiHandler
  have hLen13 : 13 ≤ bPv.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using bPv.hLen
  have ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ := hLive
  have hAcct0 : bPv.acct 0 = va := by
    simp only [TxSlotBundle.acct, hKey0, acctOrEmpty_eq_of_lookup hva]
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have h304 : PvOff.size.toNat = 304 := rfl
  have hLo0 := (bPv.slot_info (hNd 0)).1
  have hHi0 := (bPv.slot_info (hNd 0)).2.1
  have hLo5 := (bPv.slot_info (hNd 5)).1
  have hHi5 := (bPv.slot_info (hNd 5)).2.1
  change ACC_MEM_LO.toNat ≤ (bPv.slotPtr 0).toNat at hLo0
  change (bPv.slotPtr 0).toNat + 88 + (bPv.acct 0).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi0
  change ACC_MEM_LO.toNat ≤ (bPv.slotPtr 5).toNat at hLo5
  change (bPv.slotPtr 5).toNat + 88 + (bPv.acct 5).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi5
  have hDP0 : (bPv.dataPtr 0).toNat = (bPv.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 0) (by omega)
  have hDP5 : (bPv.dataPtr 5).toNat = (bPv.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 5) (by omega)
  obtain ⟨vaultV, ⟨_, _, _, hP⟩, hFr0⟩ :=
    takeoverLiquidate_deferred_frame (by change 2200 ≤ STACK_MEM_HI.toNat
                                         decide) (Nat.le_refl _) rfl hRun (fun n v a d m vc f ix pg
      hp hc0 hc1 hc2 hc3 hc4 => by
      have hEq0 : v = bPv.slotPtr 0 :=
        congrArg (fun r => r.2.1) (SvmStep.ok.inj (hp.symm.trans hV.parseIxOnly_valid)).1
      have step (k : Nat) (hk : k < bPv.specs.length) {u w : AccountView} (hu : u = bPv.slotPtr k)
          (hc : AccountView.nextCursor u (bPv.sPreCpi deferredCoreCpiHandler) =
            .ok w (bPv.sPreCpi deferredCoreCpiHandler)) : w = bPv.slotPtr (k + 1) := by
        rw [hu] at hc
        change AccountView.nextCursor (accPtr ACC_MEM_LO bPv.specs k) _ = _ at hc
        rw [hV.nextCursor_at hk] at hc
        exact (SvmStep.ok.inj hc).1.symm
      have e5 := step 4 (by omega) (step 3 (by omega) (step 2 (by omega) (step 1 (by omega)
        (step 0 (by omega) hEq0 hc0) hc1) hc2) hc3) hc4
      rw [hEq0, e5]
      change SpanValid (bPv.dataPtr 0) PvOff.size ∧ SpanValid (bPv.dataPtr 5) 72
      exact ⟨⟨by omega, by rw [hAcct0, vSz, h304] at hHi0
                           change (bPv.dataPtr 0).toNat + 304 < 2 ^ 64
                           omega⟩,
             ⟨by omega, by change (bPv.dataPtr 5).toNat + 72 < 2 ^ 64
                           omega⟩⟩)
  have hV0Eq : vaultV = bPv.slotPtr 0 :=
    congrArg (fun r => r.2.1) (SvmStep.ok.inj (hP.symm.trans hV.parseIxOnly_valid)).1
  rw [hV0Eq] at hFr0
  have hFr : MemStackOr bPv.sPre tPv (inSpan (bPv.dataPtr 0 + PvOff.totalTakeoverFees) 16) := hFr0
  have hFeesAdd : (bPv.dataPtr 0 + PvOff.totalTakeoverFees).toNat = (bPv.slotPtr 0).toNat + 368 := by
    rw [u64_add_toNat_noWrap (by rw [hAcct0, vSz, h304] at hHi0
                                 change _ + 280 < 2 ^ 64
                                 omega), hDP0]
    rfl
  have hSlot0End : (bPv.slotPtr 0).toNat + 88 + (bPv.acct 0).data.size + 10240 ≤
      (bPv.slotPtr 1).toNat := by
    have hOrd : (bPv.slotPtr 0).toNat ≤ (bPv.slotPtr 1).toNat := by
      change (accPtr ACC_MEM_LO bPv.specs 0).toNat ≤ (accPtr ACC_MEM_LO bPv.specs 1).toNat
      rw [bPv.validInput.accPtr_toNat (by omega), bPv.validInput.accPtr_toNat (by omega)]
      have := accOffsetNat_mono (accs := bPv.specs) (by decide : 0 ≤ 1) (by omega)
      omega
    have hD := slotDisjoint (b := bPv) (i := 0) (j := 1) (by decide) (hNd 0) (hNd 1)
    unfold SlotDisjoint at hD
    dsimp only [Fin.val_zero, Fin.val_one] at hD
    omega
  have hOther : ∀ k a, c.accts k = some a → k ≠ vaultKey →
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := fun k a ha hNe =>
    commitTx_acct_unchanged_of_memStackOr bPv.hB ha hFr (fun j hj hKJ _ x hx hW => by
      have hGe1 : 1 ≤ j := by
        cases j with
        | zero => exact absurd (hKJ.symm.trans hKey0) hNe
        | succ _ => omega
      have h1Le : (bPv.slotPtr 1).toNat ≤
          (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat := by
        change (accPtr ACC_MEM_LO bPv.specs 1).toNat ≤ (accPtr ACC_MEM_LO bPv.specs j).toNat
        rw [bPv.validInput.accPtr_toNat (by omega),
          bPv.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                          exact Nat.le_of_lt hj)]
        have := accOffsetNat_mono (accs := bPv.specs) hGe1
          (by rw [TxSlotBundle.specs, txAccSpecs_length]
              exact Nat.le_of_lt hj)
        omega
      have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat + 40 < 2 ^ 64 := by
        have hB := bPv.hB.2.2
        have hOff := accOffsetNat_le_total (accs := txAccSpecs c pvMetas pvSigners) (k := j)
          (by rw [txAccSpecs_length]
              exact Nat.le_of_lt hj)
        change (accPtr ACC_MEM_LO bPv.specs j).toNat + 40 < 2 ^ 64
        rw [bPv.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                            exact Nat.le_of_lt hj)]
        change ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c pvMetas pvSigners) j + 40 < 2 ^ 64
        omega
      unfold inSpan at hW
      unfold inSpanNat at hx
      rw [hFeesAdd] at hW
      rw [u64_add_toNat_noWrap hHiJ] at hx
      rw [hAcct0, vSz, h304] at hSlot0End
      change _ + 368 ≤ x.toNat ∧ x.toNat < _ + 368 + 16 at hW
      omega)
  have hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 92 := fun x hx =>
    (hFr x (fun h => h.elim (by change (bPv.slotPtr 0).toNat ≤ _ ∧ _ < (bPv.slotPtr 0).toNat + 92 at hx
                                omega) (fun hW => by
      unfold inSpan at hW
      rw [hFeesAdd] at hW
      change _ + 368 ≤ _ ∧ _ at hW
      change (bPv.slotPtr 0).toNat ≤ _ ∧ _ < (bPv.slotPtr 0).toNat + 92 at hx
      omega))).symm
  have hVSp : SpanValid (bPv.dataPtr 0) PvOff.size := ⟨by omega, by rw [hAcct0, vSz, h304] at hHi0
                                                                    change _ + 304 < 2 ^ 64
                                                                    omega⟩
  have hTot : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
      bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares) :=
    hFr.readU64_outside hVSp (off := PvOff.totalShares) (by decide) (fun x hx hW => by
      have h1 := hVSp.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
      unfold inSpan at hx hW
      rw [h1.1, hDP0] at hx
      rw [hFeesAdd] at hW
      change _ + 88 + 152 ≤ _ ∧ _ < _ + 88 + 152 + 8 at hx
      change _ + 368 ≤ _ ∧ _ at hW
      omega)
  obtain ⟨hRb0, hMag0⟩ :=
    TypedVaultQueueNiReadback.slot_readback_and_magic_of_unchanged92 hw0 hKey0 hLive.1 hHdr0
  have hV' := TypedVaultQueueNiReadback.slotReadback_isLiveVault hRb0 hKey0 hLive.1 hMag0
  have hPreTot := vault_slot0_pre_totalShares bPv (by decide) hKey0 (hNd 0) hLive
  have hTotEq : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey := by
    rw [hV'.2]
    change (tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares)).toNat = _
    rw [hTot]
    exact hPreTot
  have hAbsent : ∀ k a, c.accts k = none → k ≠ vaultKey →
      (commitTx c pvMetas pvSigners tPv).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0 := by
    have hFrSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ bPv.inDirtySlots [0] x → tPv.mem x = bPv.sPre.mem x :=
      fun x hLo hOut => hFr x (fun h => h.elim (by omega) fun hW => hOut ⟨0, by simp, hNd 0, by
        unfold inSpan at hW
        rw [hFeesAdd] at hW
        change (bPv.slotPtr 0).toNat + 368 ≤ x.toNat ∧ x.toNat < (bPv.slotPtr 0).toNat + 368 + 16 at hW
        unfold inSlotFull inSpanNat
        dsimp only [Fin.val_zero]
        rw [hAcct0, vSz, h304, hPad]
        omega⟩)
    have hAvoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := bPv) (dirty := fun p => p = vaultKey)
      (slots := [0]) (fun i hi => by
        have h0 : i = 0 := Fin.ext (List.mem_singleton.mp hi)
        subst h0
        exact hKey0)
    intro k a hNone hNe hPost
    exact commitTx_preserves_universal_acct_pred
      (fun p acct => c.accts p = none → p ≠ vaultKey → acct.owner = Pubkey.zero ∧ acct.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c pvMetas pvSigners pvIx vaultProgId defaultCpiHandler tPv _ bPv.hB
      (fun _ _ h e => nomatch h.symm.trans e) hFrSlots
      (fun _ j hj hKeyJ ndj _ ⟨x, hx, hw⟩ _ hNeV => (hAvoid j hj ndj (hKeyJ ▸ hNeV) x (hKeyJ ▸ hx) hw).elim)
      k a hPost hNone hNe
  exact ⟨⟨hV'.1, hTotEq.symm ▸ hPos⟩, hTotEq, hOther, hAbsent⟩

/-- Outer `handleVaultTakeoverLiquidate` (under `deferredCoreCpiHandler`) preserves `w.Inv`
(derived directly from `pv_takeover_commit_frame` — zero assumed `hInv` on the intermediate state!
Issue #150). -/
theorem pv_takeover_preserves_world_inv {w : TypedWorld} {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (hVaultNeCore : vaultProgId ≠ w.progId) (hVaultNeSpl : vaultProgId ≠ splTokenProgId)
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true) (hKey0 : bPv.key 0 = vaultKey)
    (hw0 : WritableSlot bPv 0) (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    (hInv : w.Inv c) : w.Inv (commitTx c pvMetas pvSigners tPv) := by
  obtain ⟨hLivePv, _, hOther, hAbsent⟩ := pv_takeover_commit_frame bPv hNd hKey0 hw0 hLive hRun
  obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
  obtain ⟨⟨va', hva', vOwn', _, _⟩, _⟩ := id hLivePv
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := hInv
  have hDexNe : w.dexKey ≠ vaultKey := fun hEq =>
    hVaultNeCore (vOwn.symm.trans (Option.some.inj ((hEq ▸ hD).symm.trans hva) ▸ hDl.1))
  have hVltNe : w.vaultKey ≠ vaultKey := fun hEq =>
    hVaultNeSpl (vOwn.symm.trans (Option.some.inj ((hEq ▸ hV).symm.trans hva) ▸ hVi.1))
  have hBacktrack {k : Pubkey} {a : ChainAcct}
      (hLk : (commitTx c pvMetas pvSigners tPv).accts k = some a)
      (hOwnA : a.owner = w.progId) (hSzPos : 0 < a.data.size) : c.accts k = some a := by
    have hNeV : k ≠ vaultKey := fun hEq =>
      hVaultNeCore (vOwn'.symm.trans (Option.some.inj ((hEq ▸ hLk).symm.trans hva') ▸ hOwnA))
    cases hPre : c.accts k with
    | none =>
      have hZ := (hAbsent k a hPre hNeV hLk).2
      omega
    | some a0 =>
      have hEq := (hOther k a0 hPre hNeV).symm.trans hLk
      rw [hPre] at hEq
      cases Option.some.inj hEq
      rfl
  refine ⟨dA, vA, (hOther w.dexKey dA hD hDexNe).trans hD, hDl, hVk, hBk,
    (hOther w.vaultKey vA hV hVltNe).trans hV, hVi, hMint, hOwn, hDel, hBack,
    fun k a hLk hM hDex => hMk k a (hBacktrack hLk hM.1 (hM.2.1 ▸ by decide)) hM hDex,
    fun k a hLk hP hDex => hPf k a (hBacktrack hLk hP.1 (hP.2.1 ▸ by decide)) hP hDex⟩

#print axioms pv_takeover_commit_frame
#print axioms pv_takeover_preserves_world_inv

end Percolator.Verify.TypedVaultLpTakeoverLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLink."
