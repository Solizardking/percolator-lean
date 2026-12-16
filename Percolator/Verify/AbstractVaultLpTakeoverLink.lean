import Percolator.Verify.AbstractVaultLpVaultLink

/-!
Commit-level outer-Vault takeover linkage under `deferredCoreCpiHandler`, fixing Astra 6.3
Finding #3 (Issue #131).

Derives `VaultLiveAt`, unchanged `vaultTotalShares`, `lpPflKey` preservation (even when WRITABLE
in `pvMetas`!), and preservation of every account `k ≠ vaultKey` directly from compiled
`handleVaultTakeoverLiquidate`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractVaultLpReceiptNi
open Percolator.Verify.AbstractVaultLpDeferredCpi Percolator.Verify.AbstractVaultLpTakeoverFrame
open Percolator.Verify.AbstractVaultLpVaultLink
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
  have hVSp : SpanValid (bPv.dataPtr 0) PvOff.size :=
    FrameAuto.slot_spanValid (FrameAuto.slot_data_span (i := 0) (hNd 0)
      (hAcct0 ▸ vSz ▸ Nat.le_add_right _ _)) (hNd 0)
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
      exact ⟨hVSp, FrameAuto.slot_spanValid (FrameAuto.slot_data_span (i := 5) (hNd 5)
        (Nat.le_trans (by decide : (72 : UInt64).toNat ≤ 10240) (Nat.le_add_left _ _))) (hNd 5)⟩)
  obtain rfl : vaultV = bPv.slotPtr 0 :=
    congrArg (fun r => r.2.1) (SvmStep.ok.inj (hP.symm.trans hV.parseIxOnly_valid)).1
  have hFr : MemStackOr bPv.sPre tPv (inSpan (bPv.dataPtr 0 + PvOff.totalTakeoverFees) 16) := hFr0
  have hFrD : MemStackOr bPv.sPre tPv (bPv.inDirtyDataSlots [0]) :=
    hFr.weaken (AccountFrameAuto.inDirtyDataSlots_of_field bPv (i := 0) (by decide) (hNd 0)
      (hAcct0 ▸ vSz ▸ by decide))
  have hDirty0 (i : Fin 13) (hi : i.val ∈ [0]) : bPv.key i = vaultKey :=
    (congrArg bPv.key (Fin.ext (List.mem_singleton.mp hi))).trans hKey0
  have hOther : ∀ k a, c.accts k = some a → k ≠ vaultKey →
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := fun k a ha hNe =>
    bPv.commitTx_untouched_of_memStackOr rfl
      (hFrD.weaken fun _ => bPv.inDirtyDataSlots_sub_inDirtySlots)
      (fun i _ hK hi => hNe (hK.symm.trans (hDirty0 i hi))) (fun hNone => nomatch ha.symm.trans hNone)
  have hClean {off w : UInt64} (hFit : off.toNat + w.toNat ≤ PvOff.size.toNat)
      (hd : FieldSpan.disjoint ⟨off, w⟩ ⟨PvOff.totalTakeoverFees, 16⟩ = true) (x : Ptr)
      (hx : inSpan (bPv.dataPtr 0 + off) w x) :
      ¬ inSpan (bPv.dataPtr 0 + PvOff.totalTakeoverFees) 16 x :=
    hVSp.field_disj hFit (by decide) hd hx
  have hMag : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT :=
    (hFr.readU32_outside hVSp (by decide) (hClean (by decide) (by decide))).trans
      ((congrArg bPv.sPre.readU32 (u64_add_0 _)).trans
        (AbstractVaultQueueNiReadback.bundle_pre_vaultMagic bPv 0 (hNd 0) hKey0 hLive.1))
  have hPreTot := vault_slot0_pre_totalShares bPv (by decide) hKey0 (hNd 0) hLive
  have hHdr := bPv.hdr_unchanged_of_inDirtyDataSlots hFrD (hNd 0)
  obtain ⟨hLive', hTotEq⟩ := vault_slot0_commit_readback bPv (by decide) hKey0 hw0 hHdr hLive hMag
    (hFr.readU64_outside hVSp (off := PvOff.totalShares) (by decide) (hClean (by decide) (by decide)))
    (Nat.lt_of_lt_of_eq hPos hPreTot.symm)
  have hAbs := (AgaveAuto.accountFrame_of_avoid (dirty := fun p => p = vaultKey) bPv.hB rfl hFrD
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := bPv) hDirty0)).absent
  exact ⟨hLive', hTotEq.trans hPreTot, hOther, fun k a hNone hNe hPost => hAbs k hNe hNone a hPost⟩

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

end Percolator.Verify.AbstractVaultLpTakeoverLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLink."
