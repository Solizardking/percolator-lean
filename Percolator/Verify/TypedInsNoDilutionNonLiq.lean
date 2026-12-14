import Percolator.Verify.TypedInsNoDilutionInit
import Percolator.Verify.TypedAuthenticModuleExec

/-!
End-to-end derived transitions for ALL FOUR non-liquidity `InsuranceModule.dispatch` opcodes
(Op 0 `InitPool`, Op 3 `CloseReceipt`, Op 4 `RequestWithdraw`, Op 5 `CancelWithdraw`) executed
through compiled `InsuranceModule.dispatch` on `serializeLinkedCoreTx` under `AuthenticCpi`.
Derives `w.Inv c'`, `w.Frozen s1.chain c'`, post-`Snapshot t`, `s2.nav.Good`, `PoolNavEdgeFacts`,
and exact preservation of both insurance and buffer pool NAV views (ZERO assumed postconditions).
-/
namespace Percolator.Verify.TypedInsNoDilutionNonLiq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedVaultWire Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticModuleDepPost
open Percolator.Verify.TypedInsNoDilutionSwap Percolator.Verify.TypedInsNoDilutionReplay
open Percolator.Verify.TypedInsNoDilutionInit

/-- Lift any single-dirty-key `AccountFrame` (avoiding DEX, vault, market, and both pools) to
`w.Inv c'`, `w.Frozen c c'`, post-`Snapshot t`, `Good`, `PoolNavEdgeFacts`, and exact NAV equality. -/
theorem single_dirty_frame_step {w : TypedWorld} {t : Tracking w}
    {metas : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (s1 : Snapshot t) (dirty : Pubkey)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (frame : AccountFrame s1.chain (commitTx s1.chain metas sg post) (fun k => k = dirty))
    (hDirty : DirtyOK w s1.chain (commitTx s1.chain metas sg post) dirty)
    (hNeDex : w.dexKey ≠ dirty) (hNeVault : w.vaultKey ≠ dirty)
    (hNeMkt : t.key ≠ dirty) (hNeIns : t.insPool ≠ dirty) (hNeBuf : t.bufPool ≠ dirty) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
      s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer = s1.nav.buffer ∧
      s2.nav.market.data = s1.nav.market.data := by
  intro c'
  have hStep : StepFacts w (.live .depositInsurance) s1.chain c' := by
    refine stepFacts_core hInv (fun k => k = dirty)
      (fun k a hNot hOld =>
        let ⟨a', ha', ho, hd, _⟩ := frame.present k a hNot hOld
        ⟨a', ha', ho, hd⟩)
      (fun k hNot hNone => frame.absent k hNot hNone)
      (fun k hEq => hEq ▸ hDirty)
      (fun dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack => by
        obtain ⟨dA', hdA', hDo, hDd, _⟩ := frame.present w.dexKey dA hNeDex hD
        obtain ⟨vA', hvA', hVo, hVd, _⟩ := frame.present w.vaultKey vA hNeVault hV
        obtain ⟨hS, hM, hO, hDl', hA⟩ := spl_eq_of_data_eq hVo hVd
        have hDxEq : dexOf dA' = dexOf dA := congrArg Dex.readBytes hDd
        exact ⟨dA', vA', hdA', by simpa only [IsDexAcct, dexOf, hDo, hDd] using hDl,
          hDxEq.symm ▸ hVk, hDxEq.symm ▸ hBk, congrArg Dex.quoteMint hDxEq, hvA', hS.mpr hVi,
          hDxEq.symm ▸ hM.trans hMint, hO.trans hOwn, hDl'.trans hDel,
          hDxEq.symm ▸ hA.symm ▸ hBack, hDxEq.symm ▸ hA.symm ▸ Nat.le_refl _,
          fun _ => Nat.le_of_eq (congrArg UInt64.toNat hA.symm)⟩)
  obtain ⟨m2, hm2, hmOwn, hmDat, _⟩ := frame.present t.key s1.nav.market hNeMkt s1.bound.market
  obtain ⟨pI, hpI, hIOwn, hISz, hIMag, hIK, hIMkt, hIMId, hISh⟩ := s1.bound.insurancePool
  obtain ⟨pI', hpI', hIOwn', hIDat', _⟩ := frame.present t.insPool pI hNeIns hpI
  obtain ⟨pB, hpB, hBOwn, hBSz, hBMag, hBK, hBMkt, hBMId, hBSh⟩ := s1.bound.bufferPool
  obtain ⟨pB', hpB', hBOwn', hBDat', _⟩ := frame.present t.bufPool pB hNeBuf hpB
  let nav2 : PoolNavState := ⟨m2, s1.nav.insuranceShares, s1.nav.buffer⟩
  have hBound2 : Bound t c' nav2 :=
    ⟨hm2, ⟨hmOwn.trans s1.bound.live.1, hmDat ▸ s1.bound.live.2.1,
        by simpa only [nav2, acctMagic, hmDat] using s1.bound.live.2.2⟩,
      hmDat ▸ s1.bound.marketId,
      by simpa only [nav2, acctMktInsuranceAuth, hmDat] using s1.bound.insuranceAuthority,
      by simpa only [nav2, acctMktBufferAuth, hmDat] using s1.bound.bufferAuthority,
      by simpa only [nav2, acctMktMaxFrontBps, hmDat] using s1.bound.cap,
      ⟨pI', hpI', hIOwn'.trans hIOwn, hIDat' ▸ hISz, hIDat' ▸ hIMag, hIDat' ▸ hIK,
        hIDat' ▸ hIMkt, hmDat ▸ hIDat' ▸ hIMId, hIDat' ▸ hISh⟩,
      ⟨pB', hpB', hBOwn'.trans hBOwn, hBDat' ▸ hBSz, hBDat' ▸ hBMag, hBDat' ▸ hBK,
        hBDat' ▸ hBMkt, hmDat ▸ hBDat' ▸ hBMId, hBDat' ▸ hBSh⟩,
      by simpa only [nav2, acctMktBuffer, hmDat] using s1.bound.cash⟩
  let s2 : Snapshot t := ⟨c', nav2, hBound2⟩
  have hInsEq : s2.nav.insurance = s1.nav.insurance := by
    simp only [s2, nav2, PoolNavState.insurance, acctMktInsurance, acctMktInsFronted, acctMktStatus, hmDat]
    rfl
  have hZero2 : TypedCoreLiveOpsDischarge.ResolvedFrontedZero m2 := fun hRes => by
    have hRes1 : acctMktStatus s1.nav.market = STATUS_RESOLVED := by
      simpa only [acctMktStatus, hmDat] using hRes
    simpa only [acctMktInsFronted, hmDat] using hGood.1 hRes1
  have hGood2 : s2.nav.Good := ⟨hZero2, hBound2.cash, hGood.2.2.1, hGood.2.2.2⟩
  have hFacts : PoolNavEdgeFacts t.cap s1.nav s2.nav :=
    ⟨hInsEq ▸ .refl _, .refl _, fun _ => Nat.le_refl _, fun hLt => by
      simp only [s2, nav2, acctMktInsFronted, hmDat] at hLt
      omega⟩
  exact ⟨hStep.1, hStep.2.1, s2, rfl, (congrArg Market.dex (congrArg Market.readBytes hmDat)).trans hDex,
    hGood2, hFacts, hInsEq, rfl, hmDat⟩

/-- Committed-mode authentic Op 0 (`InitPool`) step on `serializeLinkedCoreTx`. -/
theorem authentic_linked_initPool_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey)
    (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hCoreNeSys : w.progId ≠ systemProgId)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 0)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
      s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer = s1.nav.buffer ∧
      s2.nav.market.data = s1.nav.market.data := by
  have hRun := (dispatch_linked_nonliq_run bounds hLen hOp hDisp).1 rfl
  obtain ⟨fresh, hEmpty, hMag, frame⟩ := ins_init_linked_commit_effect bounds hAuth hCoreNeSys hRun
  have hNeOfPos {k : Pubkey} {a : ChainAcct} (hk : s1.chain.accts k = some a) (hPos : 0 < a.data.size) :
      k ≠ fresh := fun hEq => by
    subst hEq
    rw [acctOrEmpty_eq_of_lookup hk] at hEmpty
    omega
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _⟩ := id hInv
  obtain ⟨pI, hpI, _, hISz, _⟩ := s1.bound.insurancePool
  obtain ⟨pB, hpB, _, hBSz, _⟩ := s1.bound.bufferPool
  have hDirty : DirtyOK w s1.chain (commitTx s1.chain metas sg post) fresh :=
    { mkt := fun a' ha' hM _ => by
        have hMagP := hMag a' ha' (by
          rw [hM.2.1]
          decide) (by
          rw [hM.2.1]
          decide)
        have hMagM : byteArrayReadU32 a'.data 0 = MAGIC_MARKET := hM.2.2
        exact absurd (hMagP.symm.trans hMagM) (by decide)
      pfl := fun a' ha' hP _ => by
        have hMagP := hMag a' ha' (by
          rw [hP.2.1]
          decide) (by
          rw [hP.2.1]
          decide)
        have hMagF : byteArrayReadU32 a'.data 0 = MAGIC_PORTFOLIO := hP.2.2
        exact absurd (hMagP.symm.trans hMagF) (by decide)
      fmkt := fun a ha hM _ => by
        rw [acctOrEmpty_eq_of_lookup ha] at hEmpty
        have h464 := hM.2.1
        change a.data.size = 464 at h464
        omega
      fret := fun a ha hR => by
        rw [acctOrEmpty_eq_of_lookup ha] at hEmpty
        have := hR.2.1
        omega }
  exact single_dirty_frame_step s1 fresh hInv hDex hGood frame hDirty
    (hNeOfPos hD (by
      have := hDl.2.1
      change dA.data.size = 136 at this
      omega))
    (hNeOfPos hV (by
      have := hVi.2.1
      change vA.data.size = 165 at this
      omega))
    (hNeOfPos s1.bound.market (by
      have := s1.bound.live.2.1
      change s1.nav.market.data.size = 464 at this
      omega))
    (hNeOfPos hpI (Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) hISz))
    (hNeOfPos hpB (Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) hBSz))

private theorem rec_ne_tracked {w : TypedWorld} {t : Tracking w} (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) {rec : Pubkey} {a : ChainAcct}
    (ha : s1.chain.accts rec = some a) (hOwn : a.owner = t.moduleId) (hSz : a.data.size = InsRecOff.size.toNat) :
    w.dexKey ≠ rec ∧ w.vaultKey ≠ rec ∧ t.key ≠ rec ∧ t.insPool ≠ rec ∧ t.bufPool ≠ rec := by
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _⟩ := id hInv
  obtain ⟨pI, hpI, _, hISz, _⟩ := s1.bound.insurancePool
  obtain ⟨pB, hpB, _, hBSz, _⟩ := s1.bound.bufferPool
  refine ⟨fun h => env.modNeCore (hOwn.symm.trans ((congrArg ChainAcct.owner
      (Option.some.inj (ha.symm.trans (h ▸ hD)))).trans hDl.1)),
    fun h => env.modNeSpl (hOwn.symm.trans ((congrArg ChainAcct.owner
      (Option.some.inj (ha.symm.trans (h ▸ hV)))).trans hVi.1)),
    fun h => by
      have hEq := congrArg (fun x : ChainAcct => x.data.size)
        (Option.some.inj (ha.symm.trans (h ▸ s1.bound.market)))
      have h464 := s1.bound.live.2.1
      change a.data.size = 136 at hSz
      change s1.nav.market.data.size = 464 at h464
      omega,
    fun h => by
      have hEq := congrArg (fun x : ChainAcct => x.data.size) (Option.some.inj (ha.symm.trans (h ▸ hpI)))
      change a.data.size = 136 at hSz
      change 168 ≤ pI.data.size at hISz
      omega,
    fun h => by
      have hEq := congrArg (fun x : ChainAcct => x.data.size) (Option.some.inj (ha.symm.trans (h ▸ hpB)))
      change a.data.size = 136 at hSz
      change 168 ≤ pB.data.size at hBSz
      omega⟩

/-- Committed-mode authentic Op 3 (`CloseReceipt`) step on `serializeLinkedCoreTx`. -/
theorem authentic_linked_closeReceipt_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
      s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer = s1.nav.buffer ∧
      s2.nav.market.data = s1.nav.market.data := by
  have hRun := (dispatch_linked_nonliq_run bounds hLen hOp hDisp).2.1 rfl
  have hPlain := (scf_closeReceipt ACC_MEM_LO).swap hCpi [] _ _ () hRun
  have hCEq : commitTx s1.chain metas sg post =
      commitTx s1.chain metas sg { post with cpiHandler := hCpi, linkedCalleeProgs := [] } :=
    commitTx_eq_of_mem_eq s1.chain metas sg rfl
  obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, _, hClosed, frame⟩ := ins_close_commit_effect bounds hPlain
  obtain ⟨hNeD, hNeV, hNeM, hNeI, hNeB⟩ := rec_ne_tracked s1 env hInv ha hOwn hSz
  have hDirty : DirtyOK w s1.chain (commitTx s1.chain metas sg
      { post with cpiHandler := hCpi, linkedCalleeProgs := [] }) rec :=
    .of_lookups ha ha'
      (fun hM _ => absurd (hClosed.symm.trans hM.2.2) (by decide))
      (fun hP _ => absurd (hClosed.symm.trans hP.2.2) (by decide))
      (fun hM _ => absurd (hOwn.symm.trans hM.1) env.modNeCore)
      (fun hR => absurd (hOwn.symm.trans hR.1) env.modNeCore)
  simpa only [← hCEq] using single_dirty_frame_step s1 rec hInv hDex hGood frame hDirty hNeD hNeV hNeM hNeI hNeB

/-- Committed-mode authentic Op 4 (`RequestWithdraw`) step on `serializeLinkedCoreTx`. -/
theorem authentic_linked_requestWithdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
      s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer = s1.nav.buffer ∧
      s2.nav.market.data = s1.nav.market.data := by
  have hRun := (dispatch_linked_nonliq_run bounds hLen hOp hDisp).2.2.1 rfl
  have hPlain := (scf_requestWithdraw ACC_MEM_LO).swap hCpi [] _ _ () hRun
  have hCEq : commitTx s1.chain metas sg post =
      commitTx s1.chain metas sg { post with cpiHandler := hCpi, linkedCalleeProgs := [] } :=
    commitTx_eq_of_mem_eq s1.chain metas sg rfl
  unfold handleRequestWithdraw at hPlain
  obtain ⟨kind, u, hPeek, hReqK⟩ := (bind_ok_iff ..).mp hPlain
  have hu : u = serializeTxWithCpi s1.chain metas sg ix t.moduleId hCpi := by
    unfold peekPoolKind at hPeek
    svm_symexec hPeek
    split at hPeek
    · svm_symexec hPeek
      exact hpost
    · cases hPeek
      rfl
  rw [hu] at hReqK
  obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, hOwn', _, _, _, _, _, _, frame, _, _⟩ :=
    ins_request_commit_effect bounds hReqK
  obtain ⟨hNeD, hNeV, hNeM, hNeI, hNeB⟩ := rec_ne_tracked s1 env hInv ha hOwn hSz
  have hDirty : DirtyOK w s1.chain (commitTx s1.chain metas sg
      { post with cpiHandler := hCpi, linkedCalleeProgs := [] }) rec :=
    .of_lookups ha ha'
      (fun hM _ => absurd ((hOwn'.trans hOwn).symm.trans hM.1) env.modNeCore)
      (fun hP _ => absurd ((hOwn'.trans hOwn).symm.trans hP.1) env.modNeCore)
      (fun hM _ => absurd (hOwn.symm.trans hM.1) env.modNeCore)
      (fun hR => absurd (hOwn.symm.trans hR.1) env.modNeCore)
  simpa only [← hCEq] using single_dirty_frame_step s1 rec hInv hDex hGood frame hDirty hNeD hNeV hNeM hNeI hNeB

/-- Committed-mode authentic Op 5 (`CancelWithdraw`) step on `serializeLinkedCoreTx`. -/
theorem authentic_linked_cancelWithdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
      s2.nav.insurance = s1.nav.insurance ∧ s2.nav.buffer = s1.nav.buffer ∧
      s2.nav.market.data = s1.nav.market.data := by
  have hRun := (dispatch_linked_nonliq_run bounds hLen hOp hDisp).2.2.2 rfl
  have hPlain := (scf_cancelWithdraw ACC_MEM_LO).swap hCpi [] _ _ () hRun
  have hCEq : commitTx s1.chain metas sg post =
      commitTx s1.chain metas sg { post with cpiHandler := hCpi, linkedCalleeProgs := [] } :=
    commitTx_eq_of_mem_eq s1.chain metas sg rfl
  obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, hOwn', _, _, _, _, _, frame, _⟩ :=
    ins_cancel_commit_effect bounds hPlain
  obtain ⟨hNeD, hNeV, hNeM, hNeI, hNeB⟩ := rec_ne_tracked s1 env hInv ha hOwn hSz
  have hDirty : DirtyOK w s1.chain (commitTx s1.chain metas sg
      { post with cpiHandler := hCpi, linkedCalleeProgs := [] }) rec :=
    .of_lookups ha ha'
      (fun hM _ => absurd ((hOwn'.trans hOwn).symm.trans hM.1) env.modNeCore)
      (fun hP _ => absurd ((hOwn'.trans hOwn).symm.trans hP.1) env.modNeCore)
      (fun hM _ => absurd (hOwn.symm.trans hM.1) env.modNeCore)
      (fun hR => absurd (hOwn.symm.trans hR.1) env.modNeCore)
  simpa only [← hCEq] using single_dirty_frame_step s1 rec hInv hDex hGood frame hDirty hNeD hNeV hNeM hNeI hNeB

#print axioms authentic_linked_initPool_step
#print axioms authentic_linked_closeReceipt_step
#print axioms authentic_linked_requestWithdraw_step
#print axioms authentic_linked_cancelWithdraw_step
end Percolator.Verify.TypedInsNoDilutionNonLiq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionNonLiq."
