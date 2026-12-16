import Percolator.Verify.AbstractTradeWire1Prefix
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.AbstractKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
open TxCommitAuto in
/-- `dmp_stepFacts` for the step certificate `TxCert`. -/
theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler) (hInv : w.Inv c) (u : DMPCtx c metas signers ix w.progId) {sPost : SvmState} (hCert :
    TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr
    2)) (o : LiveOp) : StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨hFoot, hId, hK, hG⟩ := hCert
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := MemStackOr.weaken (fun _ h => dmp_foot_dirty u h) hFoot
  have hs0 := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  let post := commitTx c metas signers sPost
  let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas signers ix 3 post := ⟨u.b, sPost, rfl, rfl⟩
  have effect : CommitEffect wire [0, 1, 2] := ⟨fun x clean => (hFrame x clean).trans (congrFun hs0 x)⟩
  have hDx := commit_mem_to_acct wire effect (u.hnd 0) (Or.inl u.wD)
  have hMx := commit_mem_to_acct wire effect (u.hnd 1) (Or.inl u.wM)
  obtain ⟨fD, fM, fP⟩ := u.fit
  have rP' := (TxCommitFrame.readback_of_header ⟨u.hnd 2, u.wP⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots effect.frame (u.hnd 2))).1
  obtain ⟨rP, rL⟩ := rP'.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  have hag : DataAgrees (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 2) u.oP :=
    fun off h => (u.agP off h).trans (congrFun hs0 _).symm
  have hMemU : MemStackOr u.b.sPre sPost (u.b.inDirtySlots [0, 1, 2]) :=
    fun x hx => effect.frame x (fun h => hx (h.imp_right u.b.inDirtyDataSlots_sub_inDirtySlots))
  have hUnt : ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      post.accts k = some a := fun k a h0 h1 h2 hk =>
    (u.b.commitTx_untouched_of_memStackOr rfl hMemU (fun ⟨i, hi⟩ _ eq _ => by
      rcases i with _ | _ | _ | i
      · exact h0 eq.symm
      · exact h1 eq.symm
      · exact h2 eq.symm
      · omega) (notNew_of_present hk)).trans hk
  have E : Env w.progId c post (u.b.key 0) (u.b.key 1) (u.b.key 2) u.oD u.oM u.oP
      (post.acctOrEmpty (u.b.key 0)) (post.acctOrEmpty (u.b.key 1)) (post.acctOrEmpty (u.b.key 2))
      (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
      ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩,
      commit_lookup wire (u.hnd 0) u.wD, commit_lookup wire (u.hnd 1) u.wM, rP'.lookup,
      hDx.owner_eq.trans (dmp_acct_eq u.b u.hD ▸ u.ownD),
      hMx.owner_eq.trans (dmp_acct_eq u.b u.hM ▸ u.ownM),
      rP'.owner_eq.trans (dmp_acct_eq u.b u.hP ▸ u.ownP),
      hDx.data_size_eq.trans (dmp_acct_eq u.b u.hD ▸ u.szD),
      hMx.data_size_eq.trans (dmp_acct_eq u.b u.hM ▸ u.szM),
      rP'.data_size_eq.trans (dmp_acct_eq u.b u.hP ▸ u.szP),
      hDx.struct (svm_codec Dex) fD, hMx.struct (svm_codec Market) fM, rP,
      u.rdD.trans (dmp_dex_mem hs0 _).symm, u.rdM.trans (dmp_mkt_mem hs0 _).symm,
      AbstractKernelInvPfl.chain_hdr_eq_read u.pf.vp hag,
      (congrArg Market.dex (dmp_mkt_mem hs0 _)).trans u.mktDex,
      (congrArg PortfolioHeader.dex (dmp_hdr_mem hs0 _)).trans u.pflDex,
      fun _ hj => AbstractKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj, rL, hId, u.kDM, u.kDP, u.kMP, hUnt⟩
  obtain ⟨pD, pM, pP⟩ := uPred_post w E fun hA =>
    let ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    ⟨(hK hM0 hC0).1, hG hG0⟩
  have hU : ∀ k a', post.accts k = some a' → UPred w k a' := by
    refine AbstractTradeWire3.commitTx_preserves_pred_of_dirtySlots u.b (UPred w) (uPred_lam w) (uPred_empty w)
      (uPred_old w hInv) hMemU fun ⟨k, hk⟩ _ _ a hc => ?_
    rcases k with _ | _ | _ | k
    · exact Option.some.inj (E.cD.symm.trans hc) ▸ pD
    · exact Option.some.inj (E.cM.symm.trans hc) ▸ pM
    · exact Option.some.inj (E.cP.symm.trans hc) ▸ pP
    · omega
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  have hvA' := vault_kept w E hvA hvI
  have hSpl : w.splBal (commitTx c metas signers sPost) = w.splBal c := by
    simp only [TypedWorld.splBal, dmp_acctOrEmpty (c := commitTx c metas signers sPost) hvA', dmp_acctOrEmpty hvA]
  have hVb : w.vaultBal (commitTx c metas signers sPost) = w.vaultBal c := by
    simp only [TypedWorld.vaultBal, dmp_acctOrEmpty (c := commitTx c metas signers sPost) hc1, dmp_acctOrEmpty hdA, hb]
  exact ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', hvA', hvI, hvM.trans hq.symm, hvO, hvDel, hb ▸ hvBal,
    fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK, by omega, fun _ => by omega⟩
theorem dmp_ifRun {α : Type} {q : Prop} [Decidable q] {a b : SolanaM α} {s t : SvmState} {v : α} (h : (if q then a
    else b) s = .ok v t) : (q ∧ a s = .ok v t) ∨ (¬ q ∧ b s = .ok v t) :=
  (DoStep.do_ite_ok_iff ..).mp h
theorem gsum_congr {s s' : SvmState} {p : Ptr} (hH : (PortfolioHeader.read s' p).totalLockedMm = (PortfolioHeader.read
    s p).totalLockedMm) (hL : ∀ j : UInt64, j.toNat < 8 → (Leg.read s' (legPtrAt p j)).active = (Leg.read s (legPtrAt
    p j)).active ∧ (Leg.read s' (legPtrAt p j)).lockedMm = (Leg.read s (legPtrAt p j)).lockedMm) : GSum s p → GSum s'
    p := fun hg => (congrArg UInt64.toNat hH).trans (hg.trans (congrArg List.sum (List.map_congr_left fun j hj => by
  rw [(hL _ (Specs.ofNat_lt8 (List.mem_range.mp hj))).1, (hL _ (Specs.ofNat_lt8 (List.mem_range.mp hj))).2])))
theorem leg_foot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr} (h : inSpan (legPtrAt p
    i) Leg.size x) : PflFoot d m p x := by
  have := And.intro (legPtrAt_toNat pf hi) (And.intro c_leg c_pfl)
  exact Or.inr (Or.inr (inSpan_mono (by omega) (by omega) h))
/-! ### Guarded-sum helpers -/
def gs_T (L : Leg) : Nat := if L.active = 0 then 0 else L.lockedMm.toNat
theorem gs_upd {p : Ptr} {i : UInt64} (hi :
    i.toNat < 8) {s s' : SvmState} (hoth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s
    (legPtrAt p j)) : TypedCommitAndSplBridge.svmActiveLegSum s' p + gs_T (Leg.read s (legPtrAt p i)) =
    TypedCommitAndSplBridge.svmActiveLegSum s p + gs_T (Leg.read s' (legPtrAt p i)) :=
  AbstractTradeWire3.activeLockedSum_upd hi hoth
/-! ### 1. `gsum_of_delta` -/
theorem gsum_of_delta {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} {D' : Dex}
    {M' : Market} {H H' : PortfolioHeader} {L L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L') (hH :
    PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p i) = L) (hA : L.active ≠ 0) (hA' : L'.active =
    L.active) (hd : L.lockedMm.toNat ≤ H.totalLockedMm.toNat → H'.totalLockedMm.toNat + L.lockedMm.toNat =
    H.totalLockedMm.toNat + L'.lockedMm.toNat) : GSum s p → GSum s' p := by
  intro hG
  subst hH hL
  unfold GSum at *
  have e := gs_upd hi fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hle : _ ≤ TypedCommitAndSplBridge.svmActiveLegSum s p := AbstractTradeWire3.activeLockedSum_ge s p hi hA
  rw [c.rl] at e
  rw [c.rh]
  simp only [gs_T, hA', hA, ↓reduceIte] at e
  have := hd (by omega)
  omega
/-! ### 2. `freeLegIfEmpty_gsum` -/
theorem freeLegIfEmpty_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : GSum s p → GSum s' p :=
  (AbstractTradeWire3.freeLegIfEmpty_pres pf hi h).2.2.2.2.1.2.2
/-! ### 3. `syncLegMargins_gsum` -/
theorem syncLegMargins_gsum {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s s'
    : SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h : syncLegMargins m p i curSlot
    s = .ok () s') : (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧ (GSum s p → GSum s' p)
    ∧ StackStep s s' 40 := by
  obtain ⟨newMm, newIm, -, -, c, hLF, -, -, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  refine ⟨by rw [c.rl], ?_, AbstractKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' hSp h⟩
  exact gsum_of_delta pf hi c rfl rfl hA (by rfl) (fun _ => hLF.2)
/-! ### 4. Shared settlement preservation -/
/-- Record readback, active flag, lock delta, and stack consumption of settlement. -/
def OGO (d m p lp : Ptr) (s s' : SvmState) (H : PortfolioHeader) (L : Leg) (k : Nat) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg), Ctx s s' d m p lp D' M' H' L' ∧ L'.active = L.active ∧
    (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat) ∧
    StackStep s s' k
theorem o10_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) (ab
    : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d
    = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') : OGO d m p
    (legPtrAt p slotIdx) s s' H L (8 + (8 + 40)) := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
  obtain ⟨⟨D', M', H', L', _, _, _, _, _, c, _, _, _, _, _, move, _⟩, _⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp loss winner h
  exact ⟨D', M', H', L', c, hL ▸ congrArg (·.2.2) move.identity, hL ▸ move.balance,
    ((settle_idk pf hi curSlot ab).run (fun _ => hSp) h).1⟩
theorem settle_keeps_inv {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) {curSlot : UInt64} {ab : Bool} {s t : SvmState} {rr : UInt64}
    (room : StackRoom s 56) (run : settleAndRefreshLeg d m p i curSlot ab s = .ok rr t)
    (market : MktGlobalInv (Market.read s m)) (dex : DexBucketsConserved (Dex.read s d)) :
    KeepsInv (Dex.read s d) (Market.read s m) (Dex.read t d) (Market.read t m) := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  obtain ⟨_, _, _, _, readback, keep⟩ :=
    st_core_inv pf hi curSlot ab s t rr rfl rfl rfl rfl room market dex loss winner run
  simpa only [readback.rd, readback.rm] using keep
/-! ### S3: Op 17 (`claimResolved`) -/
section Claim
/-- Identity facts + conditional market invariant of a record triple update. -/
def Mild (D : Dex) (M : Market) (H : PortfolioHeader) (D' : Dex) (M' : Market) (H' : PortfolioHeader) : Prop :=
  (MktGlobalInv M → DexBucketsConserved D → KeepsInv D M D' M') ∧ D'.magic = D.magic ∧
  M'.magic = M.magic ∧ M'.dex = M.dex ∧ H'.magic = H.magic ∧ H'.dex = H.dex ∧
  H'.totalLockedMm = H.totalLockedMm
theorem Mild.refl (D : Dex) (M : Market) (H : PortfolioHeader) : Mild D M H D M H :=
  ⟨fun hI hC => KeepsInv.refl hI hC, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Mild.trans {D D1 D2 : Dex} {M M1 M2 : Market} {H H1 H2 : PortfolioHeader} (h1 : Mild D M H D1 M1 H1) (h2 :
    Mild D1 M1 H1 D2 M2 H2) : Mild D M H D2 M2 H2 :=
  ⟨fun hI hC =>
     let x1 := h1.1 hI hC
     sw_KeepsInv_trans x1 (h2.1 x1.1 x1.2.2.2.2.2),
   h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩
theorem claim_pay {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market} {H :
    PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pay : UInt64) (k : SolanaM α) (r : α) (h : (if pay > 0
    then (do
            let _ ← Market.sub_realizedPool m pay
            let _ ← Dex.sub_totalResidual d pay
            let _ ← PortfolioHeader.add_capital p pay
            let _ ← Dex.add_totalCapital d pay
            k) else k) s = .ok r s') : ∃ s1 D' M' H', Ctx
    s0 s1 d m p lp D' M' H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  split at h
  · sbM Market.read_after_sub_realizedPool
    sbD Dex.read_after_sub_totalResidual
    adH PortfolioHeader.read_after_add_capital
    adD Dex.read_after_add_totalCapital
    refine ⟨_, _, _, _, c, ⟨fun hI hC => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    unfold KeepsInv DexBucketsConserved MktGlobalInv at *
    dsimp only at *
    obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
    refine ⟨⟨h1, h2, h3, hmx.imp (fun hR => u64_eq_zero_of_toNat ?_) id, hz, h6⟩, rfl, rfl, rfl, rfl, ?_⟩
    · have h0 : M.realizedPool.toNat = 0 := congrArg UInt64.toNat hR
      exact (u64_sub_toNat (by omega)).trans (by omega)
    · subst_vars
      omega
  · exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩
theorem claim_pnl {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market} {H :
    PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (pos : UInt64) (k : SolanaM α) (r : α) (h : (if pos > 0
    then (do
            let _ ← Market.sub_totalPosPnl m pos
            k) else k) s = .ok r s') : ∃ s1 D' M' H', Ctx s0 s1 d m p lp D' M'
    H' L ∧ Mild D M H D' M' H' ∧ k s1 = .ok r s' := by
  split at h
  · sbM Market.read_after_sub_totalPosPnl
    exact ⟨_, _, _, _, c, ⟨fun hI hC => ⟨hI, rfl, rfl, rfl, rfl, hC⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, c, Mild.refl _ _ _, h⟩
theorem DMId.of_records {s s' : SvmState} {d m p : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader} (hD :
    Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hD' : Dex.read s' d = D') (hM' :
    Market.read s' m = M') (hH' : PortfolioHeader.read s' p = H') (hm : Mild D M H D' M' H') : DMId s s' d m p := by
  obtain ⟨-, a, b, c, d', e, -⟩ := hm
  subst hD hM hH hD' hM' hH'
  exact ⟨a, b, c, d', e⟩
theorem o13_free_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} (h :
    freeLegIfEmpty p i s = .ok () s') : TxCert s s' d m p :=
  let ⟨_, _, hD, hM, _, _, hMS⟩ := AbstractKernelInvPfl.freeLegIfEmpty_preserves_lockedMm pf hi s s' h
  ⟨MemStackOr.weaken (fun _ hx => leg_foot pf hi hx) hMS, freeLegIfEmpty_id pf hi h,
    fun hI hC => hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, freeLegIfEmpty_gsum pf hi h⟩
theorem claim_free_sweep_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s3 post : SvmState}
    (h : (do
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s3 = .ok () post) : TxCert s3 post d m p := by
  obtain ⟨_, s4, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨idS, hHdr, legS⟩ := sweepResolvedDust_id pf h
  refine (o13_free_cert pf hi hk).trans ⟨MemStackOr.weaken (fun _ hx => hx.elim Or.inl (Or.inr ∘ Or.inl))
    (sweepResolvedDust_frame pf h), idS, fun hI hC => ?_, gsum_congr (by rw [hHdr]) fun j hj => by simp [legS j hj]⟩
  obtain ⟨D', M', c', k⟩ := sweepResolvedDust_preserves_inv (pf.leg hi) s4 post rfl rfl rfl rfl hI hC h
  rwa [c'.rd, c'.rm]
/-- Guarded-sum transport across a `Ctx` that only rewrites leg `i` (keeping its `active`/`lockedMm`). -/
private theorem gsum_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState} {D' :
    Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L') (hH :
    H'.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm) (hL : L'.active = (Leg.read s (legPtrAt p i)).active
    ∧ L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : GSum s p → GSum s' p := by
  refine gsum_congr (c.rh ▸ hH) fun j hj => ?_
  by_cases hji : j = i
  · subst hji
    exact c.rl ▸ hL
  · rw [Ctx.other_leg pf hi hj (Ne.symm hji) c]
    exact ⟨rfl, rfl⟩
theorem txcert_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s3 post : SvmState} {D3 :
    Dex} {M3 : Market} {H3 : PortfolioHeader} {L3 : Leg} (c : Ctx s s3 d m p (legPtrAt p i) D3 M3 H3 L3) (hMild : Mild
    (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) D3 M3 H3) (hL : L3.active = (Leg.read s (legPtrAt p
    i)).active ∧ L3.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) (hT : TxCert s3 post d m p) : TxCert s post d m
    p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  have k1 := fun hI0 hC0 => hMild.1 hI0 hC0
  exact ⟨MemStackOr.trans_same (MemStackOr.weaken (fun _ hx => AbstractKernelInvPfl.wall_pflFoot pf hi hx) c.w) hF,
    (DMId.of_records rfl rfl rfl c.rd c.rm c.rh hMild).trans hI,
    fun hI0 hC0 => sw_KeepsInv_trans (k1 hI0 hC0)
      (c.rd ▸ c.rm ▸ hK (c.rm ▸ (k1 hI0 hC0).1) (c.rd ▸ (k1 hI0 hC0).2.2.2.2.2)),
    fun hg => hG (gsum_ctx pf hi c hMild.2.2.2.2.2.2 hL hg)⟩
theorem claim_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s post : SvmState} (pay
    posPnl : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if posPnl > 0 then
        let _ ← Market.sub_totalPosPnl m posPnl
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  obtain ⟨s1, D1, M1, H1, c1, m1, h⟩ := claim_pay f (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _) pay _ () h
  obtain ⟨s2, D2, M2, H2, c, m2, h⟩ := claim_pnl f c1 posPnl _ () h
  setL Leg.read_after_set_posPnl
  exact txcert_of_ctx pf hi c (m1.trans m2) ⟨rfl, rfl⟩ (claim_free_sweep_cert pf hi h)
theorem txcert_stack {d m p : Ptr} (pf : PFrame d m p) {s1 s2 post : SvmState} (hS : MemStackOr s1 s2 (fun _ =>
    False)) (hT : TxCert s2 post d m p) : TxCert s1 post d m p := by
  obtain ⟨hF, hI, hK, hG⟩ := hT
  have ⟨vd, vm, vp⟩ := (⟨pf.vd, pf.vm, pf.vp.mono (sz1 := PortfolioHeader.size) (by decide)⟩ :
    SpanValid d Dex.size ∧ SpanValid m Market.size ∧ SpanValid p PortfolioHeader.size)
  have ⟨eD, eM, eH⟩ : Dex.read s2 d = Dex.read s1 d ∧ Market.read s2 m = Market.read s1 m ∧
      PortfolioHeader.read s2 p = PortfolioHeader.read s1 p := by svm_pres_close
  have eS : TypedCommitAndSplBridge.svmActiveLegSum s2 p = TypedCommitAndSplBridge.svmActiveLegSum s1 p :=
    AbstractTradeWire3.activeLockedSum_eq_of_unchanged fun j hj =>
      Leg.read_eq_of_memStackOr (pf.leg hj).vl hS (fun _ _ h => h)
  exact ⟨(hS.weaken fun _ h => h.elim).trans_same hF, by simpa only [DMId, eD, eM, eH] using hI,
    by simpa only [eD, eM] using hK, by simpa only [GSum, eH, eS] using hG⟩
end Claim
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
