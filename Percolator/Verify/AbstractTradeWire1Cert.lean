import Percolator.Verify.AbstractTradeWire1StepFacts
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.AbstractKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
/-- `Leg.require_market` is a pure check (lets `svm_peel` step over it). -/
private theorem pureOp_reqMkt (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
attribute [local instance] pureOp_reqMkt
set_option hygiene false in
/-- Parse a successful three-slot handler before its kernel calls. -/
local macro "dmp_cert_prefix " H:ident : tactic =>
  `(tactic|
    (unfold $H at hRun
     obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
     dsimp only at h
     obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
     obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
     have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
       (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf))
/-- **Op 17**: `claimResolved` discharges `HandlerPres`. -/
theorem handleClaimResolved_cert (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (hRun :
    Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok ()
    sPost) : ∃ u : DMPCtx c metas signers ix w.progId, TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1)
    (u.b.dataPtr 2) := by
  dmp_cert_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs, -⟩ := AbstractKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  refine ⟨u, ?_⟩
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · svm_peel_step h
    exact claim_tail_cert pf hi _ _ h
  · obtain ⟨pay, st, hPay, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi (k := 8)
      (by omega)
    exact txcert_stack pf (mulDiv64_step hSp hPay).2.2.2.1 (claim_tail_cert pf hi _ _ h)
theorem handleClaimResolved_pres (w : TypedWorld) : HandlerPres w .claimResolved :=
  fun _ _ _ _ _ _ hB hInv _ _ _ hRun _ =>
    let ⟨u, cert⟩ := handleClaimResolved_cert w hB hRun
    dmp_stepFacts w _ hInv u cert .claimResolved
/-! ### Op 10 (`refreshLeg`) -/
theorem o10_txcert_refl (s : SvmState) (d m p : Ptr) : TxCert s s d m p :=
  ⟨MemStackOr.refl _ _, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hI hC => KeepsInv.refl hI hC, id⟩
theorem o13_clock {s s' : SvmState} {r : UInt64} (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s =
    .ok r s') : MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 :=
  let ⟨_, stack, frame, _⟩ := AbstractTradeWire3.getClockSlot_stepB hSp h
  ⟨HandlerAuto.MemBelowSpOr.to_memStackOr frame hSp.2, stack⟩
theorem o10_first {s : SvmState} {p mid r : UInt64} (hFR : FirstRes (LegMatch s p mid) 0 r) (hi : r.toNat < 8) :
    (Leg.read s (legPtrAt p r)).active ≠ 0 :=
  hFR.elim (fun ⟨_, _, hP, _⟩ => hP.1) fun ⟨hM, _⟩ => absurd (hM ▸ hi) (by decide)
/-- Probe branch: `set_bankruptMark` + `set_lastRefreshSlot` on the found leg after stack-only checks. -/
theorem o10_probe_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s sM s5 post : SvmState}
    (curSlot : UInt64) (hstep : MemStackOr s sM (fun _ => False)) (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok
    () s5) (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) curSlot s5 = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  have c1 := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f hstep
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
  exact txcert_of_ctx pf hi c3 (Mild.refl _ _ _) ⟨rfl, rfl⟩ (o10_txcert_refl post d m p)
/-- `settleAndRefreshLeg` step certificate (guarded by stack room). -/
theorem o13_settle_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64} {ab :
    Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s 56) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h :
    settleAndRefreshLeg d m p i curSlot ab s = .ok rr s') : TxCert s s' d m p ∧ StackStep s s' 56 ∧ (Leg.read s'
    (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active := by
  obtain ⟨D', M', H', L', c, hact, hd, hst⟩ :=
    o10_core pf hi curSlot ab s s' rr rfl rfl rfl rfl hSp h
  exact ⟨⟨MemStackOr.weaken (fun x hx => AbstractKernelInvPfl.wall_pflFoot pf hi hx) c.w,
    (settleAndRefreshLeg_id pf hi hSp h).1,
    settle_keeps_inv pf hi hSp h, gsum_of_delta pf hi c rfl rfl hA hact hd⟩, hst, c.rl ▸ hact⟩
/-- **Op 10**: `refreshLeg` discharges `HandlerPres`. -/
theorem handleRefreshLeg_cert (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (hRun :
    Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok ()
    sPost) : ∃ u : DMPCtx c metas signers ix w.progId, TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1)
    (u.b.dataPtr 2) := by
  dmp_cert_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  refine ⟨u, ?_⟩
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by omega)
  have hSt := o13_clock (hR0.mono (by omega)) hClk
  have hSp : StackRoom sC (40 + 8 + 8) := StackStep.room_after (need := 40 + 8 + 8) (k := 40) hR0 hSt.2
  refine txcert_stack pf hSt.1 ?_
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        exact o10_probe_cert pf hi _ hstep.2.1 ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, s4, hSet, hFree⟩ := (bind_ok_iff _ _ _ _ _).mp h
      exact (o13_settle_cert pf hi hSp (o10_first hFR hi) hSet).1.trans (o13_free_cert pf hi hFree)
theorem handleRefreshLeg_pres (w : TypedWorld) : HandlerPres w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds inv _ _ _ run _
  obtain ⟨u, cert⟩ := handleRefreshLeg_cert w bounds run
  exact dmp_stepFacts w hCpi inv u cert .refreshLeg
/-! ### Op 13 (`clearDeadLeg`) -/
theorem o13_stack_cert {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (hS : MemStackOr s s' (fun _ => False)) :
    TxCert s s' d m p :=
  txcert_stack pf hS (o10_txcert_refl s' d m p)
theorem o13_room {s0 s : SvmState} {N need K : Nat} (hr : StackRoom s0 N) (hs : StackStep s0 s K) (h : need + K ≤ N) :
    StackRoom s need :=
  StackStep.room_after (hr.mono h) hs
/-- `closeSingleLegSide` step certificate. -/
theorem o13_close_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (sideLong : Bool) (rawB :
    UInt64) (w : Bool) {s s' : SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m
    Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff
    Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') : TxCert s s' d m p ∧ StackStep s s' 16 ∧ ∀ j :
    UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨hF, hst⟩ := closeSingleLegSide_frame pf sideLong rawB w hSp h
  obtain ⟨hId, unchanged, hLegs⟩ := closeSingleLegSide_id pf sideLong rawB w hSp h
  refine ⟨⟨hF.weaken (fun _ => Or.inr ∘ Or.inl), hId, ?_,
    gsum_congr (congrArg PortfolioHeader.totalLockedMm unchanged) (fun j hj => hLegs j hj ▸ ⟨rfl, rfl⟩)⟩, hst, hLegs⟩
  intro hI hC
  obtain ⟨_, c, k, _⟩ := closeSingleLegSide_preserves_inv pf hi sideLong rawB w s s' rfl rfl rfl rfl hSp hI hC h
  rwa [c.rd, c.rm]
theorem o13_sync_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s s' :
    SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0) (h : syncLegMargins m p i curSlot s
    = .ok () s') : TxCert s s' d m p := by
  obtain ⟨-, hG, -⟩ := syncLegMargins_gsum pf hi curSlot hSp hA h
  obtain ⟨-, hD, hM, -, hW⟩ := AbstractKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi curSlot s s' hSp h
  exact ⟨hW, (syncLegMargins_id pf hi hSp h).1, fun hI hC => hD.symm ▸ hM.symm ▸ KeepsInv.refl hI hC, hG⟩
/-- The tail of `handleClearDeadLeg` after the leg is closed on its side. -/
theorem o13_tail_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s post :
    SvmState} (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i curSlot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () post) : TxCert s post d m p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, s4, hk4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hR : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  exact txcert_of_ctx pf hi c ⟨fun hI' hC' => ⟨hI', rfl, rfl, rfl, rfl, hC'⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    ((o13_sync_cert pf hi curSlot hR (c.rl ▸ hA) hk4).trans (o13_free_cert pf hi h))
/-- Everything after the freshness block of `handleClearDeadLeg` (`rawB`, `side`, `wd` are the loaded values). -/
def o13Rest (mData fData slotIdx curSlot rawB : UInt64) (side : UInt8) (wd : Bool) : SolanaM Unit := do
  if side == SIDE_LONG then closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
  else closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd
  Leg.set_side (legPtrAt fData slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt fData slotIdx) 0
  let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx
theorem o13_rest_cert {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot rawB : UInt64)
    (side : UInt8) (wd : Bool) {s post : SvmState} (hSp : StackRoom s 56) (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (h : o13Rest m p i curSlot rawB side wd s = .ok () post) : TxCert s post d m p := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, middle, close, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨cert, stack, legs⟩ := o13_close_cert pf hi (side == SIDE_LONG) rawB wd (hSp.mono (by omega))
      (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close)
    exact cert.trans (o13_tail_cert pf hi curSlot (o13_room hSp stack (by omega)) (legs i hi ▸ hA) tail)
theorem o13_fresh_branch {d m fData input mkt pfl progId curSlot : UInt64}
    (pf : PFrame d m fData) {R : SolanaM Unit} {s post : SvmState} {c : Prop} [Decidable c] (hSp :
    StackRoom s 248)
    (h : (if c then (do
      let n ← Input.numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      R : SolanaM Unit) else R) s = .ok () post) :
    ∃ s3, MemStackOr s s3 (fun _ => False) ∧ StackStep s s3 248 ∧ R s3 = .ok () post := by
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec +split h
    all_goals
      obtain ⟨_, mid, fresh, next⟩ := (bind_ok_iff ..).mp h
      have hRoom : StackRoom _ 192 := StackStep.room_after (hSp.mono (by decide)) hstack
      have step := (AbstractTradeWire3.checkAllLegsFreshLoop_stepB pf _ _ 0 false hRoom fresh).1
      have frame : MemStackOr s s₈ (fun _ => False) := by svm_frame_close
      exact ⟨mid, AgaveAuto.CpiFrame.append frame
        (AbstractTradeWire3.MemBelowBoundOr.to_memStackOr hRoom.2 step.2.1),
        KernelSpecs.stackStep_mono (hstack.trans step.1) (by decide), next⟩
  · exact ⟨_, MemStackOr.refl _ _, StackStep.refl _ _, h⟩
/-- The checked active non-flat target and the existing clearing certificate. -/
theorem handleClearDeadLeg_core_spec (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (hRun :
    Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok ()
    sPost) : ∃ (u : DMPCtx c metas signers ix w.progId) (idx : UInt64), idx.toNat < 8 ∧
    (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 ∧
    (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT ∧ TxCert (u.b.sPreCpi hCpi) sPost
    (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
  dmp_cert_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (Nat.le_refl _)
  svm_peel_step h
  bdn curSlot sc hClk
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  svm_peel_step h
  bdn slotIdx sF hFind
  obtain ⟨rfl, hFR⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct := o10_first hFR hi
  iterate 2 svm_peel_step h
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl hClkM (fun _ _ h => h)
  have active : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).active ≠ 0 := by
    intro zero
    apply hAct
    change (Leg.read sF (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx)).active = 0
    rw [same]
    exact zero
  have side : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).side ≠ SIDE_FLAT := by
    intro flat
    apply hg.1
    change (Leg.read sF (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx)).side = SIDE_FLAT
    rw [same]
    exact flat
  bdn sf s2 hSettle
  obtain ⟨c2, hS2, hAct2⟩ := o13_settle_cert pf hi (o13_room hSp0 hClkS (by omega)) hAct hSettle
  obtain ⟨s3, hm3, hst3, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (fData := AccountView.dataPtr (u.b.slotPtr 2))
    (curSlot := curSlot) (o13_room hSp0 (hClkS.trans hS2) (by omega)) h
  exact ⟨u, slotIdx, hi, active, side,
    (o13_stack_cert pf hClkM).trans (c2.trans ((o13_stack_cert pf hm3).trans
      (o13_rest_cert pf hi curSlot _ _ _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega))
        (by rwa [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]) hRest)))⟩
theorem handleClearDeadLeg_pres (w : TypedWorld) : HandlerPres w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost hB hInv _ _ _ hRun _
  obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w hB hRun
  exact dmp_stepFacts w hCpi hInv u cert .clearDeadLeg
/-! Exact credit deltas for the three-slot handlers. -/
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
