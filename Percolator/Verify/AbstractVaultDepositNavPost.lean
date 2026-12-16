import Percolator.Verify.AbstractVaultDepositNavFresh
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathAuto

/-! Fresh-NAV evaluation from scan inputs, the deposit pricing trace, and the final theorem: no-dilution bounds
    against fresh NAV replayed on the final dispatch state. -/

namespace Percolator.Verify.AbstractVaultDeposit

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Allocate and initialize the same three context words used by the deposit pricing prefix. -/
def freshNavContext (perc : AccountView) (mkts : List AccountView) : SolanaM Ptr := do
  let ctx ← stackAlloc 24
  storeU64 ctx 0 (trailStartOf mkts)
  storeU64 ctx 8 perc.keyPtr
  storeU64 ctx 16 (UInt64.ofNat mkts.length)
  pure ctx

/-- A fresh NAV evaluation owns its context, including when the initial stack is empty. -/
def evalFreshPvNav (vData : Ptr) (pfl perc : AccountView) (mkts : List AccountView) (slot : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let ctx ← freshNavContext perc mkts
  loadFreshPvNav vData pfl perc ctx slot 1

open Percolator.Verify.AbstractVaultWithdrawFull in
private theorem freshNavContext_spec {s t : SvmState} {perc : AccountView} {mkts : List AccountView} {ctx : Ptr}
    (room : MathSpecs.StackRoom s 216) (cursors : TrailCursors (trailStartOf mkts) mkts s)
    (headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88) (run : freshNavContext perc mkts s = .ok ctx t) :
    SymFrame (fun _ => False) s t ∧ NavContextInputs t ctx perc mkts := by
  unfold freshNavContext at run
  svm_symexec run
  have frame : SymFrame (fun _ => False) s t := by svm_frame_close
  subst ctx
  have sp : t.stackSp = ctx_1 := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  have := halloc
  have := room.1
  have := room.2
  exact ⟨frame, by u64_arith, sp ▸ Nat.le_refl _, by
      simpa only [MathSpecs.StackRoom, sp] using (by omega : 192 ≤ ctx_1.toNat ∧ ctx_1.toNat ≤ STACK_MEM_HI.toNat),
    by svm_frame_close, by svm_frame_close, by svm_frame_close,
    TrailCursors.mem_frame (frame.to_memStackOr room.2) mkts headers (fun _ _ _ _ h => h) cursors⟩

/-- Reevaluate NAV on the actual credited state using byte preservation to replay all
    finite validation and scan conditions. Only capital changes, by the exact deposit amount. -/
theorem loadFreshPvNav_post_deposit {s s1 : SvmState} {vData mCtx slot : Ptr} {pfl perc : AccountView}
    {mkts : List AccountView} {navDep amount : UInt64} (I : NavScanInputs s vData pfl perc mkts slot)
    (A : NavByteAgreement s s1 vData pfl perc mkts) (C : NavContextInputs s1 mCtx perc mkts)
    (nav : navDep.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (credit : (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat)
    (fit : navDep.toNat + amount.toNat < 2 ^ 64) :
    ∃ t, loadFreshPvNav vData pfl perc mCtx slot 1 s1 = .ok (navDep + amount, navDep + amount) t :=
  have post := I.preserved A
  have region := portfolio_noncapital_region A.valid (off := PflOff.totalLockedMm) (width := 8) (by decide)
    (Or.inl (by decide)) A.portfolio
  loadFreshPvNav_of_fresh_credit post.key post.owner post.len post.magic post.pflMem post.percMem post.headers
    post.markets post.count C.bound C.above C.room C.start C.key C.count C.cursors post.nondup post.fresh post.pnl
    nav credit (readU64_eq_of_memEqRange (Nat.le_of_lt region.valid.2) region.bytes) fit

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Fresh context allocation preserves all validation and finite freshness inputs. -/
theorem evalFreshPvNav_of_scan {s : SvmState} {vData slot : Ptr} {pfl perc : AccountView} {mkts : List AccountView}
    {nav : UInt64} (I : NavScanInputs s vData pfl perc mkts slot) (header : SpanValid pfl 88)
    (vaultKey : SpanValid (vData + PvOff.vaultPortfolio) 32) (room : MathSpecs.StackRoom s 216)
    (cursors : TrailCursors (trailStartOf mkts) mkts s)
    (value : nav.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, evalFreshPvNav vData pfl perc mkts slot s = .ok (nav, nav) t := by
  obtain ⟨ctx, u, run⟩ : ∃ ctx t, freshNavContext perc mkts s = .ok ctx t := ⟨_, _, rfl⟩
  obtain ⟨frame, C⟩ := freshNavContext_spec room cursors I.headers run
  have region {base len : Ptr} (valid : SpanValid base len) : RegionAgreement s u base len :=
    ⟨valid, fun _ hx => frame_false_above frame (Nat.le_trans room.2 (Nat.le_trans valid.1 hx.1))⟩
  have valid : SpanValid pfl.dataPtr PflOff.size := I.pflMem
  obtain ⟨t, navRun⟩ := loadFreshPvNav_post_deposit (amount := 0) I
    ⟨valid, fun n hn _ => (region valid).bytes _ (portfolio_byte_in_span valid hn), region header, region vaultKey,
      region I.percMem, fun m hm => region (I.headers m hm), fun m hm => region (I.markets m hm)⟩ C value
    (congrArg UInt64.toNat ((region valid).readU64 (off := PflOff.capital) (by decide))) nav.toNat_lt
  exact ⟨t, by simpa only [evalFreshPvNav, bind_at run, UInt64.add_zero] using navRun⟩

open Percolator.Verify.AbstractVaultWithdrawFull in
theorem trailCursors_preserved {s t : SvmState} {cur : Ptr} {mkts : List AccountView}
    (headers : ∀ m ∈ mkts, RegionAgreement s t m 88) (cursors : TrailCursors cur mkts s) :
    TrailCursors cur mkts t := by
  induction mkts generalizing cur with
  | nil => trivial
  | cons m rest ih =>
    have hm := headers m List.mem_cons_self
    rcases rest with _ | ⟨m', tail⟩
    · exact cursors
    · exact ⟨cursors.1, LinkedCpiAuto.nextCursor_of_hdr_agree
        (UInt64.add_zero m ▸ hm.readU8 (off := 0) (by decide) : t.readU8 m = s.readU8 m)
        (fun _ => hm.readU64 (off := ABI.accDataLenOffset) (by decide)) cursors.2.1,
        ih (fun x hx => headers x (List.mem_cons_of_mem _ hx)) cursors.2.2⟩

structure DepositPricingTrace (input : Ptr) (s : SvmState) where
  n : UInt64
  vault : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr
  receipt : AccountView
  (pfl perc depositor token dex mint dexVault tokProg : AccountView)
  (mCtx nMkts slot nav : UInt64)
  (ready clock counted pre navOut aligned : SvmState)
  parse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s
  cursor : nextCursor vault s = .ok receipt s
  cursor1 : nextCursor receipt s = .ok depositor s
  cursor2 : nextCursor depositor s = .ok token s
  cursor3 : nextCursor token s = .ok dex s
  cursor4 : nextCursor dex s = .ok pfl s
  cursor5 : nextCursor pfl s = .ok mint s
  cursor6 : nextCursor mint s = .ok dexVault s
  cursor7 : nextCursor dexVault s = .ok tokProg s
  cursor8 : nextCursor tokProg s = .ok perc s
  receiptRun : depositReceiptBranch vault receipt depositor
    (s.readU32 (receipt.dataPtr + PvRecOff.magic)) s = .ok () ready
  clockRun : PercolatorVault.getClockSlot ready = .ok slot clock
  countRun : pvDepositMktCount vault.dataPtr pfl n clock = .ok nMkts counted
  contextRun : Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx nMkts perc counted = .ok mCtx pre
  navRun : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut
  spotRun : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned

/-- Account regions read by fresh NAV outside the portfolio data. -/
def NavExternalByte (vData : Ptr) (_pfl perc : AccountView) (mkts : List AccountView) (x : Ptr) : Prop :=
  inSpan (vData + PvOff.vaultPortfolio) 32 x ∨ inSpan perc.keyPtr 32 x ∨
    ∃ m ∈ mkts, inSpan m 88 x ∨ inSpan m.dataPtr MktOff.size x

/-- Address separation for replay through receipt updates and committed account windows. -/
structure DepositNavGeometry {input : Ptr} {s : SvmState} (T : DepositPricingTrace input s) (post : SvmState)
    (mkts : List AccountView) : Prop where
  header : SpanValid T.pfl 88
  vaultKey : SpanValid (T.vault.dataPtr + PvOff.vaultPortfolio) 32
  receipt : ∀ x, inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
    NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x → ¬ inSpan T.receipt.dataPtr PvRecOff.size x
  vault : ∀ x, inSpan T.pfl.dataPtr PflOff.size x ∨ inSpan T.pfl 88 x ∨
    NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x →
    ¬ (inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨ inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x)
  forwarded : ∀ x, NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x →
    ¬ CpiCommitted.CpiFoot post [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg] x

theorem before_transfer_frame {input : Ptr} {s pre post : SvmState} (T : DepositPricingTrace input s)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl) (count : T.nMkts.toNat ≤ 8)
    (room : 8 ≤ T.aligned.stackSp.toNat) {amount shares minted total : UInt64}
    (mint : Math.mulDiv64 amount shares T.nav T.aligned = .ok minted pre)
    (applied : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot amount minted total pre = .ok () post) :
    SymFrame (fun x => inSpan T.receipt.dataPtr PvRecOff.size x ∨ inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x) s post := by
  exact (((pricing_prefix_frame layout count T.receiptRun T.clockRun T.countRun T.contextRun T.navRun
    T.spotRun).trans_false_right (SymFrame.of_mulDiv64 room mint)).trans
    (apply_deposit_frame layout.receiptValid layout.vaultValid applied)).weaken fun _ h => h.elim Or.inl id

/-- Compose the dispatch floor-mint result with committed linked-Core capital credit and
    strict NAV replay on the initial and final dispatch states. The trace premises identify
    the actual pricing prefix and transfer, while the remaining premises describe byte geometry. -/
theorem dispatch_spot_no_dilution_final_nav {input : Ptr} {s s1 sPre sPost : SvmState}
    (T : DepositPricingTrace input s) {minted : UInt64} {mkts : List AccountView}
    (op : s.readU8 (T.ix.ptr + 0) = 2) (run : PercolatorVault.dispatch input s = .ok () s1)
    (layout : DepositReadLayout s T.vault T.receipt T.pfl) (count : T.nMkts.toNat ≤ 8)
    (room : 8 ≤ T.aligned.stackSp.toNat) (shares : T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0)
    (mul : Math.mulDiv64 (s.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre)
    (applyRun : pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot (s.readU64 (T.ix.ptr + 1)) minted
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost)
    (supplyLayout : DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg])
    (linked : ∀ table u, SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table → CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208) T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s.readU64 (T.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call T.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L T.perc T.pfl (s.readU64 (T.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) T.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) T.pfl (accKey table T.perc))
    (geometry : DepositNavGeometry T sPost mkts) (scan : NavScanInputs s T.vault.dataPtr T.pfl T.perc mkts T.slot)
    (beforeRoom : MathSpecs.StackRoom s 216) (afterRoom : MathSpecs.StackRoom s1 216)
    (cursors : Percolator.Verify.AbstractVaultWithdrawFull.TrailCursors
      (Percolator.Verify.AbstractVaultWithdrawFull.trailStartOf mkts) mkts s)
    (nav : T.nav.toNat = (s.readU64 (T.pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (T.pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (fit : T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat < 2 ^ 64) :
    ∃ before after,
      evalFreshPvNav T.vault.dataPtr T.pfl T.perc mkts T.slot s = .ok (T.nav, T.nav) before ∧
      evalFreshPvNav T.vault.dataPtr T.pfl T.perc mkts T.slot s1 =
        .ok (T.nav + s.readU64 (T.ix.ptr + 1), T.nav + s.readU64 (T.ix.ptr + 1)) after ∧
      s1.readU64 (T.vault.dataPtr + PvOff.totalShares) = s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted ∧
      s1.readU64 (T.pfl.dataPtr + PflOff.capital) =
        s.readU64 (T.pfl.dataPtr + PflOff.capital) + s.readU64 (T.ix.ptr + 1) ∧
      minted.toNat * vaultNavNat s T.pfl ≤
        (s.readU64 (T.ix.ptr + 1)).toNat * (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 T.pfl ≥
        (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s T.pfl ∧
      minted.toNat * vaultNavNat s1 T.pfl ≤
        (s.readU64 (T.ix.ptr + 1)).toNat * (s1.readU64 (T.vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨_, n, vault, ix, progId, receipt, pfl, perc, depositor, token, dex, mint, dexVault, tokProg,
    mCtx, nMkts, slot, navDep, ready, clock, counted, pre, navOut, aligned, amount, totSh,
    hp, hc, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    hr, hclock, hn, _, hctx, hnav, hspot, _, hreads, rfl, rfl, hmint⟩ := dispatch_spot_no_dilution T.parse op run
  cases hp.symm.trans T.parse
  cases hc.symm.trans T.cursor
  cases hc1.symm.trans T.cursor1
  cases hc2.symm.trans T.cursor2
  cases hc3.symm.trans T.cursor3
  cases hc4.symm.trans T.cursor4
  cases hc5.symm.trans T.cursor5
  cases hc6.symm.trans T.cursor6
  cases hc7.symm.trans T.cursor7
  cases hc8.symm.trans T.cursor8
  cases hr.symm.trans T.receiptRun
  cases hclock.symm.trans T.clockRun
  cases hn.symm.trans T.countRun
  cases hctx.symm.trans T.contextRun
  cases hnav.symm.trans T.navRun
  cases hspot.symm.trans T.spotRun
  obtain ⟨m, total, mintState, postState, applied, transferred, kept, _, arithmetic⟩ := hmint room
  obtain ⟨hmul, _, htotal, noOvermint, incumbent, redemption, _⟩ := arithmetic shares
  rw [(hreads layout count).2.1] at htotal noOvermint incumbent redemption
  cases hmul.symm.trans mul
  obtain rfl : total = s.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted :=
    UInt64.toNat_inj.mp (by rw [toNat_add_eq (htotal ▸ total.toNat_lt), htotal])
  cases applied.symm.trans applyRun
  have supply := (deposit_tail_supply supplyLayout transferred).trans
    (Percolator.Verify.AbstractVaultAmmRewards.compiled_pv_applyDeposit_effects
      layout.receiptValid layout.vaultValid layout.receiptVault applyRun).2.2.2.1
  have supplyNat := (congrArg UInt64.toNat supply).trans htotal
  have pricingFrame := before_transfer_frame T layout count room mul applyRun
  have early (x : Ptr) (above : STACK_MEM_HI.toNat ≤ x.toNat) (read : inSpan T.pfl.dataPtr PflOff.size x ∨
      inSpan T.pfl 88 x ∨ NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x) : sPost.mem x = s.mem x :=
    pricingFrame.mem x fun h => h.elim (Nat.not_lt_of_ge (Nat.le_trans beforeRoom.2 above))
      fun w => w.elim (geometry.receipt x read) (geometry.vault x read)
  have header0 : RegionAgreement s sPost T.pfl 88 :=
    ⟨geometry.header, fun x hx => early x (Nat.le_trans geometry.header.1 hx.1) (Or.inr (Or.inl hx))⟩
  obtain ⟨table, u, spec, frame, step, tailMeta, cfg, staged, bytes, effects⟩ :=
    deposit_tail_portfolio_credit supplyLayout layout.portfolioValid
      ((header0.readU64 (off := ABI.accDataLenOffset) (by decide)).trans scan.len) transferred
  obtain ⟨core, ⟨commit⟩, headerGeometry⟩ :=
    linked table u frame step tailMeta cfg staged bytes spec.wire spec.ok.privileges
  obtain ⟨creditWord, creditNat, portfolio⟩ := effects core commit
  rw [kept layout count] at creditWord creditNat
  have header := linked_core_committed_header_preserved core headerGeometry spec
    (Nat.le_trans step.2 supplyLayout.room.2) geometry.header
  have region {base len : Ptr} (valid : SpanValid base len)
      (read : ∀ x, inSpan base len x → NavExternalByte T.vault.dataPtr T.pfl T.perc mkts x) :
      RegionAgreement s s1 base len :=
    ⟨valid, fun x hx => (deposit_tail_byte_outside supplyLayout (Nat.le_trans valid.1 hx.1)
      (geometry.forwarded x (read x hx)) transferred).trans
        (early x (Nat.le_trans valid.1 hx.1) (Or.inr (Or.inr (read x hx))))⟩
  have inPfl {n : Nat} (fit : n < PflOff.size.toNat) := portfolio_byte_in_span layout.portfolioValid fit
  have agreement : NavByteAgreement s s1 T.vault.dataPtr T.pfl T.perc mkts :=
    ⟨layout.portfolioValid, fun n fit outside => (portfolio n fit outside).trans
        (early _ (Nat.le_trans layout.portfolioValid.1 (inPfl fit).1) (Or.inl (inPfl fit))),
      ⟨geometry.header, fun x hx => ((header.bytes x hx).trans (frame_false_above frame
        (Nat.le_trans supplyLayout.room.2 (Nat.le_trans geometry.header.1 hx.1)))).trans (header0.bytes x hx)⟩,
      region geometry.vaultKey (fun _ h => Or.inl h), region scan.percMem (fun _ h => Or.inr (Or.inl h)),
      fun m hm => region (scan.headers m hm) (fun _ h => Or.inr (Or.inr ⟨m, hm, Or.inl h⟩)),
      fun m hm => region (scan.markets m hm) (fun _ h => Or.inr (Or.inr ⟨m, hm, Or.inr h⟩))⟩
  obtain ⟨before, preNav⟩ := evalFreshPvNav_of_scan scan geometry.header geometry.vaultKey beforeRoom cursors nav
  have locked := portfolio_noncapital_region agreement.valid (off := PflOff.totalLockedMm) (width := 8)
    (by decide) (Or.inl (by decide)) agreement.portfolio
  have navAfter : vaultNavNat s1 T.pfl = T.nav.toNat + (s.readU64 (T.ix.ptr + 1)).toNat := by
    unfold vaultNavNat
    rw [creditNat, readU64_eq_of_memEqRange (Nat.le_of_lt locked.valid.2) locked.bytes, nav]
    omega
  obtain ⟨after, postNav⟩ := evalFreshPvNav_of_scan (scan.preserved agreement) geometry.header geometry.vaultKey
    afterRoom (trailCursors_preserved agreement.headers cursors) ((toNat_add_eq fit).trans navAfter.symm)
  have navBefore : vaultNavNat s T.pfl = T.nav.toNat := nav.symm
  exact ⟨before, after, preNav, postNav, supply, creditWord, navBefore ▸ noOvermint,
    navBefore ▸ navAfter ▸ supplyNat ▸ incumbent, navAfter ▸ supplyNat ▸ redemption⟩

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
