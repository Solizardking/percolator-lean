/-
  Percolator.Verify.PromiseCoreTradeFwd
  Forward existence of the compiled Core `Trade` (`Op 11`), mode 1, FULL bilateral close, incl. the off-mark
  close of #199. Every proof is closed: no hypothesis is an execution fact.
  * `tradeCore_close_fwd`: from the staged entry state the compiled `tradeCore` SUCCEEDS and ends `Closed`.
  * `core_dispatch_bilateral_reduce_close_exists`: over ANY chain and `LocalTxSetup` of the six `Trade` accounts
    meeting `TradeWire` and `CloseHyps`, compiled `Core.dispatch` returns `.ok`, the transaction is a
    `ProgramAgaveStep` (`ExitStep`) confined to the DEX, market and two portfolios, and the COMMITTED market is
    `bilatMkt` (two fewer active legs). In the run's post-state `t` both leg slots are zeroed and each
    `lockedMm` is back in `capital` (`Closed`). The portfolios are not read back from the committed chain here.
  Scope (premises, see `CloseHyps`): both legs settled (`entryK = k`, `posPnl = 0`), unreduced sides
  (`oi = rawBasis`, no ADL), both legs closed whole at one `qty`, `SyncFits` no-wrap bounds, the spread payer's
  other slots inactive or flat. Partial closes, ADL-reduced sides and unsettled legs are NOT proved here.
  The leg and header premises are stated on the records decoded from the serialized input (`S.slots.sPre`).
  * `close_witness`: the premises hold together on one concrete chain, with an off-mark price.
-/
import Percolator.Verify.PromiseCoreTradePrefixFwd

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TxForward ConstructiveChainAuto ConstructiveExitAuto
open Percolator.Verify.TypedChainComposition (route dispatch_eq_route)
/-- **`tradeCore`, mode 1, full bilateral close (incl. the off-mark close of #199).** From the staged entry state
    the compiled `tradeCore` SUCCEEDS and ends `Closed`. -/
theorem tradeCore_close_fwd {d m pL pS iL iS args kp : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    {qty px : UInt64} (u0 : Duo d m pL pS iL iS s0 s0 D M HL LL HS LS) (st : Staged s0 s args kp qty px)
    (h : CloseHyps pL pS iL iS kp s0 M HL LL HS LS qty px) :
    ∃ t, tradeCore d m pL pS args s = .ok () t ∧ Closed d m pL pS iL iS s0 t M HL LL HS LS qty px := by
  refine unitRun ?_
  obtain ⟨base, room, align, aKey, aMode, aWide, aQty, aPx⟩ := st
  have u := u0.stack q hiL hiS base
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have c := u.cl
  have actL : LL.active ≠ 0 := u0.ll ▸ h.hitL.1.1
  have actS : LS.active ≠ 0 := u0.ls ▸ h.hitS.1.1
  obtain ⟨cur, hcur⟩ : ∃ cur, s.slot = cur := ⟨_, rfl⟩
  obtain ⟨vKey, key, status, hitL, hitS, side, settled, fitL, fitS, full,
    unred, act, spread, pay, gate⟩ := h
  unfold tradeCore TradeArgs.get_mktKey TradeArgs.get_mode TradeArgs.get_allowWideClose TradeArgs.get_qty
    TradeArgs.get_execPrice TradeArgs.get_freshCtx
  repeat kt
  rw [aQty, aMode, aPx, aWide, aKey]
  ktr (decide_eq_true full.2.2)
  kt
  obtain ⟨_, t1, cert, rfl, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) align
  refine seqK (clock_eq cert.run) ?_
  have u := u.stack q hiL hiS cert.mem
  have c := u.cl
  have room := room_sub40 room sp1
  obtain ⟨v, sp0⟩ : ∃ v, t1.stackSp = v := ⟨_, rfl⟩
  have bm := base.trans_same cert.mem
  have hmL := fun (j : UInt64) (hj : j.toNat < 8) => legMatch_stack q.l bm M.marketId hj
  have hmS := fun (j : UInt64) (hj : j.toNat < 8) => legMatch_stack q.s bm M.marketId hj
  have kT : readPubkey t1 kp = LL.market := (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt vKey.2) bm
    fun x hx h => h.elim (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans vKey.1 hx.1) lt)) id).trans key.1
  have rSs : t1.readU8 (legPtrAt pS iS + Leg.sideOff) = LS.side :=
    ((Leg.get_side_ok_iff _ _ t1 t1).mp rfl).1.trans (congrArg Leg.side u.ls)
  rw [hcur]
  kt
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  ktr (by simpa using status)
  refine seqK (findLegLoop_fwd pL _ iL _ hiL ((hmL iL hiL).mpr hitL.1) fun j hj h =>
    hitL.2 j hj ((hmL j (by omega)).mp h)) ?_
  refine seqK (findLegLoop_fwd pS _ iS _ hiS ((hmS iS hiS).mpr hitS.1) fun j hj h =>
    hitS.2 j hj ((hmS j (by omega)).mp h)) ?_
  ktr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hiL),
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hiS)⟩)
  refine seqK ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market u.ll).trans kT.symm, rfl⟩) ?_
  refine seqK ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market u.ls).trans (key.2.trans kT.symm), rfl⟩) ?_
  kt
  refine seqK rfl ?_
  rw [rSs]
  ktr (by simp [side.1, side.2])
  obtain ⟨t2, run2, nM, nI, st2, -, hI2, c2, lf2⟩ := settleAndRefreshLeg_fwd q.l hiL cur false u.cl
    (room.mono (by omega)) fitL (fun _ _ => settled.1.trans (congrArg (kSideOf M) side.1).symm) settled.2.1
  refine seqK run2 ?_
  have u := u.onL q hiL hiS c2
  have room := StackStep.room_after (need := 176) (k := 40) room st2
  obtain ⟨t3, run3, nM', nI', st3, -, hI3, c3, lf3⟩ := settleAndRefreshLeg_fwd q.s hiS cur false u.cs
    (room.mono (by omega)) fitS (fun _ _ => settled.2.2.1.trans (congrArg (kSideOf M) side.2).symm) settled.2.2.2
  refine seqK run3 ?_
  have u := u.onS q hiL hiS c3
  have room := StackStep.room_after (need := 136) (k := 40) room st3
  have c := u.cl
  obtain ⟨v, sp0⟩ : ∃ v, t3.stackSp = v := ⟨_, rfl⟩
  have rSr : t3.readU64 (legPtrAt pS iS + Leg.rawBasisOff) = LS.rawBasis := by
    rw [((Leg.get_rawBasis_ok_iff _ _ t3 t3).mp rfl).1, u.ls]
    rfl
  kt
  kt
  kt
  refine seqK rfl ?_
  rw [rSr]
  kt
  kt
  simp only [syncLeg, full.1, full.2.1, ← unred.1, ← unred.2.1]
  refine seqK (sideCapAndRed_full _ _ _ full.2.2 unred.2.2.1) ?_
  refine seqK (sideCapAndRed_full _ _ _ full.2.2 unred.2.2.2) ?_
  obtain ⟨t4, run4, st4, u4⟩ := bilateralReduceCore_fwd q hiL hiS cur qty true u (room.mono (by omega))
    full.1.symm full.2.1.symm ⟨unred.2.2.1, unred.2.2.2⟩ ⟨full.1.symm ▸ full.2.2, full.2.1.symm ▸ full.2.2⟩
    ⟨full.1.symm ▸ unred.1 ▸ unred.2.2.1, full.2.1.symm ▸ unred.2.1 ▸ unred.2.2.2⟩
    (by rw [show (syncLeg HL LL M cur nM nI).rawBasis = qty from full.1, unred.1])
    (by rw [show (syncLeg HS LS M cur nM' nI').rawBasis = qty from full.2.1, unred.2.1]) act
    (lock_ok lf2 fitL.2.2.2.2.1 fitL.2.2.2.2.2) (lock_ok lf3 fitS.2.2.2.2.1 fitS.2.2.2.2.2)
  refine seqK run4 ?_
  obtain ⟨HL2, eHL⟩ : ∃ h, h = closedHdr (syncHdr HL LL nM nI) (syncLeg HL LL M cur nM nI) := ⟨_, rfl⟩
  obtain ⟨HS2, eHS⟩ : ∃ h, h = closedHdr (syncHdr HS LS nM' nI') (syncLeg HS LS M cur nM' nI') := ⟨_, rfl⟩
  rw [← eHL, ← eHS] at u4
  obtain ⟨capL, tlmL, imL⟩ := closed_facts lf2 fitL hI2 eHL
  obtain ⟨capS, tlmS, imS⟩ := closed_facts lf3 fitS hI3 eHS
  obtain ⟨t5, a, run5, -, ha, u5⟩ := applyExecSpread_fwd q.swap hiS hiL qty px u4.swap
    (StackStep.room_after (need := 8) (k := 80) (room.mono (by omega)) st4) spread (by
      rw [capS, capL]
      exact pay)
  refine seqK run5 ?_
  have u := u5.swap
  have c := u.cl
  have ha' : a.toNat = spreadNat qty px M.markPrice := ha
  have hL : PortfolioHeader.read t5 pL = (if px > M.markPrice then { HL2 with capital := HL2.capital + a }
    else { HL2 with capital := HL2.capital - a }) := u.hl
  have hS : PortfolioHeader.read t5 pS = (if px > M.markPrice then { HS2 with capital := HS2.capital - a }
    else { HS2 with capital := HS2.capital + a }) := u.hs
  have gS : px > M.markPrice → ∀ fc, px ≠ 0 → px ≠ M.markPrice → requirePortfolioIm pS fc cur t5 = .ok () t5 :=
    fun dir fc h0 hm => payer_gate pS iS fc cur _ t5 (hS.trans (ite_eq_left dir)) capS tlmS imS ha'
      (Eq.mp (ite_eq_left dir) pay).1 fitS.2.2.2.2.1 fitS.2.2.2.2.2 (Eq.mp (ite_eq_left dir) (gate h0 hm))
      (congrArg Leg.side u.ls) u.os
  have gL : ¬ px > M.markPrice → ∀ fc, px ≠ 0 → px ≠ M.markPrice → requirePortfolioIm pL fc cur t5 = .ok () t5 :=
    fun dir fc h0 hm => payer_gate pL iL fc cur _ t5 (hL.trans (ite_eq_right dir)) capL tlmL imL ha'
      (Eq.mp (ite_eq_right dir) pay).1 fitL.2.2.2.2.1 fitL.2.2.2.2.2 (Eq.mp (ite_eq_right dir) (gate h0 hm))
      (congrArg Leg.side u.ll) u.ol
  have fin : ∀ s0, MemStackOr s0 t5 (Wall2 d m pL pS iL iS) → ∃ b t, (do
      freeLegIfEmpty pL iL
      freeLegIfEmpty pS iS) t5 = .ok b t ∧ Closed d m pL pS iL iS s0 t M HL LL HS LS qty px := by
    intro s0 w0
    obtain ⟨t6, run6, rel6⟩ := freeLegIfEmpty_fwd q.l iL hiL t5
    have z6 := rel6.clear (by
      rw [u.ll]
      exact ⟨actL, rfl, rfl, settled.2.1, rfl⟩)
    have w6 : MemStackOr t5 t6 (inSpan (legPtrAt pL iL) Leg.size) := fun x hx => rel6.memory x fun k => hx (.inr k)
    obtain ⟨-, h6, -, m6⟩ := legSlotFrame q.l hiL (wholeLegWrites rel6.memory)
    have o6 := other_of q.s q.ls (fun _ k => .inr (.inr (leg_in_pfl q.l hiL k))) w6
    obtain ⟨t7, run7, rel7⟩ := freeLegIfEmpty_fwd q.s iS hiS t6
    have z7 := rel7.clear (by
      rw [o6.2 iS hiS, u.ls]
      exact ⟨actS, rfl, rfl, settled.2.2.2, rfl⟩)
    have w7 : MemStackOr t6 t7 (inSpan (legPtrAt pS iS) Leg.size) := fun x hx => rel7.memory x fun k => hx (.inr k)
    obtain ⟨-, h7, -, m7⟩ := legSlotFrame q.s hiS (wholeLegWrites rel7.memory)
    have o7 := other_of q.l (spansDisjoint_symm q.ls) (fun _ k => .inr (.inr (leg_in_pfl q.s hiS k))) w7
    refine ⟨(), t7, (bind_ok_iff ..).mpr ⟨(), t6, run6, run7⟩, (w0.weaken (wall2_sub q hiL hiS)).trans_same
      ((w6.weaken fun _ k => .inr (.inr (.inl (leg_in_pfl q.l hiL k)))).trans_same
        (w7.weaken fun _ k => .inr (.inr (.inr (leg_in_pfl q.s hiS k))))),
      m7.trans (m6.trans u.rm), (o7.2 iL hiL).trans z6, z7, ?_⟩
    rw [o7.1.trans (h6.trans hL), h7.trans (o6.1.trans hS)]
    by_cases dir : px > M.markPrice
    all_goals simp only [dir, ↓reduceIte] at pay ⊢
    · exact ⟨tlmL, tlmS, (u64_add_toNat (by omega)).trans (by omega), (u64_sub_toNat (by omega)).trans (by omega)⟩
    · exact ⟨tlmL, tlmS, (u64_sub_toNat (by omega)).trans (by omega), (u64_add_toNat (by omega)).trans (by omega)⟩
  replace fin := fin _ u.w
  ks
  simp only [show (bilatMkt M (syncLeg HL LL M cur nM nI) (syncLeg HS LS M cur nM' nI') qty).markPrice =
    M.markPrice from rfl]
  by_cases hg : (px != 0 && px != M.markPrice) = true
  · obtain ⟨h0, hm⟩ : px ≠ 0 ∧ px ≠ M.markPrice := by simpa using hg
    rw [ite_eq_left hg]
    by_cases dir : px > M.markPrice
    · rw [ite_eq_left dir]
      exact seqK (gS dir _ h0 hm) fin
    · rw [ite_eq_right dir]
      exact seqK (gL dir _ h0 hm) fin
  · rw [ite_eq_right hg]
    exact fin
section Headline
variable {c : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pL oL pS oS : Pubkey}
theorem core_dispatch_bilateral_reduce_close_exists {P : AgavePolicy} (S : LocalTxSetup c M₆ signers ix pid)
    (signed : P.Signed signers) (tag : byteArrayRead ix 0 = IxOp.trade) {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg} {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (w : TradeWire S D M HL HS) (ll : Leg.read S.slots.sPre (legPtrAt (dat S 2) iL) = LL)
    (ls : Leg.read S.slots.sPre (legPtrAt (dat S 4) iS) = LS)
    (h : CloseHyps (dat S 2) (dat S 4) iL iS (AccountView.keyPtr (ptr S 1)) S.slots.sPre M HL LL HS LS
      (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10)) :
    ∃ t mk', ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩, ⟨4, slot!⟩] t ∧
      (commitTx c M₆ signers t).accts mkt = some mk' ∧
      Market.readBytes mk'.data = bilatMkt M LL LS (byteArrayReadU64 ix 2) ∧
      Closed (dat S 0) (dat S 1) (dat S 2) (dat S 4) iL iS S.slots.sPre t M HL LL HS LS (byteArrayReadU64 ix 2)
        (byteArrayReadU64 ix 10) := by
  have z0 := Nat.le_of_eq w.size.1.symm
  have z1 := Nat.le_of_eq w.size.2.1.symm
  have z2 := Nat.le_of_eq w.size.2.2.1.symm
  have z4 := Nat.le_of_eq w.size.2.2.2.symm
  have dj := fun (i j : Fin (M₆).length) (ne : i ≠ j) (wi wj : UInt64)
      (hi : wi.toNat ≤ (S.slots.acct i).data.size) (hj : wj.toNat ≤ (S.slots.acct j).data.size) =>
    (u64_add_0 (dat S i.val) ▸ u64_add_0 (dat S j.val) ▸ S.dataDisjoint ne (oi := 0) (oj := 0) (wi := wi) (wj := wj)
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hi (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hj (Nat.le_add_right _ _))) :
      spansDisjoint (dat S i.val) wi (dat S j.val) wj)
  have vd := (S.facts 0 slot!).spanValid (w := Dex.size) z0
  have vm := (S.facts 1 slot!).spanValid (w := Market.size) z1
  have dm := dj ⟨0, slot!⟩ ⟨1, slot!⟩ (fun e => by cases e) _ _ z0 z1
  have q : QFrame (dat S 0) (dat S 1) (dat S 2) (dat S 4) :=
    ⟨⟨vd, vm, (S.facts 2 slot!).spanValid (w := PflOff.size) z2, dm,
        dj ⟨0, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) _ _ z0 z2,
        dj ⟨1, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) _ _ z1 z2⟩,
      ⟨vd, vm, (S.facts 4 slot!).spanValid (w := PflOff.size) z4, dm,
        dj ⟨0, slot!⟩ ⟨4, slot!⟩ (fun e => by cases e) _ _ z0 z4,
        dj ⟨1, slot!⟩ ⟨4, slot!⟩ (fun e => by cases e) _ _ z1 z4⟩,
      dj ⟨2, slot!⟩ ⟨4, slot!⟩ (fun e => by cases e) _ _ z2 z4⟩
  obtain ⟨t, run, cl⟩ := handleTrade_wire S w fun s args st => tradeCore_close_fwd q hiL hiS
    ⟨w.rd, w.rm, w.hl, ll, w.hs, ls, MemStackOr.refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ st h
  have len : 0 < ix.size := w.ix.1 ▸ by decide
  have byte := S.ixByte 0 len
  rw [u64_add_0] at byte
  have runD : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    (dispatch_eq_route (fwd_parseIxOnly S.slots).run (S.ixLen ▸ len)).trans
      ((congrArg (route · ACC_MEM_LO S.slots.sPre) (byte.trans tag)).trans run)
  have p : ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩, ⟨4, slot!⟩] t :=
    ⟨constructive_local_step S signed runD (cl.1.weaken fun x hx => hx.elim
      (S.dataFootprint (i := ⟨0, slot!⟩) (by simp) z0 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨1, slot!⟩) (by simp) z1 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨2, slot!⟩) (by simp) z2 x) (S.dataFootprint (i := ⟨4, slot!⟩) (by simp) z4 x))
      (by svm_slots_writable), runD⟩
  obtain ⟨mk', found, read⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market) z1
  exact ⟨t, mk', p, found, read.trans cl.2.1, cl⟩
end Headline
/-- **Non-vacuity.** On the concrete `wChain` every premise of `core_dispatch_bilateral_reduce_close_exists`
    holds with an OFF-MARK price (`200` against mark `100`, so the short side pays and passes its IM gate):
    compiled `Core.dispatch` returns `.ok` and the committed market has no active leg left. -/
theorem close_witness : ∃ t mk', Core.dispatch ACC_MEM_LO (serializeTx wChain wMetas [wk 13, wk 15] wIx (wk 1)) =
      .ok () t ∧ (commitTx wChain wMetas [wk 13, wk 15] t).accts (wk 11) = some mk' ∧
    (Market.readBytes mk'.data).activeLegs = 0 := by
  have S : LocalTxSetup wChain wMetas [wk 13, wk 15] wIx (wk 1) :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have f1 := S.facts 1 (by decide)
  have rd : Dex.read S.slots.sPre _ = Dex.readBytes wDex.data :=
    (S.facts 0 (by decide)).readStruct (svm_codec Dex) (by decide +kernel : Dex.size.toNat ≤ wDex.data.size)
  have rm : Market.read S.slots.sPre _ = wM :=
    f1.readStruct (svm_codec Market) (by decide +kernel : Market.size.toNat ≤ wMkt.data.size)
  have hl : PortfolioHeader.read S.slots.sPre _ = wH (wPfl 12 13 1) :=
    (S.facts 2 (by decide)).readStruct (svm_codec PortfolioHeader)
      (by decide +kernel : PortfolioHeader.size.toNat ≤ (wPfl 12 13 1).data.size)
  have hs : PortfolioHeader.read S.slots.sPre _ = wH (wPfl 14 15 2) :=
    (S.facts 4 (by decide)).readStruct (svm_codec PortfolioHeader)
      (by decide +kernel : PortfolioHeader.size.toNat ≤ (wPfl 14 15 2).data.size)
  have lgL : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2))
      j) = wL (wPfl 12 13 1) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 2) j ▸
    S.readArray ⟨2, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel : legLayout.totalSize ≤ (wPfl 12 13 1).data.size) (by decide) hj
  have lgS : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 4))
      j) = wL (wPfl 14 15 2) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 4) j ▸
    S.readArray ⟨4, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel : legLayout.totalSize ≤ (wPfl 14 15 2).data.size) (by decide) hj
  have w : TradeWire S (Dex.readBytes wDex.data) wM (wH (wPfl 12 13 1)) (wH (wPfl 14 15 2)) :=
    ⟨⟨by decide, by decide, by decide +kernel⟩, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel,
      rd, rm, hl, hs, by decide +kernel, by decide +kernel⟩
  have others : ∀ n : Fin 8, n.val ≠ 0 → (wL (wPfl 14 15 2) n.val).active = 0 := by decide +kernel
  have h : CloseHyps (AccountView.dataPtr (S.slots.slotPtr 2)) (AccountView.dataPtr (S.slots.slotPtr 4)) 0 0
      (AccountView.keyPtr (S.slots.slotPtr 1)) S.slots.sPre wM
      (wH (wPfl 12 13 1)) (wL (wPfl 12 13 1) 0) (wH (wPfl 14 15 2)) (wL (wPfl 14 15 2) 0)
      (byteArrayReadU64 wIx 2) (byteArrayReadU64 wIx 10) :=
    ⟨f1.keySpan, ⟨(show readPubkey _ _ = wk 11 from f1.key).trans
        (by decide +kernel : wk 11 = (wL (wPfl 12 13 1) 0).market),
        (by decide +kernel : (wL (wPfl 14 15 2) 0).market = wk 11).trans
          (by decide +kernel : wk 11 = (wL (wPfl 12 13 1) 0).market)⟩,
      .inl (by decide +kernel), ⟨by
        rw [LegMatch, lgL 0 (by decide)]
        decide +kernel, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ⟨by
        rw [LegMatch, lgS 0 (by decide)]
        decide +kernel, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, by decide +kernel, by decide +kernel,
      wFit _ (.inl rfl), wFit _ (.inr rfl), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, fun _ _ => by
        rw [ite_eq_left (by decide +kernel : byteArrayReadU64 wIx 10 > wM.markPrice)]
        exact ⟨by decide +kernel, fun j hj ne => .inl ((congrArg Leg.active (lgS j hj)).trans
          (others ⟨j.toNat, hj⟩ fun e => ne (UInt64.toNat_inj.mp e)))⟩⟩
  obtain ⟨t, mk', p, found, read, -⟩ := core_dispatch_bilateral_reduce_close_exists (P := wPolicy) S
    (fun _ _ => ⟨trivial, id⟩) (by decide) (by decide) (by decide) w (lgL 0 (by decide)) (lgS 0 (by decide)) h
  exact ⟨t, mk', p.run, found, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
