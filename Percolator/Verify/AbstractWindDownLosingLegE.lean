import Percolator.Verify.AbstractWindDownLosingLegD

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
local macro "peel_settle_open " c:ident L:ident M:ident hs:ident hr:ident : tactic =>
  `(tactic| (
    have hact : (($L).side != SIDE_FLAT && decide (($L).rawBasis > 0)) = true := by
      simpa [UInt64.lt_iff_toNat_lt] using And.intro $hs $hr
    unfold Core.Kernels.settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side ($c).rl) (bind_step (fieldRun Leg.rawBasis ($c).rl)
      (bind_step (fieldRun Leg.posPnl ($c).rl) ?_))
    rw [ite_eq_left hact]
    refine bind_step (load_sideSel _ _ ($L).side Market.kLongOff Market.kShortOff ($M).kLong ($M).kShort
      (congrArg Market.kLong ($c).rm) (congrArg Market.kShort ($c).rm)) (bind_step (fieldRun Leg.entryK ($c).rl) ?_)))
/-- `settleAndRefreshLeg` on a non-losing open leg (`L.entryK ≤ kSideOf L M`) in `STATUS_WINDDOWN`. -/
theorem settle_nonlosing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M }
        (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M }
          M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  by_cases hg : kSideOf L M > L.entryK
  · obtain ⟨rg, sA, hrg, stA, memA⟩ := mulDiv64Sat_ok_clean L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, _⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly (pf.leg hi) memA
    obtain ⟨_, sB, hcs⟩ : ∃ r t, Core.Kernels.creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec (pf.leg hi) _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    have cAB := (cA.trans cB).cc rfl (by rw [← hwin]) rfl rfl
    obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ := finK_win_tail pf hi curSlot (kSideOf L M)
      (L.posPnl + winGain L M) 0 cAB
      ((StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) stA).of_sp_eq spB) hSt hs hr hF
    refine ⟨s', nM, nI, ?_, hnM, hnI, cFin, (stA.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
    peel_settle_open c L M hs hr
    exact ite_eq_left hg ▸ bind_step hrg (bind_step (hwin ▸ hcs) hTail)
  · obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      finK_win_tail pf hi curSlot (kSideOf L M) L.posPnl 0 c (hSp.mono (by omega)) hSt hs hr hF
    refine ⟨s', nM, nI, ?_, hnM, hnI, by simpa only [winGain, ite_eq_right hg, UInt64.add_zero] using cFin,
      stTail.mono (by omega), hLF⟩
    peel_settle_open c L M hs hr
    exact (ite_eq_right hg).symm ▸ (ite_eq_right (UInt64.not_lt.mpr hk)).symm ▸ hTail

local macro "peel_verify_fresh " s:ident L:ident M:ident hL:ident hM:ident hOwn:ident hLen:ident hMag:ident : tactic =>
  `(tactic| (
    unfold Core.Kernels.verifyLegFreshAgainstMkt
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨$hOwn, rfl⟩)
      (bind_step (a := ($s).readU64 _) (t := $s) rfl (bind_step (guard (beq_iff_eq.mpr $hLen))
      (bind_step (fieldRun Market.magic $hM) (bind_step (guard (beq_iff_eq.mpr $hMag))
      (bind_step (fieldRun Leg.side $hL) (bind_step (load_sideSel $s (AccountView.dataPtr _) ($L).side
        Market.kLongOff Market.kShortOff ($M).kLong ($M).kShort
        (congrArg Market.kLong $hM) (congrArg Market.kShort $hM))
      (bind_step (fieldRun Leg.entryK $hL) (bind_step (fieldRun Leg.bankruptMark $hL) ?_))))))))))

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a solvent/refreshed leg
    (`bk = 0`, `entryK = kSide`, `lastOracleSlot ≠ curSlot ∨ postOracle = 1`, `cachedMm = expMm`),
    even on an arbitrarily stale oracle in `STATUS_WINDDOWN`. -/
theorem verifyLegFreshAgainstMkt_solvent_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size) (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hbk : L.bankruptMark = 0)
    (hK : L.entryK = kSideOf L M) (hOrac : M.lastOracleSlot ≠ curSlot ∨ L.postOracle = 1)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (hSp : StackRoom s 24)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, sA, hEffRun, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (hSp.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA
  obtain ⟨nM, sB, hCmRun, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ hE1) (value ▸ hDm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA hCmRun
  have mmNat := newMargin_toNat value mVal rfl
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmNat
  have mmOk : (L.cachedMm == if (decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true then M.minMm else nM) =
      true := beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hCm, ← mmNat]))
  have hLC := (Leg.read_eq_of_memStackOr hvL (memA.trans_same memB) (by simp)).trans hL
  refine ⟨sB, ?_, (stA.trans stB).mono (by omega), memA.trans_same memB⟩
  peel_verify_fresh s L M hL hM hOwn hLen hMagic
  rw [ite_eq_left (by simp [hbk])]
  have hOrB : ((M.lastOracleSlot != curSlot) || (L.postOracle == 1)) = true :=
    (Bool.or_eq_true _ _).mpr (hOrac.elim (Or.inl ∘ bne_iff_ne.mpr) (Or.inr ∘ beq_iff_eq.mpr))
  exact bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hK))
    (bind_step (fieldRun Market.lastOracleSlot hM) (bind_step (fieldRun Leg.postOracle hL)
      (bind_step (guard hOrB) (bind_step (fieldRun Leg.rawBasis hL)
        (bind_step (load_sideSel s (AccountView.dataPtr mkt) L.side Market.oiLongOff Market.oiShortOff
            M.oiLong M.oiShort (congrArg Market.oiLong hM) (congrArg Market.oiShort hM))
          (bind_step (load_sideSel s (AccountView.dataPtr mkt) L.side Market.rawBasisLongOff Market.rawBasisShortOff
              M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong hM) (congrArg Market.rawBasisShort hM))
            (bind_step (fieldRun Market.markPrice hM) (bind_step (fieldRun Market.mmBps hM)
              (bind_step (fieldRun Market.minMm hM) (bind_step (fieldRun Market.imBps hM)
                (bind_step hEffRun (bind_step hCmRun (bind_step (fieldRun Leg.cachedMm hLC)
                  (bind_step (guard mmOk) rfl)))))))))))))))

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a bankrupt-marked leg
    (`bk ≠ 0`, `entryK > kSide`, `loss > posPnl + capital + lockedMm`). -/
theorem verifyLegFreshAgainstMkt_bankrupt_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid pflData PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hH : PortfolioHeader.read s pflData = H)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hbk : L.bankruptMark ≠ 0) (hLt : kSideOf L M < L.entryK)
    (hAvail : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M := (UInt64.ofNat_toNat (x := lossV)).symm.trans (congrArg UInt64.ofNat hLossNat)
  have hLA := (Leg.read_eq_of_memStackOr hvL hLossMem (by simp)).trans hL
  have hHA := (PortfolioHeader.read_eq_of_memStackOr hvH hLossMem (by simp)).trans hH
  have hAvailV : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLossEq ▸ hAvail
  have hFit1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) lossV.toNat_lt
  have hFit2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 := by
    rw [u64_add_toNat hFit1]
    exact Nat.lt_of_le_of_lt (by omega) lossV.toNat_lt
  have hGt : L.posPnl + H.capital + L.lockedMm < lossV := UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_add_toNat hFit2, u64_add_toNat hFit1]
    exact hAvailV)
  refine ⟨sA, ?_, hLossStep.1.mono (by omega), hLossMem⟩
  peel_verify_fresh s L M hL hM hOwn hLen hMagic
  rw [ite_eq_right (by simpa [beq_iff_eq] using hbk)]
  exact bind_step (guard (decide_eq_true hLt)) (bind_step (fieldRun Leg.rawBasis hL) (bind_step hCeil
    (bind_step (fieldRun Leg.posPnl hLA) (bind_step (fieldRun PortfolioHeader.capital hHA)
      (bind_step (checkedAdd64_succeeds _ _ sA hFit1) (bind_step (fieldRun Leg.lockedMm hLA)
        (bind_step (checkedAdd64_succeeds _ _ sA hFit2) (guard (decide_eq_true hGt)))))))))

private theorem slot_hdr_spanValid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {i : Fin n} (hnd : b.nonDup i = true) :
    SpanValid (b.slotPtr i.val) 88 :=
  have hInfo := b.slot_info hnd
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hInfo.1,
   Nat.lt_of_le_of_lt (by
     change _ + (88 : Nat) ≤ _
     omega) hInfo.2.1⟩

private theorem slot_hdr_nonDup_mark {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    s.readU8 (b.slotPtr i.val) = ABI.nonDupMarker :=
  ((u64_add_0 (b.slotPtr i.val) ▸ (hHdr.readU8 (slot_hdr_spanValid hnd) (off := 0) (by decide))).symm).trans
    (b.slot_info hnd).2.2.1

theorem nextCursor_of_hdrUnchanged {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} {i : Fin n}
    (hi : i.val < metas.length) (hnd : b.nonDup i = true) (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    AccountView.nextCursor (b.slotPtr i.val) s = .ok (b.slotPtr (i.val + 1)) s := by
  exact LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree
    ((u64_add_0 (b.slotPtr i.val) ▸ hHdr.readU8 (slot_hdr_spanValid hnd) (off := 0) (by decide)).symm)
    (fun _ => (hHdr.readU64 (slot_hdr_spanValid hnd) (by decide)).symm) (b.nextCursor_at hi)

private theorem findMktInTrailLoop_step {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    ∀ rem k : Nat, k + rem = trailing.length → k ≤ r.val →
      Core.Kernels.findMktInTrailLoop (b.slotPtr (3 + k)) lpKey (UInt64.ofNat rem) s =
        .ok (b.slotPtr (3 + r.val)) s
  | 0, _, _, _ => by omega
  | rem' + 1, k, hSum, hLe => by
    have hkLt : k < trailing.length := by omega
    have h64 : 3 + trailing.length < 2 ^ 64 :=
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, hmLen] using hLen : b.specs.length = _) ▸
        b.validInput.lenLt64
    have hfit1 : rem' + 1 < 2 ^ 64 := by omega
    let idxFin : Fin n := ⟨3 + k, by omega⟩
    have hKeyAt : readPubkey s (AccountView.keyPtr (b.slotPtr (3 + k))) = trailing[k] :=
      (b.slot_hdr_info_of_unchanged (hNd idxFin) (hHdr idxFin)).1.trans (hKeys ⟨k, hkLt⟩)
    rw [Core.Kernels.findMktInTrailLoop, dite_eq_left (u64_ofNat_pos (Nat.succ_pos _) hfit1)]
    refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr (slot_hdr_nonDup_mark (hNd idxFin) (hHdr idxFin)))]
    by_cases heq : k = r.val
    · subst heq
      exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true (hKeyAt.trans hMatch.symm)).symm, rfl⟩) rfl
    · have hNePk : trailing[k] ≠ trailing[r.val] :=
        (List.pairwise_iff_getElem.mp hTrailNd) k r.val hkLt r.isLt (Nat.lt_of_le_of_ne hLe heq)
      have hNext := nextCursor_of_hdrUnchanged (i := idxFin) (by omega) (hNd idxFin) (hHdr idxFin)
      rw [show (3 + k) + 1 = 3 + (k + 1) from by omega] at hNext
      have hSub1 : UInt64.ofNat (rem' + 1) - 1 = UInt64.ofNat rem' :=
        u64_ofNat_sub_eq (Nat.succ_le_succ (Nat.zero_le _)) hfit1
      rw [hSub1]
      exact bind_step ((pubkeyEq_ok_iff ..).mpr
          ⟨(decide_eq_false fun e => hNePk (hKeyAt.symm.trans (e.trans hMatch))).symm, rfl⟩)
        (by
          rw [ite_eq_right (by decide)]
          exact bind_step hNext (findMktInTrailLoop_step trailing hLen hmLen hNd hHdr hKeys hTrailNd lpKey r hMatch
            rem' (k + 1) (by omega) (by omega)))

/-- `findMktInTrailLoop` resolves any market key present in `trailing` to its exact slot pointer. -/
theorem findMktInTrailLoop_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    Core.Kernels.findMktInTrailLoop (b.slotPtr 3) lpKey (UInt64.ofNat trailing.length) s =
      .ok (b.slotPtr (3 + r.val)) s := by
  simpa only [Nat.add_zero] using findMktInTrailLoop_step trailing hLen hmLen hNd hHdr hKeys hTrailNd
    lpKey r hMatch trailing.length 0 (Nat.zero_add _) (Nat.zero_le _)

private theorem close_floor_run {a b d : UInt64} {s : SvmState} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  exact ⟨t, ((UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)) ▸ run,
    memStackOr_false_of_stack mem, stack⟩

theorem close_deriveAdl_run (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · exact ⟨s, by simp [Core.Kernels.deriveAdlU64, wdAdl, stop], MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr fun h => stop (Or.inr h)))
  have prod := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at prod
  obtain ⟨t, run, mem, _⟩ := close_floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul prod) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

theorem close_oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := close_floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
