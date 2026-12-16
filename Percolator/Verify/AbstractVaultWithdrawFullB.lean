import Percolator.Verify.AbstractVaultWithdrawFullA
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
/-! ### 2. Generalized `loadFreshPvNav` for `0 ≤ k ≤ 8` Open LP Legs -/
/-- Effective raw basis after ADL scaling, matching `verifyLegMarketEntryKLoop`. -/
def expectedEffRaw (rawB oiSide rawSide : UInt64) : UInt64 :=
  if rawSide == 0 then 0
  else if oiSide >= rawSide then rawB
  else UInt64.ofNat (ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat)
/-- Pure margin-floor computation matching `pvComputeMarginWithAdlFloor`. -/
def expectedMarginWithAdlFloor (effQty oi raw markPrice bps floor : UInt64) : UInt64 :=
  if effQty == 0 then 0
  else
    let r1 := ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat
    let r0 := ceilMulDiv r1 bps.toNat BPS_DEN.toNat
    let r := r0 + (pvAdlDustMargin effQty oi raw).toNat
    let r64 := UInt64.ofNat r
    if r64 < floor then floor else r64
/-- Read-level freshness, ADL, and margin coherence between an open leg `lp` and matching market `m`. -/
structure LegMarketFresh (m : AccountView) (lp percKey curSlot : Ptr) (mode : UInt8) (s : SvmState) : Prop where
  nd : s.readU8 m = ABI.nonDupMarker
  key : readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)
  own : readPubkey s (AccountView.ownerPtr m) = readPubkey s percKey
  dlen : s.readU64 (m + ABI.accDataLenOffset) = MktOff.size
  magic : s.readU32 (AccountView.dataPtr m + MktOff.magic) = MAGIC_MARKET
  entryK : s.readU64 (lp + LegOff.entryK) = s.readU64 (AccountView.dataPtr m +
    (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  fStrict : (mode == 1 || (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = true →
    s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) = curSlot ∧ s.readU8 (lp + LegOff.postOracle) = 1
  fLax : (mode == 1 || (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = false →
    s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1
  fit1 : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    effRaw ≠ 0 → ceilMulDiv effRaw.toNat (s.readU64 (AccountView.dataPtr m + MktOff.markPrice)).toNat
      POS_SCALE.toNat < 2 ^ 64
  fit2 : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    let markP := s.readU64 (AccountView.dataPtr m + MktOff.markPrice)
    let mmBps := s.readU64 (AccountView.dataPtr m + MktOff.mmBps)
    let r1 := ceilMulDiv effRaw.toNat markP.toNat POS_SCALE.toNat
    effRaw ≠ 0 → ceilMulDiv r1 mmBps.toNat BPS_DEN.toNat + (pvAdlDustMargin effRaw oiSide rawSide).toNat < 2 ^ 64
  cachedMm : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    let markP := s.readU64 (AccountView.dataPtr m + MktOff.markPrice)
    let mmBps := s.readU64 (AccountView.dataPtr m + MktOff.mmBps)
    let minMm := s.readU64 (AccountView.dataPtr m + MktOff.minMm)
    let expMm0 := expectedMarginWithAdlFloor effRaw oiSide rawSide markP mmBps minMm
    let expMm := if rawB > 0 && expMm0 < minMm then minMm else expMm0
    s.readU64 (lp + LegOff.cachedMm) = expMm
theorem LegMarketFresh.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {m : AccountView} {lp percKey curSlot : Ptr} {mode : UInt8}
    (mm : inAccMem m 88) (mmD : inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (mlp : inAccMem lp LegOff.size.toNat) (mp : inAccMem percKey 32)
    (avM : CpiBufAuto.Avoids m 88 W) (avMD : CpiBufAuto.Avoids (AccountView.dataPtr m) MktOff.size W)
    (avL : CpiBufAuto.Avoids lp LegOff.size W) (avP : CpiBufAuto.Avoids percKey 32 W)
    (lmf : LegMarketFresh m lp percKey curSlot mode s) : LegMarketFresh m lp percKey curSlot mode t := by
  have r8m {off : Ptr} (ho : off.toNat + 1 ≤ MktOff.size.toNat) := rd8_sub f mmD avMD ho
  have r64m {off : Ptr} (ho : off.toNat + 8 ≤ MktOff.size.toNat) := rd64_sub f mmD avMD ho
  have r8l {off : Ptr} (ho : off.toNat + 1 ≤ LegOff.size.toNat) := rd8_sub f mlp avL ho
  have r64l {off : Ptr} (ho : off.toNat + 8 ≤ LegOff.size.toNat) := rd64_sub f mlp avL ho
  have rSide {o1 o2 : Ptr} (h1 : o1.toNat + 8 ≤ MktOff.size.toNat) (h2 : o2.toNat + 8 ≤ MktOff.size.toNat) :
      t.readU64 (AccountView.dataPtr m + (if s.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) =
      s.readU64 (AccountView.dataPtr m + (if s.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) := by
    split
    · exact r64m h1
    · exact r64m h2
  refine ⟨hdr_b0_eq f mm avM ▸ lmf.nd,
    (hdr_key_eq f mm avM).trans (lmf.key.trans (rdPk_sub f mlp avL (off := LegOff.market) (by decide)).symm),
    (hdr_own_eq f mm avM).trans (lmf.own.trans (CpiBufAuto.readPubkey_outside_writes f mp avP).symm),
    (hdr_dlen_eq f mm avM).trans lmf.dlen,
    (rd32_sub f mmD avMD (off := MktOff.magic) (by decide)).trans lmf.magic, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [r8m, r64m, r8l, r64l, rSide]
    cases lmf
    assumption
theorem computeMargin_ok (effQty oi raw markPrice bps floor : UInt64) (s : SvmState)
    (room : StackRoom s 16)
    (fit1 : effQty ≠ 0 → ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat < 2 ^ 64)
    (fit2 : effQty ≠ 0 →
      ceilMulDiv (ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat) bps.toNat BPS_DEN.toNat +
        (pvAdlDustMargin effQty oi raw).toNat < 2 ^ 64) :
    ∃ t, pvComputeMarginWithAdlFloor effQty oi raw markPrice bps floor s =
      .ok (expectedMarginWithAdlFloor effQty oi raw markPrice bps floor) t ∧ LocalStackRun 16 s t := by
  unfold pvComputeMarginWithAdlFloor expectedMarginWithAdlFloor
  split
  · exact ⟨s, rfl, LocalStackRun.refl s 16⟩
  · rename_i hz
    have hne : effQty ≠ 0 := fun h => by simp [h] at hz
    obtain ⟨r1, t1, h1, v1, ls1⟩ := mulDiv64Ceil_local (by decide : POS_SCALE ≠ 0) (fit1 hne) (room.mono (by omega))
    have b2 : ceilMulDiv r1.toNat bps.toNat BPS_DEN.toNat < 2 ^ 64 :=
      v1 ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fit2 hne)
    obtain ⟨r0, t2, h2, v0, ls2⟩ := mulDiv64Ceil_local (by decide : BPS_DEN ≠ 0) b2
      (ls1.step.room_after (room.mono (by omega)))
    have hadd : r0.toNat + (pvAdlDustMargin effQty oi raw).toNat < 2 ^ 64 := v0 ▸ v1 ▸ fit2 hne
    have eqSum : r0 + pvAdlDustMargin effQty oi raw =
        UInt64.ofNat (ceilMulDiv (ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat)
          bps.toNat BPS_DEN.toNat + (pvAdlDustMargin effQty oi raw).toNat) :=
      UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap hadd, u64_ofNat_toNat_lt (fit2 hne), v0, v1])
    refine ⟨t2, ?_, ls1.trans ls2⟩
    rw [bind_okV h1, bind_okV h2, bind_okV (checkedAdd64_succeeds _ _ t2 hadd), eqSum]
    rfl
private theorem verifyLeg_match {m : AccountView} {lp percKey curSlot rem : UInt64} {mode : UInt8}
    {s : SvmState} (hrem : rem > 0) (room : StackRoom s 24) (mlp : inAccMem lp LegOff.size.toNat)
    (h : LegMarketFresh m lp percKey curSlot mode s) :
    ∃ t, verifyLegMarketEntryKLoop m lp percKey curSlot rem mode s = .ok () t ∧ LocalStackRun 24 s t := by
  rw [verifyLegMarketEntryKLoop, dite_eq_left hrem]
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
  let rawSide := s.readU64 (AccountView.dataPtr m +
    (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
  obtain ⟨t1, ht1, ls1⟩ : ∃ t1, (∀ K : UInt64 → SolanaM Unit, (if rawSide == 0 then pure 0 >>= K
      else if oiSide >= rawSide then pure rawB >>= K
      else LeanSVM.Math.mulDiv64Ceil rawB oiSide rawSide >>= K) s = K (expectedEffRaw rawB oiSide rawSide) t1) ∧
      LocalStackRun 8 s t1 := by
    unfold expectedEffRaw
    iterate 2
      split
      exact ⟨s, fun _ => rfl, LocalStackRun.refl s 8⟩
    rename_i hrs hge
    have bnd : ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (ceilMulDiv_le_left _ _ _
        (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))) rawB.toNat_lt
    obtain ⟨r, t1, hr, vr, ls1⟩ := mulDiv64Ceil_local (fun e => by simp [e] at hrs) bnd (room.mono (by omega))
    have er : r = UInt64.ofNat (ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat) :=
      UInt64.toNat_inj.mp (by rw [vr, u64_ofNat_toNat_lt bnd])
    exact ⟨t1, fun _ => er ▸ bind_okV hr, ls1⟩
  obtain ⟨t2, ht2, ls2⟩ := computeMargin_ok _ _ _ _ _ (s.readU64 (AccountView.dataPtr m + MktOff.minMm)) t1
    (ls1.step.room_after (room.mono (by omega))) h.fit1 h.fit2
  have ls := ls1.trans ls2
  refine ⟨t2, ?_, ls⟩
  refine (bind_okV (nd_ok h.nd)).trans ((bind_okV (pkEq_true_ok h.key)).trans ((bind_okV (pkEq_true_ok h.own)).trans
    ((bind_okV (require_succeeds _ _ s rfl)).trans ((bind_okV rfl).trans
    ((bind_okV (req_beq_ok h.dlen _ s)).trans ((bind_okV rfl).trans ((bind_okV (req_beq_ok h.magic _ s)).trans
    ((bind_okV rfl).trans ((bind_okV rfl).trans ((bind_okV rfl).trans
    ((bind_okV (req_beq_ok h.entryK _ s)).trans ((bind_okV rfl).trans ((bind_okV rfl).trans ?_)))))))))))))
  by_cases hs : (mode == 1 ||
      (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = true
  case' pos =>
    rw [ite_eq_left hs]
    refine (bind_okV (req_beq_ok (h.fStrict hs).1 _ s)).trans ((bind_okV rfl).trans
      ((bind_okV (req_beq_ok (h.fStrict hs).2 _ s)).trans ?_))
  case' neg =>
    rw [ite_eq_right hs]
    refine (bind_okV rfl).trans ((bind_okV (require_succeeds _ _ s
      (by simpa using h.fLax (Bool.eq_false_iff.mpr hs)))).trans ?_)
  all_goals exact (ht1 _).trans ((bind_okV ht2).trans ((bind_okV rfl).trans ((bind_okV (req_beq_ok
    ((ls.readU64 (inAccMem_sub mlp (off := LegOff.cachedMm) (w := 8) (by decide))).trans h.cachedMm) _ t2)).trans rfl)))
theorem verifyLegMarketEntryKLoop_ok {mktStart lp percKey curSlot rem : UInt64} {mode : UInt8}
    {s : SvmState} (mkts : List AccountView) (hc : TrailCursors mktStart mkts s)
    (hlen : rem.toNat = mkts.length) (room : StackRoom s 24) (mlp : inAccMem lp LegOff.size.toNat)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hex : ∃ m ∈ mkts, accKey s m = readPubkey s (lp + LegOff.market))
    (hf : ∀ m ∈ mkts, accKey s m = readPubkey s (lp + LegOff.market) → LegMarketFresh m lp percKey curSlot mode s) :
    ∃ t, verifyLegMarketEntryKLoop mktStart lp percKey curSlot rem mode s = .ok () t ∧ LocalStackRun 24 s t := by
  induction mkts generalizing mktStart rem with
  | nil =>
    obtain ⟨_, hm, -⟩ := hex
    simp at hm
  | cons m0 rest ih =>
    have hrem : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (hlen ▸ Nat.succ_pos _)
    obtain rfl : mktStart = m0 := by
      cases rest with
      | nil => exact hc
      | cons _ _ => exact hc.1
    by_cases hmatch : accKey s mktStart = readPubkey s (lp + LegOff.market)
    · exact verifyLeg_match hrem room mlp (hf mktStart (by simp) hmatch)
    · obtain ⟨x, hx, heq⟩ := hex
      have hx' := (List.mem_cons.mp hx).resolve_left fun e => hmatch (e ▸ heq)
      cases rest with
      | nil => cases hx'
      | cons m1 tl =>
        have hsub : (rem - 1).toNat = (m1 :: tl).length := by
          rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (hlen ▸ Nat.succ_pos _)), hlen]
          rfl
        obtain ⟨t, ht, ls⟩ := ih hc.2.2 hsub (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) ⟨x, hx', heq⟩
          (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        refine ⟨t, ?_, ls⟩
        rw [verifyLegMarketEntryKLoop, dite_eq_left hrem]
        exact (bind_okV (nd_ok (hnd mktStart (by simp)))).trans ((bind_okV ((pubkeyEq_ok_iff _ _ _ s s).mpr
          ⟨(decide_eq_false hmatch).symm, rfl⟩)).trans ((bind_okV hc.2.1).trans ht))
/-- Sum of `posPnl` across active legs `[idx .. 7]` of a portfolio `fData`. -/
def posPnlFrom (fData : Ptr) (s : SvmState) : Nat → Nat
  | idx =>
    if _h : idx < 8 then
      let lp := fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride
      let contrib := if s.readU8 (lp + LegOff.active) != 0 then (s.readU64 (lp + LegOff.posPnl)).toNat else 0
      contrib + posPnlFrom fData s (idx + 1)
    else 0
termination_by idx => 8 - idx
/-- Total unclaimed positive PnL summed over all 8 leg slots of `fData`. -/
def posPnlSumAt (s : SvmState) (fData : Ptr) : Nat :=
  posPnlFrom fData s 0
theorem posPnlFrom_ge8 (fData : Ptr) (s : SvmState) {idx : Nat} (h : 8 ≤ idx) : posPnlFrom fData s idx = 0 := by
  rw [posPnlFrom, dite_eq_right (by omega)]
theorem posPnlFrom_lt8 (fData : Ptr) (s : SvmState) {idx : Nat} (h : idx < 8) :
    posPnlFrom fData s idx =
      (if s.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) != 0
        then (s.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl)).toNat
        else 0) + posPnlFrom fData s (idx + 1) := by
  rw [posPnlFrom, dite_eq_left h]
theorem legPtr_sub {fData : Ptr} (mP : inAccMem fData PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    fData.toNat ≤ (fData + PflOff.headerSize + j * PflOff.legStride).toNat ∧
      (fData + PflOff.headerSize + j * PflOff.legStride).toNat + LegOff.size.toNat ≤
        fData.toNat + PflOff.size.toNat := by
  have m2 := mP.2
  have eH : PflOff.headerSize.toNat = 144 := rfl
  have eS : PflOff.legStride.toNat = 104 := rfl
  have eP : PflOff.size.toNat = 976 := rfl
  have eL : LegOff.size.toNat = 104 := rfl
  have hm : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, eS, Nat.mod_eq_of_lt (by omega)]
  have s1 := u64_add_toNat_noWrap (a := fData) (b := PflOff.headerSize) (by omega)
  have s2 := u64_add_toNat_noWrap (a := fData + PflOff.headerSize) (b := j * PflOff.legStride) (by omega)
  omega
theorem legPtr_inAccMem {fData : Ptr} (mP : inAccMem fData PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    inAccMem (fData + PflOff.headerSize + j * PflOff.legStride) LegOff.size.toNat :=
  ⟨Nat.le_trans mP.1 (legPtr_sub mP hj).1, Nat.lt_of_le_of_lt (legPtr_sub mP hj).2 mP.2⟩
theorem posPnlFrom_mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {fData : Ptr} (mP : inAccMem fData PflOff.size.toNat) (avP : CpiBufAuto.Avoids fData PflOff.size W) :
    ∀ idx : Nat, posPnlFrom fData t idx = posPnlFrom fData s idx := by
  intro idx
  by_cases hlt : idx < 8
  · rw [posPnlFrom_lt8 _ t hlt, posPnlFrom_lt8 _ s hlt]
    have hj : (UInt64.ofNat idx).toNat < 8 := by rwa [u64_ofNat_toNat_lt (by omega)]
    have mlp := legPtr_inAccMem mP hj
    have avL := av_sub avP (legPtr_sub mP hj).1 (legPtr_sub mP hj).2
    rw [rd8_sub f mlp avL (off := LegOff.active) (by decide),
      rd64_sub f mlp avL (off := LegOff.posPnl) (by decide), posPnlFrom_mem_frame f mP avP (idx + 1)]
  · rw [posPnlFrom_ge8 _ t (by omega), posPnlFrom_ge8 _ s (by omega)]
termination_by idx => 8 - idx
theorem posPnlFrom_local_frame {k : Nat} {s t : SvmState} {fData : Ptr} (h : LocalStackRun k s t)
    (mP : inAccMem fData PflOff.size.toNat) : ∀ idx : Nat, posPnlFrom fData t idx = posPnlFrom fData s idx :=
  posPnlFrom_mem_frame h.frame mP av_false
/-- Per-leg freshness condition for all active non-flat legs of a portfolio `fData`. -/
def PflLegsFresh (fData percKey curSlot : Ptr) (mode : UInt8) (mkts : List AccountView)
    (s : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) ≠ 0 →
    s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.lastRefreshSlot) = curSlot ∧
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.bankruptMark) = 0 ∧
      (∃ m ∈ mkts, accKey s m = readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market)) ∧
      (∀ m ∈ mkts, accKey s m = readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market) →
        LegMarketFresh m (fData + PflOff.headerSize + j * PflOff.legStride) percKey curSlot mode s)
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
