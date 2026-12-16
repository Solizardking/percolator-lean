import Percolator.Verify.AbstractLiqMultiExistsB
namespace Percolator.Verify.AbstractLiqMultiExistsC
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB LeanSVM.Verify.HandlerAuto AbstractLiqMultiExistsA AbstractLiqMultiExistsB
/-- Any `SiblingMarketAt` from entry `sIn` stays valid and yields a `SuppliedLiveLeg` at `u` whenever `u` differs from
`sIn` by an `Op17Wall` mutation on `(d, m, p, leg_i)` followed by `freshSetup` and pure-stack checks. -/
theorem sibling_supplied_at {d m p : Ptr} (pf : PFrame d m p) {mkt : AccountView}
    {pid slot trailStart trailCnt i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    {sIn t u : SvmState} (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i)))
    (hb : Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False)) (roomT : StackRoom t 208)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) → ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (mktFactsPost : hsib.mkt_j = mkt → LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (tImFit : hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      let Hu := PortfolioHeader.read u p
      (if Hu.totalMm ≥ Lj.cachedMm then Hu.totalMm - Lj.cachedMm else 0).toNat + newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if Hu.totalIm ≥ Lj.cachedIm then Hu.totalIm - Lj.cachedIm else 0).toNat + newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ Hu.totalLockedMm.toNat ∧ Hu.capital.toNat + Hu.totalLockedMm.toNat < 2 ^ 64) :
    Nonempty (SuppliedLiveLeg p (legPtrAt p j) (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u) ∧
    (Leg.read u (legPtrAt p j)).lastRefreshSlot = slot := by
  obtain ⟨-, -, -, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  obtain ⟨u0, u8, u16, u24, u32, uhead, hbelowMem⟩ := freshSetup_below_reads roomT hb
  have wallAll : MemStackOr sIn u (Op17Wall d m p (legPtrAt p i)) :=
    (wT.trans_same (amem.weaken fun _ => False.elim)).trans_same (hbelowMem.weaken fun _ hf => hf.elim)
  have hLegU : Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl wallAll fun _ hx => legPtrAt_disj_op17Wall pf hi hj hne hx
  obtain ⟨hvl1, hvl2⟩ := (pf.leg hj).vl
  have h104 : Leg.size.toNat = 104 := rfl
  have hmo : Leg.marketOff.toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hno : (legPtrAt p j + Leg.marketOff).toNat = (legPtrAt p j).toNat + 16 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [hmo])
  have hLegKeyValid : SpanValid (legPtrAt p j + Leg.marketOff) 32 := ⟨by omega, by omega⟩
  have hLegKeyDisj : ∀ x, inSpan (legPtrAt p j + Leg.marketOff) 32 x → ¬ Op17Wall d m p (legPtrAt p i) x := fun x hx =>
    legPtrAt_disj_op17Wall pf hi hj hne ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have hLegKeyEq : readPubkey u (legPtrAt p j + Leg.marketOff) = readPubkey sIn (legPtrAt p j + Leg.marketOff) :=
    congrArg Leg.market hLegU
  have hmktKeyU : readPubkey u (AccountView.keyPtr mkt) = readPubkey sIn (AccountView.keyPtr mkt) :=
    memStackOr_readPubkey wallAll mktHdrValid.1 fun _ hx => mktHdr _ (Or.inl hx)
  refine ⟨?_, (congrArg Leg.lastRefreshSlot hLegU).trans hsib.stamp⟩
  rcases hsib.route with ⟨hmEq, hkeySame⟩ | ⟨hneM, hkeyDiff, hcntPos, htrail, htrailSafe, htrailDisj⟩
  · refine ⟨⟨mkt, mkt, ?_, Or.inl ⟨hmEq ▸ hsib.nz, rfl⟩, hmEq ▸ hsib.nz, ?_⟩⟩
    · rw [u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_eq _ _ mkt u uhead (hmktKeyU.trans (hkeySame.trans hLegKeyEq.symm))
    · rw [u0]
      exact mktFactsPost hmEq
  · have hMktJU : Market.read u (AccountView.dataPtr hsib.mkt_j) = Market.read sIn (AccountView.dataPtr hsib.mkt_j) :=
      Market.read_eq_of_memStackOr hsib.mktValid wallAll fun _ hx => htrailDisj _ (Or.inl hx)
    have hOwnU := memStackOr_readPubkey wallAll hsib.ownValid fun _ hx => htrailDisj _ (Or.inr (Or.inr (Or.inl hx)))
    have hPidU := memStackOr_readPubkey wallAll mktHdrValid.2.2.2 fun _ hx => mktHdr _ (Or.inr (Or.inr (Or.inr hx)))
    have hLenU := memStackOr_readU64 wallAll hsib.lenValid fun _ hx => htrailDisj _ (Or.inr (Or.inr (Or.inr hx)))
    refine ⟨⟨hsib.mkt_j, 0, ?_, Or.inr ⟨rfl, ?_, ?_⟩, hsib.nz, ?_⟩⟩
    · rw [u16, u8, ite_eq_left (by decide)]
      exact findMktInArrLoop_one_ne _ _ mkt u uhead fun e => hkeyDiff (hmktKeyU.symm.trans (e.trans hLegKeyEq))
    · rw [u32]
      exact UInt64.lt_iff_toNat_lt.mpr hcntPos
    · rw [u24, u32]
      exact findMktInTrailLoop_congr wallAll trailStart _ hsib.mkt_j trailCnt htrailSafe
        hLegKeyValid.1 (Nat.le_of_lt hLegKeyValid.2) hLegKeyDisj htrail
    · rw [u0]
      obtain ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩ := hsib.facts
      obtain ⟨f1, f2, f3, f4⟩ := tImFit hneM
      exact ⟨vl, hOwnU.trans (own.trans hPidU.symm), hLenU.trans sz, hMktJU ▸ magic, hLegU ▸ os,
        hLegU ▸ pos, hLegU ▸ bk, hLegU ▸ hMktJU ▸ entry, hMktJU ▸ oracle, hMktJU ▸ hLegU ▸ post,
        hLegU ▸ hMktJU ▸ mm, hLegU ▸ hMktJU ▸ ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1,
          fits.2.2.2.2.1, f1, f2, f3, f4⟩⟩
/-- Multi-leg freshness scan over ALL 8 leg slots (`0..7`), succeeding for any valid mix of active open
target/sibling legs on `mkt` and trailing markets while preserving `Ctx`, `Below`, and stack headroom. -/
theorem checkAllLegsFreshLoop_multiLeg_exists {d m p : Ptr} (pf : PFrame d m p) {mkt : AccountView}
    {pid slot trailStart trailCnt i : UInt64} (hi : i.toNat < 8) {s0 sIn t : SvmState} {D : Dex} {M' : Market}
    {H' : PortfolioHeader} {L' : Leg} (ct : Ctx s0 t d m p (legPtrAt p i) D M' H' L')
    (wT : MemStackOr sIn t (Op17Wall d m p (legPtrAt p i))) {rem : Nat} (roomT : StackRoom t (256 + rem))
    (targetStamp : L'.lastRefreshSlot = slot)
    (targetSupplied : ∀ u, Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      Nonempty (SuppliedLiveLeg p (legPtrAt p i) (freshSetupState mkt pid trailStart trailCnt t).stackSp slot u))
    (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      let lj := Leg.read sIn (legPtrAt p j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT → SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (sibSameMkt : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn), hsib.mkt_j = mkt → ∀ u,
      Below (freshSetupState mkt pid trailStart trailCnt t) u (fun _ => False) →
      LiveMarketFacts p (legPtrAt p j) mkt pid slot u)
    (sibTrailFit : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      ∀ (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn), hsib.mkt_j ≠ mkt →
      let Lj := Leg.read sIn (legPtrAt p j)
      let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
      (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat + newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
      (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat + newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
      Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧ H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
      inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) → ¬ Op17Wall d m p (legPtrAt p i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32) :
    let a := freshSetupState mkt pid trailStart trailCnt t
    ∃ b, checkAllLegsFreshLoop p a.stackSp slot 0 false a = .ok () b ∧
      Ctx s0 b d m p (legPtrAt p i) D M' H' L' ∧ Below a b (fun _ => False) ∧ StackRoom b rem := by
  let a := freshSetupState mkt pid trailStart trailCnt t
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists mkt pid trailStart trailCnt t (roomT.mono (by omega))
  have aroom : StackRoom a (208 + rem) := StackStep.room_after (roomT.mono (by omega)) ast
  let P (n : Nat) (u : SvmState) : Prop :=
    Ctx s0 u d m p (legPtrAt p i) D M' H' L' ∧ Below a u (fun _ => False) ∧ StackRoom u (208 + rem - n * 24)
  have sibLegEq {j : UInt64} {u : SvmState} (hj : j.toNat < 8) (jne : j ≠ i) (hu : P j.toNat u) :
      Leg.read u (legPtrAt p j) = Leg.read sIn (legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (pf.leg hj).vl ((wT.trans_same (amem.weaken fun _ => False.elim)).trans_same
      ((MemBelowSpOr.to_memStackOr hu.2.1.1 aroom.2).weaken fun _ hf => hf.elim))
      fun _ hx => legPtrAt_disj_op17Wall pf hi hj jne hx
  obtain ⟨b, run, post⟩ := checkAllLegsFreshLoop_live_exists p a.stackSp slot 0 a P
    ⟨ct.stackOnly (pf.leg hi) (amem.weaken fun _ => False.elim), ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩,
      by simpa only [UInt64.toNat_zero, Nat.zero_mul, Nat.sub_zero] using aroom⟩ nz
    (fun _ _ _ _ hu => ⟨hu.1, hu.2.1, hu.2.2.mono (by omega)⟩)
    (fun _ _ _ hj hu => hu.2.2.mono (by omega))
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · exact jeq ▸ hu.1.rl ▸ targetStamp
      · rw [sibLegEq hj jeq hu] at ha hs ⊢
        exact (siblings j hj jeq ha hs).stamp)
    (fun j u _ hj hu ha hs => by
      by_cases jeq : j = i
      · exact jeq ▸ targetSupplied u hu.2.1
      · have hLegU := sibLegEq hj jeq hu
        have hsib := siblings j hj jeq (hLegU ▸ ha) (hLegU ▸ hs)
        exact (sibling_supplied_at pf hi hj jeq hsib wT hu.2.1 (roomT.mono (by omega)) mktHdr mktHdrValid
          (fun h => sibSameMkt j hj jeq hsib h u hu.2.1) (fun hneM => hu.1.rh ▸ sibTrailFit j hj jeq hsib hneM)).1)
    (fun j _ _ _ hj hu run step =>
      ⟨hu.1.stackOnly (pf.leg hi) step.2.1, hu.2.1.trans (verifyLegMktFresh_belowSp (hu.2.2.mono (by omega)) run),
       StackStep.room_after (need := 208 + rem - (j.toNat + 1) * 24) (k := 24) (hu.2.2.mono (by omega)) step.1⟩)
  simp only [UInt64.toNat_zero, Nat.max_eq_right (Nat.zero_le 8)] at post
  exact ⟨b, run, post.1, post.2.1, post.2.2.mono (by omega)⟩
theorem ctx_set_Market_status {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt8) :
    ∃ s', Market.set_status m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with status := v } H L :=
  let ⟨rd, wr⟩ := Market.read_after_set_status m v s _ f.vm rfl
  ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩
theorem ite_unit_k {β : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : SolanaM β} {s s1 s2 : SvmState} {y : β}
    (h1 : (if c then a else pure ()) s = .ok () s1) (h2 : k s1 = .ok y s2) :
    (if c then a >>= fun _ => k else k) s = .ok y s2 := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte] at h1 ⊢
  · exact bind_step h1 h2
  · exact ((pure_ok_iff ..).mp h1).2 ▸ h2
theorem ite_act_k {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {k : SolanaM β} {s s1 s2 : SvmState} {y : β}
    (h1 : (if c then a >>= fun _ => pure () else pure ()) s = .ok () s1) (h2 : k s1 = .ok y s2) :
    (if c then a >>= fun _ => k else k) s = .ok y s2 := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte] at h1 ⊢
  · obtain ⟨_, _, ha, hp⟩ := (bind_ok_iff ..).mp h1
    exact bind_step ha (((pure_ok_iff ..).mp hp).2 ▸ h2)
  · exact ((pure_ok_iff ..).mp h1).2 ▸ h2
theorem ctx_mkt_sub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M M' : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Market.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Market.fieldSpans) (v : UInt64)
    {fld : Market → UInt64} (hf : ∀ u, fld (Market.read u m) = u.readU64 (m + off)) (hv : v.toNat ≤ (fld M).toNat)
    (hAfter : ∀ r s', subU64At m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s') :
    ∃ r s', subU64At m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L :=
  let ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off) (delta := v) (s := s)
    (by simpa only [← hf, c.rm] using hv)
  let ⟨rd, w⟩ := hAfter r s' hk
  ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩
theorem ctx_mkt_add {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M M' : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Market.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Market.fieldSpans) (v : UInt64)
    {fld : Market → UInt64} (hf : ∀ u, fld (Market.read u m) = u.readU64 (m + off))
    (hv : (fld M).toNat + v.toNat < 2 ^ 64) (hAfter : ∀ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s') :
    ∃ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L :=
  let ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off) (delta := v) (s := s)
    (by simpa only [← hf, c.rm] using hv)
  let ⟨rd, w⟩ := hAfter r s' hk
  ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩
theorem ctx_dex_add {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D D' : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Dex.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Dex.fieldSpans) (v : UInt64)
    {fld : Dex → UInt64} (hf : ∀ u, fld (Dex.read u d) = u.readU64 (d + off)) (hv : (fld D).toNat + v.toNat < 2 ^ 64)
    (hAfter : ∀ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s') :
    ∃ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L :=
  let ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off) (delta := v) (s := s)
    (by simpa only [← hf, c.rd] using hv)
  let ⟨rd, w⟩ := hAfter r s' hk
  ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩
theorem ctx_dex_sub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D D' : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Dex.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Dex.fieldSpans) (v : UInt64)
    {fld : Dex → UInt64} (hf : ∀ u, fld (Dex.read u d) = u.readU64 (d + off)) (hv : v.toNat ≤ (fld D).toNat)
    (hAfter : ∀ r s', subU64At d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s') :
    ∃ r s', subU64At d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L :=
  let ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off) (delta := v) (s := s)
    (by simpa only [← hf, c.rd] using hv)
  let ⟨rd, w⟩ := hAfter r s' hk
  ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩
/-- Market record after `creditMarketFromLoser d m capDeb`. -/
def creditMkt (M : Market) (capDeb : UInt64) : Market :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
           cumRepaid := if repay > 0 then M.cumRepaid + repay else M.cumRepaid, realizedPool := M.realizedPool + toR }
/-- DEX record after `creditMarketFromLoser d m capDeb`. -/
def creditDex (D : Dex) (M : Market) (capDeb : UInt64) : Dex :=
  let repay := if capDeb < M.insFronted then capDeb else M.insFronted
  let toR := capDeb - repay
  { D with totalInsurance := D.totalInsurance + repay, totalResidual := D.totalResidual + toR }
theorem minU_zero_left (x : UInt64) : (if (0 : UInt64) < x then (0 : UInt64) else x) = 0 :=
  if h : 0 < x then ite_eq_left h else (ite_eq_right h).trans (u64_eq_zero_of_not_pos h)
theorem creditMkt_zero (M : Market) : creditMkt M 0 = M := by simp [creditMkt, minU_zero_left]
end Percolator.Verify.AbstractLiqMultiExistsC
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsC."
