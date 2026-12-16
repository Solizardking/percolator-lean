import Percolator.Verify.AbstractRewardSettleAndTraceB
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Verify
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimTail
open LeanSVM.Verify.MathSpecs Percolator.Verify.AbstractReduceOnlySeq
/-- Serialized address facts for the seven settle accounts, proved once in a
minimal context so each consumer proof keeps its own heartbeat budget. -/
structure SettleDp (cfg ep au esc tm tp sink : AccountView) : Prop where
  dEp : ep.dataPtr.toNat = ep.toNat + 88
  dCfg : cfg.dataPtr.toNat = cfg.toNat + 88
  dEsc : esc.dataPtr.toNat = esc.toNat + 88
  dTm : tm.dataPtr.toNat = tm.toNat + 88
  dTp : tp.dataPtr.toNat = tp.toNat + 88
  dSink : sink.dataPtr.toNat = sink.toNat + 88
  dAu : au.dataPtr.toNat = au.toNat + 88
  dAct : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat
  dEpAcc : (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat
  dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat
  dEnd : (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat
  dPot : (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat
  dVirt : (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat
  dTot : (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat
  dEpId : (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat
  dBump : (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat
  dBurn : (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat
  dEscPk : (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat
  dMintPk : (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat
  dTokPk : (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat
  dSinkPk : (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat
  dDec : (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat
  dEsc64 : (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat
  dEscB : (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat
  dSinkB : (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat
  dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat
  dCQ : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat
  dCB : (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat
  dRate : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat
  dRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat
  dPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat
  dTotQ : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat
  dTotB : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat
  kCfg : cfg.keyPtr.toNat = cfg.toNat + 8
  kEp : ep.keyPtr.toNat = ep.toNat + 8
  kEsc : esc.keyPtr.toNat = esc.toNat + 8
  kTm : tm.keyPtr.toNat = tm.toNat + 8
  kTp : tp.keyPtr.toNat = tp.toNat + 8
  kSink : sink.keyPtr.toNat = sink.toNat + 8
  kAu : au.keyPtr.toNat = au.toNat + 8
/-- Chunk of the settle address facts: dEp onward. -/
theorem settleDpNat (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    ep.dataPtr.toNat = ep.toNat + 88 ∧
      cfg.dataPtr.toNat = cfg.toNat + 88 ∧
      esc.dataPtr.toNat = esc.toNat + 88 ∧
      tm.dataPtr.toNat = tm.toNat + 88 ∧
      tp.dataPtr.toNat = tp.toNat + 88 ∧
      sink.dataPtr.toNat = sink.toNat + 88 ∧
      au.dataPtr.toNat = au.toNat + 88 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have mk (a : AccountView) (h : a.toNat + 88 < 2 ^ 64 := by omega) := dp_nat a h
  exact ⟨mk ep, mk cfg, mk esc, mk tm, mk tp, mk sink, mk au⟩
/-- All serialized address facts of the settle geometry, assembled from chunks. -/
theorem settleDpFacts (cfg ep au esc tm tp sink : AccountView) (G : GeoS cfg ep au esc tm tp sink) :
    SettleDp cfg ep au esc tm tp sink := by
  rcases settleDpNat cfg ep au esc tm tp sink G with ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu⟩
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have mc (off : UInt64) (h : off.toNat ≤ 400 := by decide) := dp_add cfg off (by omega)
  have me (off : UInt64) (h : off.toNat ≤ 112 := by decide) := dp_add ep off (by omega)
  have mt (a : AccountView) (h : a.toNat + 88 + 64 < 2 ^ 64 := by omega) := dp_add a 64 h
  have kp {a : AccountView} (h : a.toNat + 88 < 2 ^ 64 := by omega) : a.keyPtr.toNat = a.toNat + 8 :=
    FrameAuto.keyPtr_noWrap h
  exact ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu, mc _, mc _, me _, me _, me _, me _, me _, me _,
    mc _, mc _, mc _, mc _, mc _, mc _, mc _, mt esc, mt esc, mt sink, me _, me _, me _,
    mc _, mc _, mc _, mc _, mc _, kp, kp, kp, kp, kp, kp, kp⟩
private theorem w64_skip64 {s : SvmState} {p q v : UInt64} (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_mem_agree hq fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ hp (by
    unfold inSpanNat at hx
    omega)
private theorem w64_skip8 {s : SvmState} {p q v : UInt64} (hp : p.toNat + 8 < 2 ^ 64)
    (hd : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readU8 q = s.readU8 q :=
  readU8_eq_of_mem_agree fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ hp (by
    unfold inSpanNat at hx
    omega)
/-- Unified readback bundle for all 8 fields written by `settleWrites` plus any disjoint epoch word. -/
theorem settleWrites_readbacks (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (qPot qp tot r : UInt64) :
    let w := settleWrites cfg ep t z1 qPot qp tot r
    w.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
    w.readU64 (ep.dataPtr + EpochOff.quotePaid) = qp ∧
    w.readU64 (cfg.dataPtr + RewOff.activeQuote) = 0 ∧
    w.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp) ∧
    w.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp ∧
    w.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) =
      RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp ∧
    w.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) =
      RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot ∧
    w.readU64 (cfg.dataPtr + RewOff.reserveRateE6) = r ∧
    (∀ off : UInt64, off.toNat + 8 ≤ 112 → (off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) →
      (off.toNat + 8 ≤ 72 ∨ 80 ≤ off.toNat) → w.readU64 (ep.dataPtr + off) = z1.readU64 (ep.dataPtr + off)) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dEp := hdp.dEp
  have dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + 4 := hdp.dSet
  have dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + 72 := hdp.dQp
  have dRate : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + 344 := hdp.dRate
  have dAct : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + 360 := hdp.dAct
  have dRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + 368 := hdp.dRoll
  have dPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + 376 := hdp.dPend
  have dTotQ : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + 384 := hdp.dTotQ
  have hTotB : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + 392 := hdp.dTotB
  have h1n : (1 : UInt64).toNat = 1 := rfl
  dsimp only
  unfold settleWrites
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
    intro off hFit hNe4 hNe72
    have hOff : (ep.dataPtr + off).toNat = ep.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    iterate 7 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => mem_writeU8_outside _ _ _ _ (by
      unfold inSpanNat inSpan at *
      omega)⟩
  · iterate 7 rw [w64_skip8 (by omega) (by omega)]
    exact readU8_writeU8_same _ _ _
  all_goals repeat first
    | simp only [readU64_writeU64_same']
    | rw [w64_skip64 (by omega) (by omega) (by omega)]
theorem settlePostEpWord (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot r off : UInt64) (hFit : off.toNat + 8 ≤ 112)
    (hNe4 : off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) (hNe72 : off.toNat + 8 ≤ 72 ∨ 80 ≤ off.toNat)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + off) = t.readU64 (ep.dataPtr + off) := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have hOff := dp_add ep off (by omega)
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.2.2.2.2.2 off hFit hNe4 hNe72]
  exact hFrW1.rd64 _ (by omega) fun x hx h => h.elim
    (hWep x (sp_sub_dp hFit (by omega) hx)) fun h2 => by
      unfold Sp at hx
      omega
/-- The second half of the settle tail runs to the explicit `settleWrites` state
with the exact reserve-rate value and frame. -/
theorem settleTail2_run (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (_hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      ∃ r z1, u = { settleWrites cfg ep t z1 qPot qp tot r with
        logs := (settleWrites cfg ep t z1 qPot qp tot r).logs ++
          [s!"{EVT_SETTLE_EPOCH} {epId} {qp} {tot} {r}"] } ∧
        r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
          qPot.toNat tot.toNat virt.toNat ∧
        FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
        (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x) := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have nwC (off : UInt64) (ho : off.toNat + 8 ≤ 400) : (cfg.dataPtr + off).toNat + 8 < 2 ^ 64 := by
    have := dp_add cfg off (by omega)
    omega
  have nwE (off : UInt64) (ho : off.toNat + 8 ≤ 112) : (ep.dataPtr + off).toNat + 8 < 2 ^ 64 := by
    have := dp_add ep off (by omega)
    omega
  refine seq_sub hLe (seq_ld64 (hFr.rd64 _ (Nat.le_of_lt (nwC _ (by decide))) fun x hx =>
    hWcfg x (sp_sub_dp (by decide) (by omega) hx)) (seq_nextRate room8 hVirt3 fun r z1 hFr1 _ hrNat => ?_))
  have hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    (hFr1.2 x fun h => h.elim (fun h1 => hx (Or.inr h1)) id).trans (hFr x fun h => hx (Or.inl h))
  have hI3 := ((hFrW1.w8 (ep.dataPtr + EpochOff.settled) 1 fun _ => Or.inr).w64
    (ep.dataPtr + EpochOff.quotePaid) qp (nwE _ (by decide)) fun _ => Or.inr).w64
    (cfg.dataPtr + RewOff.activeQuote) 0 (nwC _ (by decide)) fun _ => Or.inr
  have hRd (off : UInt64) (h1 : 368 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 400) := by
    have hO := dp_add cfg off (by omega)
    have dE := dp_nat ep (by omega)
    have hActN : RewOff.activeQuote.toNat = 360 := rfl
    have hAct := dp_add cfg RewOff.activeQuote (by omega)
    exact hI3.rd64 (cfg.dataPtr + off) (by omega) fun x hx hWx => by
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (sp_sub_dp (by omega) (by omega) hx) h
      rotate_right
      · simp only [Sp] at hx h
        omega
      all_goals
        try replace h := sp_sub_dp (a := ep) (maxSz := 112) (by decide) (by omega) h
        simp only [Sp] at hx h
        omega
  refine seq_w8 (seq_w64 (seq_w64 (seq_ld64 (hRd _ (by decide) (by decide)) (seq_add
    (u64_sub_toNat_noWrap hLe ▸ rollFit) (seq_ld64 (hRd _ (by decide) (by decide)) (seq_add pendFit
    (seq_ld64 (hRd _ (by decide) (by decide)) (seq_ld64 (hRd _ (by decide) (by decide)) ?_))))))))
  iterate 5 refine seq_w64 ?_
  refine ⟨_, rfl, r, z1, rfl, by rw [hrNat, hQp, hTot, hVirt], hFrW1,
    (((((hI3.w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64
      _ _ (nwC _ (by decide)) fun _ => Or.inr).w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64
      _ _ (nwC _ (by decide)) fun _ => Or.inr).mono fun x hx => ?_⟩
  rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hWsub x h
  · exact Or.inl h
  iterate 2 exact Or.inr (Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h)))
  all_goals exact Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h))
/-- Epoch fields preserved by settlement stores (`quotePot`, `virtBids`, `totalBids`, `claimed*`). -/
abbrev PreservedEpochFieldCore (off : UInt64) : Prop :=
  (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨ (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112)
/-- `SettlePost` strengthened with preservation of every `PreservedEpochFieldCore`. -/
def FineSettlePostCore (cfg ep esc tm sink : AccountView) (s t : SvmState) : Prop :=
  SettlePost cfg ep esc tm sink s t ∧
    ∀ off, PreservedEpochFieldCore off →
      t.readU64 (ep.dataPtr + off) = s.readU64 (ep.dataPtr + off)
theorem settleTail2_succeeds_fine_core (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨u, hrun, r, z1, rfl, hrNat, hFrW1, hFrFin⟩ :=
    settleTail2_run cfg ep esc tm tp au sink epId qPot tot virt qp t z W G hFr hWsub hWcfg
      room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r
  have ew := fun off h1 h2 h3 => settlePostEpWord cfg ep esc tm tp au sink G t z1 W qPot qp tot r off
    h1 h2 h3 hFrW1 hWep
  exact ⟨_, hrun, SettlePost.logs ⟨b1, by rw [b2, hqp], congrArg UInt64.toNat b3,
    by rw [b4, u64_add_toNat_noWrap (u64_sub_toNat_noWrap hLe ▸ rollFit), u64_sub_toNat_noWrap hLe,
      congrArg UInt64.toNat hQp, hqp],
    by rw [b5, u64_add_toNat_noWrap pendFit, hqp],
    by rw [b6, satAdd64_toNat, hqp],
    by rw [b7, satAdd64_toNat, ← hTot],
    by rw [b8, hrNat, hQp, hTot, hVirt],
    ew _ (by decide) (by decide) (by decide), ew _ (by decide) (by decide) (by decide), hFrFin⟩,
    fun off field => ew off (by omega) (by omega) (by omega)⟩
theorem fr_mem {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {p : Ptr} {sz : UInt64} (hp : STACK_MEM_HI.toNat ≤ p.toNat) : memEqRange z.mem t.mem p sz :=
  fun x hx => h x (Nat.not_lt.mpr (Nat.le_trans hp hx.1))
theorem fr_dp8 {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat) (ho : off.toNat ≤ 400)
    (hnw : a.toNat + 88 + 400 < 2 ^ 64) : z.readU8 (a.dataPtr + off) = t.readU8 (a.dataPtr + off) := by
  have := dp_add a off (by omega)
  exact h _ (by omega)
theorem fr_dp64 {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat)
    (ho : off.toNat + 8 ≤ 400) (hnw : a.toNat + 88 + 400 < 2 ^ 64) :
    z.readU64 (a.dataPtr + off) = t.readU64 (a.dataPtr + off) :=
  have := dp_add a off (by omega)
  readU64_eq_of_memEqRange (by omega) (fr_mem h (by omega))
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
