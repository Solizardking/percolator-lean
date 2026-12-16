import Percolator.Verify.AbstractRewardSettleAndTraceD
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
/-- The six field reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsRd (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    z1.readU64 (ep.dataPtr + EpochOff.quotePot) =
        t.readU64 (ep.dataPtr + EpochOff.quotePot) ∧
      z1.readU64 (ep.dataPtr + EpochOff.virtBids) =
        t.readU64 (ep.dataPtr + EpochOff.virtBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.totalBids) =
        t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.epochId) =
        t.readU64 (ep.dataPtr + EpochOff.epochId) ∧
      z1.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        t.readU8 (cfg.dataPtr + RewOff.pdaBump) ∧
      z1.readU8 (cfg.dataPtr + RewOff.burnMode) =
        t.readU8 (cfg.dataPtr + RewOff.burnMode) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  exact ⟨fr_dp64 hFrW1 (by omega) (by decide) (by omega), fr_dp64 hFrW1 (by omega) (by decide) (by omega),
    fr_dp64 hFrW1 (by omega) (by decide) (by omega), fr_dp64 hFrW1 (by omega) (by decide) (by omega),
    fr_dp8 hFrW1 (by omega) (by decide) (by omega), fr_dp8 hFrW1 (by omega) (by decide) (by omega)⟩
/-- The burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleBurn_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  unfold settleBurnProg
  exact seq_u (I.burn htotN hb z2 hRoom2 (fun x hx => hFrW2 x (by omega)) hMetaT2) fun w hw =>
    settleTail2_of_arm n cfg ep esc tm tp au sink t w G I r hrNat
      (fun x => Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x)
      (fun x h => h.elim (fun h1 => Or.inl (sp_sub_dp (by decide) (by omega) h1))
        (fun h1 => Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h1))))
      (fun x hx => (hw.2.2 x hx).trans (hFrW2 x fun h => hx (Or.inl h))) hw.1
/-- The zero-bid arm of the settle midsection succeeds from the framed entry
state, producing the exact `SettlePost` at zero quote paid. -/
theorem settleZero_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u :=
  settleTail2_of_arm n cfg ep esc tm tp au sink t z1 G I 0 (by
    rw [show (0 : UInt64).toNat = 0 from rfl, htot0]
    simp [epochQuotePaidNat, batchPayoutNat]) (fun _ => False) (fun _ h => h.elim)
    (fun x hx => hFrW1 x fun h => hx (Or.inl h)) hRoom1
private theorem stackRoom_of_fr {s t : SvmState} {n r1 r2 : Nat}
    (hFr : Fr s t n) (hRoom : StackRoom s r1) (hle : n + r2 ≤ r1) : StackRoom t r2 := by
  have := hFr.1.1
  have := hRoom.1
  exact ⟨by omega, Nat.le_trans hFr.1.2 hRoom.2⟩
/-- The settle remainder succeeds from the framed post-prefix state, producing
the exact `SettlePost`, in both burn arms and in the zero-bid arm. -/
theorem settleMid_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ := settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_pkEq hl1 hl2 I.escKey (seq_pkEq hl3 hl4 I.tmKey (seq_pkEq hl5 hl6 I.tpKey
    (seq_ld64 hl7 (seq_ld64 hl8 (seq_ld64 hl9 (seq_ld64 hl10 (seq_ld8 hl11 (seq_ld8 hl12 ?_))))))))
  by_cases htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0
  · have htotN := UInt64.lt_iff_toNat_lt.mp htot
    rw [ite_eq_left htot]
    have hDen := u64_add_toNat_noWrap I.denomFit
    have hFl : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) + t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
      rw [hDen]
      unfold epochQuotePaidNat batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega)]
    have hNz : t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids) ≠ 0 := fun h => by
      rw [h, UInt64.toNat_zero] at hDen
      omega
    refine seq_add I.denomFit (seq_mul_meta hNz (hFl ▸ Nat.lt_of_le_of_lt (epochQuotePaid_le_pot _ _ _).1
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt) hRoom1 fun r z2 hFr2 hMeta2 hrNat => ?_)
    rw [hFl] at hrNat
    have hFrW2 := hFrW1.trans (FrW.ofFr hFr2)
    have hMetaT2 := hMeta1.trans hMeta2
    have hRoom2 : StackRoom z2 457 := stackRoom_of_fr hFr2 hRoom465 (by decide)
    by_cases hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hb)]
      exact settleBurn_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2
        htotN hb r hrNat
    · rw [ite_eq_right (by simp [beq_iff_eq, hb])]
      exact settleSink_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2
        hRoom2 htotN hb r hrNat
  · rw [ite_eq_right htot]
    exact settleZero_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1
      (Nat.eq_zero_of_not_pos fun h => htot (UInt64.lt_iff_toNat_lt.mpr h))
/-- The settle tail succeeds from any entry state satisfying `SettleIn` under the
serialized geometry: permissionless, at `slot >= endSlot`, with the exact
`SettlePost`. The ended-epoch prefix runs inline, then the midsection. -/
theorem settleTail_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ FineSettlePostCore cfg ep esc tm sink t u := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  unfold settleTail
  refine seq_ld rfl (seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos))
    (seq_pkEq rfl rfl I.epKey (seq_ld rfl (seq_req (beq_iff_eq.mpr I.settled0)
      (seq_getSlot (I.room.mono (by omega)) I.align fun z1 hFr1 hMeta1 _ => ?_)))))
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  refine seq_ld64 (fr_dp64 hFrW1 (by omega) (by decide) (by omega))
    (seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe))
      (settleMid_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hMeta1
        (stackRoom_of_fr hFr1 I.room (by decide)) (stackRoom_of_fr hFr1 I.room (by decide))))
theorem settleTail2_succeeds (cfg ep esc tm tp au sink : AccountView)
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
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩) (settleTail2_succeeds_fine_core cfg ep esc tm tp au sink
    epId qPot tot virt qp t z W G hFr hWsub hWcfg hWep room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit)
/-- Permissionless account validation before the settle tail. No signer guard is needed. -/
structure SettleGuards (s : SvmState) (n : UInt64) (cfg ep au esc tm tp : AccountView)
    (pid : Ptr) : Prop where
  six : (n ≥ 6) = true
  nd0 : (s.readU8 cfg == ABI.nonDupMarker) = true
  nd1 : (s.readU8 ep == ABI.nonDupMarker) = true
  nd2 : (s.readU8 au == ABI.nonDupMarker) = true
  nd3 : (s.readU8 esc == ABI.nonDupMarker) = true
  nd4 : (s.readU8 tm == ABI.nonDupMarker) = true
  nd5 : (s.readU8 tp == ABI.nonDupMarker) = true
  wCfg : (s.readU8 (cfg + ABI.accIsWritableOffset) != 0) = true
  wEp : (s.readU8 (ep + ABI.accIsWritableOffset) != 0) = true
  cfgOwn : decide (readPubkey s cfg.ownerPtr = readPubkey s pid) = true
  cfgLen : (s.readU64 (cfg + ABI.accDataLenOffset) == RewOff.size) = true
  cfgMagic : (s.readU32 (cfg.dataPtr + RewOff.magic) == MAGIC_REWARD) = true
  epOwn : decide (readPubkey s ep.ownerPtr = readPubkey s pid) = true
  epLen : (s.readU64 (ep + ABI.accDataLenOffset) == EpochOff.size) = true
  epMagic : (s.readU32 (ep.dataPtr + EpochOff.magic) == MAGIC_EPOCH) = true
  epCfg : decide (readPubkey s (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr) = true
/-- The `WritesWithin` predicate specialized to a fixed, validated entry state.
Its universal closure is exactly the library's `WritesWithin`, without changing the runtime program. -/
def WritesWithinAt (W : Ptr → Prop) (m : SolanaM Unit) (s : SvmState) : Prop :=
  ∀ a u, m s = .ok a u → memEqOutside u.mem s.mem W
/-- Determinism turns the settle postcondition into the exact entry-state write certificate. -/
theorem SettlePost.writesWithinAt {cfg ep esc tm sink : AccountView} {s u : SvmState}
    {m : SolanaM Unit} (post : SettlePost cfg ep esc tm sink s u) (run : m s = .ok () u) :
    WritesWithinAt (Wsettle cfg ep esc tm sink) m s := by
  intro a v hv
  cases run.symm.trans hv
  exact post.2.2.2.2.2.2.2.2.2.2
/-- Constructive permissionless settlement at or after the end slot, with exact accounting and frame. -/
theorem handleSettleEpoch_exists_fine_core {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s := by
  obtain ⟨u, run, post⟩ : ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink s u := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    exact settleTail_succeeds_fine_core n cfg ep esc tm tp au sink s geo inputs
  exact ⟨u, run, post, post.1.writesWithinAt run⟩
theorem handleSettleEpoch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩)
    (handleSettleEpoch_exists_fine_core parse c1 c2 c3 c4 c5 guards geo inputs)
/-- Direct lift through the runtime dispatcher. Its SettleEpoch opcode is 3 (4 is ClaimQuote). -/
theorem reward_settleEpoch_dispatch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3) :
    ∃ u, RewardModule.dispatch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.dispatch input) s := by
  obtain ⟨u, run, post, -⟩ := handleSettleEpoch_exists parse c1 c2 c3 c4 c5 guards geo inputs
  have hdisp : RewardModule.dispatch input s = .ok () u := by
    unfold RewardModule.dispatch
    iterate 3 svm_fwd_step using [fwd_of_eq parse]
    simpa [op] using run
  exact ⟨u, hdisp, post, post.writesWithinAt hdisp⟩
/-- Concrete six-account ABI layout, with no signer bytes set. -/
def settleWitnessAccount (i : Nat) : AccountView :=
  ACC_MEM_LO + UInt64.ofNat ([8, 10744, 21192, 31528, 42032, 52456, 62792][i]!)
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
