import Percolator.Verify.AbstractRewardSettleAndTraceC
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
open LeanSVM.Verify.ConstructiveAuto
private theorem fr_dpPk {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat)
    (ho : off.toNat + 32 ≤ 400) (hnw : a.toNat + 88 + 400 < 2 ^ 64) :
    readPubkey z (a.dataPtr + off) = readPubkey t (a.dataPtr + off) :=
  have := dp_add a off (by omega)
  readPubkey_eq_of_memEqRange (by omega) (fr_mem h (by omega))
theorem fr_keyPk {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} (ha : STACK_MEM_HI.toNat ≤ a.toNat) (hnw : a.toNat + 88 < 2 ^ 64) :
    readPubkey z a.keyPtr = readPubkey t a.keyPtr :=
  have hkp : a.keyPtr.toNat = a.toNat + 8 := FrameAuto.keyPtr_noWrap hnw
  readPubkey_eq_of_memEqRange (by omega) (fr_mem h (by omega))
theorem seq_pkEq {p1 p2 q1 q2 : Ptr} {err : UInt64} {k : SolanaM Unit}
    {s t : SvmState} {P : SvmState → Prop}
    (h1 : readPubkey s p1 = readPubkey t q1) (h2 : readPubkey s p2 = readPubkey t q2)
    (hEq : decide (readPubkey t q1 = readPubkey t q2) = true)
    (hk : ∃ u, k s = .ok () u ∧ P u) :
    ∃ u, (pubkeyEq p1 p2 >>= fun ok => SolanaM.require ok err >>= fun _ => k) s = .ok () u ∧ P u := by
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [h1, h2]
  exact seq_req hEq hk
theorem settleTail2_of_arm (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (V : Ptr → Prop)
    (hV : ∀ x, V x → Sp esc.dataPtr 165 x ∨ Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x)
    (hFr : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat ∨ V x))
    (hRoom : StackRoom z 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r z = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨dEp, dCfg, dEsc, dTm, _, dSink, _⟩ := settleDpNat cfg ep au esc tm tp sink G
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have disj (p : Ptr) (sz : Nat) (hp : STACK_MEM_HI.toNat ≤ p.toNat)
      (hdisj : p.toNat + sz ≤ esc.dataPtr.toNat) {x : Ptr} (hx : Sp p sz x) :
      ¬ (x.toNat < STACK_MEM_HI.toNat ∨ Sp esc.dataPtr 165 x ∨
        Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x) := by
    unfold Sp at hx ⊢
    omega
  refine settleTail2_succeeds_fine_core cfg ep esc tm tp au sink _ _ _ _ _ t z _
    G (hFr.mono fun x hx => hx.elim Or.inl fun hv => Or.inr (hV x hv))
    (fun x hx => hx.elim Or.inl fun h => Or.inr (Or.inr (Or.inr h)))
    (fun _ => disj _ _ (by omega) (by omega))
    (fun _ => disj _ _ (by omega) (by omega))
    hRoom rfl rfl rfl hrNat (hrNat ▸ (epochQuotePaid_le_pot _ _ _).1) I.virt3
    (hrNat ▸ I.rollFit) (hrNat ▸ I.pendFit)
/-- Finish the sink arm in a small context, independently of the CPI transport certificate. -/
theorem settleSink_finish_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dSink := dp_nat sink (by omega)
  have dEsc := dp_nat esc (by omega)
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dSinkB := dp_add sink 64 (by omega)
  have dEscB := dp_add esc 64 (by omega)
  exact settleTail2_of_arm n cfg ep esc tm tp au sink t w G I r hrNat
    (transferBalanceWrites esc sink) (fun x h => by
      unfold transferBalanceWrites inSpan at h
      unfold Sp
      omega) hw.1 hw.2
/-- The sink-burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleSink_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  have ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have hKcfg : cfg.keyPtr.toNat = cfg.toNat + 8 := FrameAuto.keyPtr_noWrap (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have e80 : (tp + ABI.accDataLenOffset).toNat = tp.toNat + 80 := u64_add_toNat_noWrap (by omega)
  obtain ⟨SI, hn7⟩ := I.sink htotN hbN
  have hRdSinkPk : readPubkey z2 sink.keyPtr = readPubkey t sink.keyPtr :=
    fr_keyPk hFrW2 (by omega) (by omega)
  have hRdAuKey : accKey z2 au = accKey t au := fr_keyPk hFrW2 (by omega) (by omega)
  obtain ⟨w0, hrun, post⟩ := tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr)
    (tag := TAG_REW_AUTH) (bump := t.readU8 (cfg.dataPtr + RewOff.pdaBump))
    (LeanSVM.Verify.SplTransport.transfer_transport SI.spl hMetaT2 SI.base SI.linked
      (fr_mem hFrW2 (by omega)) (fr_mem hFrW2 (by omega)) (fr_mem hFrW2 (by omega))
      (fr_mem hFrW2 (by omega)) (fr_mem hFrW2 (by omega)))
    (hRoom2.mono (by decide)) ⟨by omega, by omega⟩ (hMetaT2.2.1.symm ▸ SI.callerLen)
    (by
      rw [fr_keyPk hFrW2 (a := cfg) (by omega) (by omega), hMetaT2.2.1, hRdAuKey]
      exact SI.pda) (hRdAuKey.symm ▸ SI.off)
  unfold settleSinkProg
  refine seq_req (decide_eq_true hn7) (seq_ld (nextCursor_congr SI.sinkCursor (hFrW2 _ (by omega))
    (readU64_eq_of_memEqRange (by omega) (fr_mem hFrW2 (by omega)))) ?_)
  have hMem : z2.mem sink = ABI.nonDupMarker := (hFrW2 _ (by omega)).trans (beq_iff_eq.mp SI.sinkNonDup)
  refine seq_u (Q := fun w => w = z2) ⟨z2, (AccountView.requireNonDup_ok_iff sink
    PErr.aliasedAccounts z2 z2).mpr ⟨hMem, rfl⟩, rfl⟩ fun w hw => hw ▸ ?_
  refine seq_pkEq hRdSinkPk (fr_dpPk hFrW2 (by omega) (by decide) (by omega)) SI.sinkKey
    (seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_)
  rw [fr_keyPk hFrW2 (a := esc) (by omega) (by omega), hRdSinkPk]
  exact seq_req SI.escNeSink (seq_ld8 (fr_dp8 hFrW2 (by omega) (by decide) (by omega))
    (seq_u (Q := fun w => FrW t w (fun x =>
      x.toNat < STACK_MEM_HI.toNat ∨ transferBalanceWrites esc sink x) ∧ StackRoom w 8)
    ⟨w0, hrun, fun x hx => (post.memory x hx).trans (hFrW2 x fun h => hx (Or.inl h)),
      SI.roomAfter z2 w0 hRoom2 (fun x hx => hFrW2 x (by omega)) hMetaT2 hrun⟩
    fun w hw => settleSink_finish_fine_core n cfg ep esc tm tp au sink t w G I r hrNat hw))
/-- The burn remainder of the settle midsection plus the second half. -/
def settleBurnProg (cfg ep esc tm tp au : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  tokenBurnSigned tp esc tm au tot (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp
/-- The six pubkey reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsPk (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    readPubkey z1 esc.keyPtr = readPubkey t esc.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetEscrow) =
        readPubkey t (cfg.dataPtr + RewOff.targetEscrow) ∧
      readPubkey z1 tm.keyPtr = readPubkey t tm.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetMint) =
        readPubkey t (cfg.dataPtr + RewOff.targetMint) ∧
      readPubkey z1 tp.keyPtr = readPubkey t tp.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetTokProg) =
        readPubkey t (cfg.dataPtr + RewOff.targetTokProg) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  exact ⟨fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega),
    fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega),
    fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega)⟩
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
