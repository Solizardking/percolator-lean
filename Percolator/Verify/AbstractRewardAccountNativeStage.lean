import Percolator.Verify.AbstractRewardAccountBurnSettle

/-!
Signed transfer marshalling (`settleTransferStage`, `settleNativeStage`) and native branch
prefix execution (`settleMid_native`, `settleTail_native`) up to `settleSinkProg`.
-/
namespace Percolator.Verify.AbstractRewardAccountNativeStage

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.CPI LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardAccountBurnSettle

private theorem bind_assoc {α β γ : Type} (m : SolanaM α)
    (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok a t => rfl
  | err code t => rfl

private def settleTransferExecStage (tp : AccountView) (accs : Ptr) (amount : UInt64)
    (decimals : UInt8) (signers : Ptr) : SolanaM SettleCall := do
  let source ← loadU64 accs 0
  let mint ← loadU64 accs 8
  let dest ← loadU64 accs 16
  let authority ← loadU64 accs 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  writeMeta metas source 1 0
  writeMeta (metas + 16) mint 0 0
  writeMeta (metas + 32) dest 1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos source
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf tp.keyPtr metas 4 data 10
  pure ⟨buf, infos, 4, signers, if signers == 0 then 0 else 1⟩

/-- Signed transfer marshalling, with no invocation or callee execution. -/
def settleTransferStage (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let sbuf ← stackAlloc 104
  storeU64 sbuf 0 esc
  storeU64 sbuf 8 tm
  storeU64 sbuf 16 sink
  storeU64 sbuf 24 au
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  storeU32 seedBuf 0 TAG_REW_AUTH
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  settleTransferExecStage tp sbuf amount decimals signersArr

private theorem settleTransfer_split (tp esc tm sink au : AccountView) (amount : UInt64)
    (decimals : UInt8) (key : Ptr) (bump : UInt8) :
    tokenTransferCheckedSigned tp esc tm sink au amount decimals TAG_REW_AUTH key bump = (do
      let args ← settleTransferStage tp esc tm sink au amount decimals key bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc) := by
  unfold tokenTransferCheckedSigned settleTransferStage settleTransferExecStage
  simp only [bind_assoc]
  rfl

/-- The native branch guards and signed transfer marshalling, stopping before invocation. -/
def settleNativeStage (n : UInt64) (cfg esc tm tp au : AccountView) (tot : UInt64)
    (bump : UInt8) : SolanaM SettleCall := do
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let sink ← AccountView.nextCursor tp
  RewardModule.requireNonDup sink
  SolanaM.require (← pubkeyEq (AccountView.keyPtr sink) (cfg.dataPtr + RewOff.burnSinkTok)) RErr.sinkMismatch
  SolanaM.require (!(← pubkeyEq esc.keyPtr (AccountView.keyPtr sink))) PErr.aliasedAccounts
  let decimals ← loadU8 cfg.dataPtr RewOff.targetDecimals
  settleTransferStage tp esc tm sink au tot decimals cfg.keyPtr bump

theorem settleNative_split (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (epId pot tot virt qp : UInt64) (bump : UInt8) :
    settleSinkProg n cfg ep esc tm tp au sink epId pot tot virt qp bump = (do
      let args ← settleNativeStage n cfg esc tm tp au tot bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc
      settleTail2 cfg ep epId pot tot virt qp) := by
  unfold settleSinkProg settleNativeStage
  simp only [settleTransfer_split, bind_assoc]

private theorem settleMid_native (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink) (I : SettleCore t cfg ep esc tm tp)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (P : SvmState → Prop)
    (finish : ∀ z2 : SvmState, FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) →
      TailMeta t z2 → StackRoom z2 457 → ∀ r : UInt64,
      r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId)) (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)) (t.readU64 (ep.dataPtr + EpochOff.virtBids))
        r (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧ P u) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧ P u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ := settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl1, hl2]
  refine seq_req I.escKey (seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_)
  rw [hl3, hl4]
  refine seq_req I.tmKey (seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_)
  rw [hl5, hl6]
  refine seq_req I.tpKey (seq_ld rfl ?_)
  rw [hl7]
  refine seq_ld rfl ?_
  rw [hl8]
  refine seq_ld rfl ?_
  rw [hl9]
  refine seq_ld rfl ?_
  rw [hl10]
  refine seq_ld rfl ?_
  rw [hl11]
  refine seq_ld rfl ?_
  rw [hl12]
  have htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0 :=
    UInt64.lt_iff_toNat_lt.mpr htotN
  rw [ite_eq_left htot]
  have hDenomN : (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
      t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := u64_add_toNat_noWrap I.denomFit
  have hFloorEq : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
          t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
    rw [hDenomN]
    unfold epochQuotePaidNat batchPayoutNat floorMulDiv
    rw [ite_eq_right (by omega : ¬ ((t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = 0))]
  have hBound : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
          t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 :=
    hFloorEq ▸ Nat.lt_of_le_of_lt (epochQuotePaid_le_pot _ _ _).1
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt
  have hNz : t.readU64 (ep.dataPtr + EpochOff.totalBids) +
      t.readU64 (ep.dataPtr + EpochOff.virtBids) ≠ 0 := fun hzh => by
    have hh := congrArg UInt64.toNat hzh
    rw [hDenomN] at hh
    simp only [UInt64.toNat_zero] at hh
    omega
  refine seq_add I.denomFit (seq_mul_meta hNz hBound hRoom1 fun r z2 hFr2 hMeta2 hrNat => ?_)
  rw [hFloorEq] at hrNat
  rw [ite_eq_right (by simp [beq_iff_eq, mode])]
  exact finish z2 (hFrW1.trans (FrW.ofFr hFr2)) (hMeta1.trans hMeta2)
    ⟨by have a1 := hFr2.1.1
        have a2 := hRoom465.1
        omega, Nat.le_trans hFr2.1.2 hRoom465.2⟩ r hrNat

theorem settleTail_native (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t : SvmState) (G : GeoS cfg ep au esc tm tp sink) (I : SettleCore t cfg ep esc tm tp)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (P : SvmState → Prop)
    (finish : ∀ z2 : SvmState, FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat) →
      TailMeta t z2 → StackRoom z2 457 → ∀ r : UInt64,
      r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId)) (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)) (t.readU64 (ep.dataPtr + EpochOff.virtBids))
        r (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧ P u) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ P u := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  have dEp := hdp.dEp
  have dEnd := hdp.dEnd
  have cEnd : EpochOff.endSlot.toNat = 88 := rfl
  have hG := G
  obtain ⟨_, _, _, _, _, _, hi, nw⟩ := hG
  unfold settleTail
  refine seq_ld rfl (seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos))
    (seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) (seq_req I.epKey (seq_ld rfl
      (seq_req (by rw [I.settled0]
                   decide) (seq_getSlot (I.room.mono (by omega)) I.align fun z1 hFr1 hMeta1 _ => ?_))))))
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  refine seq_ld rfl ?_
  rw [hFrW1.rd64 _ (by omega) fun x hx _ => by
    unfold Sp at hx
    omega]
  refine seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe)) ?_
  exact settleMid_native n cfg ep esc tm tp au sink t z1 G I hFrW1 hMeta1
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩
    ⟨by have a1 := hFr1.1.1
        have a2 := I.room.1
        omega, Nat.le_trans hFr1.1.2 I.room.2⟩ htotN mode P finish

end Percolator.Verify.AbstractRewardAccountNativeStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountNativeStage."
