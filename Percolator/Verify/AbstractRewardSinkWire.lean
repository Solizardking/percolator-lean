import Percolator.Verify.AbstractRewardSinkSbuf
/-!
Complete marshalling of `settleNativeStage` (`burnMode ≠ 0`) into `SinkStagePost`.
-/
namespace Percolator.Verify.AbstractRewardSinkWire
open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountNativeStage
open Percolator.Verify.AbstractRewardSettleAndTrace Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardSinkPre Percolator.Verify.AbstractRewardSinkSbuf
theorem marshalSink {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {n : UInt64} {z : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z) (hn7 : (n ≥ 7) = true) :
    let B0 := sinkBuf z
    let S0 := sinkSbuf z
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let D0 := (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals)
    let b0 := (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)
    ∃ w, settleNativeStage n (v L.cfgKey) (v L.targetEscrowKey) m p au N0 b0 z =
      .ok ⟨B0, B0 + 104, 4, S0 + 88, 1⟩ w ∧
      SinkStagePost z w (v L.cfgKey) (v L.targetEscrowKey) m p y au N0 D0 b0 := by
  dsimp only
  obtain ⟨hS, hB, hSubEq, hHi, hLo⟩ := sinkBuf_arith hz
  obtain ⟨o0, o1, o2, o3, o4, o5, hGeoHi, hGeoNw⟩ := pre.geo
  obtain ⟨u1, hu1, sc1, cg1, pda1, r0, r1, r2, r3⟩ :=
    sbufStage hz (v L.targetEscrowKey) m y au (v L.cfgKey).keyPtr
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))
  have h344k : (344 : UInt64).toNat = 344 := rfl
  have hU1sp : u1.stackSp.toNat = (sinkSbuf z).toNat := congrArg UInt64.toNat sc1.sp
  have bg1 : CpiScratchBudget u1 344 (sinkBuf z) :=
    ⟨⟨by omega, by omega⟩, UInt64.lt_iff_toNat_lt.mpr (by omega),
      by
        rw [sc1.sp]
        exact hSubEq.symm⟩
  let D := sinkLayout z (v L.targetEscrowKey) m y au
  have fit : D.Fits (sinkBuf z) u1.stackSp := by
    rw [sc1.sp]
    have hf := bg1.fits_metasFirst (entries := D.entries) (views := D.views)
      (groups := sinkSbuf z + 88) (count := 1)
      (by simp [D, metasFirstLayout])
      (by simp [D, metasFirstLayout])
      (by simp [D, metasFirstLayout])
    rw [sc1.sp] at hf
    exact hf
  have mems : ∀ x ∈ D.views, WireAuto.CpiBufAuto.inAccMem x 88 := by
    intro x hx
    change x ∈ [v L.targetEscrowKey, m, y, au] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals exact ⟨by omega, by omega⟩
  have sc2_0 : CpiScratchFrame (sinkBuf z) u1.stackSp u1 { u1 with stackSp := sinkBuf z } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨s2, hOp, sc2, br2, _⟩ := bg1.op_u64_seq sc2_0 328 12
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)) (by decide)
  obtain ⟨s3, hDec⟩ := storeU8_ok (sinkBuf z + 328) 9
    ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals)) s2
  have h328 := TokenCpiBridge.u64_add_val (a := sinkBuf z) (b := 328) (k := 328) rfl (by omega)
  have h337 := TokenCpiBridge.u64_add_val (a := sinkBuf z + 328) (b := 9) (k := 9) rfl (by omega)
  have hDecOut : ∀ x, ¬ inSpanNat (sinkBuf z + 328 + 9) 1 x → s3.mem x = s2.mem x := by
    cases hDec
    intro x hx
    change (if x == sinkBuf z + 328 + 9 then _ else s2.mem x) = s2.mem x
    have hne : x ≠ sinkBuf z + 328 + 9 := by
      intro h
      subst h
      exact hx ⟨by omega, by omega⟩
    simp [beq_false_of_ne hne]
  have sc3 : CpiScratchFrame (sinkBuf z) u1.stackSp u1 s3 := by
    cases hDec
    exact sc2.stepSpan (by omega) rfl rfl rfl rfl rfl rfl rfl hDecOut
  have hlen9 : ([12] ++ u64ToLeBytes
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))).length = 9 := by
    simp [u64ToLeBytes]
  have br3 : BytesReady s3 (sinkBuf z + 328)
      ([12] ++ u64ToLeBytes ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) :=
    br2.preserve hDecOut fun x hx => by
      rw [hlen9] at hx
      unfold inSpanNat at hx ⊢
      omega
  have dec3 : s3.mem (sinkBuf z + 328 + 9) =
      (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals) := by
    cases hDec
    change (if sinkBuf z + 328 + 9 == sinkBuf z + 328 + 9 then _ else _) = _
    simp
  obtain ⟨sM, hM⟩ := writeMetasList_ok D.entries (sinkBuf z + 40) s3
  obtain ⟨sI, hI⟩ := writeInfosList_ok D.views (sinkBuf z + 104) sM
  obtain ⟨w, hX⟩ := writeInstruction_ok (sinkBuf z) p.keyPtr (sinkBuf z + 40) 4 (sinkBuf z + 328) 10 sI
  have wins : ∀ x ∈ D.views, AccWindow x := fun x hx => AccWindow.of_inAccMem88 (mems x hx)
  obtain ⟨wire, -, scX, wMem⟩ := bg1.marshal_metasFirst_within (L := D) (wAll := 328)
    (kM := 40) (kI := 104) (wM := 64) (wI := 224) p ⟨sinkBuf z + 328, 10⟩ fit sc3 wins
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hM hI hX
  have hIx := bg1.hi0 (w := 40) (by decide)
  have hdr := IxHdrReady.of_write hIx hX
  have wMem' : ∀ x, ¬ inSpanNat (sinkBuf z) 328 x → w.mem x = s3.mem x := by
    simpa only [u64_add_0] using wMem
  have brW : BytesReady w (sinkBuf z + 328)
      ([12] ++ u64ToLeBytes ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))) :=
    br3.preserve wMem' fun x hx => by
      rw [hlen9] at hx
      unfold inSpanNat at hx ⊢
      omega
  have decW : w.mem (sinkBuf z + 328 + 9) =
      (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals) :=
    (wMem' _ (fun h => by
      unfold inSpanNat at h
      omega)).trans dec3
  have scFull : CpiScratchFrame (sinkBuf z) z.stackSp z w :=
    ⟨scX.sp, scX.handler.trans sc1.handler, scX.caller.trans sc1.caller,
      scX.txAlloc.trans sc1.txAlloc, scX.slot.trans sc1.slot, scX.trace.trans sc1.trace,
      scX.privileges.trans sc1.privileges, fun x hx => by
        have h1 : x.toNat < (sinkBuf z).toNat ∨ u1.stackSp.toNat ≤ x.toNat := by
          rw [sc1.sp]
          omega
        have h2 : x.toNat < (sinkSbuf z).toNat ∨ z.stackSp.toNat ≤ x.toNat := by omega
        exact (scX.outside x h1).trans (sc1.outside x h2)⟩
  have hOpCfg : CpiStaging.CfgKept u1 s2 := by
    obtain ⟨_, s1', ha, hb⟩ := (bind_ok_iff ..).mp hOp
    exact ((CpiStaging.CfgKept.storeU64 hb).trans (CpiStaging.CfgKept.storeU8 ha)).trans
      ⟨rfl, rfl, rfl⟩
  have cgW : CpiStaging.CfgKept z w :=
    (CpiStaging.CfgKept.writeInstruction hX).trans
      ((CpiStaging.CfgKept.writeInfosList _ _ hI).trans
        ((CpiStaging.CfgKept.writeMetasList _ _ hM).trans
          ((CpiStaging.CfgKept.storeU8 hDec).trans (hOpCfg.trans cg1))))
  have pdaW : SplTokenSpecs.Pda3BufAt w (sinkSbuf z + 32) TAG_REW_AUTH (v L.cfgKey).keyPtr
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) := by
    have hS32 := TokenCpiBridge.u64_add_val (a := sinkSbuf z) (b := 32) (k := 32) rfl (by omega)
    exact pdaBuf_preserve pda1 (by omega) fun x hx => scX.outside x (by
      rw [sc1.sp]
      unfold inSpanNat at hx
      omega)
  have hInfEq : expectedCpiInfosList u1 (sinkBuf z + 104) D.views =
      expectedCpiInfosList z (sinkBuf z + 104) D.views := by
    have eqAcc (acc : AccountView) (hlo : STACK_MEM_HI.toNat ≤ acc.toNat)
        (hnw : acc.toNat + 88 < 2 ^ 64) (ip : Ptr) :
        expectedCpiInfo u1 ip acc = expectedCpiInfo z ip acc := by
      unfold expectedCpiInfo
      have h80 := accSpanOfBounds (acc := acc) (off := 80) (w := 8) hlo (by svm_frame_arith)
      have h1 := accSpanOfBounds (acc := acc) (off := 1) (w := 1) hlo (by svm_frame_arith)
      have h2 := accSpanOfBounds (acc := acc) (off := 2) (w := 1) hlo (by svm_frame_arith)
      change CpiAccountInfo.mk ip acc.keyPtr (acc + 72) (u1.readU64 (acc + 80)) acc.dataPtr
          acc.ownerPtr (u1.mem (acc + 1) != 0) (u1.mem (acc + 2) != 0) = _
      rw [readU64_eq_of_mem_agree h80.2 fun x hx =>
          sc1.outside x (Or.inr (Nat.le_trans hHi (Nat.le_trans h80.1 hx.1))),
        sc1.outside (acc + 1) (Or.inr (Nat.le_trans hHi h1.1)),
        sc1.outside (acc + 2) (Or.inr (Nat.le_trans hHi h2.1))]
    simp only [D, metasFirstLayout, expectedCpiInfosList]
    rw [eqAcc (v L.targetEscrowKey) (by omega) (by omega),
      eqAcc m (by omega) (by omega), eqAcc y (by omega) (by omega), eqAcc au (by omega) (by omega)]
  have metasW : MetasReady w (sinkBuf z + 40) D.entries := by
    have hm := wire.metas
    change decodeCpiMetas w.mem (w.readU64 (sinkBuf z + 8)) (w.readU64 (sinkBuf z + 16)).toNat = _ at hm
    rw [hdr.2.2.1, hdr.2.2.2.1] at hm
    exact ⟨Nat.le_trans fit.metasBounds.2 fit.stackLimit, hm⟩
  have infosW : InfosReady z w (sinkBuf z + 104) D.views := by
    have hi' := wire.infos
    change decodeCpiInfos w.mem (sinkBuf z + 104) 4 =
      expectedCpiInfosList u1 (sinkBuf z + 104) D.views at hi'
    rw [hInfEq] at hi'
    exact ⟨wire.infosEnd, hi'⟩
  have specW : CpiInvokeSpec z w D.call p ⟨sinkBuf z + 328, 10⟩ D.entries D.views :=
    CpiInvokeSpec.of_slices scFull metasW infosW hdr
  have hS88nz : (sinkSbuf z + 88 == 0) = false := by
    have h0k : (0 : UInt64).toNat = 0 := rfl
    have ha := TokenCpiBridge.u64_add_val (a := sinkSbuf z) (b := 88) (k := 88) rfl (by omega)
    exact beq_false_of_ne (fun h => by
      have := congrArg UInt64.toNat h
      omega)
  refine ⟨w, ?_, ⟨scFull, cgW, hdr, specW, brW, decW, pdaW⟩⟩
  have hTp8 : z.readU8 p = (t.serialize L c).readU8 p := hz.accMem p (by omega)
  have hTp64 : z.readU64 (p + ABI.accDataLenOffset) =
      (t.serialize L c).readU64 (p + ABI.accDataLenOffset) := by
    have hs := accSpanOfBounds (acc := p) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
    exact burnReadU64_z hz _ hs.1 hs.2
  have hCur := nextCursor_congr pre.sinkCursor hTp8 hTp64
  have hYnd : z.mem y = ABI.nonDupMarker :=
    (hz.accMem y (by omega)).trans (beq_iff_eq.mp pre.sinkNonDup)
  have pkEq {q : Ptr} (hs : STACK_MEM_HI.toNat ≤ q.toNat ∧ q.toNat + 32 ≤ 2 ^ 64) :
      readPubkey z q = readPubkey (t.serialize L c) q :=
    readPubkey_eq_of_mem_agree hs.2 fun x hx => hz.accMem x (Nat.le_trans hs.1 hx.1)
  have hYpk : readPubkey z y.keyPtr = readPubkey (t.serialize L c) y.keyPtr :=
    pkEq (accSpanOfBounds (acc := y) (off := 8) (w := 32) (by omega) (by svm_frame_arith))
  have hCfgSink : readPubkey z ((v L.cfgKey).dataPtr + RewOff.burnSinkTok) =
      readPubkey (t.serialize L c) ((v L.cfgKey).dataPtr + RewOff.burnSinkTok) :=
    pkEq (accDataSpan (acc := v L.cfgKey) (off := RewOff.burnSinkTok) (w := 32) (by omega) (by svm_frame_arith))
  have hEscPk : readPubkey z (v L.targetEscrowKey).keyPtr =
      readPubkey (t.serialize L c) (v L.targetEscrowKey).keyPtr :=
    pkEq (accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32) (by omega) (by svm_frame_arith))
  have hNeEY : decide (readPubkey z (v L.targetEscrowKey).keyPtr = readPubkey z y.keyPtr) = false := by
    have hnd := pre.keysNodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    apply decide_eq_false
    rw [hEscPk, hYpk]
    exact hnd.1.2.1
  have hDecZ : z.readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals) =
      (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals) :=
    hz.accMem _ (accDataSpan (acc := v L.cfgKey) (off := RewOff.targetDecimals) (w := 1)
      (by omega) (by svm_frame_arith)).1
  unfold settleNativeStage
  refine (bind_ok_iff ..).mpr ⟨(), z, by simp [SolanaM.require, hn7, SolanaM.pure], ?_⟩
  refine (bind_ok_iff ..).mpr ⟨y, z, hCur, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), z,
    (AccountView.requireNonDup_ok_iff y PErr.aliasedAccounts z z).mpr ⟨hYnd, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨true, z, (pubkeyEq_ok_iff ..).mpr ⟨by
    rw [hYpk, hCfgSink, pre.sinkCfgKey]
    exact (decide_eq_true rfl).symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), z, by simp [SolanaM.require, SolanaM.pure], ?_⟩
  refine (bind_ok_iff ..).mpr ⟨false, z, (pubkeyEq_ok_iff ..).mpr ⟨hNeEY.symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), z, by simp [SolanaM.require, SolanaM.pure], ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals),
    z, by
      change SvmStep.ok (z.readU8 _) z = _
      rw [hDecZ], ?_⟩
  refine (settleTransferStage_eq_norm ..).trans ?_
  unfold sinkTransferNorm
  obtain ⟨_, a1, e1, hu⟩ := (bind_ok_iff ..).mp hu1
  obtain ⟨_, a2, e2, hu⟩ := (bind_ok_iff ..).mp hu
  obtain ⟨_, a3, e3, hu⟩ := (bind_ok_iff ..).mp hu
  obtain ⟨_, a4, e4, hu⟩ := (bind_ok_iff ..).mp hu
  refine (bind_ok_iff ..).mpr ⟨sinkSbuf z, { z with stackSp := sinkSbuf z }, rfl, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), a1, e1, (bind_ok_iff ..).mpr ⟨(), a2, e2,
    (bind_ok_iff ..).mpr ⟨(), a3, e3, (bind_ok_iff ..).mpr ⟨(), a4, e4,
      (bind_ok_iff ..).mpr ⟨sinkSbuf z + 88, u1, hu, ?_⟩⟩⟩⟩⟩
  refine (bind_ok_iff ..).mpr ⟨v L.targetEscrowKey, u1, (loadU64_ok_iff ..).mpr ⟨r0.symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨m, u1, (loadU64_ok_iff ..).mpr ⟨r1.symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨y, u1, (loadU64_ok_iff ..).mpr ⟨r2.symm, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨au, u1, (loadU64_ok_iff ..).mpr ⟨r3.symm, rfl⟩, ?_⟩
  have hal : stackAlloc 344 u1 = .ok (sinkBuf z) { u1 with stackSp := sinkBuf z } := by
    change SvmStep.ok (u1.stackSp - 344) { u1 with stackSp := u1.stackSp - 344 } = _
    rw [sc1.sp, hSubEq]
  refine (bind_ok_iff ..).mpr ⟨sinkBuf z, { u1 with stackSp := sinkBuf z }, hal, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), s2, hOp, (bind_ok_iff ..).mpr ⟨(), s3, hDec,
    (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI,
      (bind_ok_iff ..).mpr ⟨(), w, hX, ?_⟩⟩⟩⟩⟩
  simp [hS88nz, Pure.pure, SolanaM.pure]
end Percolator.Verify.AbstractRewardSinkWire
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSinkWire."
