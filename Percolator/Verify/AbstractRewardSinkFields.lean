import Percolator.Verify.AbstractRewardSinkPre
/-!
Per-field native wSOL sink CPI input checks and word geometry transported from
`CompleteRewardDbInv`, `SinkPre`, and `SinkStagePost`.
-/
namespace Percolator.Verify.AbstractRewardSinkFields
open LeanSVM LeanSVM.Verify
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountNativePost
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardSinkPre
abbrev sinkF0 (z : SvmState) (esc : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104) esc
abbrev sinkM0 (z : SvmState) (m : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56) m
abbrev sinkD0 (z : SvmState) (y : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y
abbrev sinkA0 (z : SvmState) (au : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au
theorem sink_progId {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    isSplTokenV1Inv u.mem ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  apply (isSplTokenV1Inv_iff_readPubkey u _).mpr
  rw [hw.spec.programPtr]
  exact (sinkReadPubkey_acc hz hw (p + 8) hsp.1 hsp.2).trans pre.tokProg
theorem sink_owner_eq {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y acc : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + 72 < 2 ^ 64)
    (hown : accOwner (t.serialize L c) acc = splTokenProgId) :
    memEq32 u.mem (acc + 40)
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).progKeyPtr = true := by
  have hsp := accSpanOfBounds (acc := acc) (off := 40) (w := 32) hhi (by svm_frame_arith)
  exact (memEq32_iff_readPubkey u _ _).mpr (((sinkReadPubkey_acc hz hw (acc + 40) hsp.1 hsp.2).trans hown).trans
    ((isSplTokenV1Inv_iff_readPubkey u _).mp (sink_progId pre hz hw)).symm)
theorem sink_len_eq {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y acc : AccountView} {z : SvmState} {len : UInt64}
    (_pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + 88 < 2 ^ 64)
    (hlen : (t.serialize L c).readU64 (acc + 80) = len) :
    z.readU64 (acc + 80) = len := by
  have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) hhi (by svm_frame_arith)
  exact (burnReadU64_z hz (acc + 80) hs.1 hs.2).trans hlen
theorem sink_esc_mint {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).dataPtr (sinkM0 z m).keyPtr = true := by
  change memEq32 u.mem (v L.targetEscrowKey).dataPtr m.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs1
  have hs2 := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show m.keyPtr = m + 8 from rfl,
    sinkReadPubkey_acc hz hw _ hs1.1 hs1.2, sinkReadPubkey_acc hz hw _ hs2.1 hs2.2]
  exact pre.escMint
theorem sink_dst_mint {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).dataPtr (sinkD0 z y).dataPtr = true := by
  change memEq32 u.mem (v L.targetEscrowKey).dataPtr y.dataPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs1
  have hs2 := accDataSpan (acc := y) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs2
  rw [sinkReadPubkey_acc hz hw _ hs1.1 hs1.2, sinkReadPubkey_acc hz hw _ hs2.1 hs2.2]
  exact pre.escMint.trans pre.sinkMint.symm
theorem sink_esc_auth {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 32) (sinkA0 z au).keyPtr = true := by
  change memEq32 u.mem ((v L.targetEscrowKey).dataPtr + 32) au.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 32) (w := 32)
    (by omega) (by svm_frame_arith)
  have hs2 := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show au.keyPtr = au + 8 from rfl, sinkReadPubkey_acc hz hw _ hs1.1 hs1.2,
    sinkReadPubkey_acc hz hw _ hs2.1 hs2.2, pre.escAuth, inv.custody.targetAuthority]
  exact pre.auKey.symm
theorem sink_noDelegate {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (memReadU32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 72) == 1 &&
      memEq32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 76)
        (sinkA0 z au).keyPtr) = false := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 72) (w := 4)
    (by omega) (by svm_frame_arith)
  have hread := sinkReadU32_acc hz hw ((v L.targetEscrowKey).dataPtr + 72) hs.1 hs.2
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 72) == 1 && _) = false
  rw [hread, pre.escDelegate, inv.custody.targetDelegate]
  rfl
theorem sink_native_match {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    (memReadU32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 109) != 0) =
      (memReadU32 u.mem ((sinkD0 z y).dataPtr + 109) != 0) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 109) (w := 4)
    (by omega) (by svm_frame_arith)
  have hYnw := pre.sinkNW
  have hs2 := accDataSpan (acc := y) (off := 109) (w := 4) (by omega) (by svm_frame_arith)
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 109) != 0) =
    (memReadU32 u.mem (y.dataPtr + 109) != 0)
  rw [sinkReadU32_acc hz hw _ hs1.1 hs1.2, sinkReadU32_acc hz hw _ hs2.1 hs2.2,
    bne_iff_ne.mpr native, bne_iff_ne.mpr pre.sinkNative]
theorem sink_distinct {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr (sinkD0 z y).keyPtr = false := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hs2 := accSpanOfBounds (acc := y) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hnd := pre.keysNodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine Bool.eq_false_iff.mpr fun heq => hnd.1.2.1 ?_
  exact (sinkReadPubkey_acc hz hw _ hs1.1 hs1.2).symm.trans
    (((memEq32_iff_readPubkey u _ _).mp heq).trans (sinkReadPubkey_acc hz hw _ hs2.1 hs2.2))
theorem sink_words {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z : SvmState}
    (pre : SinkPre a e L c t v au m p y) :
    NativeSinkWordGeometry (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have dp := settleDpFacts _ _ _ _ _ _ _ pre.geo
  have hE64 := dp.dEscB
  have hY64 := dp.dSinkB
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hE72 := u64_add_toNat_noWrap (a := v L.targetEscrowKey) (b := 72) (by omega)
  have hY72 := u64_add_toNat_noWrap (a := y) (b := 72) (by omega)
  constructor
  all_goals dsimp only [sinkF0, sinkD0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
  all_goals omega
end Percolator.Verify.AbstractRewardSinkFields
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSinkFields."
