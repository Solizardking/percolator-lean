import Percolator.Verify.AbstractRewardBurnPre
/-!
Per-field SPL burn CPI input checks transported from `CompleteRewardDbInv`, `BurnPre`, and
`BurnStagePost`.
-/
namespace Percolator.Verify.AbstractRewardBurnFields
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardBurnPre
variable {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
  {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
theorem burn_esc_len
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (_hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataLen = 165 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hspan := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 80) (w := 8)
    (by omega) (by svm_frame_arith)
  exact (burnReadU64_z hz _ hspan.1 hspan.2).trans pre.escSize
theorem burn_mint_len
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (_hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (expectedCpiInfo z (burnBuf z + 88 + 56) m).dataLen = 82 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hspan := accSpanOfBounds (acc := m) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
  exact (burnReadU64_z hz (m + 80) hspan.1 hspan.2).trans pre.mintSize
theorem burn_progId (pre : BurnPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    readPubkey u ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr =
      splTokenProgId := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [hw.spec.programPtr]
  exact (burnReadPubkey_acc hz hw (p + 8) hsp.1 hsp.2).trans pre.tokProg
theorem burn_esc_owner
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).ownerPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr = true := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 40) (w := 32)
    (by omega) (by svm_frame_arith)
  exact (memEq32_iff_readPubkey u _ _).mpr ((burnReadPubkey_acc hz hw _ hsp.1 hsp.2).trans
    (pre.escOwner.trans (burn_progId pre hz hw).symm))
theorem burn_mint_owner
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88 + 56) m).ownerPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr = true := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := m) (off := 40) (w := 32) (by omega) (by svm_frame_arith)
  exact (memEq32_iff_readPubkey u _ _).mpr ((burnReadPubkey_acc hz hw _ hsp.1 hsp.2).trans
    (pre.mintOwner.trans (burn_progId pre hz hw).symm))
end Percolator.Verify.AbstractRewardBurnFields
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardBurnFields."
