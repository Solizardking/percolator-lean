import Percolator.Verify.AbstractRewardBurnFields
/-!
Marshalling and PDA signer verification for `settleBurnStage`.
-/
namespace Percolator.Verify.AbstractRewardBurnWire
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardBurnPre
variable {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
  {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
private theorem writePdaSigner3_exists (sbuf : Ptr) (tag : UInt32) (key : Ptr) (bump : UInt8)
    (s : SvmState) :
    ∃ w, CPI.writePdaSigner3 sbuf tag key bump s = .ok (sbuf + 56) w ∧
      w.cpiTrace = s.cpiTrace ∧ w.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  exact ⟨_, rfl, rfl, rfl⟩
private theorem settleBurnStage_bind (tp esc tm au : AccountView) (amt : UInt64)
    (cfgKey : Ptr) (bump : UInt8) :
    settleBurnStage tp esc tm au amt cfgKey bump = (do
      let buf ← stackAlloc 344
      (do
        storeU8 (buf + 256) 0 8
        storeU64 (buf + 256) 1 amt
        writeMetasList (buf + 40) [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)]
        writeInfosList (buf + 88) [esc, tm, au]
        CPI.writeInstruction buf tp.keyPtr (buf + 40) 3 (buf + 256) 9)
      let signersArr ← CPI.writePdaSigner3 (buf + 272) TAG_REW_AUTH cfgKey bump
      pure ⟨buf, buf + 88, 3, signersArr, 1⟩) := by
  have hrew : ∀ p, writeRewPdaSeeds p cfgKey bump =
      CPI.writePdaSigner3 p TAG_REW_AUTH cfgKey bump := fun _ => rfl
  unfold settleBurnStage
  simp only [hrew, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]
theorem marshalBurn (pre : BurnPre a e L c t v au m p y) (hz : BurnZone L c t z) :
    let B0 := burnBuf z
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let b0 := (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)
    ∃ w, settleBurnStage p (v L.targetEscrowKey) m au N0 (v L.cfgKey).keyPtr b0 z =
      .ok ⟨B0, B0 + 88, 3, B0 + 272 + 56, 1⟩ w ∧
      BurnStagePost z w (v L.cfgKey) (v L.targetEscrowKey) m p au N0 b0 := by
  dsimp only
  have bg := burnScratchBudget hz
  have mems : ∀ x ∈ [v L.targetEscrowKey, m, au], WireAuto.CpiBufAuto.inAccMem x 88 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨by omega, by omega⟩
  obtain ⟨s2, sM, sI, u, op, hm, hi, hx, _, sc, cfg, me, inf, hd, br, _⟩ := CpiStaging.stageWord
    (L := burnLayout z (v L.targetEscrowKey) m au) (km := 40) (ki := 88) (kd := 256) p 8
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)) bg
    (bg.fits_metasFirst (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)) mems rfl rfl rfl (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by decide)
  obtain ⟨w, hseed, htr, hpr⟩ :=
    writePdaSigner3_exists (burnBuf z + 272) TAG_REW_AUTH (v L.cfgKey).keyPtr
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)) u
  obtain ⟨_, sp, hand, caller, tx, sl, pda, out, cfg2⟩ :=
    CpiStaging.writePdaSigner3_ok_spec _ _ _ _ u w _
      (Nat.le_of_lt (bg.lim (k := 272) (w := 72) (by decide))) hseed
  have scW := sc.stepSpan (bg.fit (k := 272) (w := 72) (by decide)) sp hand caller tx sl htr hpr out
  have h272 : (burnBuf z + 272).toNat = (burnBuf z).toNat + 272 := bg.off_toNat (by decide)
  have hdW := hd.preserve out (by
    intro x hx
    unfold inSpanNat at hx ⊢
    omega)
  have meW := me.preserve out fun _ hx =>
    bg.disjNat (k1 := 40) (w1 := 48) (by decide) (by decide) (Or.inl (by decide)) hx
  have infW := inf.preserve out fun _ hx =>
    bg.disjNat (k1 := 88) (w1 := 168) (by decide) (by decide) (Or.inl (by decide)) hx
  have brW := br.preserveSpan bg (w1 := 9) (by decide) (by decide) rfl (Or.inl (by decide)) out
  refine ⟨w, ?_, scW, cfg2.trans cfg, hdW, CpiInvokeSpec.of_slices scW meW infW hdW, brW, pda⟩
  rw [settleBurnStage_bind, bind_ok_iff]
  obtain ⟨_, v', h1, h2⟩ := (bind_ok_iff ..).mp op
  exact ⟨burnBuf z, { z with stackSp := burnBuf z }, rfl, (bind_ok_iff ..).mpr ⟨(), u,
    (bind_ok_iff ..).mpr ⟨(), v', h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hm, (bind_ok_iff ..).mpr ⟨(), sI, hi, hx⟩⟩⟩⟩,
    (bind_ok_iff ..).mpr ⟨burnBuf z + 272 + 56, w, hseed, rfl⟩⟩⟩
end Percolator.Verify.AbstractRewardBurnWire
#print axioms Percolator.Verify.AbstractRewardBurnWire.marshalBurn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardBurnWire."
