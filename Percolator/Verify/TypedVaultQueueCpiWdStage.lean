import Percolator.Verify.AbstractShareLedgerVaultWithdrawD
import Percolator.Verify.TypedVaultQueueCpiBind
import LeanSVM.Verify.Hygiene

/-!
Full 9-byte payload (`op` + `amount`) CPI staging theorem for `cpiVaultTransfer7`
(Op 7 `WithdrawCollateral`, `0 ≤ nExtra ≤ 8` trailing read-only markets), extending
`AbstractShareLedgerVaultWithdraw.withdraw_cpi_wire_trail` with `u.readU64 (dataPtr + 1) = qty`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdStage

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.TypedVaultQueueCpiBind

def wdBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))

def wdBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0)]

private theorem wd_finish_wire_full
    {s v w u t : SvmState} {buf seed vk count : Ptr} {perc : AccountView} {bump : UInt8}
    {amount : UInt64} {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 280) views)
    (bytes : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount))
    (ne : entries.length ≤ 15) (nv : views.length ≤ 15)
    (ec : UInt64.ofNat entries.length = 7 + count) (vc : UInt64.ofNat views.length = 7 + count)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9 v = .ok () w)
    (seeds : writePvPdaSeeds (buf + 1136) vk bump w = .ok seed u)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    let call : CpiCallArgs := ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
    CpiInvokeSpec s u call perc ⟨buf + 1120, 9⟩ entries views ∧
    SignedCpiCallSpec call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
    u.mem (call.inv u).dataPtr = IxOp.withdrawCollateral ∧
    u.readU64 ((call.inv u).dataPtr + 1) = amount ∧
    (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    change 1208 ≤ s.stackSp.toNat at room
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    omega
  have b40 := bg.off_toNat (k := 40) (by decide)
  have b280 := bg.off_toNat (k := 280) (by decide)
  have b1120 := bg.off_toNat (k := 1120) (by decide)
  have b1136 := bg.off_toNat (k := 1136) (by decide)
  simp only [UInt64.reduceToNat] at b40 b280 b1120 b1136
  have hdrBound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := bg.room.2
    omega
  have hdr := IxHdrReady.of_write hdrBound hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) (7 + count)
    (buf + 1120) 9 v w (Nat.le_trans hdrBound (by decide)) hdrRun
  have scW := sc.step_writeInstruction (by omega) hdrRun
  have metasW := metas.preserve hs.2.2.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [b40] at hx
    omega)
  have infosW := infos.preserve hs.2.2.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [b280] at hx
    omega)
  have bytesW := bytes.preserve hs.2.2.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [b1120] at hx
    omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 1136) TAG_PV_AUTH vk bump w u seed
      (by rw [b1136]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = w.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = w.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU := scW.stepSpan (p := buf + 1136) (w := 72) (by rw [b1136]
                                                           omega)
    spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {n : Nat} (bound : p.toNat + n ≤ (buf + 1136).toNat) :
      ∀ x, inSpanNat p n x → ¬ inSpanNat (buf + 1136) 72 x := fun x hx hy =>
    Nat.not_lt_of_ge (Nat.le_trans bound hy.1) hx.2
  have metasU := metasW.preserve outside (safe (by rw [b40, b1136]
                                                   omega))
  have infosU := infosW.preserve outside (safe (by rw [b280, b1136]
                                                   omega))
  have hdrU := hdr.preserve outside (safe (by rw [b1136]
                                              omega))
  have hPayLen : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := by
    simp [u64ToLeBytes]
  have bytesU := bytesW.preserve outside (safe (by rw [b1120, b1136, hPayLen]
                                                   omega))
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, buf + 1136 + 56, 1⟩
  have hdrFinal : IxHdrReady u buf perc.keyPtr (buf + 40)
      (UInt64.ofNat entries.length) (buf + 1120) 9 := by
    rw [ec]
    exact hdrU
  have wire := CpiInvokeSpec.of_slices (L := layout) (program := perc)
    (ix := ⟨buf + 1120, 9⟩) scU metasU infosU hdrFinal
  let call : CpiCallArgs := ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
  have finalWire : CpiInvokeSpec s u call perc ⟨buf + 1120, 9⟩ entries views := by
    simpa only [layout, CpiBufLayout.call, vc] using wire
  have payload := finalWire.bytes_of_ready_len (n := 9) bytesU hPayLen
  have hDPNW : (call.inv u).dataPtr.toNat + 9 ≤ 2 ^ 64 := by
    rw [finalWire.dataPtr]
    change (buf + 1120).toNat + 9 ≤ 2 ^ 64
    have := s.stackSp.toNat_lt
    omega
  obtain ⟨hOp, hAmt⟩ := op_and_u64_of_memReadBytes hDPNW payload
  exact ⟨finalWire, signedCall_of_checked tail, scU, hOp, hAmt, by rwa [finalWire.dataPtr] at hDPNW⟩

/-- Full 9-byte staging of `cpiVaultTransfer7` (Op 7 `WithdrawCollateral`) with `0 ≤ count ≤ 8`
trailing read-only markets, exposing both `op` and `qty`. -/
theorem wd_cpi_stage_full
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    ∃ buf u,
      let call : CpiCallArgs := ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
      CpiInvokeSpec s u call perc ⟨buf + 1120, 9⟩
        (wdBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (wdBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      u.mem (call.inv u).dataPtr = IxOp.withdrawCollateral ∧
      u.readU64 ((call.inv u).dataPtr + 1) = qty ∧
      (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ f : Unit → SolanaM Unit,
      (SolanaM.require (count <= MAX_LEGS) PErr.invalidParams >>= f) s = f () s := fun f => by
    have bound : count ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr trailing
    simp only [SolanaM.require, bound, decide_true, ite_true]
    rfl
  rw [hreq] at run
  iterate 7
    rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨buf, s1, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s2, w2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, w3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, w4, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s5, w5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s6, w6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s7, w7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s8, w8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s9, w9, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s10, w10, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s11, w11, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s12, w12, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s13, w13, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s14, w14, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s15, w15, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s16, w16, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s17, w17, run⟩ := (bind_ok_iff ..).mp run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by change 1208 ≤ s.stackSp.toNat
                                                                omega) alloc
  have bg : CpiScratchBudget s 1208 buf :=
    ⟨⟨by change 1208 ≤ s.stackSp.toNat
         omega, hi⟩, UInt64.lt_iff_toNat_lt.mpr (by change 1208 < s.stackSp.toNat
                                                    omega), allocSpec.1⟩
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    omega
  have off (k : Ptr) (hk : k.toNat ≤ 1208) : (buf + k).toNat = buf.toNat + k.toNat := bg.off_toNat hk
  have sc1 : CpiScratchFrame buf s.stackSp s s1 := CpiScratchFrame.of_alloc (by decide) alloc
  have sc2 := sc1.step_storeU8 (by rw [u64_add_0, off 1120 (by decide)]
                                   change buf.toNat ≤ buf.toNat + 1120 ∧ buf.toNat + 1120 + 1 ≤ s.stackSp.toNat
                                   omega) w2
  have sc4 := sc2.step_storeU64 (by
    rw [u64_add_assoc, show (1120 : Ptr) + 1 = 1121 from rfl, off 1121 (by decide)]
    change buf.toNat ≤ buf.toNat + 1121 ∧ buf.toNat + 1121 + 8 ≤ s.stackSp.toNat
    omega) w3
  have opEffects := bg.step_op_u64 sc1 (k := 1120) (by decide) w2 w3
  simp only [u64_add_assoc, UInt64.reduceAdd] at w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17
  have metasRun : writeMetasList (buf + 40) (wdBaseEntries s accs) s3 = .ok () s10 := by
    simp only [wdBaseEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s4, w4, (), s5, w5, (), s6, w6, (), s7, w7, (), s8, w8, (), s9, w9, (), s10, w10, trivial, rfl⟩
  have infosRun : writeInfosList (buf + 280) (wdBaseViews s accs) s10 = .ok () s17 := by
    simp only [wdBaseViews, List.map_cons, List.map_nil, writeInfosList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s11, w11, (), s12, w12, (), s13, w13, (), s14, w14, (), s15, w15,
      (), s16, w16, (), s17, w17, trivial, rfl⟩
  have baseWindows : ∀ a ∈ wdBaseViews s accs, AccWindow a := fun a m => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp m
    exact windows k hk
  have mBound : (buf + 40).toNat + 16 * (wdBaseEntries s accs).length ≤ s.stackSp.toNat := by
    rw [off 40 (by decide)]
    change buf.toNat + 40 + 16 * 7 ≤ s.stackSp.toNat
    omega
  have iBound : (buf + 280).toNat + 56 * (wdBaseViews s accs).length ≤ s.stackSp.toNat := by
    rw [off 280 (by decide)]
    change buf.toNat + 280 + 56 * 7 ≤ s.stackSp.toNat
    omega
  have sc13 := sc4.step_writeMetasList ⟨by rw [off 40 (by decide)]
                                           change buf.toNat ≤ buf.toNat + 40
                                           omega, mBound⟩ metasRun
  have sc22 := sc13.step_writeInfosList ⟨by rw [off 280 (by decide)]
                                            change buf.toNat ≤ buf.toNat + 280
                                            omega, iBound⟩ hi baseWindows infosRun
  have mReady := MetasReady.of_write (Nat.le_trans mBound hi) metasRun
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iBound hi) baseWindows (sc13.agreeAccMem hi) infosRun
  have iReady : InfosReady s s17 (buf + 280) (wdBaseViews s accs) := ⟨Nat.le_trans iBound hi, iSpec.2.2.2.2.2.2.1⟩
  have mReady22 := mReady.preserve iSpec.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [off 40 (by decide)] at hx
    rw [off 280 (by decide)] at hy
    change buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 7 at hx
    change buf.toNat + 280 ≤ x.toNat ∧ x.toNat < buf.toNat + 280 + 56 * 7 at hy
    omega)
  have payloadBase := opEffects.2.1.of_eqOn (fun x hx =>
    (iSpec.2.2.2.2.2.2.2 x (by
      unfold inSpanNat at hx ⊢
      rw [off 1120 (by decide)] at hx
      rw [off 280 (by decide)]
      change buf.toNat + 1120 ≤ x.toNat ∧ x.toNat < buf.toNat + 1120 + 9 at hx
      change ¬ (buf.toNat + 280 ≤ x.toNat ∧ x.toNat < buf.toNat + 280 + 56 * 7)
      omega)).trans ((writeMetasList_ok_spec _ _ _ _
        (Nat.lt_of_le_of_lt mBound s.stackSp.toNat_lt) metasRun).2.2.2.2.2.2 x (by
          unfold inSpanNat at hx ⊢
          rw [off 1120 (by decide)] at hx
          rw [off 40 (by decide)]
          change buf.toNat + 1120 ≤ x.toNat ∧ x.toNat < buf.toNat + 1120 + 9 at hx
          change ¬ (buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 7)
          omega)))
  have lengthE : (wdBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length = 7 + count.toNat := by
    simp only [List.length_append, List.length_map, wdBaseEntries, List.length_cons, List.length_nil, trailLength]
  have lengthV : (wdBaseViews s accs ++ trails).length = 7 + count.toNat := by
    simp only [List.length_append, wdBaseViews, List.length_map, List.length_cons, List.length_nil, trailLength]
  have castLength : UInt64.ofNat (7 + count.toNat) = 7 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40) (wdBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 280) (wdBaseViews s accs ++ trails))
      (payload : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty))
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, let call : CpiCallArgs := ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
        CpiInvokeSpec s u call perc ⟨buf + 1120, 9⟩
          (wdBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))) (wdBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
        u.mem (call.inv u).dataPtr = IxOp.withdrawCollateral ∧
        u.readU64 ((call.inv u).dataPtr + 1) = qty ∧
        (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨u, wd_finish_wire_full bg scV mf ifinal payload (by omega) (by omega)
      (by rw [lengthE, castLength]) (by rw [lengthV, castLength]) hdrRun seeds tail⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, bytesV⟩ := withdraw_trail_loop_wire bg sc22 mReady22 iReady
      (by simp [wdBaseEntries]) (by simp [wdBaseViews]) trailing
      (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength) trailPath trailRun
    obtain ⟨u, wire⟩ := finish scV mf ifinal (payloadBase.of_eqOn (fun x hx => bytesV x hx.1)) run
    exact ⟨buf, u, wire⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire⟩ := finish sc22 (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payloadBase run
    exact ⟨buf, u, wire⟩

#print axioms wd_cpi_stage_full

end Percolator.Verify.TypedVaultQueueCpiWdStage

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdStage."
