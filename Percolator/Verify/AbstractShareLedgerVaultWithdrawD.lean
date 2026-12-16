import Percolator.Verify.AbstractShareLedgerVaultWithdrawC
namespace Percolator.Verify.AbstractShareLedgerVaultWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.Verify.AbstractShareLedgerVaultTakeover
private theorem withdraw_wire_trail_core
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    let buf := s.stackSp - 1208
    ∃ u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      (count = 0 → CpiStaging.CfgKept s u) ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
  obtain ⟨buf, s17, _, bg, sc22, cfg17, mReady22, iReady, payloadBase, run⟩ :=
    withdraw_transfer7_prefix_cfg room hi windows run
  have lengthE : (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      7 + count.toNat := by
    simp only [List.length_append, List.length_map, withdrawBaseEntries, List.length_cons, List.length_nil, trailLength]
  have lengthV : (withdrawBaseViews s accs ++ trails).length = 7 + count.toNat := by
    simp only [List.length_append, withdrawBaseViews, List.length_map, List.length_cons, List.length_nil, trailLength]
  have castLength : UInt64.ofNat (7 + count.toNat) = 7 + count :=
    (UInt64.ofNat_add 7 count.toNat).trans (congrArg (7 + ·) (UInt64.ofNat_toNat))
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40) (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 280) (withdrawBaseViews s accs ++ trails))
      (payload : BytesReady v (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty))
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩
        perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
        CpiScratchFrame buf s.stackSp s u ∧
        CpiStaging.CfgKept v u ∧
        u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
          IxOp.withdrawCollateral := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish (budget := 1208) (infoBase := 280)
      (payOff := 1120) (payLen := 9) (seedOff := 1136) (maxTotal := 15)
      bg scV mf ifinal (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (lengthE ▸ castLength) (lengthV ▸ castLength) hdrRun seeds tail
    have byteV : v.mem (buf + 1120) = IxOp.withdrawCollateral := by
      have h0 := payload.2
      change v.mem (buf + 1120) :: _ = IxOp.withdrawCollateral :: _ at h0
      exact (List.cons.inj h0).1
    have cfg := (CpiStaging.CfgKept.writePdaSigner3 seeds).trans (CpiStaging.CfgKept.writeInstruction hdrRun)
    exact ⟨u, wire, ok, scU, cfg, by rw [wire.dataPtr, payU, byteV]⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, bytesV⟩ := vault_trail_loop (budget := 1208) (infoBase := 280)
      (mOff := 152) (iOff := 672) (payOff := 1120) (nBase := 7) (maxTrail := 8)
      bg sc22 mReady22 iReady (by simp [withdrawBaseEntries]) (by simp [withdrawBaseViews])
      (by decide) trailing (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength)
      rfl rfl (by decide) (by decide) (by decide) trailPath trailRun
    obtain ⟨u, wire, ok, scU, _, opU⟩ := finish scV mf ifinal (payloadBase.of_eqOn fun x hx => bytesV x hx.1) run
    rw [bg.bufEq] at wire ok scU opU
    exact ⟨u, wire, ok, scU, fun hc => False.elim ((by decide : ¬ (0 : UInt64) < 0) (hc ▸ positive)), opU⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire, ok, scU, cfgU, opU⟩ := finish sc22
      (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payloadBase run
    rw [bg.bufEq] at wire ok scU opU
    exact ⟨u, wire, ok, scU, fun _ => cfgU.trans cfg17, opU⟩
/-- Decode the PDA-signed seven-account withdrawal transfer and its exact staging frame. -/
theorem withdraw_cpi_decode {s t : SvmState} {program dex pfl pda token mint dexVault tokenProgram : AccountView}
    {accs amount vk trail : UInt64} {bump : UInt8}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, pda, token, mint, dexVault, tokenProgram], WireAuto.CpiBufAuto.inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = pda ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧ s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.withdrawCollateral amount vk bump 1 trail 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let L := Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout buf dex pfl pda token mint dexVault tokenProgram
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ L.entries L.views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      Percolator.Verify.AbstractVaultWithdrawCpi.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf L
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)) := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact AccWindow.of_inAccMem88 (by simp_all)
  have room1209 : 1209 ≤ s.stackSp.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp nz
    change 1208 < s.stackSp.toNat at this
    omega
  obtain ⟨u, wire, signed, scratch, cfg, op⟩ := withdraw_wire_trail_core room1209 room.2 windows
    (by decide) (by rfl) (TakeoverTrailPath.nil trail) run
  have t0 : s.readU64 accs = dex := by simpa only [u64_add_0] using table.1
  have eEq : withdrawBaseEntries s accs ++ ([] : List AccountView).map (fun a => (a, 0, 0)) =
      L.entries := by
    simp [withdrawBaseEntries, L, Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout,
      Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, t0, table.2.1, table.2.2.1,
      table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2]
  have vEq : withdrawBaseViews s accs ++ [] = L.views := by
    simp [withdrawBaseViews, L, Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout,
      t0, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2]
  rw [eEq, vEq] at wire
  change SignedCpiCallSpec L.call u t at signed
  change u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral at op
  have h1208 : (1208 : UInt64).toNat = 1208 := rfl
  have hb : buf.toNat = s.stackSp.toNat - 1208 := h1208 ▸ u64_sub_toNat_noWrap (h1208 ▸ room.1)
  have low : buf.toNat ≤ s.stackSp.toNat := by omega
  have spEq : u.stackSp.toNat = buf.toNat := congrArg UInt64.toNat scratch.sp
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (spEq ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (spEq ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg rfl, op, frame⟩
/-- Every successful iteration extends the two arrays inside the 15-account scratch layout. -/
theorem withdraw_trail_loop_wire
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView} {i count : UInt64}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 280) views)
    (ne : entries.length = 7 + i.toNat) (nv : views.length = 7 + i.toNat)
    (countBound : count.toNat ≤ 8) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 152) (buf + 672) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 280) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + 1120).toNat ≤ x.toNat → w.mem x = v.mem x :=
  vault_trail_loop (budget := 1208) (infoBase := 280) (mOff := 152) (iOff := 672)
    (payOff := 1120) (nBase := 7) (maxTrail := 8)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run
/-- Shared prefix of `cpiVaultTransfer7` before the optional trailing-account loop. -/
theorem withdraw_transfer7_prefix {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) : ∃ buf s17,
      count.toNat ≤ 8 ∧ CpiScratchBudget s 1208 buf ∧ CpiScratchFrame buf s.stackSp s s17 ∧
      MetasReady s17 (buf + 40) (withdrawBaseEntries s accs) ∧ InfosReady s s17 (buf + 280) (withdrawBaseViews s accs) ∧
      BytesReady s17 (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty) ∧
      (do
        if 0 < count then appendTrailReadonlyLoop trail ((buf + 40) + 112) ((buf + 280) + 392) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) s17 = .ok () t := by
  obtain ⟨buf, s17, h1, h2, h3, _, h4, h5, h6, h7⟩ := withdraw_transfer7_prefix_cfg room hi windows run
  exact ⟨buf, s17, h1, h2, h3, h4, h5, h6, h7⟩
/-- Successful withdrawal marshals the seven base accounts and all eight possible trailing accounts. -/
theorem withdraw_cpi_wire_trail
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧ SignedCpiCallSpec ⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + count, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr =
        IxOp.withdrawCollateral := by
  obtain ⟨u, h1, h2, h3, _, h4⟩ := withdraw_wire_trail_core room hi windows trailing trailLength trailPath run
  exact ⟨_, u, h1, h2, h3, h4⟩
private theorem withdraw_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  intro info member
  obtain ⟨a, ha, eqInfo, hPtr⟩ := CpiCommitted.infoMember p views room member
  obtain ⟨i, rfl⟩ := slots a ha
  rw [eqInfo]
  refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · have h16 : (16 : UInt64).toNat = 16 := rfl
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    change (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
    have fit16 : info.infoPtr.toNat + 16 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap fit16, h16]
    omega
  · simpa only [expectedCpiInfo, OriginalSlotLayout.lamportsPtr,
      u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using lengths i
/-- Decode every withdrawal info against the immutable serialized transaction layout. -/
theorem withdraw_cpi_decode_trail {ι : Type} {L : OriginalSlotLayout ι}
    {perc trail : AccountView} {accs amount vk nExtra : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : nExtra.toNat ≤ 8) (trailLength : trails.length = nExtra.toNat)
    (trailPath : TakeoverTrailPath s trail trails) (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail nExtra s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (withdrawBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (withdrawBaseViews s accs ++ trails) ∧ SignedCpiCallSpec ⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧
      u.mem ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).dataPtr = IxOp.withdrawCollateral ∧
      ∀ info ∈ ((⟨buf, buf + 280, 7 + nExtra, buf + 1136 + 56, 1⟩ : CpiCallArgs).inv u).infos,
        ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  have window {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
    obtain ⟨i, rfl⟩ := slot
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch, opcode⟩ := withdraw_cpi_wire_trail room hi
    (fun k hk => window (slots k hk)) trailing trailLength trailPath run
  refine ⟨buf, u, wire, ok, scratch, opcode, ?_⟩
  rw [wire.infos]
  apply withdraw_expected_infos_bind lengths wire.infosEnd
  intro a member
  rcases List.mem_append.mp member with base | extra
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
    exact slots k hk
  · exact trailSlots a extra
end Percolator.Verify.AbstractShareLedgerVaultWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdraw."
