import Percolator.Verify.AbstractShareLedgerVaultTakeoverA
namespace Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
theorem vault_stage_append {s v z w : SvmState} {buf : Ptr}
    {entries newEntries : List MetaEntry} {views newViews : List AccountView}
    {budget infoBase payOff : Ptr} {maxTotal n k : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = n) (nv : views.length = n)
    (ne' : newEntries.length = k) (nv' : newViews.length = k) (bound : n + k ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat) (windows : ∀ a ∈ newViews, AccWindow a)
    (rM : writeMetasList (buf + UInt64.ofNat (40 + 16 * n)) newEntries v = .ok () z)
    (rI : writeInfosList (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) newViews z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ newEntries) ∧
    InfosReady s w (buf + infoBase) (views ++ newViews) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have h40 : (40 : Ptr).toNat = 40 := rfl
  have hlt : budget.toNat < 2 ^ 64 := budget.toNat_lt
  have hi := bg.room.2
  let mOff := UInt64.ofNat (40 + 16 * n)
  let iOff := UInt64.ofNat (infoBase.toNat + 56 * n)
  have hmOff : mOff.toNat = 40 + 16 * n := Nat.mod_eq_of_lt (by omega)
  have hiOff : iOff.toNat = infoBase.toNat + 56 * n := Nat.mod_eq_of_lt (by omega)
  have scZ := sc.step_writeMetasList (bg.fit (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have scW := scZ.step_writeInfosList (bg.fit (k := iOff) (w := 56 * newViews.length) (by omega)) hi windows rI
  have ms := writeMetasList_ok_spec newEntries (buf + mOff) v z
    (bg.lim (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have ispec := writeInfosList_accMem_spec
    (bg.hi (k := iOff) (w := 56 * newViews.length) (by omega)) windows (scZ.agreeAccMem hi) rI
  have allM : MetasReady z (buf + 40) (entries ++ newEntries) := by
    apply metas_ready_append (by
      rw [List.length_append, ne, ne']
      exact bg.hi (k := 40) (w := 16 * (n + k)) (by omega))
      (metas.preserve ms.2.2.2.2.2.2 (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx))
    rw [ne, show buf + 40 + UInt64.ofNat (16 * n) = buf + mOff by
      rw [u64_add_assoc, show (40 : Ptr) = UInt64.ofNat 40 from rfl, ← UInt64.ofNat_add]]
    exact MetasReady.of_write (bg.hi (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have lenNK : (entries ++ newEntries).length = n + k := by simp [ne, ne']
  have infosZ := infos.preserve ms.2.2.2.2.2.2 (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inr (by omega)) hx)
  refine ⟨allM.preserve ispec.2.2.2.2.2.2.2
    (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx), ?_, scW, ?_⟩
  · apply infos_ready_append (by
      rw [List.length_append, nv, nv']
      exact bg.hi (k := infoBase) (w := 56 * (n + k)) (by omega))
      (infosZ.preserve ispec.2.2.2.2.2.2.2 (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx))
    rw [nv, show buf + infoBase + UInt64.ofNat (56 * n) = buf + iOff by
      rw [u64_add_assoc, ← UInt64.ofNat_toNat (x := infoBase), ← UInt64.ofNat_add]]
    exact ⟨bg.hi (k := iOff) (w := 56 * newViews.length) (by omega), ispec.2.2.2.2.2.2.1⟩
  · have bm := bg.off_toNat (k := mOff) (by omega)
    have bi := bg.off_toNat (k := iOff) (by omega)
    have bp := bg.off_toNat hP
    intro x above
    rw [ispec.2.2.2.2.2.2.2 x (fun hx => by
      unfold inSpanNat at hx
      rw [bi, nv'] at hx
      omega), ms.2.2.2.2.2.2 x (fun hx => by
      unfold inSpanNat at hx
      rw [bm, ne'] at hx
      omega)]
theorem vault_trail_finish {s v w u t : SvmState} {buf seed vk totalAccs : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView} {budget infoBase payOff payLen seedOff : Ptr} {maxTotal : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length ≤ maxTotal) (nv : views.length ≤ maxTotal) (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat) (hPS : payOff.toNat < seedOff.toNat)
    (hSB : seedOff.toNat + 72 ≤ budget.toNat) (ec : UInt64.ofNat entries.length = totalAccs)
    (vc : UInt64.ofNat views.length = totalAccs)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) totalAccs (buf + payOff) payLen v = .ok () w)
    (seeds : writePvPdaSeeds (buf + seedOff) vk bump w = .ok seed u)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + infoBase) totalAccs seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ perc ⟨buf + payOff, payLen⟩
      entries views ∧ SignedCpiCallSpec ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + payOff) = v.mem (buf + payOff) := by
  have h0 : (0 : Ptr).toNat = 0 := rfl
  have h40 : (40 : Ptr).toNat = 40 := rfl
  have hdr := IxHdrReady.of_write (bg.hi0 (w := 40) (by omega)) hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) totalAccs
    (buf + payOff) payLen v w (Nat.le_of_lt (bg.lim0 (w := 40) (by omega))) hdrRun
  have disJ0 {k : Ptr} {n : Nat} (hk : 40 ≤ k.toNat) (hw : k.toNat + n ≤ budget.toNat)
      {x : Ptr} (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat buf 40 x :=
    u64_add_0 buf ▸ bg.disjNat hw (by omega) (Or.inr hk) hx
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + seedOff) TAG_PV_AUTH vk bump w u seed
      (Nat.le_of_lt (bg.lim (k := seedOff) (w := 72) hSB)) seeds
  subst seed
  have hSS : u.cpiTrace = w.cpiTrace ∧ u.callerSlotPrivileges = w.callerSlotPrivileges := by
    cases seeds
    exact ⟨rfl, rfl⟩
  have scU := (sc.step_writeInstruction (bg.fit0 (w := 40) (by omega)) hdrRun).stepSpan
    (bg.fit (k := seedOff) (w := 72) hSB) spEq handlerEq callerEq allocEq slotEq hSS.1 hSS.2 outside
  have disJS {k : Ptr} {n : Nat} (hk : k.toNat + n ≤ seedOff.toNat)
      {x : Ptr} (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat (buf + seedOff) 72 x :=
    bg.disjNat (by omega) hSB (Or.inl hk) hx
  have metasU := (metas.preserve hs.2.2.2.2.2.2.2.2.2 (fun _ hx => disJ0 (by omega) (by omega) hx)).preserve
    outside (fun _ hx => disJS (k := 40) (by omega) hx)
  have infosU := (infos.preserve hs.2.2.2.2.2.2.2.2.2 (fun _ hx => disJ0 (by omega) (by omega) hx)).preserve
    outside (fun _ hx => disJS (by omega) hx)
  have hdrU := hdr.preserve outside (fun _ hx =>
    disJS (k := 0) (n := 40) (by omega) (by simpa only [u64_add_0] using hx))
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + infoBase, entries, views, buf + seedOff + 56, 1⟩
  have bp := bg.off_toNat (k := payOff) (by omega)
  have bs := bg.off_toNat (k := seedOff) (by omega)
  have byteW : w.mem (buf + payOff) = v.mem (buf + payOff) := hs.2.2.2.2.2.2.2.2.2 _ (by
    unfold inSpanNat
    omega)
  have byteU : u.mem (buf + payOff) = w.mem (buf + payOff) := outside _ (by
    unfold inSpanNat
    omega)
  refine ⟨?_, signedCall_of_checked tail, scU, byteU.trans byteW⟩
  simpa only [layout, CpiBufLayout.call, vc] using
    CpiInvokeSpec.of_slices (L := layout) (program := perc) (ix := ⟨buf + payOff, payLen⟩) scU metasU infosU (ec ▸ hdrU)
theorem vault_trail_finish_do {s v t : SvmState} {buf vk totalAccs : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff payLen seedOff : Ptr} {maxTotal : Nat} {op : UInt8}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length ≤ maxTotal) (nv : views.length ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hPS : payOff.toNat < seedOff.toNat) (hSB : seedOff.toNat + 72 ≤ budget.toNat)
    (ec : UInt64.ofNat entries.length = totalAccs) (vc : UInt64.ofNat views.length = totalAccs)
    (payV : v.mem (buf + payOff) = op) (bn : buf.toNat + budget.toNat = s.stackSp.toNat)
    (run : (do
      writeInstruction buf perc.keyPtr (buf + 40) totalAccs (buf + payOff) payLen
      let seed ← writePvPdaSeeds (buf + seedOff) vk bump
      let rc ← sysInvokeSignedC buf (buf + infoBase) totalAccs seed 1
      SolanaM.require (rc == 0) rc) v = .ok () t) :
    ∃ u, CpiInvokeSpec s u ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ perc
        ⟨buf + payOff, payLen⟩ entries views ∧
      SignedCpiCallSpec ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + payOff) = op ∧
      buf.toNat + budget.toNat = s.stackSp.toNat := by
  obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish bg sc metas infos ne nv hM hI hPS hSB ec vc hdrRun seeds tail
  exact ⟨u, wire, ok, scU, payU.trans payV, bn⟩
theorem vault_stage_base {s v z w : SvmState} {buf : Ptr}
    {newEntries : List MetaEntry} {newViews : List AccountView} {budget infoBase payOff : Ptr} {maxTotal k : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (ne' : newEntries.length = k) (nv' : newViews.length = k) (bound : k ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat) (windows : ∀ a ∈ newViews, AccWindow a)
    (rM : writeMetasList (buf + 40) newEntries v = .ok () z)
    (rI : writeInfosList (buf + infoBase) newViews z = .ok () w) : MetasReady w (buf + 40) newEntries ∧
    InfosReady s w (buf + infoBase) newViews ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have m0 : MetasReady v (buf + 40) [] :=
    ⟨by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using
      bg.hi (k := 40) (w := 0) (by
        change 40 ≤ budget.toNat
        omega), rfl⟩
  have i0 : InfosReady s v (buf + infoBase) [] :=
    ⟨by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using
      bg.hi (k := infoBase) (w := 0) (by omega), rfl⟩
  have rM' : writeMetasList (buf + UInt64.ofNat (40 + 16 * 0)) newEntries v = .ok () z := rM
  have rI' : writeInfosList (buf + UInt64.ofNat (infoBase.toNat + 56 * 0)) newViews z = .ok () w := by
    simpa only [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat] using rI
  exact vault_stage_append bg sc m0 i0 rfl rfl ne' nv' (by
    rw [List.length_nil]
    omega) hM hI hP windows rM' rI'
theorem takeover_deposit_tail_payload_wire_core
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.AbstractVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  unfold Percolator.Verify.AbstractVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, s₁, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₂, opRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s₃, amtRun, run⟩ := (bind_ok_iff ..).mp run
  have run' : (writeMetasList (buf + 40)
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0), (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] >>= fun _ =>
      writeInfosList (buf + 280) [dex, pfl, auth, fee, mint, dv, tok] >>= fun _ =>
      (do writeInstruction buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9
          let seed ← writePvPdaSeeds (buf + 1136) vk bump
          let rc ← sysInvokeSignedC buf (buf + 280) 7 seed 1
          SolanaM.require (rc == 0) rc)) s₃ = .ok () t := by
    simpa only [writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using run
  obtain ⟨_, s₁₀, metas, run'⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨_, s₁₇, infos, run⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨bg, sc1, bn⟩ := cpi_budget_of_alloc (reserve := 1208) room hi (by decide) alloc
  obtain ⟨sc3, ready3, _⟩ := bg.step_op_u64 sc1 (k := 1120) (by decide) opRun amtRun
  have pay3 : s₃.mem (buf + 1120) = IxOp.depositCollateral :=
    (List.cons.inj (show s₃.mem (buf + 1120) :: _ = IxOp.depositCollateral :: _ from ready3.2)).1
  obtain ⟨metas17, infos17, sc17, pay17⟩ := vault_stage_base (budget := 1208) (infoBase := 280)
    (payOff := 1120) (maxTotal := 7) (k := 7)
    bg sc3 rfl rfl (by decide) (by decide) (by decide) (by decide) windows metas infos
  exact ⟨buf, vault_trail_finish_do (budget := 1208) (infoBase := 280) (payOff := 1120)
    (payLen := 9) (seedOff := 1136) (maxTotal := 7) bg sc17 metas17 infos17
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) rfl rfl
    ((pay17 (buf + 1120) (Nat.le_refl _)).trans pay3) bn run⟩
theorem takeover_clean_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
  refine ⟨?_, fun ⟨a, old, owner, size, magic, binding⟩ =>
    let ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩⟩
  rintro ⟨a', post, owner, size, magic, binding⟩
  cases old : c.accts k with
  | none =>
    have zero := (frame.absent k clean old a' post).2
    change a'.data.size = PvRecOff.size.toNat at size
    rw [zero] at size
    contradiction
  | some a =>
    obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
    obtain rfl := Option.some.inj (post.symm.trans hb)
    exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
end Percolator.Verify.AbstractShareLedgerVaultTakeover
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeover."
