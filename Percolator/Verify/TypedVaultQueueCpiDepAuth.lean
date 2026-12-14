import Percolator.Verify.TypedVaultQueueCpiTransfer
import Percolator.Verify.TypedShareLedgerVaultDeposit
import LeanSVM.Verify.Hygiene

/-!
Specializes `authentic_cpi_of_wire` to Op 2 (`DepositVault`) 7-account `cpiVaultTransfer7`
(Core Op 6 `DepositCollateral`, `nTrail = 0, usePdaSigner = 0`) in BOTH `.direct` and
`.committed` modes — ZERO `VaultDepositCommitSpec`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepAuth

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedVaultQueueCpiBind Percolator.Verify.TypedVaultQueueCpiTransfer

/-- Authentic-CPI postcondition for Op 2 (`DepositVault`) 7-account `cpiVaultTransfer7`
(works in BOTH `.direct` and `.committed` modes, ZERO `VaultDepositCommitSpec`). -/
theorem deposit_cpi_authentic {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {s t : SvmState}
    {program dex pfl owner token mint dexVault tokenProgram : AccountView}
    {accs amount : UInt64} {iPfl : ι}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (hPercAb : STACK_MEM_HI.toNat ≤ program.toNat ∧ program.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s (AccountView.keyPtr program) = percProgId)
    (hPfl : pfl = L.slotPtr iPfl)
    (hNe01 : readPubkey s (AccountView.keyPtr dex) ≠ readPubkey s (AccountView.keyPtr (L.slotPtr iPfl)))
    (hMap : ∀ v ∈ [dex, pfl, owner, token, mint, dexVault, tokenProgram], ∃ i, v = L.slotPtr i)
    (hNd : ([dex, pfl, owner, token, mint, dexVault, tokenProgram] : List AccountView).Nodup)
    (hLens : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.depositCollateral amount 0 0 0 0 0 s = .ok () t) :
    (cpiCallerPrivileges s.callerSlotPrivileges s.mem
      (expectedCpiInfo s (s.stackSp - 1208 + 280 + 56) (L.slotPtr iPfl))).2 = true ∧
    (let cap := s.readU64 (L.dataPtr iPfl + PflOff.capital)
     cap.toNat + amount.toNat < 2 ^ 64 ∧
     t.readU64 (L.dataPtr iPfl + PflOff.capital) = cap + amount) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      t.mem (L.dataPtr iPfl + UInt64.ofNat off) = s.mem (L.dataPtr iPfl + UInt64.ofNat off)) ∧
    readPubkey t (L.ownerPtr iPfl) = percProgId ∧
    t.readU64 (L.lamportsPtr iPfl + 8) = PflOff.size ∧
    (∀ k : ι, L.slotPtr k ∉ [dex, pfl, owner, token, mint, dexVault, tokenProgram] →
      ∀ x : Ptr, (L.slotPtr k).toNat ≤ x.toNat →
      x.toNat < (L.slotPtr k).toNat + 88 + L.origLen k + 10240 → t.mem x = s.mem x) := by
  let buf := s.stackSp - 1208
  let entries := Percolator.Verify.TypedVaultWithdrawCpi.vtEntries dex pfl owner token mint dexVault tokenProgram
  let views := [dex, pfl, owner, token, mint, dexVault, tokenProgram]
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, 0, 0⟩
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  have fit : layout.Fits buf s.stackSp := by
    have fits := Percolator.Verify.TypedVaultWithdrawCpi.vt_fits bg dex pfl owner token mint dexVault tokenProgram
    exact ⟨fits.ixBounds, fits.metasBounds, fits.infosBounds, fits.stackLimit,
      fits.disjIxMetas, fits.disjIxInfos, fits.disjMetasInfos, fits.metasCount, fits.viewsCount⟩
  have mems : ∀ a ∈ views, WireAuto.CpiBufAuto.inAccMem a 88 := fun a ha => by
    obtain ⟨i, rfl⟩ := hMap a ha
    have hF := L.fits i
    exact ⟨L.above i, by omega⟩
  obtain ⟨s2, sM, sI, u, hOpS, hM, hI, hX, wire, _, _, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := layout) (km := 40) (ki := 280) (kd := 1120)
      program IxOp.depositCollateral amount bg fit mems rfl rfl rfl (by decide)
      (by change 40 + 16 * 7 ≤ 1120
          decide)
      (by change 280 + 56 * 7 ≤ 1120
          decide) (by decide)
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq] at run
  iterate 7
    rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  simp only [show ¬ ((0 : UInt64) > 0) from by decide, show (7 : UInt64) + 0 = 7 from rfl,
    show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  have hAl : stackAlloc 1208 s = .ok buf { s with stackSp := buf } := rfl
  rw [hAl] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 1120) 0 IxOp.depositCollateral >>= fun _ => storeU64 (buf + 1120) 1 amount)
      writeMetasList layout.metasPtr layout.entries
      writeInfosList layout.infosPtr layout.views
      CPI.writeInstruction buf program.keyPtr layout.metasPtr (UInt64.ofNat layout.entries.length)
        (buf + 1120) 9
      let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [layout, entries, views, Percolator.Verify.TypedVaultWithdrawCpi.vtEntries,
      writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, b1, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOpS] at b1
  cases b1
  obtain ⟨_, _, b2, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at b2
  cases b2
  obtain ⟨_, _, b3, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at b3
  cases b3
  obtain ⟨_, _, b4, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at b4
  cases b4
  have hDPNW : (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
    have b1120 := bg.off_toNat (k := 1120) (by decide)
    have bNat := bg.bNat
    have := s.stackSp.toNat_lt
    change (buf + 1120).toNat = buf.toNat + 1120 at b1120
    change buf.toNat = s.stackSp.toNat - 1208 at bNat
    omega
  have hPay := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  obtain ⟨hOp, hAmt⟩ := op_and_u64_of_memReadBytes (wire.dataPtr ▸ hDPNW) hPay
  have hRes := authentic_cpi_of_wire (L := L) (isWithdraw := false) (amt := amount) (iPfl := iPfl)
    hAuth wire (signedCall_of_checked (err := id) checked) room.2 hPercAb hProg rfl hDPNW
    hOp hAmt ⟨dex, 1, 0, 1, 0, _, _, by dsimp only [layout, entries, Percolator.Verify.TypedVaultWithdrawCpi.vtEntries]
                                        rw [hPfl],
      by dsimp only [layout, views]
         rw [hPfl], hNe01⟩ hMap hNd hLens
  have hWr5 : (cpiCallerPrivileges s.callerSlotPrivileges s.mem
      (expectedCpiInfo s (buf + 280 + 56) (L.slotPtr iPfl))).2 = true := by
    have hAw := hRes.2.1
    unfold cpiMetaAllowsWrite at hAw
    have hPriv : (layout.call.inv u).callerSlotPrivileges = s.callerSlotPrivileges := wire.privileges
    have hF := L.fits iPfl
    have hAb := L.above iPfl
    have hSp2 := room.2
    have hEqMem (off : Nat) (hOff : off < 88) : u.mem (L.slotPtr iPfl + UInt64.ofNat off) =
        s.mem (L.slotPtr iPfl + UInt64.ofNat off) := by
      have hAdd : (L.slotPtr iPfl + UInt64.ofNat off).toNat = (L.slotPtr iPfl).toNat + off :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact wire.above _ (by omega)
    have h72 : (L.slotPtr iPfl + ABI.accLamportsOffset).toNat = (L.slotPtr iPfl).toNat + 72 :=
      L.lamportsPtr_toNat iPfl
    have hSub (c : Nat) (hc : c ≤ 72) :
        L.slotPtr iPfl + ABI.accLamportsOffset - UInt64.ofNat c = L.slotPtr iPfl + UInt64.ofNat (72 - c) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [h72, UInt64.toNat_ofNat_of_lt' (by change c < 2 ^ 64
                                                   omega)]
            omega)),
        h72, UInt64.toNat_ofNat_of_lt' (by change c < 2 ^ 64
                                           omega),
        u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hCP : cpiCallerPrivileges (layout.call.inv u).callerSlotPrivileges u.mem
        (expectedCpiInfo s (layout.call.infosPtr + 56) (L.slotPtr iPfl)) =
        cpiCallerPrivileges s.callerSlotPrivileges s.mem
        (expectedCpiInfo s (buf + 280 + 56) (L.slotPtr iPfl)) := by
      unfold cpiCallerPrivileges
      rw [hPriv]
      dsimp only [layout, CpiBufLayout.call, expectedCpiInfo]
      cases s.callerSlotPrivileges (L.slotPtr iPfl + ABI.accLamportsOffset)
      · cases s.callerSlotPrivileges (AccountView.keyPtr (L.slotPtr iPfl))
        · have h71 := hSub 71 (by decide)
          have h70 := hSub 70 (by decide)
          change (u.mem (L.slotPtr iPfl + ABI.accLamportsOffset - UInt64.ofNat 71) != 0,
              u.mem (L.slotPtr iPfl + ABI.accLamportsOffset - UInt64.ofNat 70) != 0) =
            (s.mem (L.slotPtr iPfl + ABI.accLamportsOffset - UInt64.ofNat 71) != 0,
              s.mem (L.slotPtr iPfl + ABI.accLamportsOffset - UInt64.ofNat 70) != 0)
          rw [h71, h70, hEqMem 1 (by decide), hEqMem 2 (by decide)]
        · rfl
      · rfl
    rw [hCP] at hAw
    cases hB : (cpiCallerPrivileges s.callerSlotPrivileges s.mem
        (expectedCpiInfo s (buf + 280 + 56) (L.slotPtr iPfl))).2
    · simp [hB] at hAw
    · rfl
  exact ⟨hWr5, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1, hRes.2.2.2.2.2.2⟩

#print axioms deposit_cpi_authentic

end Percolator.Verify.TypedVaultQueueCpiDepAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepAuth."
