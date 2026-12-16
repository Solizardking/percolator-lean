import Percolator.Verify.AbstractVaultQueueCpiTransfer
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import LeanSVM.Verify.Hygiene

/-!
Authentic linked-CPI Phase 3 keeper-fee sweep (`takeoverSweepAccounts` +
`cpiVaultTransfer7 ... IxOp.depositCollateral (postFee - preFee) ... 1 0 0`) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`: proves exact
`lpPfl.capital` credit by `amt`, preserved `totalLockedMm`/`totalIm`/`owner`/`dataLen` on
`lpPfl`, and untouched vault slot 0 (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverSweep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultQueueCpiTransfer

/-- Compiled Phase 3 keeper-fee sweep under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler` credits
`lpPfl.capital` by exact `amt`, preserves `totalLockedMm`/`totalIm`/`owner`/`dataLen` on
`lpPfl`, and leaves `vault` (slot 0) untouched. -/
theorem takeover_sweep_authentic_effects {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {perc : AccountView} {vk accs7 : Ptr} {amt : UInt64} {bump : UInt8}
    {s2 u s3 : SvmState} {iVault iDex iPfl iAuth iFee iMint iDv iTok : ι}
    (hAuth : s2.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hRoom : 1265 ≤ s2.stackSp.toNat) (hHi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s2 (AccountView.keyPtr perc) = percProgId)
    (hLens : ∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (hKeyNe : readPubkey s2 (AccountView.keyPtr (L.slotPtr iDex)) ≠
      readPubkey s2 (AccountView.keyPtr (L.slotPtr iPfl)))
    (hNd7 : ([L.slotPtr iDex, L.slotPtr iPfl, L.slotPtr iAuth, L.slotPtr iFee,
      L.slotPtr iMint, L.slotPtr iDv, L.slotPtr iTok] : List AccountView).Nodup)
    (hVaultOut : L.slotPtr iVault ∉ ([L.slotPtr iDex, L.slotPtr iPfl, L.slotPtr iAuth,
      L.slotPtr iFee, L.slotPtr iMint, L.slotPtr iDv, L.slotPtr iTok] : List AccountView))
    (hSwRun : takeoverSweepAccounts (L.slotPtr iDex) (L.slotPtr iPfl) (L.slotPtr iAuth)
      (L.slotPtr iFee) (L.slotPtr iMint) (L.slotPtr iDv) (L.slotPtr iTok) s2 = .ok accs7 u)
    (hCpiRun : cpiVaultTransfer7 perc accs7 IxOp.depositCollateral amt vk bump 1 0 0 u = .ok () s3) :
    (s2.readU64 (L.dataPtr iPfl + PflOff.capital)).toNat + amt.toNat < 2 ^ 64 ∧
    s3.readU64 (L.dataPtr iPfl + PflOff.capital) =
      s2.readU64 (L.dataPtr iPfl + PflOff.capital) + amt ∧
    s3.readU64 (L.dataPtr iPfl + PflOff.totalLockedMm) =
      s2.readU64 (L.dataPtr iPfl + PflOff.totalLockedMm) ∧
    s3.readU64 (L.dataPtr iPfl + PflOff.totalIm) =
      s2.readU64 (L.dataPtr iPfl + PflOff.totalIm) ∧
    readPubkey s3 (L.ownerPtr iPfl) = percProgId ∧
    s3.readU64 (L.lamportsPtr iPfl + 8) = PflOff.size ∧
    (∀ x : Ptr, (L.slotPtr iVault).toNat ≤ x.toNat →
      x.toNat < (L.slotPtr iVault).toNat + 88 + L.origLen iVault + 10240 → s3.mem x = s2.mem x) := by
  obtain ⟨hSwFr, hSwStk, hSwPtrs⟩ := takeover_sweep_accounts_stack (by omega) hHi hSwRun
  have hSwCfg := takeover_sweep_config (L.slotPtr iDex) (L.slotPtr iPfl) (L.slotPtr iAuth)
    (L.slotPtr iFee) (L.slotPtr iMint) (L.slotPtr iDv) (L.slotPtr iTok) s2 accs7 u hSwRun
  have hUAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s2.mem x := fun x hx =>
    hSwFr x fun h => h.elim (fun hLo => by omega) id
  have hPtrsE : u.readU64 (accs7 + 0) = L.slotPtr iDex ∧ u.readU64 (accs7 + 8) = L.slotPtr iPfl ∧
      u.readU64 (accs7 + 16) = L.slotPtr iAuth ∧ u.readU64 (accs7 + 24) = L.slotPtr iFee ∧
      u.readU64 (accs7 + 32) = L.slotPtr iMint ∧ u.readU64 (accs7 + 40) = L.slotPtr iDv ∧
      u.readU64 (accs7 + 48) = L.slotPtr iTok := by
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using hSwPtrs
  have hUSpLo : 1209 ≤ u.stackSp.toNat := by
    have := hSwStk.1
    omega
  have hUSpHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSwStk.2 hHi
  rw [Percolator.Verify.AbstractVaultWithdrawCpi.body_shape] at hCpiRun
  rw [hPtrsE.1, hPtrsE.2.1, hPtrsE.2.2.1, hPtrsE.2.2.2.1, hPtrsE.2.2.2.2.1,
    hPtrsE.2.2.2.2.2.1, hPtrsE.2.2.2.2.2.2] at hCpiRun
  unfold Percolator.Verify.AbstractVaultWithdrawCpi.vtTail at hCpiRun
  obtain ⟨buf, u1, hAlloc, hCpiRun⟩ := (bind_ok_iff ..).mp hCpiRun
  have hAllocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by change 1208 ≤ u.stackSp.toNat
                                                                 omega) hAlloc
  have bg : CpiScratchBudget u 1208 buf :=
    ⟨⟨by change 1208 ≤ u.stackSp.toNat
         omega, hUSpHi⟩, UInt64.lt_iff_toNat_lt.mpr (by change 1208 < u.stackSp.toNat
                                                        omega), hAllocSpec.1⟩
  have hU1Eq : u1 = { u with stackSp := buf } := hAllocSpec.2.2
  subst hU1Eq
  have hAccMem (i : ι) : WireAuto.CpiBufAuto.inAccMem (L.slotPtr i) 88 := by
    have hF := L.fits i
    have hA := L.above i
    have hS : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  have hMems : ∀ a ∈ [L.slotPtr iDex, L.slotPtr iPfl, L.slotPtr iAuth, L.slotPtr iFee,
      L.slotPtr iMint, L.slotPtr iDv, L.slotPtr iTok], WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact hAccMem _
  obtain ⟨s2', sM, sI, sX, hStore, hMetas, hInfos, hInst, _, scX, _, metasR, infosR, hdrR, bytesR, _⟩ :=
    Percolator.Verify.AbstractVaultWithdrawCpi.marshal_stage (s := u) (percProg := perc)
      (op := IxOp.depositCollateral) (amount := amt) bg hMems
  have hBn : buf.toNat + 1208 = u.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = u.stackSp.toNat - 1208 at bNat
    omega
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h1136 : (buf + 1136).toNat = buf.toNat + 1136 := bg.off_toNat (k := 1136) (by decide)
  obtain ⟨uCpi, hSeeds, _, trS, prS, spS, hdS, cpS, txS, slS, _, hSeedFr⟩ :=
    Percolator.Verify.AbstractVaultWithdrawCpi.seeds_run (buf + 1136) vk bump sX (by omega)
  have hTail : (do
      let rc ← sysInvokeSignedC buf (buf + 280) 7 (buf + 1136 + 56) 1
      SolanaM.require (rc == 0) rc) uCpi = .ok () s3 := by
    have hPre : ∀ {α : Type} {f : SolanaM α} {g : α → SolanaM Unit} {a : α} {s0 s1 sF : SvmState},
        f s0 = .ok a s1 → (f >>= g) s0 = .ok () sF → g a s1 = .ok () sF := by
      intro α f g a s0 s1 sF hf hfg
      obtain ⟨a', s1', hf', hg'⟩ := (bind_ok_iff ..).mp hfg
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hf'.symm.trans hf)
      exact hg'
    have hS1 : (CPI.writeInstruction buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9 >>= fun _ =>
        writePvPdaSeeds (buf + 1136) vk bump) sI = .ok (buf + 1136 + 56) uCpi :=
      (bind_ok_iff ..).mpr ⟨(), sX, hInst, hSeeds⟩
    have hS2 := Percolator.Verify.AbstractVaultWithdrawCpi.infos7_run (rest := fun _ => _) hInfos hS1
    have hS3 := Percolator.Verify.AbstractVaultWithdrawCpi.metas7_run (rest := fun _ => _) hMetas hS2
    have hDet := Percolator.Verify.AbstractVaultWithdrawCpi.op_run (rest := fun _ => _) hStore hS3
    exact hPre (g := fun seedPtr => sysInvokeSignedC buf (buf + 280) 7 seedPtr 1 >>= fun rc =>
      SolanaM.require (rc == 0) rc) hDet (by simpa only [bind_assoc] using hCpiRun)
  obtain ⟨rc, s3', hSys, hReq⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  let call : CpiCallArgs := (Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout buf
    (L.slotPtr iDex) (L.slotPtr iPfl) (L.slotPtr iAuth) (L.slotPtr iFee)
    (L.slotPtr iMint) (L.slotPtr iDv) (L.slotPtr iTok)).call
  have hOk := signedCall_of_run (call := call) hSys
  have scS : CpiScratchFrame buf u.stackSp u uCpi :=
    ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
     slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx =>
      (hSeedFr x (by unfold inSpanNat
                     omega)).trans (scX.outside x hx)⟩
  have hFr' : ∀ x, ¬ inSpanNat (buf + 1136) 72 x → uCpi.mem x = sX.mem x := hSeedFr
  have h40 : (buf + 40).toNat = buf.toNat + 40 := bg.off_toNat (k := 40) (by decide)
  have h280 : (buf + 280).toNat = buf.toNat + 280 := bg.off_toNat (k := 280) (by decide)
  have metasS := metasR.preserve (W := inSpanNat (buf + 1136) 72) hFr' fun x hx => by
    simp only [Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout,
      Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, List.length_cons, List.length_nil] at hx
    unfold inSpanNat at hx ⊢
    rw [h40] at hx
    rw [h1136]
    omega
  have infosS := infosR.preserve (W := inSpanNat (buf + 1136) 72) hFr' fun x hx => by
    simp only [Percolator.Verify.AbstractVaultWithdrawCpi.vtLayout, List.length_cons, List.length_nil] at hx
    unfold inSpanNat at hx ⊢
    rw [h280] at hx
    rw [h1136]
    omega
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 1136) 72) hFr' fun x hx => by
    unfold inSpanNat at hx ⊢
    omega
  have hWire : CpiInvokeSpec u uCpi call perc ⟨buf + 1120, 9⟩
      (Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries (L.slotPtr iDex) (L.slotPtr iPfl)
        (L.slotPtr iAuth) (L.slotPtr iFee) (L.slotPtr iMint) (L.slotPtr iDv) (L.slotPtr iTok))
      [L.slotPtr iDex, L.slotPtr iPfl, L.slotPtr iAuth, L.slotPtr iFee,
       L.slotPtr iMint, L.slotPtr iDv, L.slotPtr iTok] :=
    CpiInvokeSpec.of_slices scS metasS infosS hdrS
  have h1120 : (buf + 1120).toNat = buf.toNat + 1120 := bg.off_toNat (k := 1120) (by decide)
  have hDataNW : (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by omega
  have bytesS := bytesR.preserve (W := inSpanNat (buf + 1136) 72) hFr' fun x hx => by
    simp only [List.cons_append, List.nil_append, List.length_cons, u64ToLeBytes, List.length_nil] at hx
    unfold inSpanNat at hx ⊢
    omega
  obtain ⟨hOp, hAmt⟩ := Percolator.Verify.AbstractVaultQueueCpiBind.op_and_u64_of_memReadBytes
    (hWire.dataPtr ▸ hDataNW) (hWire.bytes_of_ready_len (n := 9) bytesS rfl)
  have hPercKP : (AccountView.keyPtr perc).toNat = perc.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hProgU : readPubkey u (AccountView.keyPtr perc) = percProgId :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hUAb x (by omega)).trans hProg
  have hLensU : ∀ i, (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := fun i => by
    have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    have hA := L.above i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hUAb x (by omega)]
    exact hLens i
  have hKeyU (i : ι) : readPubkey u (AccountView.keyPtr (L.slotPtr i)) =
      readPubkey s2 (AccountView.keyPtr (L.slotPtr i)) := by
    have hF := L.fits i
    have hA := L.above i
    have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hUAb x (by omega)
  have hAuthRes := authentic_cpi_of_wire (L := L) (isWithdraw := false) (amt := amt) (iPfl := iPfl)
    (hSwCfg.1.trans hAuth) hWire hOk hUSpHi hPercAb hProgU rfl hDataNW hOp hAmt
    ⟨L.slotPtr iDex, 1, 0, 1, 0, _, _, rfl, rfl, by rwa [hKeyU iDex, hKeyU iPfl]⟩
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨_, rfl⟩) hNd7 hLensU
  have hPflF := L.fits iPfl
  have hPflDP := L.dataPtr_toNat iPfl
  have hPflAb := L.above iPfl
  have hS : PflOff.size.toNat = 976 := rfl
  have hAddOff (off : UInt64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat) :
      (L.dataPtr iPfl + off).toNat = (L.slotPtr iPfl).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPflDP]
  have hPflRdU (off : UInt64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat) :
      u.readU64 (L.dataPtr iPfl + off) = s2.readU64 (L.dataPtr iPfl + off) := by
    have hAdd := hAddOff off hOff
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hUAb x (by omega)
  have hPflKeep (off : UInt64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat)
      (hDisj : off.toNat + 8 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off.toNat) :
      s3.readU64 (L.dataPtr iPfl + off) = s2.readU64 (L.dataPtr iPfl + off) := by
    have hAdd := hAddOff off hOff
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans (hPflRdU off hOff)
    unfold inSpan at hx
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
    let d := x.toNat - (L.dataPtr iPfl + off).toNat
    have hXEq : x = L.dataPtr iPfl + UInt64.ofNat (off.toNat + d) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), hPflDP]
      omega
    rw [hXEq]
    exact hAuthRes.2.2.2.1 (off.toNat + d) (by omega) (by omega)
  have hCap := hAuthRes.2.2.1
  dsimp only at hCap
  rw [hPflRdU PflOff.capital (by decide)] at hCap
  refine ⟨hCap.1, hCap.2, hPflKeep PflOff.totalLockedMm (by decide) (Or.inl (by decide)),
    hPflKeep PflOff.totalIm (by decide) (Or.inr (by decide)), hAuthRes.2.2.2.2.1, hAuthRes.2.2.2.2.2.1,
    fun x hxLo hxHi => (hAuthRes.2.2.2.2.2.2 iVault hVaultOut x hxLo hxHi).trans
      (hUAb x (Nat.le_trans (L.above iVault) hxLo))⟩

#print axioms takeover_sweep_authentic_effects

end Percolator.Verify.AbstractVaultLpTakeoverSweep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverSweep."
