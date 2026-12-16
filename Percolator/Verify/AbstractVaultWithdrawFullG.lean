import Percolator.Verify.AbstractVaultWithdrawFullF
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem marshal_trail_stage {s : SvmState}
    {percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {op : UInt8} {amount : UInt64} {buf : Ptr}
    (bg : CpiScratchBudget s 1208 buf) (hlen : mkts.length ≤ 8)
    (mems : ∀ a ∈ vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts, inAccMem a 88)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hc : TrailCursors (trailStartOf mkts) mkts s) :
    let L := vtLayoutTrail buf dex vaultPfl pda tokAcc mint dexVault tokProg mkts
    ∃ s2 sM sI sT sX,
      (storeU8 (buf + 1120) 0 op >>= fun _ => storeU64 (buf + 1120) 1 amount) { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList (buf + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) s2 = .ok () sM ∧
      writeInfosList (buf + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] sM = .ok () sI ∧
      (if UInt64.ofNat mkts.length > 0 then
          appendTrailReadonlyLoop (trailStartOf mkts) (buf + 40 + 112) (buf + 280 + 392) 0 (UInt64.ofNat mkts.length)
        else pure ()) sI = .ok () sT ∧
      writeInstruction buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length) (buf + 1120) 9 sT = .ok () sX ∧
      CpiScratchFrame buf s.stackSp s sX ∧ CfgKept s sX ∧
      MetasReady sX (buf + 40) L.entries ∧ InfosReady s sX (buf + 280) L.views ∧
      IxHdrReady sX buf percProg.keyPtr (buf + 40) (UInt64.ofNat L.entries.length) (buf + 1120) 9 ∧
      BytesReady sX (buf + 1120) ([op] ++ u64ToLeBytes amount) := by
  intro L
  obtain ⟨_, -, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl bg.room bg.bufNz bg.bufEq.symm
  have bn := buf1208_nat bg
  have hi := bg.room.2
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have b40 : (buf + 40).toNat = buf.toNat + 40 := buf1208_off bg 40 (by decide)
  have b280 : (buf + 280).toNat = buf.toNat + 280 := buf1208_off bg 280 (by decide)
  have b152 : (buf + 40 + 112).toNat = buf.toNat + 152 := by
    have : (112 : UInt64).toNat = 112 := rfl
    rw [u64_add_toNat_noWrap (by omega), b40, this]
  have b672 : (buf + 280 + 392).toNat = buf.toNat + 672 := by
    have : (392 : UInt64).toNat = 392 := rfl
    rw [u64_add_toNat_noWrap (by omega), b280, this]
  have b1120 : (buf + 1120).toNat = buf.toNat + 1120 := buf1208_off bg 1120 (by decide)
  obtain ⟨s2, hOp, sc2, brIx2, -⟩ := bg.op_u64_seq sc0 1120 op amount (by decide)
  have hOpMem : MemOnly { s with stackSp := buf } s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    cases h1
    cases h2
    exact ⟨_, rfl⟩
  obtain ⟨sM, hM⟩ := writeMetasList_ok (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) (buf + 40) s2
  have hmOut : ∀ x : Ptr, ¬ inSpanNat (buf + 40) (16 * 7) x → sM.mem x = s2.mem x :=
    (writeMetasList_ok_spec _ _ _ _ (show (buf + 40).toNat + 16 * 7 < 2 ^ 64 by omega) hM).2.2.2.2.2.2
  have hMrM := MetasReady.of_write (show (buf + 40).toNat + 16 * 7 ≤ STACK_MEM_HI.toNat by omega) hM
  obtain ⟨sI, hI⟩ := writeInfosList_ok [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] (buf + 280) sM
  have hAbvM : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx =>
    (hmOut x (by
      unfold inSpanNat
      omega)).trans (sc2.outside x (Or.inr (by omega)))
  have hWin7 : ∀ a ∈ [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a (List.mem_append_left mkts ha))
  have hIrI := InfosReady.of_write (show (buf + 280).toNat + 56 * 7 ≤ STACK_MEM_HI.toNat by omega) hWin7 hAbvM hI
  have hiOut : ∀ x : Ptr, ¬ inSpanNat (buf + 280) (56 * 7) x → sI.mem x = sM.mem x :=
    (writeInfosList_accMem_spec hIrI.1 hWin7 hAbvM hI).2.2.2.2.2.2.2
  have hMrI := hMrM.preserve hiOut fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by
    unfold inSpanNat at hx ⊢
    omega
  have brIxI := brIx2.preserveSpan2 bg (k2 := 40) (k3 := 280) (w1 := 9) (w2 := 16 * 7) (w3 := 56 * 7)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) hmOut hiOut
  have hMemMI : MemOnly s2 sI := (writeMetasList_memOnly _ _ hM).trans (writeInfosList_memOnly _ _ hI)
  have scI := cpiScratchFrame_of_memOnly sc2 hMemMI fun x hx =>
    (hiOut x (by
      unfold inSpanNat
      omega)).trans (hmOut x (by
        unfold inSpanNat
        omega))
  have cfgI : CfgKept s sI := hMemMI.cfg.trans hOpMem.cfg
  have hTrailStep : ∃ sT,
      (if UInt64.ofNat mkts.length > 0 then
          appendTrailReadonlyLoop (trailStartOf mkts) (buf + 40 + 112) (buf + 280 + 392) 0 (UInt64.ofNat mkts.length)
        else pure ()) sI = .ok () sT ∧
      CpiScratchFrame buf s.stackSp s sT ∧ CfgKept s sT ∧
      MetasReady sT (buf + 40) L.entries ∧ InfosReady s sT (buf + 280) L.views ∧
      BytesReady sT (buf + 1120) ([op] ++ u64ToLeBytes amount) := by
    cases hmk : mkts with
    | nil =>
      simp only [show ¬ (UInt64.ofNat ([] : List AccountView).length > 0) from by decide, ↓reduceIte]
      exact ⟨sI, rfl, scI, cfgI, by simpa [L, vtLayoutTrail, vtEntriesTrail, trailEntries, hmk] using hMrI,
        by simpa [L, vtLayoutTrail, vtViewsTrail, hmk] using hIrI, brIxI⟩
    | cons m0 rest =>
      have hlenC : (m0 :: rest).length ≤ 8 := hmk ▸ hlen
      simp only [u64_ofNat_pos_cons hlenC, ↓reduceIte]
      have hAbvI : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sI.mem x = s.mem x := fun x hx =>
        scI.agreeAbove x (Nat.le_trans hi hx)
      have hmC : ∀ m ∈ m0 :: rest, inAccMem m 88 := fun m hm => mems m (by simp [vtViewsTrail, hmk, hm])
      obtain ⟨sT, hLoop, hMemLoop, hMrTail, hIrTail, hFrLoop⟩ :=
        appendTrailReadonlyLoop_ok s (buf + 40 + 112) (buf + 280 + 392) (m0 :: rest).length hlenC
          (by omega) (by omega) (m0 :: rest) (trailStartOf (m0 :: rest)) 0 sI (by simp) (by simp) hmC
          (fun m hm => (hAbvI m (hmC m hm).1).trans (hnd m (hmk ▸ hm)))
          (TrailCursors.of_above hAbvI hmC (hmk ▸ hc)) hAbvI
      simp only [UInt64.zero_mul, u64_add_0] at hMrTail hIrTail hFrLoop
      have hWFr : ∀ x, ¬ (inSpanNat (buf + 40 + 112) (16 * (m0 :: rest).length) x ∨
          inSpanNat (buf + 280 + 392) (56 * (m0 :: rest).length) x) → sT.mem x = sI.mem x :=
        fun x hx => hFrLoop x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2))
      refine ⟨sT, hmk ▸ hLoop, cpiScratchFrame_of_memOnly scI hMemLoop fun x hx => hFrLoop x
          (by unfold inSpanNat
              omega)
          (by unfold inSpanNat
              omega),
        hMemLoop.cfg.trans cfgI, ?_, ?_, brIxI.preserve hWFr fun x (hx : inSpanNat (buf + 1120) 9 x) hw => by
          unfold inSpanNat at hx hw
          omega⟩
      · simpa only [L, vtLayoutTrail, vtEntriesTrail, hmk] using MetasReady.append_slices
          (hMrI.preserve hWFr fun x (hx : inSpanNat (buf + 40) (16 * 7) x) hw => by
            unfold inSpanNat at hx hw
            omega)
          (show MetasReady sT (buf + 40 + UInt64.ofNat (16 * 7)) (trailEntries (m0 :: rest)) from hMrTail)
          (by simp only [vtEntries, trailEntries, List.length_append, List.length_cons, List.length_nil,
                List.length_map] at hlenC ⊢
              omega)
      · simpa only [L, vtLayoutTrail, vtViewsTrail, hmk] using InfosReady.append_slices
          (hIrI.preserve hWFr fun x (hx : inSpanNat (buf + 280) (56 * 7) x) hw => by
            unfold inSpanNat at hx hw
            omega)
          (show InfosReady s sT (buf + 280 + UInt64.ofNat (56 * 7)) (m0 :: rest) from hIrTail)
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlenC ⊢
              omega)
  obtain ⟨sT, hT, scT, cfgT, mrT, irT, brT⟩ := hTrailStep
  obtain ⟨sX, hX⟩ := writeInstruction_ok buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length)
    (buf + 1120) 9 sT
  have hxSpec := writeInstruction_ok_spec buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length)
    (buf + 1120) 9 sT sX (by omega) hX
  have hMemX : MemOnly sT sX := by
    cases hX
    exact ⟨_, rfl⟩
  have eL1 : L.entries.length = 7 + mkts.length := vtEntriesTrail_len ..
  have eL2 : L.views.length = 7 + mkts.length := vtViewsTrail_len ..
  have hNumEq : (7 : UInt64) + UInt64.ofNat mkts.length = UInt64.ofNat L.entries.length :=
    ((congrArg UInt64.ofNat eL1).trans (UInt64.ofNat_add ..)).symm
  exact ⟨s2, sM, sI, sT, sX, hOp, hM, hI, hT, hX,
    cpiScratchFrame_of_memOnly scT hMemX fun x hx => hxSpec.2.2.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      omega),
    hMemX.cfg.trans cfgT,
    mrT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x hx => by
      unfold inSpanNat at hx ⊢
      omega,
    irT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x hx => by
      unfold inSpanNat at hx ⊢
      omega,
    hNumEq ▸ IxHdrReady.of_write (by omega) hX,
    brT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x (hx : inSpanNat (buf + 1120) 9 x) => by
      unfold inSpanNat at hx ⊢
      omega⟩
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
