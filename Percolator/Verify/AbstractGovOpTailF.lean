import Percolator.Verify.AbstractGovOpTailE
import Percolator.Verify.TypedGovCpiDisjoint
/-! `systemAllocateWithSeeds` escrow-tail preservation, plus the CPI staging kit shared with `systemAssignWithSeeds`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailF
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs Percolator GovernanceModule
open AbstractGovUnlockLayout TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB
open AbstractGovOpTailC TypedGovSplTailHelpers AbstractGovOpTailD AbstractGovOpTailE
/-- A key equal to the all-zero System program id passes `memIsZero32`. -/
theorem isSystemProg_of_key {s : SvmState} {p : Ptr}
    (hKey : readPubkey s p = systemProgId) : memIsZero32 s.mem p = true := by
  unfold memIsZero32
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64,
    show s.readU64 p = 0 from congrArg Pubkey.w0 hKey, show s.readU64 (p + 8) = 0 from congrArg Pubkey.w1 hKey,
    show s.readU64 (p + 16) = 0 from congrArg Pubkey.w2 hKey, show s.readU64 (p + 24) = 0 from congrArg Pubkey.w3 hKey]
  rfl
/-- The single account info written at `buf + 56` decodes to the fields `writeAccountInfo` stored. -/
theorem decode_single_info_fields {sA sI : SvmState} {buf : Ptr} {acc : AccountView}
    (hBufHi : buf.toNat + 112 ≤ STACK_MEM_HI.toNat) (hInfo : CPI.writeAccountInfo (buf + 56) acc sA = .ok () sI)
    {sPrep : SvmState} (hAfter : ∀ x, ¬ inSpanNat buf 40 x → sPrep.mem x = sI.mem x) :
    ∃ info : CpiAccountInfo, decodeCpiInfos sPrep.mem (buf + 56) 1 = [info] ∧ info.infoPtr = buf + 56 ∧
      info.lamportsPtr = acc + ABI.accLamportsOffset ∧ info.dataLen = sA.readU64 (acc + ABI.accDataLenOffset) ∧
      info.dataPtr = AccountView.dataPtr acc ∧ info.ownerPtr = AccountView.ownerPtr acc := by
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by
    have : (56 : UInt64).toNat = 56 := rfl
    omega)
  have hSpec := writeAccountInfo_ok_spec (buf + 56) acc sA sI (by omega) hInfo
  have hU64 : ∀ c : UInt64, c.toNat ≤ 32 → sPrep.readU64 (buf + 56 + c) = sI.readU64 (buf + 56 + c) := by
    intro c hc
    have hC : (buf + 56 + c).toNat = buf.toNat + 56 + c.toNat := by
      rw [u64_add_toNat_noWrap (by omega), h56]
    exact slot_u64_eq_of_mem_agree (by omega) fun x h1 h2 => hAfter x (by
      unfold inSpanNat
      omega)
  refine ⟨{
    infoPtr := buf + 56
    keyPtr := memReadU64 sPrep.mem (buf + 56)
    lamportsPtr := memReadU64 sPrep.mem (buf + 56 + 8)
    dataLen := memReadU64 sPrep.mem (buf + 56 + 16)
    dataPtr := memReadU64 sPrep.mem (buf + 56 + 24)
    ownerPtr := memReadU64 sPrep.mem (buf + 56 + 32)
    isSigner := sPrep.mem (buf + 56 + 48) != 0
    isWritable := sPrep.mem (buf + 56 + 49) != 0
  }, rfl, rfl, (memReadU64_eq_readU64 ..).trans ((hU64 8 (by decide)).trans hSpec.2.2.2.2.2.1),
    (memReadU64_eq_readU64 ..).trans ((hU64 16 (by decide)).trans hSpec.2.2.2.2.2.2.1),
    (memReadU64_eq_readU64 ..).trans ((hU64 24 (by decide)).trans hSpec.2.2.2.2.2.2.2.1),
    (memReadU64_eq_readU64 ..).trans ((hU64 32 (by decide)).trans hSpec.2.2.2.2.2.2.2.2.1)⟩
/-- Staging shared by the PDA-signed System CPIs: decoded invocation, its resolved info and the handler frame. -/
theorem sysSeedsCpi_prep {s s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ sP : SvmState} {buf sys acc k seeds cnt dl : UInt64}
    {op : UInt32} (hBuf : buf.toNat + 116 ≤ STACK_MEM_HI.toNat) (hk : buf.toNat + k.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (hSys : STACK_MEM_HI.toNat ≤ sys.toNat ∧ sys.toNat + 40 < 2 ^ 64)
    (hAcc : STACK_MEM_HI.toNat ≤ acc.toNat ∧ acc.toNat + 88 < 2 ^ 64)
    (hHand : s.cpiHandler = defaultCpiHandler) (hSysKey : accKey s sys = systemProgId)
    (hs₁ : s₁ = SymExec.withStackSp s buf) (hs₂ : s₂ = s₁.writeU64 (buf + k + 0) seeds)
    (hs₃ : s₃ = s₂.writeU64 (buf + k + 8) cnt) (hs₄ : s₄ = s₃.writeU32 (buf + 112 + 0) op)
    (h5h : s₅.cpiHandler = s₄.cpiHandler)
    (h5m : ∀ x : Ptr, buf.toNat ≤ x.toNat → x.toNat < buf.toNat + 116 ∨ STACK_MEM_HI.toNat ≤ x.toNat →
      s₅.mem x = s₄.mem x)
    (hMt : writeMeta (buf + 40) acc 1 1 s₅ = .ok () s₆) (hAi : writeAccountInfo (buf + 56) acc s₆ = .ok () s₇)
    (hIx : writeInstruction buf (AccountView.keyPtr sys) (buf + 40) 1 (buf + 112) dl s₇ = .ok () s₈)
    (hcpi : sysInvokeSignedC buf (buf + 56) 1 (buf + k) 1 s₈ = .ok 0 sP) :
    sP.cpiHandler = defaultCpiHandler ∧ sP.stackSp = s₅.stackSp ∧
    (∀ x : Ptr, buf.toNat + 112 ≤ x.toNat → s₈.mem x = s₅.mem x) ∧
    ∃ inv info m', isSystemProgInv s₈.mem inv ∧ inv.dataLen = dl ∧ inv.dataPtr = buf + 112 ∧
      memReadU32 s₈.mem inv.dataPtr = op ∧ resolveDefaultCpiInfos s₈.mem inv = some [info] ∧
      info.infoPtr = buf + 56 ∧ info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      info.dataLen = s.readU64 (acc + ABI.accDataLenOffset) ∧ info.dataPtr = AccountView.dataPtr acc ∧
      info.ownerPtr = AccountView.ownerPtr acc ∧ defaultCpiHandler s₈.mem inv = (0, m') ∧
      ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → m' x = s₈.mem x → sP.mem x = s.mem x := by
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hBA : ∀ d : UInt64, d.toNat ≤ 116 → (buf + d).toNat = buf.toNat + d.toNat :=
    fun d hd => u64_add_toNat_noWrap (by omega)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hBA 40 (by decide)
  have h56 : (buf + 56).toNat = buf.toNat + 56 := hBA 56 (by decide)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := hBA 112 (by decide)
  have hkk : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have hk8 : (buf + k + 8).toNat = buf.toNat + k.toNat + 8 :=
    (u64_add_toNat_noWrap (show (buf + k).toNat + 8 < 2 ^ 64 by omega)).trans (congrArg (· + 8) hkk)
  have hOut : ∀ (p : Ptr) (n : Nat) (x : Ptr), x.toNat < p.toNat ∨ p.toNat + n ≤ x.toNat → ¬ inSpanNat p n x :=
    fun p n x hx h => by
      unfold inSpanNat at h
      omega
  have hOutS : ∀ (p : Ptr) (n : UInt64) (x : Ptr), p.toNat + n.toNat ≤ x.toNat → ¬ inSpan p n x := fun p n x hx h => by
    unfold inSpan at h
    omega
  have hIxS := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hAiS := writeAccountInfo_ok_spec _ _ _ _ (by omega) hAi
  have hMtS := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hMt
  have h87 := hIxS.2.2.2.2.2.2.2.2.2
  have h76 := hAiS.2.2.2.2.2.2.2.2.2.2.2
  have h65 := hMtS.2.2.2.2.2.2.2
  have h85 : ∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + 107 ≤ x.toNat → s₈.mem x = s₅.mem x := fun x hx =>
    (h87 x (hOut _ _ _ (by omega))).trans ((h76 x (hOut _ _ _ (by omega))).trans (h65 x (hOut _ _ _ (by omega))))
  have h5s : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₅.mem x = s.mem x := fun x hx => by
    rw [h5m x (by omega) (Or.inr hx), hs₄, u64_add_0,
      mem_writeU32_outside _ _ _ _ (by omega) (hOutS _ _ _ (by omega)), hs₃,
      mem_writeU64_outside_span _ _ _ _ (by omega) (hOutS _ _ _ (by omega)), hs₂, u64_add_0,
      mem_writeU64_outside_span _ _ _ _ (by omega) (hOutS _ _ _ (by omega)), hs₁]
    rfl
  have h8s : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₈.mem x = s.mem x := fun x hx =>
    (h85 x (Or.inr (by omega))).trans (h5s x hx)
  have hH8 : s₈.cpiHandler = defaultCpiHandler := by
    rw [hIxS.2.1, hAiS.2.1, hMtS.2.1, h5h, hs₄, hs₃, hs₂, hs₁]
    exact hHand
  obtain ⟨info, hInfos, hIp, hLam, hDL, hDP, hOP⟩ := decode_single_info_fields (by omega) hAi h87
  obtain ⟨hZero, hProp⟩ := sysInvokeSignedC_ok_elim hcpi
  rw [hH8] at hZero hProp
  have hMeta := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s₈ sP 0 hcpi
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + k) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
  have hDataPtr : inv.dataPtr = buf + 112 := (memReadU64_eq_readU64 ..).trans hIxS.2.2.2.2.2.2.2.1
  have hMPtr : inv.metasPtr = buf + 40 := (memReadU64_eq_readU64 ..).trans hIxS.2.2.2.2.2.1
  have hSysInv : isSystemProgInv s₈.mem inv := by
    unfold isSystemProgInv
    rw [show inv.progKeyPtr = AccountView.keyPtr sys from (memReadU64_eq_readU64 ..).trans hIxS.2.2.2.2.1]
    exact isSystemProg_of_key ((govKey_agree hSys.2 fun x h1 h2 => h8s x (by omega)).trans hSysKey)
  have hOp : memReadU32 s₈.mem inv.dataPtr = op := by
    rw [hDataPtr, memReadU32_eq_readU32, readU32_eq_of_memEqRange (s1 := s₈) (s2 := s₄) (by omega)
      fun x ⟨hx1, hx2⟩ => (h85 x (Or.inr (by omega))).trans (h5m x (by omega) (Or.inl (by omega))), hs₄, u64_add_0]
    exact readU32_writeU32_same _ _ _
  have hMPtrNe : inv.metasPtr ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat (hMPtr.symm.trans h0)
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have hInfoKey : info.keyPtr = memReadU64 s₈.mem (buf + 56) := by
    simp only [decodeCpiInfos, List.cons.injEq, and_true] at hInfos
    rw [← hInfos]
  have hMetaKey : memReadU64 s₈.mem inv.metasPtr = info.keyPtr := by
    rw [hMPtr, hInfoKey, memReadU64_eq_readU64, memReadU64_eq_readU64,
      slot_u64_eq_of_mem_agree (s1 := s₈) (s2 := s₆) (p := buf + 40) (by omega) fun x h1 h2 =>
        (h87 x (hOut _ _ _ (by omega))).trans (h76 x (hOut _ _ _ (by omega))),
      slot_u64_eq_of_mem_agree (s1 := s₈) (s2 := s₇) (p := buf + 56) (by omega) fun x h1 h2 =>
        h87 x (hOut _ _ _ (by omega)), hMtS.2.2.2.2.1, hAiS.2.2.2.2.1]
  exact ⟨hMeta.2.2.2.2.2.2.2.2.trans hH8, hMeta.1.trans (hIxS.1.trans (hAiS.1.trans hMtS.1)),
    fun x hx => h85 x (Or.inr (by omega)), inv, info, _, hSysInv,
    (memReadU64_eq_readU64 ..).trans hIxS.2.2.2.2.2.2.2.2.1, hDataPtr, hOp,
    resolveDefaultCpiInfos_metas1 s₈.mem inv info [] hInfos
      ((memReadU64_eq_readU64 ..).trans hIxS.2.2.2.2.2.2.1) hMPtrNe (hMetaKey.symm ▸ memEq32_self s₈.mem info.keyPtr),
    hIp, hLam, hDL.trans (govLen_agree hAcc.2 fun x h1 h2 => (h65 x (hOut _ _ _ (by omega))).trans (h5s x (by omega))),
    hDP, hOP, Prod.ext hZero rfl, fun x hx hm => (hProp x hm).trans (h8s x hx)⟩
/-- `systemAllocateWithSeeds` keeps the handler, stack window, System key and every live escrow tail. -/
theorem allocWithSeeds_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {s s2 : SvmState}
    {seeds : Ptr} (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s (slotOf c metas sg 2) = systemProgId)
    (hJLen : s.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88)
    (hRun : Token2022.systemAllocateWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
      VoteRecord.size seeds 4 s = .ok () s2) :
    s2.cpiHandler = defaultCpiHandler ∧
    (s.stackSp.toNat - 144 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    accKey s2 (slotOf c metas sg 2) = systemProgId ∧
    (∀ x, EscrowTail (slotOf c metas sg j) x → s2.mem x = s.mem x) := by
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  obtain ⟨hSt1, -, hHi1⟩ := govSlot_bounds hB h1lt hnd1
  obtain ⟨hSt2, -, hHi2⟩ := govSlot_bounds hB h2lt hnd2
  obtain ⟨hStJ, hLoJ, -⟩ := govSlot_bounds hB hj hndj
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  subst hreq_1
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_toNat_noWrap (show buf.toNat + 112 < 2 ^ 64 by omega)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 112 + 4 :=
    (u64_add_toNat_noWrap (show (buf + 112).toNat + 4 < 2 ^ 64 by omega)).trans (congrArg (· + 4) h112)
  obtain ⟨hH2, hSp2, hD85, inv, info, m', hSysInv, hDataLen, hDataPtr, hOp8, hResolved, hIp, hLam, hDL, hDP, -, hOk,
      hProp⟩ := sysSeedsCpi_prep (k := 128) (by omega) (show buf.toNat + 128 + 16 ≤ _ by omega) ⟨hSt2, by omega⟩
    ⟨hSt1, by omega⟩ hHand hSysKey hs₁ hs₂ hs₃ hs₄ (hs₅ ▸ rfl) (fun x _ hx => by
      rw [hs₅]
      exact mem_writeU64_outside_span _ _ _ _ (by omega) fun h => by
        unfold inSpan at h
        omega) hwriteMeta hwriteAccountInfo hwriteInstruction hcpi
  have hSpace : memReadU64 s₈.mem (inv.dataPtr + 4) = VoteRecord.size := by
    rw [hDataPtr, memReadU64_eq_readU64, slot_u64_eq_of_mem_agree (s1 := s₈) (s2 := s₅) (p := buf + 112 + 4)
      (by omega) fun x h1 h2 => hD85 x (by omega), hs₅]
    exact SvmState.readU64_writeU64_same _ _ _
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have h80 : VoteRecord.size.toNat = 80 := rfl
  have h56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (show buf.toNat + 56 < 2 ^ 64 by omega)
  have hI16 : (info.infoPtr + 16).toNat = buf.toNat + 56 + 16 := by
    rw [hIp]
    exact (u64_add_toNat_noWrap (show (buf + 56).toNat + 16 < 2 ^ 64 by omega)).trans (congrArg (· + 16) h56)
  have hLm : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 :=
    u64_add_toNat_noWrap (show (slotOf c metas sg 1).toNat + 72 < 2 ^ 64 by omega)
  have hL8 : (info.lamportsPtr + 8).toNat = (slotOf c metas sg 1).toNat + 72 + 8 := by
    rw [hLam]
    exact (u64_add_toNat_noWrap (show (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64 by
      omega)).trans (congrArg (· + 8) hLm)
  obtain ⟨-, -, hAccDL0, -, -, -, -, hFr⟩ := defaultCpiHandler_systemAllocate_frame_ok s₈.mem m' inv info [] hSysInv
    (by
      rw [hDataLen]
      decide) hOp8 hResolved (by omega) (by omega) (by
      rw [hDP, hSpace, hPD1]
      omega) hOk
  have h1neJ : 1 ≠ j := fun hEq => by
    subst hEq
    cases hJLen.symm.trans (hDL.symm.trans hAccDL0)
  have hOutside : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x →
      s2.mem x = s.mem x := fun x hxSt hNot1 => by
    refine hProp x hxSt (hFr x fun hIn => ?_)
    rw [hDP, hSpace] at hIn
    unfold inSpan inSpanNat at hIn
    unfold inSlotFull inSpanNat at hNot1
    omega
  have hSp5 : s₅.stackSp = buf := by
    rw [hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  refine ⟨hH2, ?_, ?_, fun x hx => hOutside x (escrowTail_ge_stackHi hLoJ hx)
    (nonDup_slot_disj_escrowTail (pid := cfg.govProg) hB h1lt hj h1neJ hnd1 hndj (hkj.symm ▸ hE.size) hx)⟩
  · rw [hSp2, hSp5]
    omega
  · exact (govKey_agree (by omega) fun x h1 h2 => hOutside x (by omega) fun hIn1 =>
      inSlotFull_disjoint_of_ne c metas sg ix cfg.govProg hB h1lt h2lt (by decide) hnd1 hnd2
        (show inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x from
          ⟨by omega, by omega⟩) hIn1).trans hSysKey
end Percolator.Verify.AbstractGovOpTailF
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailF."
