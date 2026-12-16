import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene
/-! # Compiled SPL Token `MintTo` (Op 7) CPI Invocation Prelude -/
namespace Percolator.Verify.AbstractIncMintCpiA
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
/-- Mirror of `CPI.cpiExecMintTo` (`LeanSVM/CPI.lean:120`) for definitional-equality proof replay. -/
def mirrorExecMintTo (tokProg : AccountView) (accs3Ptr : Ptr)
    (amount : UInt64) (signersPtr : Ptr) : SolanaM Unit := do
  let mint ← loadU64 accs3Ptr 0
  let dest ← loadU64 accs3Ptr 8
  let pdaAuthority ← loadU64 accs3Ptr 16
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 amount
  CPI.writeMeta metas mint 1 0
  CPI.writeMeta (metas + 16) dest 1 0
  CPI.writeMeta (metas + 32) pdaAuthority 0 1
  CPI.writeAccountInfo infos mint
  CPI.writeAccountInfo (infos + 56) dest
  CPI.writeAccountInfo (infos + 112) pdaAuthority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 3 signersPtr 1
  SolanaM.require (rc == 0) rc
theorem mirrorExecMintTo_prelude {tokProg accs3Ptr mint dest auth amount signersPtr : UInt64}
    {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 272 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs3Ptr = mint)
    (hAcc1 : s0.readU64 (accs3Ptr + 8) = dest)
    (hAcc2 : s0.readU64 (accs3Ptr + 16) = auth)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hOk : mirrorExecMintTo tokProg accs3Ptr amount signersPtr s0 = .ok () sPost) :
    ∃ (sPrep : SvmState) (proposedMem : UInt64 → UInt8),
      let b := s0.stackSp - 272
      (∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = s0.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.stackSp = b ∧ sPrep.cpiHandler = defaultCpiHandler ∧
      sPrep.callerProgramId = s0.callerProgramId ∧ sPrep.slot = s0.slot ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sPost.stackSp = b ∧ sPost.cpiHandler = defaultCpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 signersPtr 1
        sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.dataPtr = b + 256 ∧ inv.dataLen = 9 ∧
      sPrep.mem (b + 256) = 7 ∧ memReadU64 sPrep.mem (b + 256 + 1) = amount ∧
      inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth] ∧
      (inv.metasPtr = b + 40 ∧ inv.metasLen = 3 ∧ inv.metasPtr ≠ 0 ∧
        memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr mint ∧
        memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr dest ∧
        memReadU64 sPrep.mem (inv.metasPtr + 16 + 16) = AccountView.keyPtr auth) ∧
      isSplTokenV1Inv sPrep.mem inv ∧
      defaultCpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ a : UInt64, sPost.mem a =
        if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then
          proposedMem a
        else sPrep.mem a) := by
  unfold mirrorExecMintTo at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v0, s0, hL0, hOk⟩
  obtain ⟨rfl, rfl⟩ := loadU64_ok_elim hL0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v1, s0, hL1, hOk⟩
  obtain ⟨rfl, rfl⟩ := loadU64_ok_elim hL1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v2, s0, hL2, hOk⟩
  obtain ⟨rfl, rfl⟩ := loadU64_ok_elim hL2
  rw [u64_add_0, hAcc0, hAcc1, hAcc2] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, s1, hAlloc, hOk⟩
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 272) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩
  have hsD0 := storeU8_ok_elim hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩
  have hsD1 := storeU64_ok_elim hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sPost', hSys, hReq⟩
  obtain ⟨hRc0, rfl⟩ := require_ok_elim hReq
  cases beq_iff_eq.mp hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl,
    show (40 : UInt64) + 32 = 72 from rfl, show (88 : UInt64) + 56 = 144 from rfl,
    show (88 : UInt64) + 112 = 200 from rfl] at hM1 hM2 hI1 hI2
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 272 → (b + c).toNat = b.toNat + n :=
    fun c n hc hn => ptr_add c n (by omega) hc
  have hNW : ∀ (c : UInt64) (n w : Nat), c.toNat = n → n + w ≤ 272 → (b + c).toNat + w ≤ 2 ^ 64 :=
    fun c n w hc hn => by
      rw [hP c n hc (by omega)]
      omega
  have hN : ∀ {st1 st2 : SvmState} (c : UInt64) (n : Nat) {len : Nat}, c.toNat = n → n ≤ 272 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      ∀ x, x.toNat < b.toNat + n ∨ b.toNat + n + len ≤ x.toNat → st2.mem x = st1.mem x :=
    fun c n _ hc hn h x hx => h x fun hin => by
      unfold inSpanNat at hin
      rw [hP c n hc hn] at hin
      omega
  have hIn : ∀ {st : SvmState} (c : UInt64) (n len : Nat), c.toNat = n → n ≤ 272 →
      (∀ x, b.toNat + n ≤ x.toNat → x.toNat < b.toNat + n + len → sPrep.mem x = st.mem x) →
      ∀ x, inSpanNat (b + c) len x → sPrep.mem x = st.mem x :=
    fun c n len hc hn h x hx => h x (hP c n hc hn ▸ hx.1) (hP c n hc hn ▸ hx.2)
  have h256 := hP 256 256 rfl (by decide)
  have h257 : (b + 256 + 1).toNat = b.toNat + 257 := by
    rw [ptr_add 1 1 (by omega), h256]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 40 40 16 rfl (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 56 56 16 rfl (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 72 72 16 rfl (by decide)) hM2
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hNW 88 88 56 rfl (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hNW 144 144 56 rfl (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hNW 200 200 56 rfl (by decide)) hI2
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have fM0 := hN 40 40 rfl (by decide) hS_M0.2.2.2.2.2.2.2
  have fM1 := hN 56 56 rfl (by decide) hS_M1.2.2.2.2.2.2.2
  have fM2 := hN 72 72 rfl (by decide) hS_M2.2.2.2.2.2.2.2
  have fI0 := hN 88 88 rfl (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2
  have fI1 := hN 144 144 rfl (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2
  have fI2 := hN 200 200 rfl (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2
  have fIx : ∀ x, x.toNat < b.toNat ∨ b.toNat + 40 ≤ x.toNat → sPrep.mem x = sI2.mem x := fun x hx =>
    hS_Ix.2.2.2.2.2.2.2.2.2 x fun hin => by
      unfold inSpanNat at hin
      omega
  have fD : ∀ x, x.toNat < b.toNat + 256 ∨ b.toNat + 265 ≤ x.toNat → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, hsD0, hs1Eq, u64_add_0, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega), mem_writeU8_ne _ _ x _ (fun h => by
        subst h
        omega)]
  have hDataEq : ∀ x, x.toNat < b.toNat ∨ b.toNat + 256 ≤ x.toNat → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [fIx x (by omega), fI2 x (by omega), fI1 x (by omega), fI0 x (by omega), fM2 x (by omega),
      fM1 x (by omega), fM0 x (by omega)]
  have hPrepOut : ∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = s0.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hDataEq x (by omega), fD x (by omega)]
  have hAboveEq := stack_preserves_above_accLo (by omega) hPrepOut
  have hAbvM2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM2.mem x = s0.mem x := fun x hx => by
    rw [fM2 x (by omega), fM1 x (by omega), fM0 x (by omega), fD x (by omega)]
  have hOp7 : sPrep.mem (b + 256) = 7 := by
    rw [hDataEq _ (by omega), hsD1, hsD0, u64_add_0,
      mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 256 + 1) = amount := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx
      exact hDataEq x (by omega)), hsD1, SvmState.readU64_writeU64_same]
  have hRS0 := accHeader_eq_of_above hMintLo (by omega) hAbvM2
  have hRS1 := accHeader_eq_of_above hDstLo (by omega) fun x hx => (fI0 x (by omega)).trans (hAbvM2 x hx)
  have hRS2 := accHeader_eq_of_above hAuthLo (by omega) fun x hx =>
    ((fI1 x (by omega)).trans (fI0 x (by omega))).trans (hAbvM2 x hx)
  have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 88) (acc := mint)
    (Nat.lt_of_lt_of_le (by omega) (hNW 88 88 56 rfl (by decide))) (hIn 88 88 51 rfl (by decide) fun x h1 h2 => by
      rw [fIx x (by omega), fI2 x (by omega), fI1 x (by omega)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
    hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := s0) (ptr := b + 144) (acc := dest)
    (Nat.lt_of_lt_of_le (by omega) (hNW 144 144 56 rfl (by decide))) (hIn 144 144 51 rfl (by decide) fun x h1 h2 => by
      rw [fIx x (by omega), fI2 x (by omega)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1) (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
  have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := s0) (ptr := b + 200) (acc := auth)
    (Nat.lt_of_lt_of_le (by omega) (hNW 200 200 56 rfl (by decide)))
    (hIn 200 200 51 rfl (by decide) fun x h1 h2 => fIx x (by omega))
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
    hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  obtain ⟨_, _, _, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, hSlotPost, hMemPost, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 88) 3 signersPtr 1 sPrep sPost hSys
  have hK : sPrep.stackSp = b ∧ sPrep.cpiHandler = defaultCpiHandler ∧
      sPrep.callerProgramId = s0.callerProgramId ∧ sPrep.slot = s0.slot ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [hS_Ix.1, hS_Ix.2.1, hS_Ix.2.2.1, writeInstruction_slot hIx, writeInstruction_callerSlotPrivileges hIx,
      hS_I2.1, hS_I2.2.1, hS_I2.2.2.1, writeAccountInfo_slot hI2, writeAccountInfo_callerSlotPrivileges hI2,
      hS_I1.1, hS_I1.2.1, hS_I1.2.2.1, writeAccountInfo_slot hI1, writeAccountInfo_callerSlotPrivileges hI1,
      hS_I0.1, hS_I0.2.1, hS_I0.2.2.1, writeAccountInfo_slot hI0, writeAccountInfo_callerSlotPrivileges hI0,
      hS_M2.1, hS_M2.2.1, hS_M2.2.2.1, writeMeta_slot hM2, writeMeta_callerSlotPrivileges hM2,
      hS_M1.1, hS_M1.2.1, hS_M1.2.2.1, writeMeta_slot hM1, writeMeta_callerSlotPrivileges hM1,
      hS_M0.1, hS_M0.2.1, hS_M0.2.2.1, writeMeta_slot hM0, writeMeta_callerSlotPrivileges hM0, hsD1, hsD0, hs1Eq]
    exact ⟨rfl, hHand, rfl, rfl, rfl⟩
  let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 signersPtr 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
  have hInvMPtr : inv.metasPtr = b + 40 := show memReadU64 sPrep.mem (b + 8) = b + 40 from hS_Ix.2.2.2.2.2.1
  have hInvMLen : inv.metasLen = 3 := show memReadU64 sPrep.mem (b + 16) = 3 from hS_Ix.2.2.2.2.2.2.1
  have hMPtrNe0 : inv.metasPtr ≠ 0 := fun h => by
    have : (b + 40).toNat = 0 := congrArg UInt64.toNat (hInvMPtr.symm.trans h)
    rw [hP 40 40 rfl (by decide)] at this
    omega
  have hMetaRead0 : memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr mint := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    exact (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM0) (hNW 40 40 8 rfl (by decide))
      (hIn 40 40 8 rfl (by decide) fun x h1 h2 => by
      rw [fIx x (by omega), fI2 x (by omega), fI1 x (by omega), fI0 x (by omega), fM2 x (by omega),
        fM1 x (by omega)])).trans hS_M0.2.2.2.2.1
  have hMetaRead1 : memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr dest := by
    rw [hInvMPtr, show b + 40 + 16 = b + 56 from u64_add_assoc b 40 16, memReadU64_eq_readU64]
    exact (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM1) (hNW 56 56 8 rfl (by decide))
      (hIn 56 56 8 rfl (by decide) fun x h1 h2 => by
      rw [fIx x (by omega), fI2 x (by omega), fI1 x (by omega), fI0 x (by omega),
        fM2 x (by omega)])).trans hS_M1.2.2.2.2.1
  have hMetaRead2 : memReadU64 sPrep.mem (inv.metasPtr + 16 + 16) = AccountView.keyPtr auth := by
    rw [hInvMPtr, show b + 40 + 16 + 16 = b + 72 from (u64_add_assoc b 40 16 ▸ u64_add_assoc b 56 16 :),
      memReadU64_eq_readU64]
    exact (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM2) (hNW 72 72 8 rfl (by decide))
      (hIn 72 72 8 rfl (by decide) fun x h1 h2 => by
      rw [fIx x (by omega), fI2 x (by omega), fI1 x (by omega), fI0 x (by omega)])).trans hS_M2.2.2.2.2.1
  have hInvInfos : inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth] := by
    show decodeCpiInfos sPrep.mem (b + 88) 3 = _
    rw [decodeCpiInfos, hInfo0, show b + 88 + 56 = b + 144 from u64_add_assoc b 88 56, decodeCpiInfos, hInfo1,
      show b + 144 + 56 = b + 200 from u64_add_assoc b 144 56, decodeCpiInfos, hInfo2]
    rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
    exact (key_eq_abv tokProg hTokLo hTokNW hAboveEq).trans hTokId
  subst hBufEq
  exact ⟨sPrep, proposedMem, hPrepOut, hAboveEq, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2,
    hSpPost.trans hK.1, hHandPost.trans hK.2.1, hCallerPost.trans hK.2.2.1, hSlotPost.trans hK.2.2.2.1,
    hS_Ix.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.2.1, hOp7, hAmt, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMetaRead0, hMetaRead1, hMetaRead2⟩, hProgSpl,
    hK.2.1 ▸ hHandCall, hMemPost⟩
end Percolator.Verify.AbstractIncMintCpiA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncMintCpiA."
