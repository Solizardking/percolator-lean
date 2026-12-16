import Percolator.Verify.TypedGovPdaBuf

/-!
# Constructive `derivePda` and `checkPdaKey` Execution Lemmas

Proves forward execution of `GovernanceModule.derivePda` and `GovernanceModule.checkPdaKey`
from any valid stack state when `tryFindPda` succeeds on `[tag, k1[0..32], k2[0..k2Len]]`.
Shared by constructive `LockVoteCoins`, `CastVote`, `InitEpochPool`, and `SubmitReceipt`.
-/

namespace Percolator.Verify.TypedGovPdaExec

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf

private theorem add_assoc_u64 (b x y : UInt64) : b + x + y = b + (x + y) :=
  UInt64.add_assoc b x y

private theorem stackAlloc104_ok {s : SvmState}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAl : s.stackSp.toNat % 8 = 0) :
    stackAlloc 104 s = .ok (s.stackSp - 104) { s with stackSp := s.stackSp - 104 } := by
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have _ : s.stackSp.toNat - 104 < ACC_MEM_LO.toNat := by omega
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hBufN : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 := by
    rw [UInt64.toNat_sub_of_le s.stackSp 104 (UInt64.le_iff_toNat_le.mpr (by omega)), h104]
  have hAlign : ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 := by decide
  unfold stackAlloc rawStackAlloc
  simp only [hAlign]

/-- Constructive forward execution of `GovernanceModule.derivePda`. -/
theorem derivePda_ok {s : SvmState} {tag : UInt32} {k1 k2 k2Len progId : UInt64}
    {expected : Pubkey} {bump : UInt8}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAl : s.stackSp.toNat % 8 = 0)
    (hk1Lo : ACC_MEM_LO.toNat ≤ k1.toNat) (hk1Hi : k1.toNat + 32 < 2 ^ 64)
    (hk2Lo : k2Len = 0 ∨ ACC_MEM_LO.toNat ≤ k2.toNat) (hk2Hi : k2.toNat + k2Len.toNat < 2 ^ 64)
    (hk2Le : k2Len.toNat ≤ 32)
    (hpLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hpHi : progId.toNat + 32 < 2 ^ 64)
    (hPda : tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
        (memReadBytes s.mem progId 32) = some (pubkeyToBytes expected, bump)) :
    let buf := s.stackSp - 104
    ∃ s', derivePda tag k1 k2 k2Len progId s = .ok buf s' ∧
      readPubkey s' (buf + 72) = expected ∧
      s'.stackSp = buf ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.txDataAllocated = s.txDataAllocated ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs ∧ MemStackOr s s' (fun _ => False) := by
  intro buf
  have hSMLo : 0 < STACK_MEM_LO.toNat := by decide
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have hBufN : buf.toNat = s.stackSp.toNat - 104 := by
    change (s.stackSp - 104).toNat = s.stackSp.toNat - 104
    rw [UInt64.toNat_sub_of_le s.stackSp 104 (UInt64.le_iff_toNat_le.mpr (by omega)), h104]
  have hBufFit : buf.toNat + 104 < 2 ^ 64 := by omega
  have hBufNe0 : buf ≠ 0 := u64_ne_zero_of_pos (by omega)
  have hStackOk := stackAlloc104_ok hSpLo hSpHi hSpAl
  let s1 := { s with stackSp := buf }
  let s10 := ((((((((s1.writeU32 buf tag).writeU64 (buf + 8) buf).writeU64 (buf + 16) 4).writeU64
    (buf + 24) k1).writeU64 (buf + 32) 32).writeU64 (buf + 40) k2).writeU64
    (buf + 48) k2Len).writeU64 (buf + 56) (buf + 4)).writeU64 (buf + 64) 1
  have hRds := buf_chain_reads (s := s1) (b := buf) (k1 := k1) (k2 := k2) (k2Len := k2Len) (tag := tag) hBufFit
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s10.mem x = s.mem x := fun x hx =>
    buf_chain_outside hBufFit (Or.inr (by omega))
  have hReadAcc : ∀ (p : UInt64) (n : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n < 2 ^ 64 →
      memReadBytes s10.mem p n = memReadBytes s.mem p n := fun p n hp hfit =>
    memReadBytes_eq_of_eq fun i hi => hOutAcc _ (by
      have hiN : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hK2Read : memReadBytes s10.mem k2 k2Len.toNat = memReadBytes s.mem k2 k2Len.toNat := by
    rcases hk2Lo with rfl | hLo
    · rfl
    · exact hReadAcc k2 k2Len.toNat hLo hk2Hi
  have hDec : decodeSignerSeedGroup s10.mem (buf + 8) 3 =
      some (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat) := by
    have hk1Ne0 : k1 ≠ 0 := u64_ne_zero_of_pos (by omega)
    have h4C : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && buf == 0)) = false := by
      simp [hBufNe0, MAX_PDA_SEED_LEN]
    have h32C : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && k1 == 0)) = false := by
      simp [hk1Ne0, MAX_PDA_SEED_LEN]
    have hk2C : (k2Len > MAX_PDA_SEED_LEN || (k2Len != 0 && k2 == 0)) = false := by
      have hLe : ¬ (MAX_PDA_SEED_LEN < k2Len) :=
        UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr hk2Le)
      rcases hk2Lo with rfl | hLo
      · simp [hLe]
      · have hk2Ne0 : k2 ≠ 0 := u64_ne_zero_of_pos (by omega)
        simp [hLe, hk2Ne0]
    have ha1 : buf + 8 + 8 = buf + 16 := (add_assoc_u64 buf 8 8).trans rfl
    have ha2 : buf + 8 + 16 = buf + 24 := (add_assoc_u64 buf 8 16).trans rfl
    have ha3 : buf + 24 + 8 = buf + 32 := (add_assoc_u64 buf 24 8).trans rfl
    have ha4 : buf + 24 + 16 = buf + 40 := (add_assoc_u64 buf 24 16).trans rfl
    have ha5 : buf + 40 + 8 = buf + 48 := (add_assoc_u64 buf 40 8).trans rfl
    have hM : ∀ p, memReadU64 s10.mem p = s10.readU64 p := fun _ => rfl
    unfold decodeSignerSeedGroup
    rw [hM, ha1, hM, hRds.2.1, hRds.2.2.1, ha2]
    dsimp only
    rw [h4C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    rw [hM, ha3, hM, hRds.2.2.2.1, hRds.2.2.2.2.1, ha4]
    dsimp only
    rw [h32C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    rw [hM, ha5, hM, hRds.2.2.2.2.2.1, hRds.2.2.2.2.2.2]
    dsimp only
    rw [hk2C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    change some (memReadBytes s10.mem buf 4 ++
      (memReadBytes s10.mem k1 32 ++ (memReadBytes s10.mem k2 k2Len.toNat ++ []))) = _
    rw [hRds.1, hReadAcc k1 32 hk1Lo hk1Hi, hK2Read, List.append_nil, List.append_assoc]
  have hb8N : (buf + 8).toNat = buf.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hb4N : (buf + 4).toNat = buf.toNat + 4 := by rw [u64_add_toNat_noWrap (by omega), h4]
  have hb72N : (buf + 72).toNat = buf.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72]
  have hSpec := (sysTryFindProgramAddress_spec (buf + 8) 3 progId (buf + 72) (buf + 4) s10).2
    (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
    (u64_ne_zero_of_pos (by omega)) (by decide)
    (Or.inr ⟨u64_ne_zero_of_pos (by omega), by omega⟩) hDec
  have hPda10 : tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
      (s10.readBytes progId 32) = some (pubkeyToBytes expected, bump) := by
    rw [s_readBytes_eq, hReadAcc progId 32 hpLo hpHi]
    exact hPda
  obtain ⟨sPost, hTryOk, hDig, -, -, hFrTry⟩ := hSpec.2 (pubkeyToBytes expected) bump (by decide)
    (u64_ne_zero_of_pos (by omega)) (u64_ne_zero_of_pos (by omega)) (Or.inl (by omega)) hPda10 (by omega)
  have hMeta := tryFind_meta hTryOk
  have hRun : derivePda tag k1 k2 k2Len progId s = .ok buf sPost := by
    have hSt32 : storeU32 buf 0 tag s1 = .ok () (s1.writeU32 buf tag) := by
      unfold storeU32 rawStoreU32
      rw [UInt64.add_zero]
    unfold derivePda
    apply bind_step hStackOk
    apply bind_step hSt32
    apply bind_step (rfl : storeU64 buf 8 buf _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 16 4 _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 24 k1 _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 32 32 _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 40 k2 _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 48 k2Len _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 56 (buf + 4) _ = .ok () _)
    apply bind_step (rfl : storeU64 buf 64 1 _ = .ok () _)
    apply bind_step hTryOk
    apply req_step rfl
    rfl
  have hReadExp : readPubkey sPost (buf + 72) = expected := by
    rw [s_readBytes_eq, memReadBytes_32_eq_pubkeyToBytes] at hDig
    exact pubkeyToBytes_injective hDig
  refine ⟨sPost, hRun, hReadExp, hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2.1, hMeta.2.2.2.2.1,
    hMeta.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.1, hMeta.2.2.2.2.2.2.2, fun x hx => ?_⟩
  have hGeSt : STACK_MEM_HI.toNat ≤ x.toNat := by
    by_cases hlt : x.toNat < STACK_MEM_HI.toNat
    · exact absurd (Or.inl hlt) hx
    · omega
  exact (hFrTry x (Or.inr (by omega)) (fun e => by
    have := congrArg UInt64.toNat e
    omega)).trans (hOutAcc x hGeSt)

/-- Constructive forward execution of `GovernanceModule.checkPdaKey`. -/
theorem checkPdaKey_ok {s : SvmState} {acc : AccountView} {progId : UInt64}
    {tag : UInt32} {k1 k2 k2Len : UInt64} {expected : Pubkey} {bump : UInt8}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpAl : s.stackSp.toNat % 8 = 0)
    (hk1Lo : ACC_MEM_LO.toNat ≤ k1.toNat) (hk1Hi : k1.toNat + 32 < 2 ^ 64)
    (hk2Lo : k2Len = 0 ∨ ACC_MEM_LO.toNat ≤ k2.toNat) (hk2Hi : k2.toNat + k2Len.toNat < 2 ^ 64)
    (hk2Le : k2Len.toNat ≤ 32)
    (hpLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hpHi : progId.toNat + 32 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr acc).toNat)
    (hAccHi : (AccountView.keyPtr acc).toNat + 32 < 2 ^ 64)
    (hAccKey : readPubkey s (AccountView.keyPtr acc) = expected)
    (hPda : tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
        (memReadBytes s.mem progId 32) = some (pubkeyToBytes expected, bump)) :
    ∃ s', checkPdaKey acc progId tag k1 k2 k2Len s = .ok () s' ∧
      s'.stackSp = s.stackSp - 104 ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.txDataAllocated = s.txDataAllocated ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨s', hDer, hExp, hSp, hSl, hCpi, hTx, hPid, hPriv, hBase, hLnk, hFr⟩ :=
    derivePda_ok hSpLo hSpHi hSpAl hk1Lo hk1Hi hk2Lo hk2Hi hk2Le hpLo hpHi hPda
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccEq : readPubkey s' (AccountView.keyPtr acc) = expected := by
    rw [← hAccKey]
    refine pubkeyToBytes_injective ?_
    rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
    exact memReadBytes_eq_of_eq fun i hi => hFr _ (by
      intro hBad
      rcases hBad with hLt | hF
      · have hiN : (UInt64.ofNat i).toNat = i := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega)] at hLt
        omega
      · exact hF)
  refine ⟨s', ?_, hSp, hSl, hCpi, hTx, hPid, hPriv, hBase, hLnk, hFr⟩
  unfold checkPdaKey
  apply bind_step hDer
  exact requirePubkey_ok (hExp.trans hAccEq.symm)

end Percolator.Verify.TypedGovPdaExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPdaExec."
