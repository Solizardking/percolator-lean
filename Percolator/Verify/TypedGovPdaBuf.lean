import Percolator.Verify.AbstractGovUnlockPrims

/-!
# Stack Buffer Helpers for Constructive `derivePda` Execution

Proves readback and frame properties for the 104-byte stack buffer initialized by
`GovernanceModule.derivePda`, plus metadata preservation of `sysTryFindProgramAddress`.
-/

namespace Percolator.Verify.TypedGovPdaBuf

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims

theorem u64_ne_zero_of_pos {x : UInt64} (h : 0 < x.toNat) : x ≠ 0 := fun e =>
  Nat.ne_of_gt h (congrArg UInt64.toNat e)

theorem memReadBytes_eq_of_eq {m1 m2 : UInt64 → UInt8} {p : UInt64} {n : Nat}
    (h : ∀ i, i < n → m1 (p + UInt64.ofNat i) = m2 (p + UInt64.ofNat i)) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := by
      have := h 0 (Nat.zero_lt_succ k)
      simpa using this
    rw [h0]
    congr 1
    apply ih
    intro i hi
    have := h (i + 1) (Nat.succ_lt_succ hi)
    simpa [UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm] using this

theorem s_readBytes_eq (s : SvmState) (p : UInt64) (n : Nat) :
    s.readBytes p n = memReadBytes s.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold SvmState.readBytes memReadBytes
    congr 1
    exact ih (p + 1)

private theorem buf_writeU64_other {s : SvmState} {b i j v : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (hi : i.toNat + 8 ≤ 104) (hj : j.toNat + 8 ≤ 104)
    (hDisj : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (b + i) v).readU64 (b + j) = s.readU64 (b + j) := by
  have ai := u64_add_toNat_noWrap (show b.toNat + i.toNat < 2 ^ 64 by omega)
  have aj := u64_add_toNat_noWrap (show b.toNat + j.toNat < 2 ^ 64 by omega)
  refine readU64_writeU64_disjoint_span s _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ai, aj, show (8 : UInt64).toNat = 8 from rfl]
  omega

private theorem buf_writeU64_out {s : SvmState} {b o v x : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (ho : o.toNat + 8 ≤ 104)
    (hOut : x.toNat < b.toNat ∨ b.toNat + 104 ≤ x.toNat) :
    (s.writeU64 (b + o) v).mem x = s.mem x := by
  have ao := u64_add_toNat_noWrap (show b.toNat + o.toNat < 2 ^ 64 by omega)
  exact mem_writeU64_outside_span s (b + o) x v (by omega) (by
    unfold inSpan
    rw [ao, show (8 : UInt64).toNat = 8 from rfl]
    omega)

private theorem readBytes_writeU64_buf4 {s : SvmState} {b o v : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (hlo : 4 ≤ o.toNat) (hhi : o.toNat + 8 ≤ 104) :
    memReadBytes (s.writeU64 (b + o) v).mem b 4 = memReadBytes s.mem b 4 :=
  memReadBytes_eq_of_eq fun i hi => by
    have ao := u64_add_toNat_noWrap (show b.toNat + o.toNat < 2 ^ 64 by omega)
    have hbi := u64_add_toNat_noWrap (show b.toNat + (UInt64.ofNat i).toNat < 2 ^ 64 by
      rw [UInt64.toNat_ofNat']
      omega)
    have hi' : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact mem_writeU64_outside_span s (b + o) (b + UInt64.ofNat i) v (by omega) (by
      unfold inSpan
      rw [ao, hbi, hi', show (8 : UInt64).toNat = 8 from rfl]
      omega)

theorem buf_chain_outside {s : SvmState} {b k1 k2 k2Len x : UInt64} {tag : UInt32}
    (hFit : b.toNat + 104 < 2 ^ 64) (hOut : x.toNat < b.toNat ∨ b.toNat + 104 ≤ x.toNat) :
    let s10 := ((((((((s.writeU32 b tag).writeU64 (b + 8) b).writeU64 (b + 16) 4).writeU64
      (b + 24) k1).writeU64 (b + 32) 32).writeU64 (b + 40) k2).writeU64
      (b + 48) k2Len).writeU64 (b + 56) (b + 4)).writeU64 (b + 64) 1
    s10.mem x = s.mem x := by
  dsimp only
  rw [buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    mem_writeU32_outside s b x tag (by omega) (by
      unfold inSpan
      rw [show (4 : UInt64).toNat = 4 from rfl]
      omega)]

theorem buf_chain_reads {s : SvmState} {b k1 k2 k2Len : UInt64} {tag : UInt32}
    (hFit : b.toNat + 104 < 2 ^ 64) :
    let s10 := ((((((((s.writeU32 b tag).writeU64 (b + 8) b).writeU64 (b + 16) 4).writeU64
      (b + 24) k1).writeU64 (b + 32) 32).writeU64 (b + 40) k2).writeU64
      (b + 48) k2Len).writeU64 (b + 56) (b + 4)).writeU64 (b + 64) 1
    memReadBytes s10.mem b 4 = u32ToLeBytes tag ∧
    s10.readU64 (b + 8) = b ∧ s10.readU64 (b + 16) = 4 ∧
    s10.readU64 (b + 24) = k1 ∧ s10.readU64 (b + 32) = 32 ∧
    s10.readU64 (b + 40) = k2 ∧ s10.readU64 (b + 48) = k2Len := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32, readU32_writeU32_same]
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']

private theorem writeBytes_meta (s : SvmState) (d : UInt64) (bs : List UInt8) :
    (s.writeBytes d bs).stackSp = s.stackSp ∧ (s.writeBytes d bs).slot = s.slot ∧
    (s.writeBytes d bs).cpiHandler = s.cpiHandler ∧
    (s.writeBytes d bs).txDataAllocated = s.txDataAllocated ∧
    (s.writeBytes d bs).callerProgramId = s.callerProgramId ∧
    (s.writeBytes d bs).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeBytes d bs).cpiBaselineMem = s.cpiBaselineMem ∧
    (s.writeBytes d bs).linkedCalleeProgs = s.linkedCalleeProgs := by
  induction bs generalizing s d with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons b tl ih => exact ih (s.writeU8 d b) (d + 1)

private theorem applyPdaResult_meta {d e rc : UInt64} {s s' : SvmState} {o : Option (List UInt8 × UInt8)}
    (h : applyPdaResult d e s o = .ok rc s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
    s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  cases o with
  | none =>
    obtain ⟨-, hEq⟩ := SvmStep.ok.inj h
    subst hEq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some pr =>
    obtain ⟨dig, bmp⟩ := pr
    simp only [applyPdaResult] at h
    split at h
    · cases h
    · obtain ⟨-, hEq⟩ := SvmStep.ok.inj h
      subst hEq
      exact writeBytes_meta (s.writeU8 e bmp) d dig

theorem tryFind_meta {a l p d e rc : UInt64} {s s' : SvmState}
    (h : sysTryFindProgramAddress a l p d e s = .ok rc s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
    s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysTryFindProgramAddress at h
  split at h
  · cases h
  · cases hDec : decodeSignerSeedGroup s.mem a l.toNat with
    | none =>
      rw [hDec] at h
      cases h
    | some sb =>
      rw [hDec] at h
      dsimp only at h
      split at h
      · obtain ⟨-, hEq⟩ := SvmStep.ok.inj h
        subst hEq
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · unfold tryFindPdaDecoded at h
        exact applyPdaResult_meta h

end Percolator.Verify.TypedGovPdaBuf

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPdaBuf."
