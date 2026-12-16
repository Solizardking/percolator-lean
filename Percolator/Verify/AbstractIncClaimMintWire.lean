import Percolator.Verify.AbstractIncClaimLayout

/-!
# SPL Token `MintTo` PDA-Signed CPI Stack Marshalling

Proves exact stack-buffer marshalling and `cpiSignedBySeeds` verification for `CPI.tokenMintToSigned`
(96-byte 3-seed PDA + 3-account stack frame followed by the 272-byte `MintTo` CPI frame), using
kernel definitional equality (`rfl`) with zero private-name reflection.
-/

namespace Percolator.Verify.AbstractIncClaimMintWire

open LeanSVM LeanSVM.CPI LeanSVM.Verify

/-- 96-byte stack prefix of `CPI.tokenMintToSigned`: stores `[mint, dst, auth]` and 3-seed PDA. -/
def mintPda3Buffer {α : Type} (mint dst auth : AccountView) (tag : UInt32)
    (key : Ptr) (bump : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let sbuf ← stackAlloc 96
  storeU64 sbuf 0 mint
  storeU64 sbuf 8 dst
  storeU64 sbuf 16 auth
  let seedBuf := sbuf + 24
  let seedsArr := sbuf + 32
  let signersArr := sbuf + 80
  storeU32 seedBuf 0 tag
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  k sbuf signersArr

/-- 272-byte CPI frame of `CPI.tokenMintToSigned` (SPL Token v1 `MintTo`, opcode 7). -/
def mintToBuffer {α : Type} (tokProg mint dst auth : AccountView) (amount : UInt64)
    (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 amount
  writeMetasList metas [(mint, 1, 0), (dst, 1, 0), (auth, 0, 1)]
  writeInfosList infos [mint, dst, auth]
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  k buf infos

/-- Outlined-body mirror of `cpiExecMintTo` (definitionally equal to the SDK private helper). -/
def mintToBody (tokProg : AccountView) (accs3Ptr : Ptr) (amount signersPtr : UInt64) : SolanaM Unit := do
  let mint ← loadU64 accs3Ptr 0
  let dest ← loadU64 accs3Ptr 8
  let pdaAuthority ← loadU64 accs3Ptr 16
  mintToBuffer tokProg mint dest pdaAuthority amount fun buf infos => do
    let rc ← sysInvokeSignedC buf infos 3 signersPtr 1
    SolanaM.require (rc == 0) rc

/-- Definitional decomposition of `CPI.tokenMintToSigned` into `mintPda3Buffer` + `mintToBody`. -/
theorem tokenMintToSigned_eq_body (tokProg mint dst auth : AccountView) (amt : UInt64)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    CPI.tokenMintToSigned tokProg mint dst auth amt tag seed bump =
      mintPda3Buffer mint dst auth tag seed bump (fun sbuf signers => mintToBody tokProg sbuf amt signers) := by
  change mintPda3Buffer mint dst auth tag seed bump (fun sbuf signersArr => do
    let mint' ← loadU64 sbuf 0
    let dest' ← loadU64 sbuf 8
    let pdaAuthority' ← loadU64 sbuf 16
    let buf ← stackAlloc 272
    let metas := buf + 40
    let infos := buf + 88
    let data := buf + 256
    storeU8 data 0 7
    storeU64 data 1 amt
    writeMeta metas mint' 1 0
    writeMeta (metas + 16) dest' 1 0
    writeMeta (metas + 32) pdaAuthority' 0 1
    writeAccountInfo infos mint'
    writeAccountInfo (infos + 56) dest'
    writeAccountInfo (infos + 112) pdaAuthority'
    writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
    let rc ← sysInvokeSignedC buf infos 3 signersArr 1
    SolanaM.require (rc == 0) rc) = _
  simp only [mintToBody, mintToBuffer, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

/-- Exact specification of the 96-byte `mintPda3Buffer` stack frame. -/
theorem writeMintPda3Sbuf_spec (s : SvmState) (mint dst auth : AccountView) (tagU32 : UInt32)
    (keySeedPtr : Ptr) (bump : UInt8) (hSpLo : 96 ≤ s.stackSp.toNat) :
    let sbuf := s.stackSp - 96
    let seedBuf := sbuf + 24
    let seedsArr := sbuf + 32
    let signersArr := sbuf + 80
    ∃ st : SvmState, (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState),
        k sbuf signersArr st = .ok r sEnd → mintPda3Buffer mint dst auth tagU32 keySeedPtr bump k s = .ok r sEnd) ∧
      st.slot = s.slot ∧ st.unixTimestamp = s.unixTimestamp ∧ st.epoch = s.epoch ∧
      st.stackSp = sbuf ∧ st.cpiHandler = s.cpiHandler ∧ st.callerProgramId = s.callerProgramId ∧
      st.txDataAllocated = s.txDataAllocated ∧ st.callerSlotPrivileges = s.callerSlotPrivileges ∧
      st.cpiBaselineMem = s.cpiBaselineMem ∧ st.cpiBaselineSlots = s.cpiBaselineSlots ∧
      st.linkedCalleeProgs = s.linkedCalleeProgs ∧
      st.readU64 (sbuf + 0) = mint ∧ st.readU64 (sbuf + 8) = dst ∧ st.readU64 (sbuf + 16) = auth ∧
      st.readU32 seedBuf = tagU32 ∧ st.readU8 (seedBuf + 4) = bump ∧
      st.readU64 (seedsArr + 0) = seedBuf ∧ st.readU64 (seedsArr + 8) = 4 ∧
      st.readU64 (seedsArr + 16) = keySeedPtr ∧ st.readU64 (seedsArr + 24) = 32 ∧
      st.readU64 (seedsArr + 32) = seedBuf + 4 ∧ st.readU64 (seedsArr + 40) = 1 ∧
      st.readU64 (signersArr + 0) = seedsArr ∧ st.readU64 (signersArr + 8) = 3 ∧
      SymExec.MemBelowSpOr s st (fun _ => False) := by
  intro sbuf seedBuf seedsArr signersArr
  obtain ⟨t, run⟩ : ∃ t, mintPda3Buffer mint dst auth tagU32 keySeedPtr bump
      (fun _ _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  obtain ⟨extend, slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked⟩ :
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState), k sbuf signersArr t = .ok r u →
        mintPda3Buffer mint dst auth tagU32 keySeedPtr bump k s = .ok r u) ∧
      t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch ∧
      t.stackSp = sbuf ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
    cases run
    exact ⟨fun _ _ _ hk => hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold mintPda3Buffer at run
  svm_symexec run
  have baseEq : sbuf = sbuf_1 := hsbuf_1.symm
  simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    try simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0]
    svm_frame_close

/-- Proves `cpiSignedBySeeds = true` from the 96-byte `mintPda3Buffer` stack frame, by decoding the
    3-seed group and closing with `CpiInvokeAuto.cpiSignedBySeeds_of_decoded`. -/
theorem mintPda3_signedBySeeds_ok (s st pre : SvmState) (seed : Ptr) (auth : AccountView)
    (tag : UInt32) (bump : UInt8) (sbuf : Ptr)
    (hCallerL : s.callerProgramId.length = 32) (hCidPre : pre.callerProgramId = s.callerProgramId)
    (hSbufLo : 0 < sbuf.toNat) (hSbufHi : sbuf.toNat + 96 ≤ STACK_MEM_HI.toNat)
    (hSeedHi : STACK_MEM_HI.toNat ≤ seed.toNat) (hSeedNW : seed.toNat + 32 ≤ 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hPreSbuf : ∀ x : Ptr, inSpanNat sbuf 96 x → pre.mem x = st.mem x)
    (hPreAcc : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
    (hTag : st.readU32 (sbuf + 24) = tag) (hBump : st.mem (sbuf + 24 + 4) = bump)
    (hS0 : st.readU64 (sbuf + 32 + 0) = sbuf + 24) (hS1 : st.readU64 (sbuf + 32 + 8) = 4)
    (hS2 : st.readU64 (sbuf + 32 + 16) = seed) (hS3 : st.readU64 (sbuf + 32 + 24) = 32)
    (hS4 : st.readU64 (sbuf + 32 + 32) = sbuf + 24 + 4) (hS5 : st.readU64 (sbuf + 32 + 40) = 1)
    (hSg0 : st.readU64 (sbuf + 80 + 0) = sbuf + 32) (hSg1 : st.readU64 (sbuf + 80 + 8) = 3)
    (hPda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (hOff : ConcreteIsOffCurvePda (accKey s auth)) :
    cpiSignedBySeeds pre.mem pre.callerProgramId (AccountView.keyPtr auth) (sbuf + 80) 1 = true := by
  have w8 : (8 : UInt64).toNat = 8 := rfl
  have at_ : ∀ (k : UInt64) (n : Nat), k.toNat = n → n < 96 → (sbuf + k).toNat = sbuf.toNat + n :=
    fun k n hk hn => (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have nz : ∀ k : UInt64, k.toNat < 96 → (sbuf + k == 0) = false := fun k hk => beq_false_of_ne fun h0 => by
    have hk' := at_ k _ rfl hk
    rw [h0] at hk'
    exact absurd hk' (Nat.ne_of_lt (Nat.lt_add_right _ hSbufLo))
  have r64 : ∀ k : UInt64, k.toNat + 8 ≤ 96 → memReadU64 pre.mem (sbuf + k) = st.readU64 (sbuf + k) := fun k hk => by
    have hk' := at_ k _ rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := pre) (by omega) fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩
  have rTag : memReadU32 pre.mem (sbuf + 24) = st.readU32 (sbuf + 24) := by
    have hk' := at_ 24 24 rfl (by omega)
    have w4 : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange (s1 := pre) (by omega) fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩
  have rBump : pre.mem (sbuf + 28) = st.mem (sbuf + 28) := by
    have hk' := at_ 28 28 rfl (by omega)
    exact hPreSbuf _ ⟨by omega, by omega⟩
  have rPk : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      memReadBytes pre.mem p 32 = pubkeyToBytes (readPubkey s p) := fun p lo nw => by
    rw [memReadBytes_32_eq_pubkeyToBytes, readPubkey_eq_of_memEqRange nw fun x hx => hPreAcc x (Nat.le_trans lo hx.1)]
  have hvk := keyPtr_toNat_of_lt (a := auth) (by omega)
  have seedNz : (seed == 0) = false := beq_false_of_ne fun h0 => absurd (h0 ▸ hSeedHi) (by decide)
  simp only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine CpiInvokeAuto.cpiSignedBySeeds_of_decoded (seedsArr := sbuf + 32) (numSeeds := 3)
    (bytes := pda3SeedsBytes tag (readPubkey s seed) bump) (by simpa using nz 80 (by decide)) (by decide)
    (fun _ => by simpa using nz 32 (by decide))
    (hCidPre ▸ hCallerL) ((r64 80 (by decide)).trans hSg0) ?_ ?_ ?_ ?_
  · rw [u64_add_assoc]
    exact (r64 88 (by decide)).trans hSg1
  · rw [show (3 : UInt64).toNat = 3 from rfl]
    simp only [decodeSignerSeedGroup, u64_add_assoc, UInt64.reduceAdd, r64 _ (by decide : (32 : UInt64).toNat + 8 ≤ 96),
      r64 40 (by decide), r64 48 (by decide), r64 56 (by decide), r64 64 (by decide), r64 72 (by decide),
      hS0, hS1, hS2, hS3, hS4, hS5, nz 24 (by decide), nz 28 (by decide), seedNz, Bool.and_false, Bool.or_false,
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, rPk seed hSeedHi hSeedNW, memReadBytes_4_eq_u32ToLeBytes, rTag, hTag]
    simp only [memReadBytes, rBump, hBump, pda3SeedsBytes, List.append_assoc, List.append_nil]
  · rw [hCidPre, hPda, rPk _ (by omega) (by omega)]
    rfl
  · rw [hCidPre, hPda]
    exact (concreteIsOffCurvePda_iff_isOffCurveBytes _).mp hOff

end Percolator.Verify.AbstractIncClaimMintWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimMintWire."
