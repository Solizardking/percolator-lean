import Percolator.Verify.TypedIncClaimLayout

/-!
# SPL Token `MintTo` PDA-Signed CPI Stack Marshalling

Proves exact stack-buffer marshalling and `cpiSignedBySeeds` verification for `CPI.tokenMintToSigned`
(96-byte 3-seed PDA + 3-account stack frame followed by the 272-byte `MintTo` CPI frame), using
kernel definitional equality (`rfl`) with zero private-name reflection.
-/

namespace Percolator.Verify.TypedIncClaimMintWire

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto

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
  change (do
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
    storeU64 seedsArr 16 seed
    storeU64 seedsArr 24 32
    storeU64 seedsArr 32 (seedBuf + 4)
    storeU64 seedsArr 40 1
    storeU64 signersArr 0 seedsArr
    storeU64 signersArr 8 3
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
  simp only [mintPda3Buffer, mintToBody, mintToBuffer, writeMetasList, writeInfosList,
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
  have hMeta : t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch ∧
      t.stackSp = sbuf ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
    unfold mintPda3Buffer at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked⟩ := hMeta
  have extend {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState)
      (hk : k sbuf signersArr t = .ok r u) :
      mintPda3Buffer mint dst auth tagU32 keySeedPtr bump k s = .ok r u := by
    unfold mintPda3Buffer at run ⊢
    cases run
    exact hk
  unfold mintPda3Buffer at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have baseEq : sbuf = sbuf_1 := hsbuf_1.symm
  have allocMem : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, slot, stamp, epoch, sp, cpi, cid, alloc, priv, hBase, hSlots, hLinked,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    try simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0]
    svm_frame_close

private theorem offNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]

private theorem offsNat (base a b : UInt64) (m n : Nat) (ha : a.toNat = m) (hb : b.toNat = n)
    (fit : base.toNat + (m + n) < 2 ^ 64) : (base + a + b).toNat = base.toNat + (m + n) := by
  have h1 := offNat base a m ha (by omega)
  rw [offNat (base + a) b n hb (by omega), h1]
  omega

/-- Proves `cpiSignedBySeeds = true` from the 96-byte `mintPda3Buffer` stack frame. -/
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
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  let seedBuf := sbuf + 24
  let seedsArr := sbuf + 32
  let signersArr := sbuf + 80
  have h24 : seedBuf.toNat = sbuf.toNat + 24 := offNat sbuf 24 24 rfl (by omega)
  have h28 : (seedBuf + 4).toNat = sbuf.toNat + 28 := offsNat sbuf 24 4 24 4 rfl rfl (by omega)
  have h32 : seedsArr.toNat = sbuf.toNat + 32 := offNat sbuf 32 32 rfl (by omega)
  have h80 : signersArr.toNat = sbuf.toNat + 80 := offNat sbuf 80 80 rfl (by omega)
  have h88 : (signersArr + 8).toNat = sbuf.toNat + 88 := offsNat sbuf 80 8 80 8 rfl rfl (by omega)
  have h40 : (seedsArr + 8).toNat = sbuf.toNat + 40 := offsNat sbuf 32 8 32 8 rfl rfl (by omega)
  have h48 : (seedsArr + 16).toNat = sbuf.toNat + 48 := offsNat sbuf 32 16 32 16 rfl rfl (by omega)
  have h56 : (seedsArr + 24).toNat = sbuf.toNat + 56 := offsNat sbuf 32 24 32 24 rfl rfl (by omega)
  have h64 : (seedsArr + 32).toNat = sbuf.toNat + 64 := offsNat sbuf 32 32 32 32 rfl rfl (by omega)
  have h72 : (seedsArr + 40).toNat = sbuf.toNat + 72 := offsNat sbuf 32 40 32 40 rfl rfl (by omega)
  have hRd : ∀ p : Ptr, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 96 →
      memReadU64 pre.mem p = st.readU64 p := fun p h1 h2 => by
    rw [memReadU64_eq_readU64]
    have w8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩
  have hNe0 : ∀ p : Ptr, 0 < p.toNat → p ≠ 0 := by
    intro p hp heq
    subst heq
    exact Nat.lt_irrefl 0 hp
  have hSigNe := hNe0 signersArr (by omega)
  have hSdsNe := hNe0 seedsArr (by omega)
  have hSbNe := hNe0 seedBuf (by omega)
  have hSb4Ne := hNe0 (seedBuf + 4) (by omega)
  have hKeyNe := hNe0 seed (by omega)
  unfold cpiSignedBySeeds
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || signersArr == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hSigNe, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]
  unfold cpiSignedBySeedsLoop
  have hSg0' : memReadU64 pre.mem signersArr = seedsArr := by
    simpa [u64_add_0] using (hRd signersArr (by omega) (by omega)).trans (by
      rw [← u64_add_0 signersArr]
      exact hSg0)
  rw [hSg0', (hRd (signersArr + 8) (by omega) (by omega)).trans hSg1, hCidPre]
  have hG2 : ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && seedsArr == 0) ||
      s.callerProgramId.length != 32) = false := by
    simp [beq_eq_false_iff_ne.mpr hSdsNe, hCallerL, show ¬ ((3 : UInt64) > MAX_PDA_SEEDS) by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, hG2, show (3 : UInt64).toNat = 3 from rfl]
  have hDec : decodeSignerSeedGroup pre.mem seedsArr 3 =
      some (pda3SeedsBytes tag (readPubkey s seed) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have hE0 : memReadU64 pre.mem seedsArr = seedBuf :=
      (hRd seedsArr (by omega) (by omega)).trans (by simpa only [u64_add_0] using hS0)
    have hE1 : memReadU64 pre.mem (seedsArr + 8) = 4 := (hRd _ (by omega) (by omega)).trans hS1
    have hE2 : memReadU64 pre.mem (seedsArr + 16) = seed := (hRd _ (by omega) (by omega)).trans hS2
    have hE3 : memReadU64 pre.mem (seedsArr + 24) = 32 := (hRd _ (by omega) (by omega)).trans hS3
    have hE4 : memReadU64 pre.mem (seedsArr + 32) = seedBuf + 4 := (hRd _ (by omega) (by omega)).trans hS4
    have hE5 : memReadU64 pre.mem (seedsArr + 40) = 1 := (hRd _ (by omega) (by omega)).trans hS5
    rw [show seedsArr + 16 + 16 = seedsArr + 32 from u64_add_assoc _ _ _,
      show seedsArr + 16 + 8 = seedsArr + 24 from u64_add_assoc _ _ _,
      show seedsArr + 32 + 8 = seedsArr + 40 from u64_add_assoc _ _ _,
      hE0, hE1, hE2, hE3, hE4, hE5]
    have g1 : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && seedBuf == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hSbNe, show ¬ ((4 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g2 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && seed == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hKeyNe, show ¬ ((32 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && seedBuf + 4 == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hSb4Ne, show ¬ ((1 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    simp only [g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl,
      show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    have hb0 : memReadBytes pre.mem seedBuf 4 = u32ToLeBytes tag := by
      have w4 : (4 : UInt64).toNat = 4 := rfl
      rw [memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32,
        readU32_eq_of_memEqRange (s2 := st) (by omega) fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩, hTag]
    have hb1 : memReadBytes pre.mem seed 32 = pubkeyToBytes (readPubkey s seed) := by
      have hPk : readPubkey pre seed = readPubkey s seed :=
        readPubkey_eq_of_memEqRange hSeedNW fun x hx =>
          hPreAcc x (Nat.le_trans hSeedHi hx.1)
      rw [memReadBytes_32_eq_pubkeyToBytes, hPk]
    have hb2 : memReadBytes pre.mem (seedBuf + 4) 1 = [bump] := by
      unfold memReadBytes memReadBytes
      rw [hPreSbuf (seedBuf + 4) ⟨by omega, by omega⟩, hBump]
    rw [hb0, hb1, hb2]
    simp [pda3SeedsBytes, List.append_assoc]
  rw [hDec]
  have hvk := keyPtr_toNat_of_lt (a := auth) (by omega)
  have hVk : memReadBytes pre.mem (AccountView.keyPtr auth) 32 = pubkeyToBytes (accKey s auth) := by
    have hAuthKeyLo : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr auth).toNat := by omega
    have hPk : readPubkey pre (AccountView.keyPtr auth) = accKey s auth :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPreAcc x (Nat.le_trans hAuthKeyLo hx.1)
    rw [memReadBytes_32_eq_pubkeyToBytes, hPk]
  have hOffB : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (accKey s auth)) = true :=
    (concreteIsOffCurvePda_iff_isOffCurveBytes (accKey s auth)).mp hOff
  have hHash : Sha256.hash (pda3SeedsBytes tag (readPubkey s seed) bump ++
      (s.callerProgramId ++ pdaMarkerBytes)) = pubkeyToBytes (accKey s auth) := by
    simpa [pdaDerive, List.append_assoc] using hPda
  rw [hVk, ← hPda]
  simp only [pdaDerive, List.append_assoc, hHash, hOffB, beq_self_eq_true, Bool.and_self]
  rfl

end Percolator.Verify.TypedIncClaimMintWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMintWire."
