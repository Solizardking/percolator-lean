import Percolator.Verify.TypedIncMintCpiA
import LeanSVM.Verify.Hygiene

/-! # Constructive 3-Seed PDA Signer Proof for `CPI.tokenMintToSigned` -/

namespace Percolator.Verify.TypedIncPdaSign

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs

theorem cpiSignedBySeeds_of_pda3Buf {s s0 : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tagU32 : UInt32} {bump : UInt8} {progBytes : List UInt8}
    (hSbufPos : 0 < sbuf.toNat) (hSbufNW : sbuf.toNat + 72 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hKeyNW : keyPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : progBytes.length = 32)
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (hBuf : Pda3BufAt s sbuf tagU32 keySeedPtr bump)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) progBytes =
      pubkeyToBytes (readPubkey s0 keyPtr))
    (hOff : ConcreteIsOffCurvePda (readPubkey s0 keyPtr)) :
    cpiSignedBySeeds s.mem progBytes keyPtr (sbuf + 56) 1 = true := by
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at this
    change _ = 0 at this
    omega
  have hSeedNe : keySeedPtr ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    change keySeedPtr.toNat = 0 at this
    have : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    change sbuf.toNat = 0 at this
    omega
  unfold cpiSignedBySeeds cpiSignedBySeedsLoop
  simp only [show ((1 : UInt64) == 0) = false by decide,
    show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
    beq_false_of_ne (hNe 56 (by decide)), Bool.false_or,
    show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop]
  have hS0' : memReadU64 s.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 s.mem (sbuf + 56 + 8) = 3 := by
    rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]
    exact hSL
  have hPL : (progBytes.length != 32) = false := by simp [hProgLen]
  simp only [hS0', hSL', hPL, show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
    show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 8 (by decide)),
    Bool.true_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    show (3 : UInt64).toNat = 3 from rfl]
  have hA0' : memReadU64 s.mem (sbuf + 8) = sbuf := hA0
  have hL0' : memReadU64 s.mem (sbuf + 8 + 8) = 4 := by
    rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
    exact hL0
  have hA1' : memReadU64 s.mem (sbuf + 8 + 16) = keySeedPtr := by
    rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
    exact hA1
  have hL1' : memReadU64 s.mem (sbuf + 8 + 16 + 8) = 32 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]
    exact hL1
  have hA2' : memReadU64 s.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]
    exact hA2
  have hL2' : memReadU64 s.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]
    exact hL2
  have hDec : decodeSignerSeedGroup s.mem (sbuf + 8) 3 =
      some (memReadBytes s.mem sbuf 4 ++ (memReadBytes s.mem keySeedPtr 32 ++ memReadBytes s.mem (sbuf + 4) 1)) := by
    simp only [decodeSignerSeedGroup, hA0', hL0', hA1', hL1', hA2', hL2',
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((4 : UInt64) != 0) = true by decide,
      show ((32 : UInt64) != 0) = true by decide,
      show ((1 : UInt64) != 0) = true by decide,
      beq_false_of_ne hSbufNe, beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 4 (by decide)),
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
  rw [hDec]
  dsimp only
  have hHash : LeanSVM.Sha256.hash ((memReadBytes s.mem sbuf 4 ++
      (memReadBytes s.mem keySeedPtr 32 ++ memReadBytes s.mem (sbuf + 4) 1)) ++ progBytes ++ pdaMarkerBytes) =
      memReadBytes s.mem keyPtr 32 := by
    rw [memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes,
      show memReadU32 s.mem sbuf = s.readU32 sbuf from rfl, hTag,
      pk_eq_abv keySeedPtr hSeedLo (by omega) hAbv, pk_eq_abv keyPtr hKeyLo (by omega) hAbv]
    simp only [memReadBytes, hBump]
    unfold pdaDerive pda3SeedsBytes at hDer
    simpa only [List.append_assoc] using hDer
  rw [hHash]
  have hOff' : LeanSVM.Ed25519.isOffCurveBytes (memReadBytes s.mem keyPtr 32) = true := by
    rw [memReadBytes_32_eq_pubkeyToBytes, pk_eq_abv keyPtr hKeyLo (by omega) hAbv]
    exact (concreteIsOffCurvePda_iff_isOffCurveBytes _).mp hOff
  rw [beq_self_eq_true, hOff']
  rfl

theorem writeMeta_total (p : Ptr) (a : AccountView) (w sg : UInt8) (s : SvmState) :
    ∃ s', CPI.writeMeta p a w sg s = .ok () s' ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem writeAccountInfo_total (p : Ptr) (a : AccountView) (s : SvmState) :
    ∃ s', CPI.writeAccountInfo p a s = .ok () s' ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem writeInstruction_total (ix pk mp nm dp dl : UInt64) (s : SvmState) :
    ∃ s', CPI.writeInstruction ix pk mp nm dp dl s = .ok () s' ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold CPI.writeInstruction storeU64 rawStoreU64
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem bind_step_u {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β}
    {s0 s1 s2 : SvmState} (h1 : m s0 = .ok a s1) (h2 : f a s1 = .ok b s2) :
    (m >>= f) s0 = .ok b s2 := by
  show (match m s0 with | .ok x s' => f x s' | .err e s' => .err e s') = .ok b s2
  rw [h1]
  exact h2

end Percolator.Verify.TypedIncPdaSign

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncPdaSign."
