import Percolator.Verify.TypedVaultLpOracleAmmFast

/-!
O(1)-lookup piece-based fast serializer `ammS0Fast` and equality theorem `ammS0_eq_fast`
eliminating both per-byte `txAccSpecs` rescans AND kernel `ByteArray.append` (`Array.replicate`)
allocations during evaluation of `TypedVaultLpOracleAmmWitness` (Issues #131, #150, Astra 6.3 P0).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmFastMem

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultLpOracleAmmHandler Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultLpOracleAmmFixture

inductive BufPiece where
  | word (v : UInt64)
  | pub (k : Pubkey)
  | zeros (n : Nat)

def BufPiece.toBA : BufPiece → ByteArray
  | .word v => wWord v
  | .pub k => wPub k
  | .zeros n => wZeros n

def BufPiece.len : BufPiece → Nat
  | .word _ => 8
  | .pub _ => 32
  | .zeros n => n

def BufPiece.read : BufPiece → Nat → UInt8
  | .word v, i => u64Byte v i
  | .pub k, i => pubkeyByte k i
  | .zeros _, _ => 0

def piecesLen : List BufPiece → Nat
  | [] => 0
  | p :: ps => p.len + piecesLen ps

def readPieces : List BufPiece → Nat → UInt8
  | [], _ => 0
  | p :: ps, i => if i < p.len then p.read i else readPieces ps (i - p.len)

def baOfPieces : List BufPiece → ByteArray
  | [] => .empty
  | p :: ps => ps.foldl (fun acc q => acc ++ q.toBA) p.toBA

private theorem byteArrayRead_append (a b : ByteArray) (i : Nat) :
    byteArrayRead (a ++ b) i =
      if i < a.size then byteArrayRead a i else byteArrayRead b (i - a.size) := by
  unfold byteArrayRead
  by_cases h1 : i < a.size
  · have hSum : i < (a ++ b).size := by
      rw [ByteArray.size_append]
      omega
    simp only [h1, hSum, ↓reduceIte, ↓reduceDIte]
    exact ByteArray.getElem_append_left h1
  · by_cases h2 : i - a.size < b.size
    · have hSum : i < (a ++ b).size := by
        rw [ByteArray.size_append]
        omega
      simp only [h1, h2, hSum, ↓reduceIte, ↓reduceDIte]
      exact ByteArray.getElem_append_right (by omega)
    · have hSum : ¬ i < (a ++ b).size := by
        rw [ByteArray.size_append]
        omega
      simp only [h1, h2, hSum, ↓reduceIte, ↓reduceDIte]

private theorem piece_size (p : BufPiece) : p.toBA.size = p.len := by
  cases p with
  | word _ => rfl
  | pub _ =>
    unfold BufPiece.toBA BufPiece.len wPub wWord
    simp only [ByteArray.size_append]
    rfl
  | zeros n =>
    unfold BufPiece.toBA BufPiece.len wZeros
    change (Array.replicate n (0 : UInt8)).size = n
    exact Array.size_replicate

private theorem byteArrayRead_wWord (v : UInt64) (i : Nat) (h : i < 8) :
    byteArrayRead (wWord v) i = u64Byte v i := by
  unfold byteArrayRead wWord
  have hSz : (ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
      u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]).size = 8 := rfl
  have hLt : i < (ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
      u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]).size := by omega
  simp only [hLt, ↓reduceDIte]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | n + 8 => omega

private theorem byteArrayRead_piece (p : BufPiece) (i : Nat) (h : i < p.len) :
    byteArrayRead p.toBA i = p.read i := by
  cases p with
  | word v => exact byteArrayRead_wWord v i h
  | zeros n =>
    unfold BufPiece.len at h
    dsimp only at h
    unfold byteArrayRead BufPiece.toBA BufPiece.read wZeros
    have hSz : (ByteArray.mk (Array.replicate n (0 : UInt8))).size = n := Array.size_replicate
    have hLt : i < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := hSz.symm ▸ h
    simp only [hLt, ↓reduceDIte]
    change (Array.replicate n (0 : UInt8))[i]'(Array.size_replicate.symm ▸ h) = 0
    exact Array.getElem_replicate _
  | pub k =>
    unfold BufPiece.len at h
    dsimp only at h
    unfold BufPiece.toBA BufPiece.read wPub pubkeyByte
    have h8 (v : UInt64) : (wWord v).size = 8 := rfl
    rw [byteArrayRead_append, byteArrayRead_append, byteArrayRead_append,
      ByteArray.size_append, ByteArray.size_append, h8, h8, h8]
    by_cases h1 : i < 8
    · simp only [h1, show i < 8 + 8 by omega, show i < 8 + 8 + 8 by omega, ↓reduceIte]
      exact byteArrayRead_wWord k.w0 i h1
    · by_cases h2 : i < 16
      · simp only [h1, h2, show i < 8 + 8 + 8 by omega, ↓reduceIte]
        exact byteArrayRead_wWord k.w1 (i - 8) (by omega)
      · by_cases h3 : i < 24
        · simp only [h1, h2, h3, ↓reduceIte]
          exact byteArrayRead_wWord k.w2 (i - 16) (by omega)
        · simp only [h1, h2, h3, ↓reduceIte]
          exact byteArrayRead_wWord k.w3 (i - 24) (by omega)

private theorem foldl_size (ps : List BufPiece) (acc : ByteArray) :
    (ps.foldl (fun b q => b ++ q.toBA) acc).size = acc.size + piecesLen ps := by
  induction ps generalizing acc with
  | nil => simp [piecesLen]
  | cons q qs ih =>
    simp only [List.foldl_cons, piecesLen]
    rw [ih, ByteArray.size_append, piece_size]
    omega

private theorem foldl_read (ps : List BufPiece) (acc : ByteArray) (i : Nat) :
    byteArrayRead (ps.foldl (fun b q => b ++ q.toBA) acc) i =
      if i < acc.size then byteArrayRead acc i else readPieces ps (i - acc.size) := by
  induction ps generalizing acc i with
  | nil =>
    simp only [List.foldl_nil, readPieces]
    by_cases h : i < acc.size
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, byteArrayRead, ↓reduceDIte]
  | cons q qs ih =>
    simp only [List.foldl_cons, readPieces]
    rw [ih, ByteArray.size_append, piece_size, byteArrayRead_append]
    by_cases h1 : i < acc.size
    · simp only [h1, show i < acc.size + q.len by omega, ↓reduceIte]
    · by_cases h2 : i - acc.size < q.len
      · simp only [h1, h2, show i < acc.size + q.len by omega, ↓reduceIte]
        exact byteArrayRead_piece q _ h2
      · simp only [h1, h2, show ¬ i < acc.size + q.len by omega, ↓reduceIte,
          show i - (acc.size + q.len) = i - acc.size - q.len by omega]

theorem baOfPieces_size (ps : List BufPiece) : (baOfPieces ps).size = piecesLen ps := by
  cases ps with
  | nil => rfl
  | cons p qs =>
    unfold baOfPieces piecesLen
    rw [foldl_size, piece_size]

theorem byteArrayRead_baOfPieces (ps : List BufPiece) (i : Nat) :
    byteArrayRead (baOfPieces ps) i = readPieces ps i := by
  cases ps with
  | nil =>
    simp only [baOfPieces, readPieces, byteArrayRead, ByteArray.size_empty,
      Nat.not_lt_zero, ↓reduceDIte]
  | cons p qs =>
    unfold baOfPieces readPieces
    rw [foldl_read, piece_size]
    by_cases h : i < p.len
    · simp only [h, ↓reduceIte]
      exact byteArrayRead_piece p i h
    · simp only [h, ↓reduceIte]

def fastSlotByte (spec : SerializedAccSpec) (ps : List BufPiece) (sz off : Nat) : UInt8 :=
  if spec.isDup then if off == 0 then spec.dupIdx else 0
  else if off == 0 then ABI.nonDupMarker
  else if off == 1 then spec.isSigner
  else if off == 2 then spec.isWritable
  else if off == 3 then spec.isExecutable
  else if off < 8 then 0
  else if off < 40 then pubkeyByte spec.key (off - 8)
  else if off < 72 then pubkeyByte spec.owner (off - 40)
  else if off < 80 then u64Byte spec.lamports (off - 72)
  else if off < 88 then u64Byte spec.dataLen (off - 80)
  else if off < 88 + sz then readPieces ps (off - 88)
  else 0

def fastReadAccsMem (rel : Nat) : List (List BufPiece × Nat × SerializedAccSpec) → UInt8
  | [] => 0
  | (ps, sz, spec) :: rest =>
    if rel < spec.stride.toNat then fastSlotByte spec ps sz rel
    else fastReadAccsMem (rel - spec.stride.toNat) rest

def fastSerializeMem (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat) (ix : ByteArray) (progId : Pubkey) : Ptr → UInt8 :=
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then u64Byte (UInt64.ofNat specsLen) r
      else if r < 8 + totalAccs then fastReadAccsMem (r - 8) dpairs
      else if r < 8 + totalAccs + 8 then u64Byte (UInt64.ofNat ix.size) (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ix.size then byteArrayRead ix (r - (8 + totalAccs + 8))
      else if r < 8 + totalAccs + 8 + ix.size + 32 then
        pubkeyByte progId (r - (8 + totalAccs + 8 + ix.size))
      else 0

private theorem slotByte_eq_fast (spec : SerializedAccSpec) (ps : List BufPiece) (sz off : Nat)
    (hSz : piecesLen ps = sz) :
    slotByte spec (baOfPieces ps) off = fastSlotByte spec ps sz off := by
  unfold slotByte fastSlotByte
  rw [baOfPieces_size, hSz]
  simp only [byteArrayRead_baOfPieces]

theorem readAccsMem_eq_fast (c : Chain) :
    ∀ (pairs : List (TxAccMeta × SerializedAccSpec))
      (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (rel : Nat),
      pairs.length = dpairs.length →
      (∀ j (h1 : j < pairs.length) (h2 : j < dpairs.length),
        (c.acctOrEmpty (pairs[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
        piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
        (pairs[j]'h1).2 = (dpairs[j]'h2).2.2) →
      readAccsMem c rel pairs = fastReadAccsMem rel dpairs
  | [], [], _, _, _ => rfl
  | (m, spec) :: rest, (ps, sz, spec') :: drest, rel, hLen, hAll => by
    obtain ⟨hD, hSz, hSp⟩ := hAll 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hD hSz hSp
    subst hSp
    unfold readAccsMem fastReadAccsMem
    split
    · rw [hD]
      exact slotByte_eq_fast spec ps sz rel hSz
    · exact readAccsMem_eq_fast c rest drest _ (Nat.succ.inj hLen)
        (fun j hj1 hj2 => hAll (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2))
  | [], _ :: _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, hLen, _ => by cases hLen

theorem serializeMem_eq_fast (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat)
    (hSp : txAccSpecs c metas signers = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
      ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeMem c metas signers ix progId =
      fastSerializeMem dpairs specsLen totalAccs ix progId := by
  funext addr
  unfold serializeMem fastSerializeMem
  rw [hSp, hLen, hTot]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact readAccsMem_eq_fast c (metas.zip specs) dpairs _ hPLen hAll
      · rfl

def stepOkU64 (step : SvmStep Unit) (p v : UInt64) : Bool :=
  match step with
  | .ok () post => post.readU64 p == v
  | .err _ _ => false

theorem of_stepOkU64 {step : SvmStep Unit} {p v : UInt64} (h : stepOkU64 step p v = true) :
    ∃ post, step = .ok () post ∧ post.readU64 p = v := by
  unfold stepOkU64 at h
  cases step with
  | err _ _ => cases h
  | ok u post =>
    cases u
    exact ⟨post, rfl, beq_iff_eq.mp h⟩

#print axioms baOfPieces_size
#print axioms byteArrayRead_baOfPieces
#print axioms serializeMem_eq_fast
#print axioms of_stepOkU64

end Percolator.Verify.TypedVaultLpOracleAmmFastMem

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmFastMem."
