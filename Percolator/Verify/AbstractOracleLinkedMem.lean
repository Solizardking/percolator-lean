import Percolator.Verify.AbstractAuthenticLinkedMemEq
import LeanSVM.Verify.Hygiene

/-!
Marshaled callee memory against `serializeMem` for an instruction of any length (Issue #176).

`AbstractAuthenticLinkedMemEq.marshalCpiCalleeMem_eq_serializeMem` is fixed to the 9-byte `op ++ amount`
instruction. `marshalMem_eq` takes any instruction `ByteArray` that agrees bytewise with the caller's
instruction data, and `ixOf` is the instruction read back from memory, for which that agreement holds by
construction.
-/
namespace Percolator.Verify.AbstractOracleLinkedMem

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractAuthenticLinkedMemEq

/-- The `n` instruction bytes at `p`, as a `ByteArray`. -/
def ixOf (m : Ptr → UInt8) (p : Ptr) (n : Nat) : ByteArray :=
  ⟨(List.ofFn fun i : Fin n => m (p + UInt64.ofNat i.val)).toArray⟩

theorem ixOf_size (m : Ptr → UInt8) (p : Ptr) (n : Nat) : (ixOf m p n).size = n := by
  simp [ixOf, ByteArray.size]

theorem ixOf_read (m : Ptr → UInt8) (p : Ptr) (n i : Nat) (hi : i < n) :
    byteArrayRead (ixOf m p n) i = m (p + UInt64.ofNat i) := by
  have hs : i < (ixOf m p n).size := by
    rw [ixOf_size]
    exact hi
  unfold byteArrayRead
  simp only [hs, ↓reduceDIte]
  change (List.ofFn fun i : Fin n => m (p + UInt64.ofNat i.val)).toArray[i]'(by simpa using hi) = _
  simp

theorem marshalMem_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {c : Chain} {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {coreId : Pubkey} {cpiIx : ByteArray}
    (hRes : resolveCpiInfos mem inv = some inv.infos)
    (hSpecs : cpiCalleeAccSpecs mem inv = txAccSpecs c cpiMetas cpiSg)
    (hLenI : inv.infos.length = cpiMetas.length)
    (hDLen : inv.dataLen = UInt64.ofNat cpiIx.size) (hSz : cpiIx.size < 2 ^ 64)
    (hIx : ∀ i, i < cpiIx.size → mem (inv.dataPtr + UInt64.ofNat i) = byteArrayRead cpiIx i)
    (hAccs : ∀ (i : Nat) (hi : i < inv.infos.length),
      let info := inv.infos[i]'hi
      let m := cpiMetas[i]'(hLenI ▸ hi)
      let spec := (txAccSpecs c cpiMetas cpiSg)[i]'(by
        rw [txAccSpecs_length]
        omega)
      spec.isDup = false ∧ info.dataLen.toNat = (c.acctOrEmpty m.key).data.size ∧
      ∀ d, d < info.dataLen.toNat →
        mem (info.dataPtr + UInt64.ofNat d) = byteArrayRead (c.acctOrEmpty m.key).data d) :
    marshalCpiCalleeMem coreId mem inv = serializeMem c cpiMetas cpiSg cpiIx coreId := by
  funext addr
  unfold marshalCpiCalleeMem serializeMem
  have hTo : (UInt64.ofNat cpiIx.size).toNat = cpiIx.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSz]
  simp only [hRes, Option.getD_some, hSpecs, hDLen, hTo]
  by_cases hLo : addr.toNat < ACC_MEM_LO.toNat
  · simp [hLo]
  · simp only [hLo, ↓reduceIte]
    generalize addr.toNat - ACC_MEM_LO.toNat = r
    by_cases h8 : r < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      by_cases hA : r < 8 + totalAccsBytes (txAccSpecs c cpiMetas cpiSg)
      · simp only [hA, ↓reduceIte]
        exact readCpiAccsMem_eq_readAccsMem inv.infos cpiMetas (txAccSpecs c cpiMetas cpiSg) (r - 8)
          hLenI (txAccSpecs_length c cpiMetas cpiSg).symm hAccs
      · simp only [hA, ↓reduceIte]
        by_cases hL : r < 8 + totalAccsBytes (txAccSpecs c cpiMetas cpiSg) + 8
        · simp [hL]
        · simp only [hL, ↓reduceIte]
          by_cases hI : r < 8 + totalAccsBytes (txAccSpecs c cpiMetas cpiSg) + 8 + cpiIx.size
          · simp only [hI, ↓reduceIte]
            exact hIx _ (by omega)
          · simp [hI]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedMem."
end Percolator.Verify.AbstractOracleLinkedMem
