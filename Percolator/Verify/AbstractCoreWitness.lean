/-
  Percolator.Verify.AbstractCoreWitness
  Concrete `AccountDb` and `AbstractWorld` fixture for non-vacuity of `AbsRel`
  and `AbstractSolventInv` in `AbstractCoreProofDemo`.
-/
import Percolator.Verify.AbstractWorld
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreWitness

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld

def witnessProg : Pubkey := ⟨0xA1, 0, 0, 0⟩
def witnessDexKey : Pubkey := ⟨1, 0, 0, 0⟩
def witnessVaultKey : Pubkey := Pubkey.zero

def witnessDexByte (i : Nat) : UInt8 :=
  if i = 0 then 0x50
  else if i = 1 then 0x44
  else if i = 2 then 0x45
  else if i = 3 then 0x58
  else 0

def witnessDexBytes : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 136 => witnessDexByte i.val)

def witnessVaultBytes : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 165 => if i.val = 108 then 1 else 0)

def witnessDexAcct : ChainAcct := ⟨witnessDexKey, witnessProg, 0, witnessDexBytes, false⟩
def witnessVaultAcct : ChainAcct := ⟨witnessVaultKey, splTokenProgId, 0, witnessVaultBytes, false⟩

theorem witness_keys_ne : witnessVaultKey ≠ witnessDexKey := by decide

def witnessDb : AccountDb where
  accts := fun k =>
    if k = witnessDexKey then some witnessDexAcct
    else if k = witnessVaultKey then some witnessVaultAcct
    else none
  slot := 0
  keysConsistent := fun k a h => by
    by_cases hD : k = witnessDexKey
    · subst hD
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    · by_cases hV : k = witnessVaultKey
      · subst hV
        simp only [witness_keys_ne, ↓reduceIte, Option.some.injEq] at h
        subst h
        rfl
      · simp [hD, hV] at h

def witnessWorld : AbstractWorld where
  slot := 0
  dex := fun k => if k = witnessDexKey then some (dexOf witnessDexAcct) else none
  markets := fun _ => none
  portfolios := fun _ => none
  splBalances := fun k => if k = witnessVaultKey then some 0 else none

private theorem witnessDexBytes_size : witnessDexBytes.size = 136 := by
  simp [witnessDexBytes, ByteArray.size]

private theorem witnessVaultBytes_size : witnessVaultBytes.size = 165 := by
  simp [witnessVaultBytes, ByteArray.size]

private theorem byteArrayRead_ofFn {n : Nat} (f : Fin n → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) i = f ⟨i, hi⟩ := by
  unfold byteArrayRead
  have hLt : i < (ByteArray.mk (Array.ofFn f)).size := by simp [ByteArray.size, hi]
  rw [dite_eq_left_of_eq_true (eq_true hLt)]
  exact Array.getElem_ofFn (f := f) (i := i) (by simp [hi])

private theorem witnessDexBytes_read (i : Nat) (hi : i < 136) :
    byteArrayRead witnessDexBytes i = witnessDexByte i :=
  byteArrayRead_ofFn (fun j : Fin 136 => witnessDexByte j.val) i hi

private theorem witnessVaultBytes_read (i : Nat) (hi : i < 165) :
    byteArrayRead witnessVaultBytes i = (if i = 108 then 1 else 0) :=
  byteArrayRead_ofFn (fun j : Fin 165 => if j.val = 108 then 1 else 0) i hi

private theorem witnessDex_u64_zero (off : Nat) (hLo : 4 ≤ off) (hHi : off + 8 ≤ 136) :
    byteArrayReadU64 witnessDexBytes off = 0 := by
  unfold byteArrayReadU64 byteArrayReadU32
  repeat rw [witnessDexBytes_read _ (by omega)]
  simp only [witnessDexByte, show off ≠ 0 by omega, show off ≠ 1 by omega,
    show off ≠ 2 by omega, show off ≠ 3 by omega,
    show off + 1 ≠ 0 by omega, show off + 1 ≠ 1 by omega,
    show off + 1 ≠ 2 by omega, show off + 1 ≠ 3 by omega,
    show off + 2 ≠ 0 by omega, show off + 2 ≠ 1 by omega,
    show off + 2 ≠ 2 by omega, show off + 2 ≠ 3 by omega,
    show off + 3 ≠ 0 by omega, show off + 3 ≠ 1 by omega,
    show off + 3 ≠ 2 by omega, show off + 3 ≠ 3 by omega,
    show off + 4 ≠ 0 by omega, show off + 4 ≠ 1 by omega,
    show off + 4 ≠ 2 by omega, show off + 4 ≠ 3 by omega,
    show off + 4 + 1 ≠ 0 by omega, show off + 4 + 1 ≠ 1 by omega,
    show off + 4 + 1 ≠ 2 by omega, show off + 4 + 1 ≠ 3 by omega,
    show off + 4 + 2 ≠ 0 by omega, show off + 4 + 2 ≠ 1 by omega,
    show off + 4 + 2 ≠ 2 by omega, show off + 4 + 2 ≠ 3 by omega,
    show off + 4 + 3 ≠ 0 by omega, show off + 4 + 3 ≠ 1 by omega,
    show off + 4 + 3 ≠ 2 by omega, show off + 4 + 3 ≠ 3 by omega, ↓reduceIte]
  decide

theorem witness_dex_ok :
    IsDexAcct witnessProg witnessDexAcct ∧
    DexBucketsConserved (dexOf witnessDexAcct) ∧
    (dexOf witnessDexAcct).vaultPda = witnessVaultKey ∧
    (dexOf witnessDexAcct).vaultBalance = 0 ∧
    (dexOf witnessDexAcct).totalCapital = 0 := by
  have hMag : (dexOf witnessDexAcct).magic = MAGIC_DEX := by
    unfold dexOf Dex.readBytes byteArrayReadU32
    dsimp only [witnessDexAcct]
    have h0 : Dex.magicOff.toNat = 0 := rfl
    rw [h0]
    repeat rw [witnessDexBytes_read _ (by omega)]
    decide
  have hVP : (dexOf witnessDexAcct).vaultPda = witnessVaultKey := by
    unfold dexOf Dex.readBytes byteArrayReadPubkey witnessVaultKey Pubkey.zero
    dsimp only [witnessDexAcct]
    have h40 : Dex.vaultPdaOff.toNat = 40 := by decide
    rw [h40]
    repeat rw [witnessDex_u64_zero _ (by omega) (by omega)]
  have hVB : (dexOf witnessDexAcct).vaultBalance = 0 := witnessDex_u64_zero 88 (by omega) (by omega)
  have hTC : (dexOf witnessDexAcct).totalCapital = 0 := witnessDex_u64_zero 96 (by omega) (by omega)
  have hTI : (dexOf witnessDexAcct).totalInsurance = 0 := witnessDex_u64_zero 104 (by omega) (by omega)
  have hTR : (dexOf witnessDexAcct).totalResidual = 0 := witnessDex_u64_zero 112 (by omega) (by omega)
  have hTF : (dexOf witnessDexAcct).totalRewards = 0 := witnessDex_u64_zero 120 (by omega) (by omega)
  have hTB : (dexOf witnessDexAcct).totalBuffer = 0 := witnessDex_u64_zero 128 (by omega) (by omega)
  refine ⟨⟨rfl, witnessDexBytes_size, hMag⟩, ?_, hVP, hVB, hTC⟩
  unfold DexBucketsConserved
  rw [hTC, hTI, hTR, hTF, hTB, hVB]
  rfl

theorem witness_vault_ok :
    witnessVaultAcct.isInitSplTokenV1 ∧ witnessVaultAcct.splAmount.toNat = 0 := by
  have hSt : witnessVaultAcct.splState = 1 := by
    unfold ChainAcct.splState
    dsimp only [witnessVaultAcct]
    rw [witnessVaultBytes_read 108 (by omega)]
    rfl
  have hAmt : witnessVaultAcct.splAmount = 0 := by
    unfold ChainAcct.splAmount byteArrayReadU64 byteArrayReadU32
    dsimp only [witnessVaultAcct]
    repeat rw [witnessVaultBytes_read _ (by omega)]
    decide
  exact ⟨⟨rfl, witnessVaultBytes_size, hSt⟩, by
    rw [hAmt]
    rfl⟩

theorem witness_db_cases {k : Pubkey} {a : ChainAcct} (h : witnessDb.accts k = some a) :
    (k = witnessDexKey ∧ a = witnessDexAcct) ∨ (k = witnessVaultKey ∧ a = witnessVaultAcct) := by
  dsimp only [witnessDb] at h
  by_cases hD : k = witnessDexKey
  · subst hD
    simp only [↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · by_cases hV : k = witnessVaultKey
    · subst hV
      simp only [witness_keys_ne, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h.symm⟩
    · simp [hD, hV] at h

/-- Non-vacuity: `AbsRel` is inhabited on a concrete `AccountDb` state. -/
theorem witness_absRel : AbsRel witnessProg witnessDb witnessWorld where
  slotEq := rfl
  dexRel := fun k d => by
    dsimp only [witnessWorld]
    constructor
    · intro h
      by_cases hD : k = witnessDexKey
      · subst hD
        simp only [↓reduceIte, Option.some.injEq] at h
        exact ⟨witnessDexAcct, by simp [witnessDb], witness_dex_ok.1, h⟩
      · simp [hD] at h
    · rintro ⟨a, ha, hIs, rfl⟩
      rcases witness_db_cases ha with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · simp
      · exact absurd (witness_vault_ok.1.2.1.symm.trans (dex_size_val ▸ hIs.2.1)) (by decide)
  mktRel := fun k m => by
    dsimp only [witnessWorld]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨a, ha, hIs, -⟩
    rcases witness_db_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd ((dex_size_val ▸ witness_dex_ok.1.2.1).symm.trans (mkt_size_val ▸ hIs.2.1)) (by decide)
    · exact absurd (witness_vault_ok.1.2.1.symm.trans (mkt_size_val ▸ hIs.2.1)) (by decide)
  pflRel := fun k p => by
    dsimp only [witnessWorld]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨a, ha, hIs, -⟩
    rcases witness_db_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd ((dex_size_val ▸ witness_dex_ok.1.2.1).symm.trans (pfl_size_val ▸ hIs.2.1)) (by decide)
    · exact absurd (witness_vault_ok.1.2.1.symm.trans (pfl_size_val ▸ hIs.2.1)) (by decide)
  splRel := fun k bal => by
    dsimp only [witnessWorld]
    constructor
    · intro h
      by_cases hV : k = witnessVaultKey
      · subst hV
        simp only [↓reduceIte, Option.some.injEq] at h
        exact ⟨witnessVaultAcct, by simp [witnessDb, witness_keys_ne], witness_vault_ok.1,
          witness_vault_ok.2.trans h⟩
      · simp [hV] at h
    · rintro ⟨a, ha, hIs, rfl⟩
      rcases witness_db_cases ha with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ((dex_size_val ▸ witness_dex_ok.1.2.1).symm.trans hIs.2.1) (by decide)
      · simp [witness_vault_ok.2]

end Percolator.Verify.AbstractCoreWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreWitness."
