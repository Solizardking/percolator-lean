/-
  Percolator.Verify.AbstractBufferShortfallCoexist
  Coexistence & non-vacuity witness (`percolator-lean#183`): a foreign Token-2022 DEX on
  the same `progId` falsifies the old universal all-DEX SPL premise, yet
  `SingleDexHasVaultSpl`, `compiled_takeover_counter_frame`, and
  `compiled_core21_buffer_shortfall_trace_conservation` still hold for the classic-SPL DEX.
-/
import Percolator.Verify.AbstractBufferShortfall
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractBufferShortfallCoexist

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractBufferShortfallKernels Percolator.Verify.AbstractBufferShortfallSteps
open Percolator.Verify.AbstractBufferShortfall Percolator.Verify.AbstractCoreWitness

def witnessDex2Key : Pubkey := ⟨2, 0, 0, 0⟩
def witnessVault2Key : Pubkey := ⟨4, 0, 0, 0⟩
def witnessDex2Byte (i : Nat) : UInt8 := if i = 40 then 4 else witnessDexByte i
def witnessDex2Bytes : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 136 => witnessDex2Byte i.val)
def witnessDex2Acct : ChainAcct := ⟨witnessDex2Key, witnessProg, 0, witnessDex2Bytes, false⟩
def witnessVault2Acct : ChainAcct := ⟨witnessVault2Key, splToken2022ProgId, 0, witnessVaultBytes, false⟩

theorem witness_dex2_keys_ne :
    witnessDex2Key ≠ witnessDexKey ∧ witnessDex2Key ≠ witnessVaultKey ∧
    witnessVault2Key ≠ witnessDexKey ∧ witnessVault2Key ≠ witnessVaultKey ∧
    witnessVault2Key ≠ witnessDex2Key := by decide

def multiDex22Db : AccountDb where
  accts := fun k =>
    if k = witnessDex2Key then some witnessDex2Acct
    else if k = witnessVault2Key then some witnessVault2Acct
    else witnessDb.accts k
  slot := 0
  keysConsistent := fun k a h => by
    by_cases hD2 : k = witnessDex2Key
    · subst hD2
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases hV2 : k = witnessVault2Key
      · subst hV2
        simp only [witness_dex2_keys_ne.2.2.2.2, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · simp only [hD2, hV2, ↓reduceIte] at h
        exact witnessDb.keysConsistent k a h

def multiDex22World : AbstractWorld :=
  { witnessWorld with dex := mapUpdate witnessWorld.dex witnessDex2Key (dexOf witnessDex2Acct) }

private theorem witnessDex2Bytes_read (i : Nat) (hi : i < 136) :
    byteArrayRead witnessDex2Bytes i = witnessDex2Byte i := by
  unfold byteArrayRead witnessDex2Bytes
  have hLt : i < (ByteArray.mk (Array.ofFn fun j : Fin 136 => witnessDex2Byte j.val)).size := by
    simp [ByteArray.size, hi]
  rw [dite_eq_left_of_eq_true (eq_true hLt)]
  exact Array.getElem_ofFn (f := fun j : Fin 136 => witnessDex2Byte j.val) (i := i) (by simp [hi])

theorem witness_dex2_ok :
    IsDexAcct witnessProg witnessDex2Acct ∧ (dexOf witnessDex2Acct).vaultPda = witnessVault2Key := by
  have hSz : witnessDex2Bytes.size = 136 := by simp [witnessDex2Bytes, ByteArray.size]
  have hMag : (dexOf witnessDex2Acct).magic = MAGIC_DEX := by
    unfold dexOf Dex.readBytes byteArrayReadU32
    dsimp only [witnessDex2Acct]
    have h0 : Dex.magicOff.toNat = 0 := rfl
    rw [h0]
    repeat rw [witnessDex2Bytes_read _ (by omega)]
    decide
  have hVP : (dexOf witnessDex2Acct).vaultPda = witnessVault2Key := by
    unfold dexOf Dex.readBytes byteArrayReadPubkey byteArrayReadU64 byteArrayReadU32 witnessVault2Key
    dsimp only [witnessDex2Acct]
    have h40 : Dex.vaultPdaOff.toNat = 40 := by decide
    rw [h40]
    repeat rw [witnessDex2Bytes_read _ (by omega)]
    decide
  exact ⟨⟨rfl, hSz, hMag⟩, hVP⟩

theorem witness_vault2_not_v1 : ¬ witnessVault2Acct.isInitSplTokenV1 := fun h =>
  absurd h.1 (by decide : splToken2022ProgId ≠ splTokenProgId)

theorem multiDex22_absRel : AbsRel witnessProg multiDex22Db multiDex22World where
  slotEq := rfl
  dexRel := fun k d => by
    dsimp only [multiDex22World, multiDex22Db]
    by_cases hD2 : k = witnessDex2Key
    · subst hD2
      simp only [mapUpdate_self, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨witnessDex2Acct, rfl, witness_dex2_ok.1, h⟩,
        fun ⟨_, ha, _, hRd⟩ => by cases ha
                                  exact hRd⟩
    · rw [mapUpdate_ne _ _ hD2]
      by_cases hV2 : k = witnessVault2Key
      · subst hV2
        simp only [witness_dex2_keys_ne.2.2.2.2, ↓reduceIte]
        have hNone : witnessWorld.dex witnessVault2Key = none := by
          simp [witnessWorld, witness_dex2_keys_ne.2.2.1]
        rw [hNone]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨a, ha, hIs, -⟩
        exact absurd (witness_vault_ok.1.2.1.symm.trans (Option.some.inj ha ▸ dex_size_val ▸ hIs.2.1)) (by decide)
      · simp only [hD2, hV2, ↓reduceIte]
        exact witness_absRel.dexRel k d
  mktRel := fun k m => by
    dsimp only [multiDex22World, multiDex22Db]
    by_cases hD2 : k = witnessDex2Key
    · subst hD2
      simp only [↓reduceIte]
      change witnessWorld.markets witnessDex2Key = some m ↔ _
      simp only [witnessWorld, reduceCtorEq, false_iff]
      rintro ⟨a, ha, hIs, -⟩
      exact absurd ((dex_size_val ▸ witness_dex2_ok.1.2.1).symm.trans
        (Option.some.inj ha ▸ mkt_size_val ▸ hIs.2.1)) (by decide)
    · by_cases hV2 : k = witnessVault2Key
      · subst hV2
        simp only [witness_dex2_keys_ne.2.2.2.2, ↓reduceIte]
        change witnessWorld.markets witnessVault2Key = some m ↔ _
        simp only [witnessWorld, reduceCtorEq, false_iff]
        rintro ⟨a, ha, hIs, -⟩
        exact absurd (witness_vault_ok.1.2.1.symm.trans (Option.some.inj ha ▸ mkt_size_val ▸ hIs.2.1)) (by decide)
      · simp only [hD2, hV2, ↓reduceIte]
        exact witness_absRel.mktRel k m
  pflRel := fun k p => by
    dsimp only [multiDex22World, multiDex22Db]
    by_cases hD2 : k = witnessDex2Key
    · subst hD2
      simp only [↓reduceIte]
      change witnessWorld.portfolios witnessDex2Key = some p ↔ _
      simp only [witnessWorld, reduceCtorEq, false_iff]
      rintro ⟨a, ha, hIs, -⟩
      exact absurd ((dex_size_val ▸ witness_dex2_ok.1.2.1).symm.trans
        (Option.some.inj ha ▸ pfl_size_val ▸ hIs.2.1)) (by decide)
    · by_cases hV2 : k = witnessVault2Key
      · subst hV2
        simp only [witness_dex2_keys_ne.2.2.2.2, ↓reduceIte]
        change witnessWorld.portfolios witnessVault2Key = some p ↔ _
        simp only [witnessWorld, reduceCtorEq, false_iff]
        rintro ⟨a, ha, hIs, -⟩
        exact absurd (witness_vault_ok.1.2.1.symm.trans (Option.some.inj ha ▸ pfl_size_val ▸ hIs.2.1)) (by decide)
      · simp only [hD2, hV2, ↓reduceIte]
        exact witness_absRel.pflRel k p
  splRel := fun k bal => by
    dsimp only [multiDex22World, multiDex22Db]
    by_cases hD2 : k = witnessDex2Key
    · subst hD2
      simp only [↓reduceIte]
      have hNone : witnessWorld.splBalances witnessDex2Key = none := by
        simp [witnessWorld, witness_dex2_keys_ne.2.1]
      rw [hNone]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨a, ha, hIs, -⟩
      exact absurd ((dex_size_val ▸ witness_dex2_ok.1.2.1).symm.trans (Option.some.inj ha ▸ hIs.2.1)) (by decide)
    · by_cases hV2 : k = witnessVault2Key
      · subst hV2
        simp only [witness_dex2_keys_ne.2.2.2.2, ↓reduceIte]
        have hNone : witnessWorld.splBalances witnessVault2Key = none := by
          simp [witnessWorld, witness_dex2_keys_ne.2.2.2.1]
        rw [hNone]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨a, ha, hIs, -⟩
        exact witness_vault2_not_v1 (Option.some.inj ha ▸ hIs)
      · simp only [hD2, hV2, ↓reduceIte]
        exact witness_absRel.splRel k bal

/-- **Concrete Multi-DEX Non-Vacuity (`percolator-lean#183`)**: `multiDex22Db` has both a classic-SPL
    DEX (`witnessDexKey`) and a Token-2022 DEX (`witnessDex2Key`) on `witnessProg`. The old universal
    all-DEX SPL premise is FALSE, yet `AbsRel` and `SingleDexHasVaultSpl` for `witnessDexKey` hold. -/
theorem classic_spl_coexists_with_token2022_dex :
    AbsRel witnessProg multiDex22Db multiDex22World ∧
    SingleDexHasVaultSpl witnessProg multiDex22Db witnessDexKey ∧
    ¬ (∀ k a, multiDex22Db.accts k = some a → IsDexAcct witnessProg a →
        ∃ vA, multiDex22Db.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1) := by
  refine ⟨multiDex22_absRel, fun a ha _ => ?_, fun hAll => ?_⟩
  · have ha' : witnessDb.accts witnessDexKey = some a := by
      simpa [multiDex22Db, witness_dex2_keys_ne.1.symm, witness_dex2_keys_ne.2.2.1.symm] using ha
    rcases witness_db_cases ha' with ⟨_, rfl⟩ | ⟨hBad, _⟩
    · refine ⟨witnessVaultAcct, ?_, witness_vault_ok.1⟩
      rw [witness_dex_ok.2.2.1]
      simp [multiDex22Db, witness_dex2_keys_ne.2.1.symm,
        witness_dex2_keys_ne.2.2.2.1.symm, witnessDb, witness_keys_ne]
    · exact absurd hBad witness_keys_ne.symm
  · obtain ⟨vA, hvLk, hvSpl⟩ := hAll witnessDex2Key witnessDex2Acct (by simp [multiDex22Db]) witness_dex2_ok.1
    rw [witness_dex2_ok.2] at hvLk
    simp only [multiDex22Db, witness_dex2_keys_ne.2.2.2.2, ↓reduceIte, Option.some.injEq] at hvLk
    exact witness_vault2_not_v1 (hvLk ▸ hvSpl)

/-- **Coexistence Theorem (`percolator-lean#183`)**: when a foreign Token-2022 DEX (`k22`) coexists on
    the same `progId` (falsifying the old all-DEX SPL premise), both `compiled_takeover_counter_frame`
    and `compiled_core21_buffer_shortfall_trace_conservation` remain valid for the classic-SPL DEX. -/
theorem coexist_token2022_dex_frames_valid (progId dexKey mktKey k22 : Pubkey)
    (hCpi : VerifyCpiHandler) {c₀ : AccountDb} {w₀ : AbstractWorld} {m₀ : Market}
    {d22 v22A : ChainAcct}
    (hD22 : c₀.accts k22 = some d22) (hIs22 : IsDexAcct progId d22)
    (hV22 : c₀.accts (dexOf d22).vaultPda = some v22A) (hOwn22 : v22A.owner = splToken2022ProgId)
    (hR₀ : AbsRel progId c₀ w₀) (hM₀ : w₀.markets mktKey = some m₀)
    (hV : SingleDexHasVaultSpl progId c₀ dexKey) :
    ¬ (∀ k a, c₀.accts k = some a → IsDexAcct progId a →
        ∃ vA, c₀.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1) ∧
    (∀ {metas signers ix post}, metaKeyOrZero metas 0 = dexKey → AgaveTxBounds c₀ metas signers ix →
      CpiPolicyAgave progId hCpi → liqIxMode ix = 1 →
      handleLiquidate ACC_MEM_LO (serializeTxWithCpi c₀ metas signers ix progId hCpi) = .ok () post →
      ∃ w' m', AbsRel progId (commitTx c₀ metas signers post) w' ∧ w'.markets mktKey = some m' ∧
        m'.buffer = m₀.buffer ∧ m'.cumBadDebtPaid = m₀.cumBadDebtPaid) ∧
    (∀ {log cₙ} initBadDebt, m₀.cumBadDebtPaid.toNat = initBadDebt % 2 ^ 64 →
      CompiledCore21ShortfallTrace progId dexKey mktKey hCpi log c₀ cₙ →
      ∃ wₙ mₙ, AbsRel progId cₙ wₙ ∧ wₙ.markets mktKey = some mₙ ∧
        (∀ ke ∈ log, ¬ IsBankruptcyOp ke.1 → ke.2.shortfall = 0) ∧
        ghostBadDebtPaid (log.map Prod.snd) + sumUncovered (log.map Prod.snd) =
          sumGenuineShortfalls (log.map Prod.snd) ∧
        mₙ.cumBadDebtPaid.toNat = (initBadDebt + ghostBadDebtPaid (log.map Prod.snd)) % 2 ^ 64) := by
  refine ⟨fun hAll => ?_, fun hKey hB hPol hM1 hRun => ?_, fun init hInit hTr => ?_⟩
  · obtain ⟨vA, hvLk, hvSpl⟩ := hAll k22 d22 hD22 hIs22
    have hEq := Option.some.inj (hvLk.symm.trans hV22)
    exact (by decide : splToken2022ProgId ≠ splTokenProgId) (hOwn22.symm.trans (hEq ▸ hvSpl.1))
  · exact compiled_takeover_counter_frame progId dexKey mktKey hCpi hR₀ hM₀ (hKey ▸ hV) hB hPol hM1 hRun
  · obtain ⟨wₙ, mₙ, hRₙ, hMₙ, hNB, _, hCons, hMod, _⟩ :=
      compiled_core21_buffer_shortfall_trace_conservation progId dexKey mktKey hCpi hR₀ hM₀ init hInit hTr
    exact ⟨wₙ, mₙ, hRₙ, hMₙ, hNB, hCons, hMod⟩

end Percolator.Verify.AbstractBufferShortfallCoexist

#print axioms Percolator.Verify.AbstractBufferShortfallCoexist.classic_spl_coexists_with_token2022_dex
#print axioms Percolator.Verify.AbstractBufferShortfallCoexist.coexist_token2022_dex_frames_valid
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfallCoexist."
