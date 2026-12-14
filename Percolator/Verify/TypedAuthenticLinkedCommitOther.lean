import Percolator.Verify.TypedAuthenticLinkedCommitWriteback

/-!
`Cpi7LensPreserved` definition and untouched-key (`key ∉ {k 3, k 4, k 5, k 7}`) commit
equivalence helper for `.committed`-mode 7-account Core pool CPIs.
-/
namespace Percolator.Verify.TypedAuthenticLinkedCommitOther

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedCommitPrims Percolator.Verify.TypedAuthenticLinkedCommitSlot
open Percolator.Verify.TypedAuthenticLinkedCommitWriteback

theorem expectedInfo_eq_mkInfo {s : SvmState} {pI accV : Ptr} {len : UInt64}
    (hLen : s.readU64 (accV + ABI.accDataLenOffset) = len) :
    expectedCpiInfo s pI accV = mkInfo pI accV len
      (s.mem (accV + ABI.accIsSignerOffset) != 0) (s.mem (accV + ABI.accIsWritableOffset) != 0) := by
  unfold expectedCpiInfo mkInfo AccountView.keyPtr
  rw [hLen]

/-- Fixed-size preservation predicate for the 4 writable Core CPI accounts (`dex`, `market`,
`userTok`, `vault`) in `cs2'`. -/
def Cpi7LensPreserved (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (hLen : 10 ≤ metas.length)
    (j2 : Fin 10) (cpiStart cs2' : SvmState) : Prop :=
  let cMid := commitTx c metas sg cpiStart
  let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
  let cpiMetas : List TxAccMeta :=
    [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
  let cSpecs := txAccSpecs cMid cpiMetas [k j2]
  let oSpecs := txAccSpecs c metas sg
  (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) =
      (oSpecs[3]'(by
        rw [txAccSpecs_length]
        omega)).dataLen ∧
    (oSpecs[3]'(by
      rw [txAccSpecs_length]
      omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN) ∧
  (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 1 + ABI.accDataLenOffset) =
      (oSpecs[4]'(by
        rw [txAccSpecs_length]
        omega)).dataLen ∧
    (oSpecs[4]'(by
      rw [txAccSpecs_length]
      omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN) ∧
  (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 3 + ABI.accDataLenOffset) =
      (oSpecs[5]'(by
        rw [txAccSpecs_length]
        omega)).dataLen ∧
    (oSpecs[5]'(by
      rw [txAccSpecs_length]
      omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN) ∧
  (cs2'.readU64 (accPtr ACC_MEM_LO cSpecs 5 + ABI.accDataLenOffset) =
      (oSpecs[7]'(by
        rw [txAccSpecs_length]
        omega)).dataLen ∧
    (oSpecs[7]'(by
      rw [txAccSpecs_length]
      omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN)

/-- Untouched-key commit equivalence: for any `key ∉ {k 3, k 4, k 5, k 7}`, committing `cpiEnd`
on `(c, metas, sg)` equals committing `cs2'` on `(cMid, cpiMetas, [k j2])` (both equal `cMid.accts key`). -/
theorem committed_cpi7_other_key {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd cs' cs2' : SvmState} {inv : CpiInvocation} {j2 : Fin 10} {key : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ p : Ptr, cpiStart.stackSp.toNat ≤ p.toNat → u.mem p = cpiStart.mem p)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv a .committed then
        commitCpiCalleeWritable u.mem inv cs' a
      else u.mem a)
    (hOutWin : let oSpecs := txAccSpecs c metas sg
      ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        (x.toNat < (accPtr ACC_MEM_LO oSpecs 3).toNat + 40 ∨
          (accPtr ACC_MEM_LO oSpecs 3).toNat + 88 + (oSpecs[3]'(by
            rw [txAccSpecs_length]
            omega)).dataLen.toNat ≤ x.toNat) →
        (x.toNat < (accPtr ACC_MEM_LO oSpecs 4).toNat + 40 ∨
          (accPtr ACC_MEM_LO oSpecs 4).toNat + 88 + (oSpecs[4]'(by
            rw [txAccSpecs_length]
            omega)).dataLen.toNat ≤ x.toNat) →
        (x.toNat < (accPtr ACC_MEM_LO oSpecs 5).toNat + 40 ∨
          (accPtr ACC_MEM_LO oSpecs 5).toNat + 88 + (oSpecs[5]'(by
            rw [txAccSpecs_length]
            omega)).dataLen.toNat ≤ x.toNat) →
        (x.toNat < (accPtr ACC_MEM_LO oSpecs 7).toNat + 40 ∨
          (accPtr ACC_MEM_LO oSpecs 7).toNat + 88 + (oSpecs[7]'(by
            rw [txAccSpecs_length]
            omega)).dataLen.toNat ≤ x.toNat) →
        cpiAddrWritable u.mem (commitCpiCalleeWritable u.mem inv cs') inv x .committed = false)
    (hk3 : key ≠ (metas[3]'(by omega)).key) (hk4 : key ≠ (metas[4]'(by omega)).key)
    (hk5 : key ≠ (metas[5]'(by omega)).key) (hk7 : key ≠ (metas[7]'(by omega)).key) :
    let cMid := commitTx c metas sg cpiStart
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    (commitTx c metas sg cpiEnd).accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key := by
  intro cMid k cpiMetas
  have hRO : metaIsWritable cpiMetas key = false := by
    have h3 : k 3 ≠ key := Ne.symm hk3
    have h4 : k 4 ≠ key := Ne.symm hk4
    have h5 : k 5 ≠ key := Ne.symm hk5
    have h7 : k 7 ≠ key := Ne.symm hk7
    unfold metaIsWritable
    simp [cpiMetas, h3, h4, h5, h7]
  rw [commitTx_readOnly_eq cMid cpiMetas [k j2] cs2' hRO]
  apply commitTx_accts_eq_of_slot_readEq c metas sg cpiEnd cpiStart key
  intro j hj hKj _ hNdJ
  have hJNe : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 7 :=
    ⟨fun h => by
       subst h
       exact hk3 hKj.symm,
     fun h => by
       subst h
       exact hk4 hKj.symm,
     fun h => by
       subst h
       exact hk5 hKj.symm,
     fun h => by
       subst h
       exact hk7 hKj.symm⟩
  have hOL : 10 ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hLen
  have hvO := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  obtain ⟨h1j, h2j, h3j, _, h5j, h6j⟩ := nonDup_slot_bounds hvO (by
    rw [txAccSpecs_length]
    exact hj) hNdJ
  rw [h3j] at h5j
  have hStartDl := cpiStart_slot_dataLen bounds hLen (hNd 0) (hNd 1) hFr hj hNdJ
  dsimp only at hStartDl
  apply readChainAcct_eq_of_mem_slot (by
    rw [hStartDl]
    omega)
  intro x hxLo hxHi
  rw [hStartDl] at hxHi
  have hOut (t : Fin 10) (hNeT : j ≠ t.val) :
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) t.val).toNat + 40 ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) t.val).toNat + 88 +
        ((txAccSpecs c metas sg)[t.val]'(by omega)).dataLen.toNat ≤ x.toNat := by
    have hDj := slot_disj_other hvO (by
      rw [txAccSpecs_length]
      exact hj) (Nat.lt_of_lt_of_le t.isLt hOL) hNeT
    obtain ⟨_, _, h3t, _, h5t, _⟩ := nonDup_slot_bounds hvO (Nat.lt_of_lt_of_le t.isLt hOL) (hNd t)
    rw [h3t] at h5t
    omega
  have hNotW := hOutWin x (by omega) (hOut 3 hJNe.1) (hOut 4 hJNe.2.1) (hOut 5 hJNe.2.2.1) (hOut 7 hJNe.2.2.2)
  rw [hEndMem x, hNotW]
  exact hAbove x (Nat.le_trans hHi (by omega))

#print axioms committed_cpi7_other_key
end Percolator.Verify.TypedAuthenticLinkedCommitOther
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCommitOther."
