import Percolator.Verify.AbstractVaultLinkedWithdrawMid
import Percolator.Verify.AbstractLinkedCpiListOuter
import LeanSVM.Verify.Hygiene

/-!
Data-length facts for the list-generic commit equality of a `PercolatorVault` Op 3 CPI (Issue #176).

`lensKept_of_mid`: a state that agrees with the entry state outside `WdDirty` keeps the data-length word of
every non-duplicate outer slot (`AbstractLinkedCpiListOuter.LensKept`). `lens_of_sizes`: for a writable CPI
account whose data size is the same before and after the replayed top-level callee run, the callee slot's
length word after the run is the caller slot's length word, which is what
`AbstractLinkedCpiListCommitEq.list_commit_eq` asks for.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawLens

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListWriteback Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractVaultLinkedWithdrawMid

theorem lensKept_of_mid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 3 ≤ metas.length)
    (hNd : ∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (hKeep : MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q) :
    LensKept c metas sg q := by
  intro j hj hNdJ
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hb := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ hj) hNdJ
  dsimp only at hb
  have g0 := geo bounds (by omega : 0 < metas.length) (hNd 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
  have g2 := geo bounds (by omega : 2 < metas.length) (hNd 2 (by decide))
  have gj := geo bounds hj hNdJ
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := u64_add_toNat_noWrap (by
    change _ + 80 < 2 ^ 64
    omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [← hb.2.2.1]
  refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
  unfold inSpan at hx
  rw [h80, h8] at hx
  refine hKeep x (by omega) ?_
  rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
  unfold WdDirty
  by_cases e0 : j = 0
  · subst e0
    have a1 := apart bounds (by omega : 0 < metas.length) (by omega : 1 < metas.length) (by decide)
    have a2 := apart bounds (by omega : 0 < metas.length) (by omega : 2 < metas.length) (by decide)
    omega
  · by_cases e1 : j = 1
    · subst e1
      have a0 := apart bounds (by omega : 0 < metas.length) (by omega : 1 < metas.length) (by decide)
      have a2 := apart bounds (by omega : 1 < metas.length) (by omega : 2 < metas.length) (by decide)
      omega
    · have a0 := apart bounds (by omega : 0 < metas.length) hj (Ne.symm e0)
      have a1 := apart bounds (by omega : 1 < metas.length) hj (Ne.symm e1)
      by_cases e2 : j = 2
      · subst e2
        omega
      · have a2 := apart bounds (by omega : 2 < metas.length) hj (Ne.symm e2)
        omega

theorem lens_of_sizes {cM : Chain} {acs : List CpiAcc} {sP t : SvmState}
    (hKeys : (acs.map (·.key)).Nodup) {k : Nat} (hk : k < acs.length) (hw : (acs[k]'hk).w = true)
    (hAg : SlotAgree cM sP (acs[k]'hk).view (acs[k]'hk).key) {N : Nat} (hN : N ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hPre : (cM.acctOrEmpty (acs[k]'hk).key).data.size = N) {a' : ChainAcct}
    (ha' : (commitTx cM (metasOf acs) (signersOf acs) t).accts (acs[k]'hk).key = some a')
    (hSz : a'.data.size = N) :
    t.readU64 (accPtr ACC_MEM_LO (txAccSpecs cM (metasOf acs) (signersOf acs)) k + ABI.accDataLenOffset) =
      lenAt sP (acs[k]'hk) ∧ lenAt sP (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hML : (metasOf acs).length = acs.length := by simp [metasOf]
  have hNodup : ((metasOf acs).map TxAccMeta.key).Nodup := by
    simpa [metasOf, List.map_map, Function.comp_def] using hKeys
  have hNdK : ((txAccSpecs cM (metasOf acs) (signersOf acs))[k]'(by
      rw [txAccSpecs_length, hML]
      exact hk)).isDup = false := by
    have hEqS := AbstractAuthenticLinkedMemEq.txAccSpecs_of_nodup cM (metasOf acs) (signersOf acs) []
      (metasOf acs) hNodup
    change ((txAccSpecsAux cM (metasOf acs) (signersOf acs) [] (metasOf acs))[k]'_).isDup = false
    simp only [hEqS, List.getElem_map]
  have hMax : MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64 := by decide
  have hLenAt : lenAt sP (acs[k]'hk) = UInt64.ofNat N := by
    unfold lenAt
    rw [hAg.dataLen, hPre]
  have hCom := commitTx_writable_at_slot cM (metasOf acs) (signersOf acs) t
    (k := (acs[k]'hk).key) ((metaIsWritable_metasOf hKeys (List.getElem_mem hk)).trans hw)
    (j := k) (hML ▸ hk) (by simp [metasOf]) hNdK
  obtain rfl := Option.some.inj (ha'.symm.trans hCom)
  rw [readChainAcctFromSlot_size] at hSz
  refine ⟨?_, ?_⟩
  · rw [hLenAt]
    apply UInt64.toNat_inj.mp
    rw [hSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rw [hLenAt]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hN)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawLens."
end Percolator.Verify.AbstractVaultLinkedWithdrawLens
