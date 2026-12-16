import Percolator.Verify.AbstractVaultLinkedTakeoverFinish
import LeanSVM.Verify.Hygiene

/-!
`takeover_finish`: the tail of `PercolatorVault` Op 4 keeps `AbsRel` and the share projection
(Issue #176). See `AbstractVaultLinkedTakeoverFinish`.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverFinishRel

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedCpiListSkel
open Percolator.Verify.AbstractLinkedCpiListSlotAccs Percolator.Verify.AbstractOracleLinkedCommit
open Percolator.Verify.AbstractOracleLinked Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases
open Percolator.Verify.AbstractVaultLinkedTakeoverFinish

theorem takeover_finish {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {s3 post : SvmState} {preFee postFee : UInt64} {wF : AbstractWorld}
    (bounds : AgaveTxBounds c metas sg ix) (h13 : 13 ≤ metas.length)
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false)
    (sk3 : Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) s3)
    (hSp3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : finishBody (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)
      preFee postFee s3 = .ok () post)
    (hR3 : AbsRel coreId (commitTx c metas sg s3) wF)
    (hVault3 : ∀ a, (commitTx c metas sg s3).accts (metaKeyOrZero metas 0) = some a →
      a.owner = vaultId ∧ a.data.size = PvOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVAULT)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) :
    AbsRel coreId (commitTx c metas sg post) wF ∧
    ∀ track, sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg s3) := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    bounds
  have h0 : 0 < metas.length := by omega
  have hk0 : metaKeyOrZero metas 0 = (metas[0]'h0).key := metaKeyOrZero_lt h0
  have hFr := finish_frame hv h0 (hNdAll 0 h0) hSp3 hRun
  obtain ⟨a1, a2, a3, _, a5, a6⟩ := nonDup_slot_bounds hv (hSL ▸ h0) (hNdAll 0 h0)
  rw [a3] at a5
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hL0 := sk3.len 0 h0 (hNdAll 0 h0)
  generalize hp0 : accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 = p0 at hFr a2 a5 a6 hL0
  generalize hl0 : ((txAccSpecs c metas sg)[0]'(hSL ▸ h0)).dataLen = L0 at a5 hL0
  have hF1 : ∀ k, k ≠ metaKeyOrZero metas 0 →
      (commitTx c metas sg post).accts k = (commitTx c metas sg s3).accts k := by
    intro k hk
    refine commitTx_accts_eq_of_slot_readEq c metas sg post s3 k fun j hj hkj _ hnd => ?_
    have hj0 : j ≠ 0 := fun h => by
      subst h
      exact hk (hk0.trans hkj).symm
    obtain ⟨b1, b2, b3, _, b5, b6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [b3] at b5
    have hLj := sk3.len j hj hnd
    have hA := (slots_apart hv (hSL ▸ hj) (hSL ▸ h0) hj0 hnd (hNdAll 0 h0)).2
    rw [hp0, hl0] at hA
    have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        (s3.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      rw [hLj]
      omega
    refine readChainAcct_eq_of_mem_slot hHiJ fun x hx1 hx2 => hFr x (by omega) ?_
    rw [hLj] at hx2
    omega
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (AccountView.dataPtr p0).toNat = p0.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hVault : (∀ a, (commitTx c metas sg post).accts (metaKeyOrZero metas 0) = some a → a.owner = vaultId) ∧
      ∀ track, sharesOf track (commitTx c metas sg post) (metaKeyOrZero metas 0) =
        sharesOf track (commitTx c metas sg s3) (metaKeyOrZero metas 0) := by
    cases hW : metaIsWritable metas (metaKeyOrZero metas 0) with
    | false =>
      have hE : (commitTx c metas sg post).accts (metaKeyOrZero metas 0) =
          (commitTx c metas sg s3).accts (metaKeyOrZero metas 0) := by
        rw [commitTx_readOnly_eq c metas sg post hW, commitTx_readOnly_eq c metas sg s3 hW]
      refine ⟨fun a ha => (hVault3 a (hE ▸ ha)).1, fun track => ?_⟩
      unfold sharesOf
      rw [hE]
    | true =>
      have hc3 := commitTx_writable_at_slot c metas sg s3 hW h0 hk0.symm (hNdAll 0 h0)
      have hcp := commitTx_writable_at_slot c metas sg post hW h0 hk0.symm (hNdAll 0 h0)
      rw [hp0] at hc3 hcp
      obtain ⟨hOwn3, hSz3, hMag3⟩ := hVault3 _ hc3
      rw [readChainAcctFromSlot_size, hL0] at hSz3
      have hPv : PvOff.size.toNat = 304 := rfl
      have hRng (q : Ptr) (n : UInt64) (qN nN : Nat) (hq : q.toNat = qN) (hn : n.toNat = nN)
          (hlo : p0.toNat ≤ qN) (hOut : qN + nN ≤ p0.toNat + 88 + 280 ∨ p0.toNat + 88 + 296 ≤ qN) :
          memEqRange post.mem s3.mem q n := fun x hx => by
        unfold inSpan at hx
        exact hFr x (by omega) (by omega)
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hLenW : post.readU64 (p0 + ABI.accDataLenOffset) = s3.readU64 (p0 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                     omega)
          (hRng _ 8 (p0.toNat + 80) 8 (u64_add_toNat_noWrap (by omega)) rfl (by omega) (Or.inl (by omega)))
      have hOwnW : readPubkey post (AccountView.ownerPtr p0) = readPubkey s3 (AccountView.ownerPtr p0) :=
        readPubkey_eq_of_memEqRange (by unfold AccountView.ownerPtr
                                        rw [u64_add_toNat_noWrap (by omega)]
                                        omega)
          (hRng _ 32 (p0.toNat + 40) 32 (u64_add_toNat_noWrap (by omega)) rfl (by omega) (Or.inl (by omega)))
      have hOff (o : Nat) (ho : o ≤ 304) : (AccountView.dataPtr p0 + UInt64.ofNat o).toNat = p0.toNat + 88 + o := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hD]
      have hMagW : post.readU32 (AccountView.dataPtr p0 + UInt64.ofNat 0) =
          s3.readU32 (AccountView.dataPtr p0 + UInt64.ofNat 0) :=
        readU32_eq_of_memEqRange (by rw [hOff 0 (by omega)]
                                     omega)
          (hRng _ 4 (p0.toNat + 88 + 0) 4 (hOff 0 (by omega)) rfl (by omega) (Or.inl (by omega)))
      have hW152 : post.readU64 (AccountView.dataPtr p0 + UInt64.ofNat 152) =
          s3.readU64 (AccountView.dataPtr p0 + UInt64.ofNat 152) :=
        readU64_eq_of_memEqRange (by rw [hOff 152 (by omega)]
                                     omega)
          (hRng _ 8 (p0.toNat + 88 + 152) 8 (hOff 152 (by omega)) rfl (by omega) (Or.inl (by omega)))
      have hW296 : post.readU64 (AccountView.dataPtr p0 + UInt64.ofNat 296) =
          s3.readU64 (AccountView.dataPtr p0 + UInt64.ofNat 296) :=
        readU64_eq_of_memEqRange (by rw [hOff 296 (by omega)]
                                     omega)
          (hRng _ 8 (p0.toNat + 88 + 296) 8 (hOff 296 (by omega)) rfl (by omega) (Or.inr (Nat.le_refl _)))
      have hLen3 : (s3.readU64 (p0 + ABI.accDataLenOffset)).toNat = 304 := by
        rw [hL0]
        exact hSz3.trans hPv
      have hLenP : (post.readU64 (p0 + ABI.accDataLenOffset)).toNat = 304 := by
        rw [hLenW]
        exact hLen3
      have hSzP : (readChainAcctFromSlot post (metaKeyOrZero metas 0) p0
          (c.acctOrEmpty (metaKeyOrZero metas 0)).executable).data.size = PvOff.size.toNat := by
        rw [readChainAcctFromSlot_size, hLenP]
        rfl
      have hSzS : (readChainAcctFromSlot s3 (metaKeyOrZero metas 0) p0
          (c.acctOrEmpty (metaKeyOrZero metas 0)).executable).data.size = PvOff.size.toNat := by
        rw [readChainAcctFromSlot_size, hLen3]
        rfl
      have hOwnP : (readChainAcctFromSlot post (metaKeyOrZero metas 0) p0
          (c.acctOrEmpty (metaKeyOrZero metas 0)).executable).owner = vaultId := by
        rw [readChainAcctFromSlot_owner, hOwnW]
        exact hOwn3
      refine ⟨fun a ha => ?_, fun track => ?_⟩
      · rw [hcp] at ha
        exact (Option.some.inj ha) ▸ hOwnP
      · unfold sharesOf
        rw [hcp, hc3]
        change shareRecOf track _ = shareRecOf track _
        by_cases hT : vaultId ∈ track
        · have hMagP : byteArrayReadU32 (readChainAcctFromSlot post (metaKeyOrZero metas 0) p0
              (c.acctOrEmpty (metaKeyOrZero metas 0)).executable).data 0 = MAGIC_PVAULT := by
            rw [readChainAcctFromSlot_readU32 post _ p0 _ 0 (by omega) (by omega), hMagW,
              ← readChainAcctFromSlot_readU32 s3 (metaKeyOrZero metas 0) p0
                (c.acctOrEmpty (metaKeyOrZero metas 0)).executable 0 (by omega) (by omega)]
            exact hMag3
          rw [shareRecOf_vault (hOwnP.symm ▸ hT) hSzP hMagP, shareRecOf_vault (hOwn3.symm ▸ hT) hSzS hMag3,
            hOwnP, hOwn3]
          unfold shareWord
          rw [show PvOff.totalShares.toNat = 152 from rfl, show PvOff.totalPendingShares.toNat = 296 from rfl,
            readChainAcctFromSlot_readU64 post _ p0 _ 152 (by omega) (by omega),
            readChainAcctFromSlot_readU64 post _ p0 _ 296 (by omega) (by omega),
            readChainAcctFromSlot_readU64 s3 _ p0 _ 152 (by omega) (by omega),
            readChainAcctFromSlot_readU64 s3 _ p0 _ 296 (by omega) (by omega), hW152, hW296]
        · rw [shareRecOf_untracked (hOwnP.symm ▸ hT), shareRecOf_untracked (hOwn3.symm ▸ hT)]
  refine ⟨absRel_except_foreign hR3 rfl hNeCore hNeSpl ⟨fun a ha => (hVault3 a ha).1, hVault.1⟩
    fun k hk => ?_, fun track => ?_⟩
  · rw [hF1 k hk]
    exact ⟨fun x hx => ⟨x, hx, rfl, rfl⟩, fun hn x' hx' => by
      rw [hn] at hx'
      cases hx'⟩
  · funext k
    by_cases hk : k = metaKeyOrZero metas 0
    · rw [hk]
      exact hVault.2 track
    · unfold sharesOf
      rw [hF1 k hk]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverFinishRel."
end Percolator.Verify.AbstractVaultLinkedTakeoverFinishRel
