import Percolator.Verify.TypedVaultQueueCpiDepPre
import Percolator.Verify.TypedVaultQueueCpiDepAuth
import Percolator.Verify.TypedVaultQueueCpiDepFrame
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Deliverable 1A: Authentic-CPI theorem for compiled `PercolatorVault.dispatch` Op 2
(`DepositVault`) under `executeChainTxnWithLinkedCpi` (BOTH `.direct` and `.committed`
modes, ZERO `VaultDepositCommitSpec`, ZERO `DepositNavGeometry`/`NavScanInputs`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiDeposit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiDepPre Percolator.Verify.TypedVaultQueueCpiDepAuth
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiCommitAux
open Percolator.Verify.TypedVaultQueueCpiDepKeys

private theorem linked_readU64 (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (p : Ptr) :
    (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked).readU64 p =
      (serializeTx c metas sg ix pid).readU64 p := rfl

/-- Deliverable 1A: Compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`) under
`AuthenticCpi` (`calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler`,
arbitrary `linked` — covering BOTH `.direct` and `.committed` modes — ZERO `VaultDepositCommitSpec`)
preserves `VaultLiveBound cfg`, preserves any read-only receipt `rKey`, keeps `c'.slot = c.slot`,
and is non-dilutive (`vaultCapNav c * totalShares c' ≤ vaultCapNav c' * totalShares c`). -/
theorem vault_deposit_dispatch_authentic {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {linked : List (List UInt8)} {rKey : Pubkey}
    (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false)
    (hLive : VaultLiveBound cfg c) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let c' := executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch
      metas sg ix hCpi linked
    VaultLiveBound cfg c' ∧ c'.accts rKey = c.accts rKey ∧ c'.slot = c.slot ∧
    vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  have hRO := executeChainTxnWithLinkedCpi_readOnly_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked (rKey := rKey) (fun m hm hWr hEq =>
      Bool.false_ne_true ((hRecRO m hm hEq).symm.trans hWr))
  have hSlot := executeChainTxnWithLinkedCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch
    metas sg ix hCpi linked
  unfold executeChainTxnWithLinkedCpi at hRO hSlot ⊢
  dsimp only at hRO hSlot ⊢
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) with
  | err _ _ =>
      exact ⟨hLive, rfl, rfl, Nat.le_refl _⟩
  | ok _ post =>
      simp only [hRun] at hRO hSlot
      obtain ⟨b, a, amount, nav, minted, total, accs, staged,
        pb, hK0, hK5, hK9, hNavEq, hNavPos, hMintEq, hTotEq,
        hFr, hRoomS, hPriv, hStMag, hStPerc, hStPfl, hStTot, hTab, hCpiRun⟩ :=
        dep_dispatch_to_staged bounds hIx hOp hVaultMeta hLive hRun
      have hStCpi : staged.cpiHandler = hCpi :=
        hPriv.1.trans (linked_cpi_handler_eq c metas sg ix cfg.vaultProgId hCpi linked)
      have hStPriv : staged.callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
        hPriv.2.1.trans (linked_caller_priv_eq c metas sg ix cfg.vaultProgId hCpi linked)
      let L := originalSlotLayoutOfValid b.validInput
      let idx (k : Fin 10) : OriginalSlotIndex b.specs :=
        ⟨⟨k.val, by
          rw [TxSlotBundle.specs, txAccSpecs_length]
          exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k (pb.nd k)⟩
      have hKeyEq (k : Fin 10) := dep_key_eq_of_frame b pb.nd pb.poolSize pb.recSize hFr k
      have hLens := dep_lens_of_frame b pb.nd pb.poolSize pb.recSize hFr
      have hSlotOrigLen (k : Fin 10) := slot_origLen_eq_acct_size b k (pb.nd k)
      have hMap : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
          ∃ i, v = L.slotPtr i := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨idx 4, pb.edex⟩
        · exact ⟨idx 5, pb.epfl⟩
        · exact ⟨idx 2, pb.eowner⟩
        · exact ⟨idx 3, pb.etoken⟩
        · exact ⟨idx 6, pb.emint⟩
        · exact ⟨idx 7, pb.evault⟩
        · exact ⟨idx 8, pb.etokProg⟩
      have hSlotNe (i j : Fin 10) (hij : i ≠ j) : b.slotPtr i.val ≠ b.slotPtr j.val := fun heq =>
        hij (Fin.ext (congrArg (fun z => z.val.val) (slotPtr_inj (L := L) (i := idx i) (j := idx j) heq)))
      have hNdViews : ([a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg] :
          List AccountView).Nodup := by
        rw [pb.edex, pb.epfl, pb.eowner, pb.etoken, pb.emint, pb.evault, pb.etokProg]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hSlotNe 4 5 (by decide), hSlotNe 4 2 (by decide), hSlotNe 4 3 (by decide),
          hSlotNe 4 6 (by decide), hSlotNe 4 7 (by decide), hSlotNe 4 8 (by decide)⟩,
          ⟨hSlotNe 5 2 (by decide), hSlotNe 5 3 (by decide), hSlotNe 5 6 (by decide),
            hSlotNe 5 7 (by decide), hSlotNe 5 8 (by decide)⟩,
          ⟨hSlotNe 2 3 (by decide), hSlotNe 2 6 (by decide), hSlotNe 2 7 (by decide), hSlotNe 2 8 (by decide)⟩,
          ⟨hSlotNe 3 6 (by decide), hSlotNe 3 7 (by decide), hSlotNe 3 8 (by decide)⟩,
          ⟨hSlotNe 6 7 (by decide), hSlotNe 6 8 (by decide)⟩, hSlotNe 7 8 (by decide)⟩
      have hAuthCpi := deposit_cpi_authentic (L := L) (iPfl := idx 5) hStCpi
        ⟨by have := hRoomS.1
            omega, hRoomS.2⟩
        (UInt64.lt_iff_toNat_lt.mpr (by have := hRoomS.1
                                        change 1208 < staged.stackSp.toNat
                                        omega))
        ⟨pb.ecore ▸ L.above (idx 9), by have hF9 : (b.slotPtr 9).toNat + 88 + L.origLen (idx 9) + 10240 < 2 ^ 64 :=
                                          L.fits (idx 9)
                                        rw [pb.ecore]
                                        omega⟩
        (by rw [pb.ecore]
            exact (hKeyEq 9).trans hK9)
        pb.epfl
        (by rw [pb.edex]
            have h4 := hKeyEq 4
            have h5 := hKeyEq 5
            change readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 at h4
            change readPubkey staged (AccountView.keyPtr (b.slotPtr 5)) = b.key 5 at h5
            change readPubkey staged (AccountView.keyPtr (b.slotPtr 4)) ≠
              readPubkey staged (AccountView.keyPtr (b.slotPtr 5))
            rw [h4, h5]
            exact b.key_ne (by decide) (pb.nd 4) (pb.nd 5))
        hMap hNdViews hLens hTab hCpiRun
      have hF5 : (b.slotPtr 5).toNat + 88 + L.origLen (idx 5) + 10240 < 2 ^ 64 := L.fits (idx 5)
      have hW5 : (b.slotPtr 5 + ABI.accIsWritableOffset).toNat = (b.slotPtr 5).toNat + 2 :=
        u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 2 < 2 ^ 64
                                 omega)
      have hWr5 : WritableSlot b 5 := writableSlot_of_cpiCallerPriv b 5 (pb.nd 5)
        (mem_eq_of_outside_01 b pb.nd pb.poolSize pb.recSize hFr (idx 5) _
          (by change (b.slotPtr 5).toNat ≤ (b.slotPtr 5 + ABI.accIsWritableOffset).toNat
              omega)
          (by change (b.slotPtr 5 + ABI.accIsWritableOffset).toNat <
                (b.slotPtr 5).toNat + 88 + L.origLen (idx 5) + 10240
              omega)
          (Or.inr (by change (b.slotPtr 5 + ABI.accIsWritableOffset).toNat < (b.slotPtr 5).toNat + 88
                      omega)))
        (by have hP := hAuthCpi.1
            rw [hStPriv] at hP
            exact hP)
      have hA5 : (b.acct 5).data.size = PflOff.size.toNat := by
        obtain ⟨ap, hap, _, hsz, _⟩ := hLive.1.2.1
        change (c.acctOrEmpty (b.key 5)).data.size = PflOff.size.toNat
        rw [hK5, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
        exact hsz
      have hSt5Mem (off : Nat) (hOff : off < PflOff.size.toNat) :
          staged.mem (b.dataPtr 5 + UInt64.ofNat off) = b.sPre.mem (b.dataPtr 5 + UInt64.ofNat off) := by
        have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
        have hSz5 : L.origLen (idx 5) = PflOff.size.toNat := (hSlotOrigLen 5).trans hA5
        have hAdd : (b.dataPtr 5 + UInt64.ofNat off).toNat = (b.dataPtr 5).toNat + off :=
          u64_add_ofNat_toNat_noWrap (by omega)
        exact mem_eq_of_outside_01 b pb.nd pb.poolSize pb.recSize hFr (idx 5) _
          (by change (b.slotPtr 5).toNat ≤ _
              omega)
          (by change _ < (b.slotPtr 5).toNat + 88 + L.origLen (idx 5) + 10240
              rw [hSz5]
              omega) (Or.inl ⟨by change 5 ≠ 0
                                 decide, by change 5 ≠ 1
                                            decide⟩)
      have hPflPost := openPortfolio_of_slot_cap_delta b 5 hWr5 hK5 hLive.2.1
        hAuthCpi.2.2.2.1
        (by have hAddr : L.lamportsPtr (idx 5) + 8 = b.slotPtr (5 : Fin 10).val + ABI.accDataLenOffset := by
              unfold OriginalSlotLayout.lamportsPtr
              rw [u64_add_assoc]
              rfl
            rw [← hAddr]
            exact hAuthCpi.2.2.2.2.1)
        (fun off hOff hDisj => (hAuthCpi.2.2.1 off hOff hDisj).trans (hSt5Mem off hOff))
      have hSlot0Eq : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr 0).toNat + 88 + L.origLen (idx 0) + 10240 → post.mem x = staged.mem x := by
        apply hAuthCpi.2.2.2.2.2 (idx 0)
        rw [pb.edex, pb.epfl, pb.eowner, pb.etoken, pb.emint, pb.evault, pb.etokProg]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hSlotNe 0 4 (by decide), hSlotNe 0 5 (by decide), hSlotNe 0 2 (by decide),
          hSlotNe 0 3 (by decide), hSlotNe 0 6 (by decide), hSlotNe 0 7 (by decide), hSlotNe 0 8 (by decide)⟩
      have hF0 : (b.slotPtr 0).toNat + 88 + L.origLen (idx 0) + 10240 < 2 ^ 64 := L.fits (idx 0)
      have hOrig0 : L.origLen (idx 0) = PvOff.size.toNat := (hSlotOrigLen 0).trans pb.poolSize
      have hPvSz : PvOff.size.toNat = 304 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hHdr0 : AccMemUnchanged b.sPre post (b.slotPtr 0) 88 := fun x hx => by
        unfold inSpan at hx
        exact ((hSlot0Eq x hx.1 (by omega)).trans
          (mem_eq_of_outside_01 b pb.nd pb.poolSize pb.recSize hFr (idx 0) x
            hx.1 (by change x.toNat < (b.slotPtr 0).toNat + 88 + L.origLen (idx 0) + 10240
                     omega) (Or.inr (by change x.toNat < (b.slotPtr 0).toNat + 88
                                        omega)))).symm
      have hRb0 : SlotReadback b post 0 := (readback_of_header pb.wrPool hHdr0).1
      have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
        dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
      have hNW0 : (b.dataPtr 0).toNat + PvOff.size.toNat < 2 ^ 64 := by omega
      have hS0Range (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ PvOff.size.toNat) :
          ∀ x : Ptr, inSpan (b.dataPtr 0 + off) (UInt64.ofNat w) x → post.mem x = staged.mem x := by
        intro x hx
        have hAdd : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        have hW64 : (UInt64.ofNat w).toNat = w :=
          UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : w ≤ 304) (by decide))
        unfold inSpan at hx
        rw [hAdd, hW64] at hx
        exact hSlot0Eq x (by omega) (by rw [hOrig0]
                                        omega)
      have hMag0 : post.readU32 (b.dataPtr 0) = MAGIC_PVAULT :=
        (readU32_eq_of_memEqRange (by omega) (fun x hx => by
          have h := hS0Range 0 4 (by decide) x
          rw [u64_add_0] at h
          exact h hx)).trans hStMag
      have hVaultPost := slotReadback_isLiveVault hRb0 hK0 hLive.1.1 hMag0
      have hTotPost : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey =
          vaultTotalShares c cfg.vaultKey + minted.toNat := by
        have hTotOff : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
        have hRd : post.readU64 (b.dataPtr 0 + PvOff.totalShares) = total :=
          (readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                        omega)
            (hS0Range PvOff.totalShares 8 hTotOff)).trans hStTot
        have hVT : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey =
            (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hVaultPost.2
        rw [hVT, hRd, hTotEq]
      have hPercOff : PvOff.percProg.toNat + 32 ≤ PvOff.size.toNat := by decide
      have hVPflOff : PvOff.vaultPortfolio.toNat + 32 ≤ PvOff.size.toNat := by decide
      have hPinPost : VaultConfigPinned cfg (commitTx c metas sg post) :=
        vaultConfigPinned_of_slot0_readback b (by decide) hRb0 hK0 hLive.1.1 hLive.2.2
          ((readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                            omega)
              (hS0Range PvOff.percProg 32 hPercOff)).trans
            (hStPerc.trans (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSize
              PvOff.percProg (by decide) |>.trans hLive.2.2.1).symm))
          ((readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                            omega)
              (hS0Range PvOff.vaultPortfolio 32 hVPflOff)).trans
            (hStPfl.trans (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSize
              PvOff.vaultPortfolio (by decide) |>.trans hLive.2.2.2).symm))
      have hCapPre : staged.readU64 (b.dataPtr 5 + PflOff.capital) =
          b.sPre.readU64 (b.dataPtr 5 + PflOff.capital) := by
        have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
        have hSz5 : L.origLen (idx 5) = PflOff.size.toNat := (hSlotOrigLen 5).trans hA5
        have hCapOff : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := PflOff.capital) (by omega)
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
          unfold inSpan at hx
          rw [hAdd] at hx
          let k := x.toNat - (b.dataPtr 5).toNat
          have hxEq : x = b.dataPtr 5 + UInt64.ofNat k := UInt64.toNat_inj.mp (by
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega)
          rw [hxEq]
          exact hSt5Mem k (by omega))
      have hNavPost : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey =
          vaultCapNav c cfg.lpPflKey + amount.toNat := by
        have hD5 : L.dataPtr (idx 5) = b.dataPtr 5 := rfl
        have hCapC := (bundle_pre_vaultCapNav_linked (hCpi := hCpi) (linked := linked) b 5
          (pb.nd 5) hK5 hLive.1.2.1).symm
        unfold vaultNavNat at hCapC
        have hNavPre : vaultCapNav c cfg.lpPflKey =
            (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
              (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat := by
          rw [hCapC, linked_readU64, linked_readU64]
          rfl
        have hNavEqPost : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey =
            (post.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
              (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat := hPflPost.2.2
        have hNoWrap : (staged.readU64 (b.dataPtr 5 + PflOff.capital)).toNat + amount.toNat < 2 ^ 64 := by
          simpa only [hD5] using hAuthCpi.2.1.1
        have hCapPost : post.readU64 (b.dataPtr 5 + PflOff.capital) =
            staged.readU64 (b.dataPtr 5 + PflOff.capital) + amount := by
          simpa only [hD5] using hAuthCpi.2.1.2
        rw [hNavEqPost, hCapPost, u64_add_toNat_noWrap hNoWrap, hCapPre, hNavPre]
        omega
      refine ⟨⟨⟨hVaultPost.1, hPflPost.1, by rw [hTotPost]
                                             have := hLive.1.2.2
                                             omega⟩, hPflPost.2.1, hPinPost⟩, hRO, hSlot, ?_⟩
      rw [hTotPost, hNavPost, ← hNavEq]
      have hDiv : minted.toNat * nav.toNat ≤ amount.toNat * vaultTotalShares c cfg.vaultKey := by
        rw [hMintEq]
        exact Nat.div_mul_le_self _ _
      calc nav.toNat * (vaultTotalShares c cfg.vaultKey + minted.toNat)
          = nav.toNat * vaultTotalShares c cfg.vaultKey + minted.toNat * nav.toNat := by
              rw [Nat.mul_add, Nat.mul_comm nav.toNat minted.toNat]
        _ ≤ nav.toNat * vaultTotalShares c cfg.vaultKey +
              amount.toNat * vaultTotalShares c cfg.vaultKey := Nat.add_le_add_left hDiv _
        _ = (nav.toNat + amount.toNat) * vaultTotalShares c cfg.vaultKey := (Nat.add_mul ..).symm

#print axioms vault_deposit_dispatch_authentic

end Percolator.Verify.TypedVaultQueueCpiDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDeposit."
