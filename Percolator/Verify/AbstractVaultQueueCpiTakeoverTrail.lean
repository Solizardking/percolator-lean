import Percolator.Verify.AbstractVaultQueueCpiTakeoverMid
import Percolator.Verify.AbstractVaultQueueCpiTakeoverPre
import LeanSVM.Verify.Hygiene

/-!
Trail nodup, slot-0 exclusion, and initial length/key helpers for `AbstractVaultQueueCpiTakeover`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverTrail

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractVaultLpDelta Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultQueueNiSteps Percolator.Verify.AbstractVaultQueueNiReadback
open Percolator.Verify.AbstractVaultQueueCpiDepKeys
open Percolator.Verify.AbstractVaultQueueCpiTakeoverGeomHelpers
open Percolator.Verify.AbstractVaultQueueCpiTakeoverMid

theorem takeover_trail_nodup_and_not0 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas sg ix progId 13)
    (nd : ∀ i : Fin 13, b.nonDup i = true) {count : UInt64}
    (hCntFit : 13 + count.toNat ≤ (txAccSpecs c metas sg).length)
    (hTrailNd : ∀ j, 13 ≤ j → (hj : j < 13 + count.toNat) →
      ((txAccSpecs c metas sg)[j]'(by omega)).isDup = false)
    {s0 : SvmState} {accs : Ptr}
    (hBaseEq : tkBaseViews s0 accs =
      [b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
        b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (trails : List Ptr)
    (hTrails : trails = (List.range' 13 count.toNat).map (fun j => accPtr ACC_MEM_LO b.specs j)) :
    let L := originalSlotLayoutOfValid b.validInput
    let idx0 : OriginalSlotIndex b.specs :=
      ⟨⟨0, by rw [TxSlotBundle.specs, txAccSpecs_length]
              have := b.hLen
              omega⟩, b.hNonDup 0 (nd 0)⟩
    (tkBaseViews s0 accs ++ trails).Nodup ∧ L.slotPtr idx0 ∉ tkBaseViews s0 accs ++ trails := by
  let L := originalSlotLayoutOfValid b.validInput
  let idx (j : Fin 13) : OriginalSlotIndex b.specs :=
    ⟨⟨j.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have hSlotIdx (i j : OriginalSlotIndex b.specs) (hEq : L.slotPtr i = L.slotPtr j) : i.val.val = j.val.val :=
    congrArg (fun z => z.val.val) (layout_slotPtr_inj hEq)
  have hEqList : ([b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
      b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] ++ trails) =
      ([2, 3, 4, 5, 6, 7, 8, 9, 10] ++ List.range' 13 count.toNat).map
        (fun j => accPtr ACC_MEM_LO b.specs j) := by
    rw [hTrails]
    simp [TxSlotBundle.slotPtr, TxSlotBundle.specs]
  have hGet (z : Nat) (hz : z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] ++ List.range' 13 count.toNat) :
      ∃ i : OriginalSlotIndex b.specs, accPtr ACC_MEM_LO b.specs z = L.slotPtr i ∧ i.val.val = z := by
    rcases List.mem_append.mp hz with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact ⟨idx ⟨z, by omega⟩, rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp h2
      have hLt : 13 + 1 * k < b.specs.length := by rw [TxSlotBundle.specs]
                                                   omega
      exact ⟨⟨⟨13 + 1 * k, hLt⟩, hTrailNd (13 + 1 * k) (by omega) (by omega)⟩, rfl, rfl⟩
  have hNdAll : (tkBaseViews s0 accs ++ trails).Nodup := by
    rw [hBaseEq, hEqList]
    have hIdxNd : ([2, 3, 4, 5, 6, 7, 8, 9, 10] ++ List.range' 13 count.toNat).Nodup := by
      rw [List.nodup_append]
      refine ⟨by decide, List.nodup_range', ?_⟩
      intro a ha b' hb' hEq
      subst hEq
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b'} ha hb' hne hEq => hne ?_) hIdxNd
    obtain ⟨ia, hia, hiaV⟩ := hGet a ha
    obtain ⟨ib, hib, hibV⟩ := hGet b' hb'
    exact hiaV.symm.trans ((hSlotIdx ia ib (hia.symm.trans (hEq.trans hib))).trans hibV)
  have hNot0 : L.slotPtr (idx 0) ∉ tkBaseViews s0 accs ++ trails := by
    rw [hBaseEq, hEqList]
    intro hIn
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp hIn
    obtain ⟨i, hi, hiV⟩ := hGet z hz
    have hZ : i.val.val = 0 := hSlotIdx i (idx 0) (hi.symm.trans hEq)
    exact absurd ((hiV.symm.trans hZ) ▸ hz) (by simp)
  exact ⟨hNdAll, hNot0⟩

theorem takeover_init_lens_and_keys {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas sg ix progId 13)
    {s0 : SvmState} (hPreEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = b.sPre.mem x) :
    let L := originalSlotLayoutOfValid b.validInput
    (∀ i : OriginalSlotIndex b.specs, (s0.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
    (∀ i j : OriginalSlotIndex b.specs, i ≠ j →
      readPubkey s0 (AccountView.keyPtr (L.slotPtr i)) ≠ readPubkey s0 (AccountView.keyPtr (L.slotPtr j))) := by
  let L := originalSlotLayoutOfValid b.validInput
  have hSpec (q : OriginalSlotIndex b.specs) :
      readPubkey s0 (AccountView.keyPtr (L.slotPtr q)) = (b.specs[q.val.val]'q.val.isLt).key ∧
      (s0.readU64 (L.lamportsPtr q + 8)).toNat = L.origLen q := by
    have hFq := L.fits q
    have hAq := L.above q
    have hLq := L.lamportsPtr_toNat q
    have hKP : (AccountView.keyPtr (L.slotPtr q)).toNat = (L.slotPtr q).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hL8 : (L.lamportsPtr q + 8).toNat = (L.lamportsPtr q).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hEqU : s0.readU64 (L.lamportsPtr q + 8) = b.sPre.readU64 (L.lamportsPtr q + 8) :=
      readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hPreEq x (by omega)
    have hSpec := b.validInput.slotsValid q.val.val q.val.isLt
    unfold ValidAccSlot at hSpec
    rw [show (b.specs[q.val.val]'q.val.isLt).isDup = false from q.property] at hSpec
    simp only [Bool.false_eq_true, ↓reduceIte] at hSpec
    have hAddr : L.lamportsPtr q + 8 = L.slotPtr q + ABI.accDataLenOffset := by
      unfold OriginalSlotLayout.lamportsPtr
      rw [u64_add_assoc]
      rfl
    rw [hEqU, hAddr]
    exact ⟨(readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hPreEq x (by omega)).trans
      hSpec.2.2.2.2.1, congrArg UInt64.toNat hSpec.2.2.2.2.2.2.2.1⟩
  refine ⟨fun i => (hSpec i).2, fun i j hne => ?_⟩
  rw [(hSpec i).1, (hSpec j).1]
  have hiM : i.val.val < metas.length := (txAccSpecs_length c metas sg) ▸ i.val.isLt
  have hjM : j.val.val < metas.length := (txAccSpecs_length c metas sg) ▸ j.val.isLt
  have hKi : (b.specs[i.val.val]'i.val.isLt).key = (metas[i.val.val]'hiM).key :=
    (txAccSpecs_nonDup_fields c metas sg hiM i.property).1
  have hKj : (b.specs[j.val.val]'j.val.isLt).key = (metas[j.val.val]'hjM).key :=
    (txAccSpecs_nonDup_fields c metas sg hjM j.property).1
  rw [hKi, hKj]
  exact txAccSpecs_nonDup_key_ne c metas sg hiM hjM
    (fun h => hne (Subtype.ext (Fin.ext h))) i.property j.property

theorem takeover_key_from_slot0 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (b : TxSlotBundle c metas sg ix progId 13) (nd : ∀ i : Fin 13, b.nonDup i = true)
    (j : Fin 13) (off : Ptr) (hOff : off.toNat + 32 ≤ PvOff.size.toNat)
    {vk pk : Pubkey} (hK0 : b.key 0 = vk)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hPin : byteArrayReadPubkey (c.acctOrEmpty vk).data off.toNat = pk)
    (hEq : readPubkey (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked)
        (AccountView.keyPtr (b.slotPtr j.val)) =
      readPubkey (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked)
        (AccountView.dataPtr (b.slotPtr 0) + off)) :
    b.key j = pk := by
  let L := originalSlotLayoutOfValid b.validInput
  let idx (k : Fin 13) : OriginalSlotIndex b.specs :=
    ⟨⟨k.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k (nd k)⟩
  have hFj := L.fits (idx j)
  have hKP : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (L.slotPtr (idx j)).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (show (L.slotPtr (idx j)).toNat + 8 < 2 ^ 64 by omega)
  exact ((readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr j.val)) (by omega) (fun _ _ => by
    simp only [serializeTxWithLinkedCpi, serializeTxWithCpi, TxSlotBundle.sPre])).trans
      (b.slot_info (nd j)).2.2.2.1).symm.trans
    (hEq.trans ((slot0_readPubkey_pre b (by decide) (nd 0) hK0 hSz0 off hOff).trans hPin))

theorem takeover_finish_pfl_readback {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId 13) (nd : ∀ i : Fin 13, b.nonDup i = true)
    (hK9 : b.key 9 = cfg.lpPflKey)
    (hOpen : Percolator.Verify.AbstractOpenOwnerBase.OpenPortfolioAt cfg.w.progId cfg.w.dexKey
      cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLen : (originalSlotLayoutOfValid b.validInput).origLen
      ⟨⟨9, by rw [TxSlotBundle.specs, txAccSpecs_length]
              have := b.hLen
              omega⟩, b.hNonDup 9 (nd 9)⟩ = Percolator.PflOff.size.toNat)
    {s0 s3 post : SvmState}
    (hPreEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = b.sPre.mem x)
    (hFin9 : ∀ x, inSpanNat (b.slotPtr 9) (88 + Percolator.PflOff.size.toNat) x →
      post.mem x = s3.mem x)
    (hS3Own : readPubkey s3 (b.slotPtr 9 + ABI.accOwnerOffset) = cfg.w.progId)
    (hS3Len : s3.readU64 (b.slotPtr 9 + ABI.accLamportsOffset + 8) = Percolator.PflOff.size)
    (hS3Mag : s3.readU32 (b.dataPtr 9 + Percolator.PflOff.magic) =
      s0.readU32 (b.dataPtr 9 + Percolator.PflOff.magic))
    (hS3Dex : readPubkey s3 (b.dataPtr 9 + Percolator.PflOff.dex) =
      readPubkey s0 (b.dataPtr 9 + Percolator.PflOff.dex))
    (hS3Owner : readPubkey s3 (b.dataPtr 9 + Percolator.PflOff.owner) =
      readPubkey s0 (b.dataPtr 9 + Percolator.PflOff.owner)) :
    isLiveVaultPfl cfg.w.progId (commitTx c metas sg post) cfg.lpPflKey ∧
    OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda (commitTx c metas sg post) cfg.lpPflKey := by
  let L := originalSlotLayoutOfValid b.validInput
  let i9 : OriginalSlotIndex b.specs :=
    ⟨⟨9, by rw [TxSlotBundle.specs, txAccSpecs_length]
            have := b.hLen
            omega⟩, b.hNonDup 9 (nd 9)⟩
  have hF9 : (b.slotPtr 9).toNat + 88 + 976 + 10240 < 2 ^ 64 := by
    have h1 := L.fits i9
    rw [hPflLen] at h1
    exact h1
  have hD9 : (b.dataPtr 9).toNat = (b.slotPtr 9).toNat + 88 := L.dataPtr_toNat i9
  have hO9 : (b.slotPtr 9 + ABI.accOwnerOffset).toNat = (b.slotPtr 9).toNat + 40 := L.ownerPtr_toNat i9
  have hL9 : (b.slotPtr 9 + ABI.accLamportsOffset).toNat = (b.slotPtr 9).toNat + 72 := L.lamportsPtr_toNat i9
  have hW : (4 : UInt64).toNat = 4 ∧ (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 := ⟨rfl, rfl, rfl⟩
  have hLenAddr : b.slotPtr 9 + ABI.accDataLenOffset = b.slotPtr 9 + ABI.accLamportsOffset + 8 := by
    rw [u64_add_assoc]
    rfl
  have hL98 : (b.slotPtr 9 + ABI.accDataLenOffset).toNat = (b.slotPtr 9).toNat + 80 := by
    rw [hLenAddr, u64_add_toNat_noWrap (by omega), hL9, hW.2.1]
  have hAb9 : STACK_MEM_HI.toNat ≤ (b.slotPtr 9).toNat := L.above i9
  have hP9Sz : Percolator.PflOff.size.toNat = 976 := rfl
  have hAt (off w : Ptr) (hO : off.toNat + w.toNat ≤ 88) : (b.dataPtr 9 + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      memEqRange post.mem s3.mem (b.dataPtr 9 + off) w ∧ memEqRange s0.mem b.sPre.mem (b.dataPtr 9 + off) w := by
    have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 9) (b := off) (by omega)
    exact ⟨by omega, fun x ⟨_, _⟩ => hFin9 x ⟨by omega, by omega⟩, fun x ⟨_, _⟩ => hPreEq x (by omega)⟩
  have hP9Pk (off : Ptr) (hO : off.toNat + 32 ≤ 88) (hEq : readPubkey s3 (b.dataPtr 9 + off) =
      readPubkey s0 (b.dataPtr 9 + off)) :
      readPubkey post (b.dataPtr 9 + off) = readPubkey b.sPre (b.dataPtr 9 + off) :=
    have ⟨n, f, g⟩ := hAt off 32 hO
    (readPubkey_eq_of_memEqRange n f).trans (hEq.trans (readPubkey_eq_of_memEqRange n g))
  have hOwnPost : readPubkey post (b.slotPtr 9 + ABI.accOwnerOffset) = cfg.w.progId :=
    (readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hFin9 x ⟨by omega, by omega⟩).trans hS3Own
  have hLenPost : post.readU64 (b.slotPtr 9 + ABI.accDataLenOffset) = Percolator.PflOff.size :=
    (readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hFin9 x ⟨by omega, by omega⟩).trans
      (hLenAddr ▸ hS3Len)
  have hMagPost : post.readU32 (b.dataPtr 9 + Percolator.PflOff.magic) =
      b.sPre.readU32 (b.dataPtr 9 + Percolator.PflOff.magic) :=
    have ⟨n, f, g⟩ := hAt Percolator.PflOff.magic 4 (by decide)
    (readU32_eq_of_memEqRange n f).trans (hS3Mag.trans (readU32_eq_of_memEqRange n g))
  exact Percolator.Verify.AbstractVaultQueueCpiTakeoverReadback.openPortfolio_of_slot_fields
    b 9 (nd 9) hK9 hOpen hOwnPost hLenPost hMagPost
    (hP9Pk Percolator.PflOff.dex (by decide) hS3Dex)
    (hP9Pk Percolator.PflOff.owner (by decide) hS3Owner)

end Percolator.Verify.AbstractVaultQueueCpiTakeoverTrail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverTrail."
