import Percolator.Verify.TypedAuthenticLinkedCommit
import Percolator.Verify.TypedVaultWire

/-!
Intermediate-chain invariant preservation (`cMid := commitTx c metas sg cpiStart` preserves `w.Inv`,
`w.Frozen`, and every account outside `{k 0, k 1}`) plus `byteArrayReadU64_ix9`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedMidInv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedVaultWire
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedCommitPrims Percolator.Verify.TypedAuthenticLinkedCommitSlot
open Percolator.Verify.TypedAuthenticLinkedCommitWriteback Percolator.Verify.TypedAuthenticLinkedCommitOther
open Percolator.Verify.TypedAuthenticLinkedCommit Percolator.Verify.TypedAuthenticLinkedMemEq

theorem byteArrayReadU64_ix9 (op : UInt8) (amt : UInt64) :
    byteArrayReadU64 (ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)) 1 = amt := by
  let ix : ByteArray := ByteArray.mk (#[op] ++ (u64ToLeBytes amt).toArray)
  let m : UInt64 → UInt8 := fun p => byteArrayRead ix p.toNat
  change memReadU64 m 1 = amt
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes m 1]
  have hb (k : Nat) (hk : k < 8) : m (1 + UInt64.ofNat k) = u64Byte amt k := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hTo : (1 + UInt64.ofNat k).toNat = 1 + k := by rw [u64_add_toNat_noWrap (by omega), h1, h2]
    dsimp only [m]
    rw [hTo]
    have h := byteArrayRead_ix9 op amt (1 + k) (by omega)
    have hne : 1 + k ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel_left] at h
    exact h
  change [m (1 + UInt64.ofNat 0), m (1 + UInt64.ofNat 1), m (1 + UInt64.ofNat 2),
    m (1 + UInt64.ofNat 3), m (1 + UInt64.ofNat 4), m (1 + UInt64.ofNat 5),
    m (1 + UInt64.ofNat 6), m (1 + UInt64.ofNat 7)] = u64ToLeBytes amt
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rfl

private theorem inSpan_data_sub_inSlotFull {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (modId : Pubkey) (bounds : AgaveTxBounds c metas sg ix) {i : Nat}
    (hi : i < metas.length)
    (hNd : ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).isDup = false) {x : Ptr}
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i))
      ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).dataLen x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas sg ix modId bounds hi hNd
  have hv := serializeTx_valid_input_of_bounds c metas sg ix modId bounds
  obtain ⟨_, _, h3, _, _, _⟩ := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ hi) hNd
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hDl : ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).dataLen.toNat =
      (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    rw [h3.symm.trans hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold inSpan at hx
  unfold inSlotFull inSpanNat
  omega

theorem cMid_accts_other {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    {key : Pubkey} (hk0 : key ≠ (metas[0]'(by omega)).key) (hk1 : key ≠ (metas[1]'(by omega)).key) :
    let cMid := commitTx c metas sg cpiStart
    (∀ a, c.accts key = some a → ∃ a', cMid.accts key = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable) ∧
    (c.accts key = none → ∀ a', cMid.accts key = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  intro cMid
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).isDup = false → (i = 0 ∨ i = 1) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      cpiStart.mem x = (serializeTxWithCpi c metas sg ix modId hCpi).mem x := by
    intro x hx hOut
    apply hFr x
    intro hBad
    rcases hBad with hSt | hIn0 | hIn1
    · omega
    · exact hOut 0 (by omega) (hNd 0) (Or.inl rfl) (inSpan_data_sub_inSlotFull modId bounds (by omega) (hNd 0) hIn0)
    · exact hOut 1 (by omega) (hNd 1) (Or.inr rfl) (inSpan_data_sub_inSlotFull modId bounds (by omega) (hNd 1) hIn1)
  have hClean : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false →
      (metas[j]'hj).key = key → ¬ (j = 0 ∨ j = 1) := by
    intro j hj _ hKj h01
    rcases h01 with rfl | rfl
    · exact hk0 hKj.symm
    · exact hk1 hKj.symm
  refine ⟨fun a ha => commitTx_preserves_acct_outside_dirty_slots c metas sg ix modId hCpi cpiStart
      (fun i => i = 0 ∨ i = 1) key a bounds ha hMem hClean, fun hNone a' ha' => ?_⟩
  by_cases hWrt : metaIsWritable metas key = true
  · obtain ⟨j, hj, hKj, hNdJ, hCom⟩ := commitTx_writable_slot c metas sg cpiStart hWrt
    rw [hCom] at ha'
    cases ha'
    have hI := serializeTx_slot_info c metas sg ix modId bounds hj hNdJ
    have hj01 : j ≠ 0 ∧ j ≠ 1 := ⟨fun h => hk0 (h ▸ hKj.symm), fun h => hk1 (h ▸ hKj.symm)⟩
    have hSub (x : Ptr) (hxLo : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat)
        (hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88) :
        cpiStart.mem x = (serializeTx c metas sg ix modId).mem x := by
      apply hMem x (Nat.le_trans hI.1 hxLo)
      intro i hi hNdI hi01 hInI
      have hne : i ≠ j := by
        rcases hi01 with rfl | rfl
        · exact Ne.symm hj01.1
        · exact Ne.symm hj01.2
      have hFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
          (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      exact inSlotFull_disjoint_of_ne c metas sg ix modId bounds hi hj hne hNdI hNdJ hFullJ hInI
    have hOwn40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 := by
      rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), hOwn40]
    have h80Ptr : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hOwnEq : readPubkey cpiStart (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) =
        Pubkey.zero := by
      have hR := readPubkey_eq_of_memEqRange (s1 := cpiStart) (s2 := serializeTx c metas sg ix modId)
        (a := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (by omega) fun x hx => by
        unfold inSpan at hx
        exact hSub x (by omega) (by omega)
      rw [hR, hI.2.2.2.2.1, hKj]
      simp [Chain.acctOrEmpty, hNone]
    have hLenEq : cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) = 0 := by
      have hR := readU64_eq_of_memEqRange (s1 := cpiStart) (s2 := serializeTx c metas sg ix modId)
        (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) (by omega) fun x hx => by
        unfold inSpan at hx
        exact hSub x (by omega) (by omega)
      rw [hR, hI.2.2.2.2.2.2.1, hKj]
      simp [Chain.acctOrEmpty, hNone]
    exact ⟨by rw [readChainAcctFromSlot_owner, hOwnEq], by
      rw [readChainAcctFromSlot_size, hLenEq]
      rfl⟩
  · rw [commitTx_readOnly_eq c metas sg cpiStart (Bool.eq_false_iff.mpr hWrt), hNone] at ha'
    cases ha'

theorem cMid_slot_owner_preserved {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (j : Nat) (hj01 : j = 0 ∨ j = 1) :
    let cMid := commitTx c metas sg cpiStart
    ∀ a', cMid.accts (metas[j]'(by omega)).key = some a' →
      a'.owner = (c.acctOrEmpty (metas[j]'(by omega)).key).owner := by
  intro cMid a' ha'
  have hNdJ : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false :=
    hNd ⟨j, by omega⟩
  have hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false := hNd 0
  have hNd1 : ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false := hNd 1
  have hW : metaIsWritable metas (metas[j]'(by omega)).key = true := by
    rcases hj01 with rfl | rfl
    · exact hW0
    · exact hW1
  rw [commitTx_writable_at_slot c metas sg cpiStart hW (by omega) rfl hNdJ] at ha'
  cases ha'
  rw [readChainAcctFromSlot_owner]
  have hI := serializeTx_slot_info c metas sg ix modId bounds (by omega) hNdJ
  have hOwn40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 := by
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), hOwn40]
  have hRd := readPubkey_eq_of_memEqRange (s1 := cpiStart)
    (s2 := serializeTx c metas sg ix modId)
    (a := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (by omega) fun x hx => by
    change cpiStart.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x
    apply hFr x
    intro hBad
    have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    unfold inSpan at hx
    have hFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
        (c.acctOrEmpty (metas[j]'(by omega)).key).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    rcases hBad with hSt | hIn0 | hIn1
    · omega
    · rcases hj01 with rfl | rfl
      · have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
        unfold inSpan at hIn0
        omega
      · exact inSlotFull_disjoint_of_ne c metas sg ix modId bounds (by omega) (by omega) (by decide)
          hNd0 hNd1 hFullJ (inSpan_data_sub_inSlotFull modId bounds (by omega) hNd0 hIn0)
    · rcases hj01 with rfl | rfl
      · exact inSlotFull_disjoint_of_ne c metas sg ix modId bounds (by omega) (by omega) (by decide)
          hNd1 hNd0 hFullJ (inSpan_data_sub_inSlotFull modId bounds (by omega) hNd1 hIn1)
      · have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
        unfold inSpan at hIn1
        omega
  exact hRd.trans hI.2.2.2.2.1

theorem cMid_preserves_inv {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hInv : w.Inv c) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hModNeCore : modId ≠ w.progId) (hModNeSpl : modId ≠ splTokenProgId) :
    let cMid := commitTx c metas sg cpiStart
    w.Inv cMid ∧ w.Frozen c cMid := by
  intro cMid
  have hStep : StepFacts w (.live .depositInsurance) c cMid := by
    refine stepFacts_core hInv (fun key => key = (metas[0]'(by omega)).key ∨ key = (metas[1]'(by omega)).key)
      (fun key a hNot hOld =>
        let ⟨a', ha', ho, hd, _⟩ :=
          (cMid_accts_other bounds hLen hNd hFr (fun h => hNot (Or.inl h)) (fun h => hNot (Or.inr h))).1 a hOld
        ⟨a', ha', ho, hd⟩)
      (fun key hNot hNone =>
        (cMid_accts_other bounds hLen hNd hFr (fun h => hNot (Or.inl h)) (fun h => hNot (Or.inr h))).2 hNone)
      (fun key hDirty => by
        rcases hDirty with rfl | rfl
        · exact DirtyOK.of_not_progOwned
            (fun a ha => by
              rw [← acctOrEmpty_eq_of_lookup ha, hOwn0]
              exact hModNeCore)
            (fun a' ha' => by
              rw [cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 0 (Or.inl rfl) a' ha', hOwn0]
              exact hModNeCore)
        · exact DirtyOK.of_not_progOwned
            (fun a ha => by
              rw [← acctOrEmpty_eq_of_lookup ha, hOwn1]
              exact hModNeCore)
            (fun a' ha' => by
              rw [cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 1 (Or.inr rfl) a' ha', hOwn1]
              exact hModNeCore))
      (fun dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack => by
        have hDNe0 : w.dexKey ≠ (metas[0]'(by omega)).key := fun h =>
          hModNeCore (hOwn0.symm.trans (by rw [← h, acctOrEmpty_eq_of_lookup hD, hDl.1]))
        have hDNe1 : w.dexKey ≠ (metas[1]'(by omega)).key := fun h =>
          hModNeCore (hOwn1.symm.trans (by rw [← h, acctOrEmpty_eq_of_lookup hD, hDl.1]))
        have hVNe0 : w.vaultKey ≠ (metas[0]'(by omega)).key := fun h =>
          hModNeSpl (hOwn0.symm.trans (by rw [← h, acctOrEmpty_eq_of_lookup hV, hVi.1]))
        have hVNe1 : w.vaultKey ≠ (metas[1]'(by omega)).key := fun h =>
          hModNeSpl (hOwn1.symm.trans (by rw [← h, acctOrEmpty_eq_of_lookup hV, hVi.1]))
        obtain ⟨dA', hdA', hDo, hDd, _⟩ := (cMid_accts_other bounds hLen hNd hFr hDNe0 hDNe1).1 dA hD
        obtain ⟨vA', hvA', hVo, hVd, _⟩ := (cMid_accts_other bounds hLen hNd hFr hVNe0 hVNe1).1 vA hV
        obtain ⟨hS, hM, hO, hDl', hA⟩ := spl_eq_of_data_eq hVo hVd
        have hDxEq : dexOf dA' = dexOf dA := congrArg Dex.readBytes hDd
        exact ⟨dA', vA', hdA', by simpa only [IsDexAcct, dexOf, hDo, hDd] using hDl,
          hDxEq.symm ▸ hVk, hDxEq.symm ▸ hBk, congrArg Dex.quoteMint hDxEq, hvA', hS.mpr hVi,
          hDxEq.symm ▸ hM.trans hMint, hO.trans hOwn, hDl'.trans hDel,
          hDxEq.symm ▸ hA.symm ▸ hBack, hDxEq.symm ▸ hA.symm ▸ Nat.le_refl _,
          fun _ => Nat.le_of_eq (congrArg UInt64.toNat hA.symm)⟩)
  exact ⟨hStep.1, hStep.2.1⟩

#print axioms byteArrayReadU64_ix9
#print axioms cMid_accts_other
#print axioms cMid_slot_owner_preserved
#print axioms cMid_preserves_inv
end Percolator.Verify.TypedAuthenticLinkedMidInv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedMidInv."
