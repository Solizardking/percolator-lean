import Percolator.Verify.TypedVaultQueueNiDepTab
import LeanSVM.Verify.Hygiene

/-! # Concrete `TransferInputs` Discharge for Op 2 Linked-Core Deposit Witness -/

namespace Percolator.Verify.TypedVaultQueueNiDepTransfer

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiFixture Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply Percolator.Verify.TypedVaultQueueNiDepTab

theorem depTransferInputs_ok {table u cs : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    (hFr : MemStackOr vDepS0 table depFoot)
    (hHi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTx : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (wire : CpiInvokeSpec table u call (depPtr 9) ix
      (depositEntries (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3) (depPtr 6) (depPtr 7) (depPtr 8))
      depViews)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey table (depPtr 9)) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 : AccountView := accPtr ACC_MEM_LO specs 0
    let c2 : AccountView := accPtr ACC_MEM_LO specs 2
    let c3 : AccountView := accPtr ACC_MEM_LO specs 3
    let c4 : AccountView := accPtr ACC_MEM_LO specs 4
    let c5 : AccountView := accPtr ACC_MEM_LO specs 5
    let c6 : AccountView := accPtr ACC_MEM_LO specs 6
    TransferInputs cs c6 c3 c4 c5 c2 1000 6 ∧
    Avoids c0.dataPtr Dex.size (transferBalanceWrites c3 c5) := by
  have hL4 : table.readU64 (depPtr 4 + ABI.accDataLenOffset) = Dex.size :=
    (depTab_dataLen hFr ⟨4, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL3 : table.readU64 (depPtr 3 + ABI.accDataLenOffset) = 165 :=
    (depTab_dataLen hFr ⟨3, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL6 : table.readU64 (depPtr 6 + ABI.accDataLenOffset) = 82 :=
    (depTab_dataLen hFr ⟨6, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL7 : table.readU64 (depPtr 7 + ABI.accDataLenOffset) = 165 :=
    (depTab_dataLen hFr ⟨7, by decide⟩ (by decide)).trans (by decide +kernel)
  have hTpId : accKey table (depPtr 8) = splTokenProgId :=
    (depTab_key hFr ⟨8, by decide⟩ (by decide)).trans (by decide +kernel)
  have hFields := marshalCpiCalleeState_fields hM
  have hMeta := cpi7_valid_slot_meta wire hHi depWins (depNodup hFr) hPriv hM
  obtain ⟨_, hInf, hSp, hStr, hSD, hStr88⟩ := cpi7_slot_str_disj hHi depWins (depNodup hFr) hM wire
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  let c0 : AccountView := accPtr ACC_MEM_LO specs 0
  let c2 : AccountView := accPtr ACC_MEM_LO specs 2
  let c3 : AccountView := accPtr ACC_MEM_LO specs 3
  let c4 : AccountView := accPtr ACC_MEM_LO specs 4
  let c5 : AccountView := accPtr ACC_MEM_LO specs 5
  let c6 : AccountView := accPtr ACC_MEM_LO specs 6
  have hKey2 : accKey cs c2 = vOtherOwn := by
    rw [hMeta.2.1.2.2.1, depTab_key hFr ⟨2, by decide⟩ (by decide)]
    decide +kernel
  have hKey3 : accKey cs c3 = vDepTokKey := by
    rw [hMeta.2.1.2.2.2.1, depTab_key hFr ⟨3, by decide⟩ (by decide)]
    decide +kernel
  have hKey4 : accKey cs c4 = vMintKey := by
    rw [hMeta.2.1.2.2.2.2.1, depTab_key hFr ⟨6, by decide⟩ (by decide)]
    decide +kernel
  have hKey5 : accKey cs c5 = vDexVaultKey := by
    rw [hMeta.2.1.2.2.2.2.2.1, depTab_key hFr ⟨7, by decide⟩ (by decide)]
    decide +kernel
  have hKey6 : accKey cs c6 = splTokenProgId := hMeta.2.1.2.2.2.2.2.2.trans hTpId
  have hOwn3 : accOwner cs c3 = splTokenProgId := by
    rw [hMeta.2.2.1.2.2.1, depTab_owner hFr ⟨3, by decide⟩ (by decide)]
    decide +kernel
  have hOwn4 : accOwner cs c4 = splTokenProgId := by
    rw [hMeta.2.2.1.2.2.2.1, depTab_owner hFr ⟨6, by decide⟩ (by decide)]
    decide +kernel
  have hOwn5 : accOwner cs c5 = splTokenProgId := by
    rw [hMeta.2.2.1.2.2.2.2, depTab_owner hFr ⟨7, by decide⟩ (by decide)]
    decide +kernel
  have hStr0 := hStr 0 (by decide) (depPtr 4) Dex.size rfl hL4
  have hStr3 := hStr 3 (by decide) (depPtr 3) 165 rfl hL3
  have hStr4 := hStr 4 (by decide) (depPtr 6) 82 rfl hL6
  have hStr5 := hStr 5 (by decide) (depPtr 7) 165 rfl hL7
  have hM0 := hSp 0 (by decide) Dex.size hStr0
  have hM3 := hSp 3 (by decide) 165 hStr3
  have hM5 := hSp 5 (by decide) 165 hStr5
  have hD35 := hSD (by decide : 3 < 7) (by decide : 5 < 7) (by decide) hStr3 hStr5
  have hD03 := hSD (by decide : 0 < 7) (by decide : 3 < 7) (by decide) hStr0 hStr3
  have hD05 := hSD (by decide : 0 < 7) (by decide : 5 < 7) (by decide) hStr0 hStr5
  have hD0 : c0.dataPtr.toNat = c0.toNat + 88 := dataPtr_toNat_of_lt (by
    have : c0.toNat + (88 + Dex.size.toNat) < 2 ^ 64 := hM0.2
    omega)
  have hD3 : c3.dataPtr.toNat = c3.toNat + 88 := dataPtr_toNat_of_lt (by
    have : c3.toNat + (88 + (165 : UInt64).toNat) < 2 ^ 64 := hM3.2
    omega)
  have hD5 : c5.dataPtr.toNat = c5.toNat + 88 := dataPtr_toNat_of_lt (by
    have : c5.toNat + (88 + (165 : UInt64).toNat) < 2 ^ 64 := hM5.2
    omega)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA3 : (c3.dataPtr + 64).toNat = c3.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
      have : c3.toNat + (88 + (165 : UInt64).toNat) < 2 ^ 64 := hM3.2
      omega), hD3, h64]
  have hA5 : (c5.dataPtr + 64).toNat = c5.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by
      have : c5.toNat + (88 + (165 : UInt64).toNat) < 2 ^ 64 := hM5.2
      omega), hD5, h64]
  have h224 : (88 + Dex.size).toNat = 224 := rfl
  have h253 : (88 + (165 : UInt64)).toNat = 253 := rfl
  have hBase := marshalCpiCalleeStateWith_baseline hM
  obtain ⟨hSLen, hSlotG⟩ := Percolator.Verify.TypedVaultQueueNiDepCoreRun.cpi7_slot_geom
    hHi depWins (depNodup hFr) (fun a ha => (depLens hFr a ha).2) wire hPriv hM
  have hLinkedNil : cs.linkedCalleeProgs = [] := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
    split at hM
    · cases hM
      rfl
    · cases hM
  dsimp only [c0, c2, c3, c4, c5, c6, specs] at hKey2 hKey3 hKey4 hKey5 hD0 hD3 hD5 hA3 hA5
  refine ⟨{
    handler := hFields.2.2.2.2.2
    budget := by rw [hFields.2.2.2.2.1]
                 exact hTx
    tokenSpan := hSp 6 (by decide) 0 (by simpa using hStr88 6 (by decide))
    sourceSpan := hM3
    mintSpan := hSp 4 (by decide) 82 hStr4
    destSpan := hM5
    authoritySpan := hSp 2 (by decide) 0 (by simpa using hStr88 2 (by decide))
    tokenKey := hKey6
    sourceOwner := hOwn3
    mintOwner := hOwn4
    destOwner := hOwn5
    sourceSize := hMeta.2.2.2.1.2.2.1.trans hL3
    mintSize := hMeta.2.2.2.1.2.2.2.1.trans hL6
    destSize := hMeta.2.2.2.1.2.2.2.2.trans hL7
    sourceWritable := hMeta.2.2.2.2.2.2.2.2.2.1
    destWritable := hMeta.2.2.2.2.2.2.2.2.2.2.1
    mintInitialized := by
      rw [cpi7_readU8_data wire hHi depMems (depNodup hFr) hM 4 (by decide) rfl hInf.2.2.2.2.1
        (by rw [hL6]
            decide) (by decide +kernel)]
      exact (depTab_u8 hFr ⟨6, by decide⟩ (by decide) 45 (by decide +kernel) (by decide +kernel)).trans
        (by decide +kernel)
    mintDecimals := by
      rw [cpi7_readU8_data wire hHi depMems (depNodup hFr) hM 4 (by decide) rfl hInf.2.2.2.2.1
        (by rw [hL6]
            decide) (by decide +kernel)]
      exact (depTab_u8 hFr ⟨6, by decide⟩ (by decide) 44 (by decide +kernel) (by decide +kernel)).trans
        (by decide +kernel)
    sourceInitialized := by
      rw [cpi7_readU8_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
        (by rw [hL3]
            decide) (by decide +kernel)]
      exact (depTab_u8 hFr ⟨3, by decide⟩ (by decide) 108 (by decide +kernel) (by decide +kernel)).trans
        (by decide +kernel)
    destInitialized := by
      rw [cpi7_readU8_data wire hHi depMems (depNodup hFr) hM 5 (by decide) rfl hInf.2.2.2.2.2.1
        (by rw [hL7]
            decide) (by decide +kernel)]
      exact (depTab_u8 hFr ⟨7, by decide⟩ (by decide) 108 (by decide +kernel) (by decide +kernel)).trans
        (by decide +kernel)
    sourceMint := by
      rw [hKey4, ← u64_add_0 c3.dataPtr,
          cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
            (by rw [hL3]
                decide) (by decide +kernel)]
      exact (depTab_pub hFr ⟨3, by decide⟩ (by decide) 0 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans (by decide +kernel)
    destMint := by
      rw [hKey4, ← u64_add_0 c5.dataPtr,
          cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 5 (by decide) rfl hInf.2.2.2.2.2.1
            (by rw [hL7]
                decide) (by decide +kernel)]
      exact (depTab_pub hFr ⟨7, by decide⟩ (by decide) 0 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans (by decide +kernel)
    sourceNonNative := by
      rw [cpi7_readU32_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
        (by rw [hL3]
            decide) (by decide +kernel)]
      exact (depTab_u32 hFr ⟨3, by decide⟩ (by decide) 109 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans (by decide +kernel)
    destNonNative := by
      rw [cpi7_readU32_data wire hHi depMems (depNodup hFr) hM 5 (by decide) rfl hInf.2.2.2.2.2.1
        (by rw [hL7]
            decide) (by decide +kernel)]
      exact (depTab_u32 hFr ⟨7, by decide⟩ (by decide) 109 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans (by decide +kernel)
    sourceAuthority := by
      rw [hKey2, cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
        (by rw [hL3]
            decide) (by decide +kernel)]
      exact (depTab_pub hFr ⟨3, by decide⟩ (by decide) 32 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans (by decide +kernel)
    noMatchingDelegate := Or.inl (by
      rw [cpi7_readU32_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
        (by rw [hL3]
            decide) (by decide +kernel),
        show table.readU32 ((depPtr 3).dataPtr + 72) = 0 from
          (depTab_u32 hFr ⟨3, by decide⟩ (by decide) 72 (by decide +kernel) (by decide +kernel)
            (by decide +kernel)).trans (by decide +kernel)]
      decide)
    distinct := by rw [hKey3, hKey5]
                   decide +kernel
    canonical := by
      intro a ha b hb hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl
      all_goals rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | rfl
        | (simp only [hKey3, hKey4, hKey5, hKey2] at hEq
           exact absurd hEq (by decide +kernel))
    balanceDisjoint := by
      unfold spansDisjoint at hD35 ⊢
      rw [h253] at hD35
      omega
    srcDstDisjoint := hD35
    debit := by
      change (1000 : UInt64).toNat ≤ (cs.readU64 (c3.dataPtr + 64)).toNat
      rw [cpi7_readU64_data wire hHi depMems (depNodup hFr) hM 3 (by decide) rfl hInf.2.2.2.1
        (by rw [hL3]
            decide) (by decide +kernel),
        show table.readU64 ((depPtr 3).dataPtr + 64) = 5000 from
          (depTab_u64 hFr ⟨3, by decide⟩ (by decide) 64 (by decide +kernel) (by decide +kernel)
            (by decide +kernel)).trans (by decide +kernel)]
      decide
    credit := by
      change (cs.readU64 (c5.dataPtr + 64)).toNat + (1000 : UInt64).toNat < 2 ^ 64
      rw [cpi7_readU64_data wire hHi depMems (depNodup hFr) hM 5 (by decide) rfl hInf.2.2.2.2.2.1
        (by rw [hL7]
            decide) (by decide +kernel),
        show table.readU64 ((depPtr 7).dataPtr + 64) = 1000 from
          (depTab_u64 hFr ⟨7, by decide⟩ (by decide) 64 (by decide +kernel) (by decide +kernel)
            (by decide +kernel)).trans (by decide +kernel)]
      decide
    baseline := fun _ => by
      rw [hBase.1, Option.getD_some, hBase.2]
      have hSlBound : ∀ sl ∈ cpiBaselineSlotsOf specs,
          memReadU64 cs.mem (sl.1 + 80) ≤ MAX_ACCOUNT_DATA_LEN ∧
          STACK_MEM_HI.toNat ≤ sl.1.toNat ∧ sl.1.toNat + 88 + (memReadU64 cs.mem (sl.1 + 80)).toNat < 2 ^ 64 := by
        intro sl hsl
        unfold cpiBaselineSlotsOf at hsl
        rw [List.mem_filterMap] at hsl
        obtain ⟨⟨spec, k⟩, hZ, hF⟩ := hsl
        have hSpEq : specs[k]? = some spec := List.mem_zipIdx_iff_getElem?.mp hZ
        have hkL : k < specs.length := (List.getElem?_eq_some_iff.mp hSpEq).1
        have hk : k < 7 := by rw [← hSLen]
                              exact hkL
        have hSp : spec = specs[k]'hkL := Option.some.inj ((List.getElem?_eq_getElem hkL).symm.trans hSpEq).symm
        subst hSp
        have hNdK : (specs[k]'hkL).isDup = false := (hMeta.1 ⟨k, hk⟩).2
        simp only [hNdK, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hF
        rw [← hF]
        dsimp only
        have hG := hSlotG k hk
        have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hRd80 : memReadU64 cs.mem (accPtr ACC_MEM_LO specs k + 80) = (specs[k]'hkL).dataLen := by
          rw [memReadU64_eq_readU64 cs]
          exact hG.2.2.2.2
        rw [hRd80]
        exact ⟨hG.2.2.2.1, Nat.le_trans hLim hG.1, hG.2.1⟩
      exact ⟨cpiDirectDiffValid_refl cs.mem cs.callerProgramId _ (fun sl hsl => by
        have hLe := UInt64.le_iff_toNat_le.mp (hSlBound sl hsl).1
        have hMx : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
        have hInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        omega),
        fun sl hsl => (hSlBound sl hsl).2⟩
    directMode := by rw [hLinkedNil]
                     simp
    callerSlots := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hMeta.2.2.2.2.2.2.2.2.2.2.2 ⟨3, by decide⟩
      · exact hMeta.2.2.2.2.2.2.2.2.2.2.2 ⟨4, by decide⟩
      · exact hMeta.2.2.2.2.2.2.2.2.2.2.2 ⟨5, by decide⟩
      · exact hMeta.2.2.2.2.2.2.2.2.2.2.2 ⟨2, by decide⟩
  }, fun x hx hD => by
    unfold inSpan at hx
    unfold spansDisjoint at hD03 hD05
    rw [h224, h253] at hD03 hD05
    have hDS : Dex.size.toNat = 136 := rfl
    rcases hD with hS | hV
    · unfold inSpan at hS
      omega
    · unfold inSpan at hV
      omega⟩

end Percolator.Verify.TypedVaultQueueNiDepTransfer

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepTransfer."
