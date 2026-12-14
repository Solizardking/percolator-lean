import Percolator.Verify.TypedRewardOpenWitnessHdr

/-!
Assembles `CoreClaimRewardHyps` on a marshaled 7-account callee state and discharges compiled
`Percolator.Core.dispatch` Op 21 (`handleClaimReward`) with exact accounting and header preservation.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessDispatch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessCore
open Percolator.Verify.TypedRewardOpenWitnessMarshal
open Percolator.Verify.TypedRewardOpenWitnessLift
open Percolator.Verify.TypedRewardOpenWitnessMeta
open Percolator.Verify.TypedRewardOpenWitnessBase
open Percolator.Verify.TypedRewardOpenWitnessHdr

private theorem stride_of_dl {s u : SvmState} {call : CpiCallArgs} {specs : List SerializedAccSpec}
    {k : Nat} (hk7 : k < 7) {v : AccountView} {pI : Ptr} {sz : UInt64}
    (hLenI : (call.inv u).infos.length = 7) (hSLen : specs.length = 7)
    (hStr : 88 + ((call.inv u).infos[k]'(hLenI.symm ▸ hk7)).dataLen.toNat ≤
      (specs[k]'(hSLen.symm ▸ hk7)).stride.toNat)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pI v))
    (hDl : s.readU64 (v + ABI.accDataLenOffset) = sz) :
    88 + sz.toNat ≤ (specs[k]'(hSLen.symm ▸ hk7)).stride.toNat := by
  have hE := Option.some.inj ((List.getElem?_eq_getElem (hLenI.symm ▸ hk7)).symm.trans hIk)
  rw [hE] at hStr
  exact hDl ▸ hStr

/-- Constructive compiled `Core.dispatch` Op 21 execution on a marshaled 7-account callee state. -/
theorem claim_core_dispatch {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView} {amount : UInt64}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : ClaimCallerPre s prog dex mkt auth mint vault dest tok amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated) (hIx9 : ix.len = 9)
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.claimReward] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s prog) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 : AccountView := accPtr ACC_MEM_LO specs 0
    let c1 : AccountView := accPtr ACC_MEM_LO specs 1
    let c4 : AccountView := accPtr ACC_MEM_LO specs 4
    let c5 : AccountView := accPtr ACC_MEM_LO specs 5
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cs'.readU64 (c1.dataPtr + MktOff.rewardAccrued) =
        s.readU64 (mkt.dataPtr + MktOff.rewardAccrued) - amount ∧
      cs'.readU64 (c0.dataPtr + DexOff.totalRewards) =
        s.readU64 (dex.dataPtr + DexOff.totalRewards) - amount ∧
      cs'.readU64 (c0.dataPtr + DexOff.vaultBalance) =
        s.readU64 (dex.dataPtr + DexOff.vaultBalance) - amount ∧
      splBalance cs' c4 = splBalance s vault - amount ∧
      splBalance cs' c5 = splBalance s dest + amount ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let sl := accPtr ACC_MEM_LO specs k
        cs'.readU64 (sl + ABI.accLamportsOffset) = cs.readU64 (sl + ABI.accLamportsOffset) ∧
        cs'.readU64 (sl + ABI.accDataLenOffset) = cs.readU64 (sl + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  intro specs c0 c1 c4 c5
  have wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨hRes, hLenI, _, -, hInfos⟩ := claim_resolve wire hi wins P.nodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, hW4, hW5, hSg2, hCW4, hCW5, hCA⟩ :=
    claim_slot_meta wire hi wins P.nodup hPriv hM
  obtain ⟨hSpan, hDj, hStr⟩ := claim_slot_disj wire hi wins P.nodup hM
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) vault) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) dest) := by
    rw [hInfos]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hS0 : 224 ≤ (specs[0]'(hSLen.symm ▸ (by decide))).stride.toNat :=
    stride_of_dl (by decide) hLenI hSLen (hStr 0 (by decide)) hIAll.1 P.dexLen
  have hS1 : 552 ≤ (specs[1]'(hSLen.symm ▸ (by decide))).stride.toNat :=
    stride_of_dl (by decide) hLenI hSLen (hStr 1 (by decide)) hIAll.2.1 P.mktLen
  have hS3 : 170 ≤ (specs[3]'(hSLen.symm ▸ (by decide))).stride.toNat :=
    stride_of_dl (by decide) hLenI hSLen (hStr 3 (by decide)) hIAll.2.2.1 P.mintSz
  have hS4 : 253 ≤ (specs[4]'(hSLen.symm ▸ (by decide))).stride.toNat :=
    stride_of_dl (by decide) hLenI hSLen (hStr 4 (by decide)) hIAll.2.2.2.1 P.vaultSz
  have hS5 : 253 ≤ (specs[5]'(hSLen.symm ▸ (by decide))).stride.toNat :=
    stride_of_dl (by decide) hLenI hSLen (hStr 5 (by decide)) hIAll.2.2.2.2 P.destSz
  have hStr88 : ∀ k (hk : k < 7), 88 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat := fun k hk => by
    have h1 := hStr k hk
    dsimp only [specs] at h1 ⊢
    omega
  have hS6 := hStr88 6 (by decide)
  dsimp only [specs] at hS0 hS1 hS3 hS4 hS5 hS6
  have hLkNil : cs.linkedCalleeProgs = [] := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
    split at hM
    · cases hM
      rfl
    · cases hM
  have hNds := P.nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true] at hNds
  have hDl9 : (call.inv u).dataLen = 9 := wire.dataLen.trans hIx9
  obtain ⟨hPix, hUnp, -⟩ := valid7_parse_and_unpack (hDl9 ▸ hv) hSLen fun k => (hND k).2
  obtain ⟨hOp, hAmt⟩ := claim_ix_read wire hIx9 hBytes hM
  have hPid : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s prog :=
    hDl9 ▸ marshalCpiCalleeState_progId hM
  have hL0 := P.dexLen ▸ (P.lens dex (by simp)).1
  have hL1 := P.mktLen ▸ (P.lens mkt (by simp)).1
  have hL3 := P.mintSz ▸ (P.lens mint (by simp)).1
  have hL4 := P.vaultSz ▸ (P.lens vault (by simp)).1
  have hL5 := P.destSz ▸ (P.lens dest (by simp)).1
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hMsz : MktOff.size.toNat = 464 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h82 : (82 : UInt64).toNat = 82 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have d64 : ∀ (o : UInt64), o.toNat + 8 ≤ 136 →
      cs.readU64 (c0.dataPtr + o) = s.readU64 (dex.dataPtr + o) := fun o ho =>
    claim_data_u64 wire hi P.mems P.nodup hM 0 (by decide) rfl hIAll.1 (P.dexLen ▸ ho) (by omega)
  have m64 : ∀ (o : UInt64), o.toNat + 8 ≤ 464 →
      cs.readU64 (c1.dataPtr + o) = s.readU64 (mkt.dataPtr + o) := fun o ho =>
    claim_data_u64 wire hi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1 (P.mktLen ▸ ho) (by omega)
  have dpk : ∀ (o : UInt64), o.toNat + 32 ≤ 136 →
      readPubkey cs (c0.dataPtr + o) = readPubkey s (dex.dataPtr + o) := fun o ho =>
    claim_data_pk wire hi P.mems P.nodup hM 0 (by decide) rfl hIAll.1 (P.dexLen ▸ ho) (by omega)
  have mpk : ∀ (o : UInt64), o.toNat + 32 ≤ 464 →
      readPubkey cs (c1.dataPtr + o) = readPubkey s (mkt.dataPtr + o) := fun o ho =>
    claim_data_pk wire hi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1 (P.mktLen ▸ ho) (by omega)
  have db : ∀ (o : UInt64), o.toNat < 136 → cs.mem (c0.dataPtr + o) = s.mem (dex.dataPtr + o) :=
    fun o ho => claim_data_byte wire hi P.mems P.nodup hM 0 (by decide) rfl hIAll.1 (P.dexLen ▸ ho) (by omega)
  have mb : ∀ (o : UInt64), o.toNat < 82 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + o) = s.mem (mint.dataPtr + o) :=
    fun o ho => claim_data_byte wire hi P.mems P.nodup hM 3 (by decide) rfl hIAll.2.2.1 (P.mintSz ▸ ho) (by omega)
  have v64 : cs.readU64 (c4.dataPtr + 64) = s.readU64 (vault.dataPtr + 64) :=
    claim_data_u64 wire hi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.1 (P.vaultSz ▸ (by decide)) (by omega)
  have dt64 : cs.readU64 (c5.dataPtr + 64) = s.readU64 (dest.dataPtr + 64) :=
    claim_data_u64 wire hi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2 (P.destSz ▸ (by decide)) (by omega)
  have vpk : ∀ (o : UInt64), o.toNat + 32 ≤ 165 →
      readPubkey cs (c4.dataPtr + o) = readPubkey s (vault.dataPtr + o) := fun o ho =>
    claim_data_pk wire hi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.1 (P.vaultSz ▸ ho) (by omega)
  have vu32 : ∀ (o : UInt64), o.toNat + 4 ≤ 165 →
      cs.readU32 (c4.dataPtr + o) = s.readU32 (vault.dataPtr + o) := fun o ho =>
    claim_data_u32 wire hi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.1 (P.vaultSz ▸ ho) (by omega)
  have hSpl : CoreSplFacts cs c0 (accPtr ACC_MEM_LO specs 6) c4 (accPtr ACC_MEM_LO specs 3) c5 amount :=
    { handler := hFields.2.2.2.2.2
      budget := hFields.2.2.2.2.1.symm ▸ hInvTx.symm ▸ P.txAlloc
      directMode := by
        rw [hLkNil]
        decide
      callerLen := by
        rw [hFields.2.2.2.1]
        rfl
      dexSpan := hSpan 0 (by decide) 224 (by omega)
      tokSpan := hSpan 6 (by decide) 88 (by omega)
      vaultSpan := hSpan 4 (by decide) 253 (by omega)
      mintSpan := hSpan 3 (by decide) 170 (by omega)
      destSpan := hSpan 5 (by decide) 253 (by omega)
      disjDV := hDj 0 4 (by decide) (by decide) (by decide) 224 253 (by omega) (by omega)
      disjDM := hDj 0 3 (by decide) (by decide) (by decide) 224 170 (by omega) (by omega)
      disjDD := hDj 0 5 (by decide) (by decide) (by decide) 224 253 (by omega) (by omega)
      disjDT := hDj 0 6 (by decide) (by decide) (by decide) 224 88 (by omega) (by omega)
      disjVD := hDj 4 5 (by decide) (by decide) (by decide) 253 253 (by omega) (by omega)
      disjVM := hDj 4 3 (by decide) (by decide) (by decide) 253 170 (by omega) (by omega)
      disjDMt := hDj 5 3 (by decide) (by decide) (by decide) 253 170 (by omega) (by omega)
      disjBal := by
        have hVD := hDj 4 5 (by decide) (by decide) (by decide) 253 253 (by omega) (by omega)
        have hSp4 := (hSpan 4 (by decide) 253 (by omega)).2
        have hSp5 := (hSpan 5 (by decide) 253 (by omega)).2
        have h4 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4) (off := 64) (by omega)
        have h5 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) (off := 64) (by omega)
        dsimp only [c4, c5, specs]
        unfold spansDisjoint at hVD ⊢
        have : (8 : UInt64).toNat = 8 := rfl
        rcases hVD with d | d
        · exact .inl (by omega)
        · exact .inr (by omega)
      tokNonDup := (hND ⟨6, by decide⟩).1
      mintNonDup := (hND ⟨3, by decide⟩).1
      vaultNonDup := (hND ⟨4, by decide⟩).1
      tokKey := hKeys.2.2.2.2.2.2.trans P.tokKey
      dexMint := (hKeys.2.2.2.1.trans P.dexMint).trans (dpk DexOff.quoteMint (by decide)).symm
      dexVault := (hKeys.2.2.2.2.1.trans P.dexVault).trans (dpk DexOff.vaultPda (by decide)).symm
      destNeVault := fun hE => hNds.2.2.2.2.1.1 ((hKeys.2.2.2.2.1.symm.trans hE.symm).trans hKeys.2.2.2.2.2.1)
      mintNeDest := fun hE => hNds.2.2.2.1.2.1 ((hKeys.2.2.2.1.symm.trans hE).trans hKeys.2.2.2.2.2.1)
      vaultNeMint := fun hE => hNds.2.2.2.1.1 ((hKeys.2.2.2.1.symm.trans hE.symm).trans hKeys.2.2.2.2.1)
      vaultOwn := hOwns.2.2.2.1.trans P.vaultOwn
      mintOwn := hOwns.2.2.1.trans P.mintOwn
      destOwn := hOwns.2.2.2.2.trans P.destOwn
      vaultSz := hLens.2.2.2.1.trans P.vaultSz
      mintSz := hLens.2.2.1.trans P.mintSz
      destSz := hLens.2.2.2.2.trans P.destSz
      vaultWritable := hCW4
      destWritable := hCW5
      mintInit := (mb 45 (by decide)).trans P.mintInit
      mintDec := ((mb 44 (by decide)).trans P.mintDec).trans (db DexOff.decimals (by decide)).symm
      vaultInit := (claim_data_byte wire hi P.mems P.nodup hM 4 (by decide) rfl hIAll.2.2.2.1
        (P.vaultSz ▸ (by decide)) (by
          have : (108 : UInt64).toNat = 108 := rfl
          omega)).trans P.vaultInit
      destInit := (claim_data_byte wire hi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2
        (P.destSz ▸ (by decide)) (by
          have : (108 : UInt64).toNat = 108 := rfl
          omega)).trans P.destInit
      vaultMint := by
        have h1 := vpk 0 (by decide)
        rw [u64_add_0, u64_add_0] at h1
        exact (h1.trans P.vaultMint).trans hKeys.2.2.2.1.symm
      destMint := by
        have h1 := claim_data_pk wire hi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2 (off := 0)
          (P.destSz ▸ (by decide)) (by omega)
        rw [u64_add_0, u64_add_0] at h1
        exact (h1.trans P.destMint).trans hKeys.2.2.2.1.symm
      vaultNN := (vu32 109 (by decide)).trans P.vaultNN
      destNN := (claim_data_u32 wire hi P.mems P.nodup hM 5 (by decide) rfl hIAll.2.2.2.2
        (P.destSz ▸ (by decide)) (by
          have : (109 : UInt64).toNat = 109 := rfl
          omega)).trans P.destNN
      vaultAuth := ((vpk 32 (by decide)).trans P.vaultAuth).trans hKeys.2.2.2.2.1.symm
      noDel := by
        rw [vu32 72 (by decide), vpk 76 (by decide), hKeys.2.2.2.2.1]
        exact P.noDel
      debit := by
        change amount.toNat ≤ (cs.readU64 (c4.dataPtr + 64)).toNat
        rw [v64]
        exact P.debit
      credit := by
        change (cs.readU64 (c5.dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
        rw [dt64]
        exact P.credit
      slots := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hCA ⟨4, by decide⟩
        · exact hCA ⟨3, by decide⟩
        · exact hCA ⟨5, by decide⟩
      pda := by
        rw [hFields.2.2.2.1, hKeys.1, hKeys.2.2.2.2.1, db DexOff.vaultBump (by decide)]
        exact P.dexVaultPda
      offCurve := hKeys.2.2.2.2.1.symm ▸ P.dexVaultOffCurve }
  have hHyps : CoreClaimRewardHyps cs ACC_MEM_LO c0 c1 (accPtr ACC_MEM_LO specs 2)
      (accPtr ACC_MEM_LO specs 3) c4 c5 (accPtr ACC_MEM_LO specs 6)
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9) amount :=
    { spl := hSpl, unpack := hUnp
      mktSpan := hSpan 1 (by decide) 552 (by
        have : (552 : UInt64).toNat = 552 := rfl
        omega)
      disjDM := hDj 0 1 (by decide) (by decide) (by decide) 224 (88 + MktOff.size) (by omega) (by omega)
      disjMV := hDj 1 4 (by decide) (by decide) (by decide) (88 + MktOff.size) 253 (by omega) (by omega)
      disjMM := hDj 1 3 (by decide) (by decide) (by decide) (88 + MktOff.size) 170 (by omega) (by omega)
      disjMD := hDj 1 5 (by decide) (by decide) (by decide) (88 + MktOff.size) 253 (by omega) (by omega)
      disjMT := hDj 1 6 (by decide) (by decide) (by decide) (88 + MktOff.size) 88 (by omega) (by omega)
      ixLen := UInt64.le_refl 9, amtLoad := hAmt, amtPos := P.amtPos, authSig := hSg2
      dexWr := hW0, mktWr := hW1, vaultWr := hW4, destWr := hW5
      dexOwn := hOwns.1.trans (P.dexOwn.trans hPid.symm), dexLen := hLens.1.trans P.dexLen
      dexMagic := (claim_data_u32 wire hi P.mems P.nodup hM 0 (by decide) rfl hIAll.1
        (P.dexLen ▸ (by decide)) (by
          have : DexOff.magic.toNat = 0 := rfl
          omega)).trans P.dexMagic
      mktOwn := hOwns.2.1.trans (P.mktOwn.trans hPid.symm), mktLen := hLens.2.1.trans P.mktLen
      mktMagic := (claim_data_u32 wire hi P.mems P.nodup hM 1 (by decide) rfl hIAll.2.1
        (P.mktLen ▸ (by decide)) (by
          have : MktOff.magic.toNat = 0 := rfl
          omega)).trans P.mktMagic
      mktDex := (hKeys.1.trans P.mktDex).trans (mpk MktOff.dex (by decide)).symm
      authNZ := (mpk MktOff.rewardRecipient (by decide)).symm ▸ P.authNZ
      authEq := (hKeys.2.2.1.trans P.authEq).trans (mpk MktOff.rewardRecipient (by decide)).symm
      rewGe := (m64 MktOff.rewardAccrued (by decide)).symm ▸ P.rewGe
      totGe := (d64 DexOff.totalRewards (by decide)).symm ▸ P.totGe
      vBalGe := (d64 DexOff.vaultBalance (by decide)).symm ▸ P.vBalGe
      room := ⟨hFields.2.2.1.symm ▸ (by decide : 449 ≤ STACK_MEM_HI.toNat),
        hFields.2.2.1.symm ▸ Nat.le_refl _⟩
      baseOk := claim_baseline_ok wire hi wins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen }
  obtain ⟨cs', hRun, hM', hT', hV', hSpV, hSpD, hFr, hBs⟩ :=
    core_dispatch_claimReward_exists hPix hOp hHyps
  exact ⟨cs', hRun, hM'.trans (congrArg (· - amount) (m64 MktOff.rewardAccrued (by decide))),
    hT'.trans (congrArg (· - amount) (d64 DexOff.totalRewards (by decide))),
    hV'.trans (congrArg (· - amount) (d64 DexOff.vaultBalance (by decide))),
    hSpV.trans (congrArg (· - amount) v64), hSpD.trans (congrArg (· + amount) dt64), hBs,
    claim_hdr_keep hSLen hStr88 hSpan hDj hS0 hS1 hS4 hS5 hFr⟩

end Percolator.Verify.TypedRewardOpenWitnessDispatch

#print axioms Percolator.Verify.TypedRewardOpenWitnessDispatch.claim_core_dispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessDispatch."
