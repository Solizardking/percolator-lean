import Percolator.Verify.TypedGovFreshLockPrefix

/-!
# Constructive Fresh `LockVoteCoins` Prefix (`magic = 0 → GOV_ESCROW_MAGIC`)

Proves constructive execution of `GovernanceModule.lockPrefix` on a fresh escrow (`magic = 0`)
for any valid 7-slot bundle, producing `LockMidMeta`, memory frame, and initialized `VoteEscrow`.
-/

namespace Percolator.Verify.TypedGovFreshLockRun

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.AbstractGovUnlockMidReads Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedGovFreshLockPrefix

private abbrev i0 : Fin 7 := ⟨0, by decide⟩
private abbrev i1 : Fin 7 := ⟨1, by decide⟩
private abbrev i2 : Fin 7 := ⟨2, by decide⟩
private abbrev i3 : Fin 7 := ⟨3, by decide⟩
private abbrev i4 : Fin 7 := ⟨4, by decide⟩
private abbrev i5 : Fin 7 := ⟨5, by decide⟩
private abbrev i6 : Fin 7 := ⟨6, by decide⟩

/-- Additional source-account preconditions on `ownerTokKey` for voter-signed SPL `TransferChecked`. -/
structure GovLockSourceLive (cfg : GovRealmCfg) (ownerKey ownerTokKey : Pubkey) (c : Chain) : Prop where
  destLive : GovDestTokenLive cfg ownerTokKey c
  ownerAuth : byteArrayReadPubkey (c.acctOrEmpty ownerTokKey).data 32 = ownerKey
  noDelegate : byteArrayReadU32 (c.acctOrEmpty ownerTokKey).data 72 = 0

private theorem bundle_sPre_meta {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    b.sPre.stackSp = STACK_MEM_HI ∧ b.sPre.cpiHandler = defaultCpiHandler ∧
    b.sPre.txDataAllocated = 0 ∧ b.sPre.cpiBaselineMem = none ∧ b.sPre.linkedCalleeProgs = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem lockPrefix_step_core {s sPda s1 s2 s3 s4 mid : SvmState}
    {input n : UInt64} {r0 r1 r2 r3 r4 r5 r6 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64} {dec : UInt8} {held0 : UInt64} {bR bO : Bool} {buf : Ptr}
    (hParse : LeanSVM.Input.parseIxOnly input s = .ok (n, r0, ix, progId) s)
    (hN : (n >= 7 && ix.len >= 9) = true)
    (h01 : AccountView.nextCursor r0 s = .ok r1 s) (h12 : AccountView.nextCursor r1 s = .ok r2 s)
    (h23 : AccountView.nextCursor r2 s = .ok r3 s) (h34 : AccountView.nextCursor r3 s = .ok r4 s)
    (h45 : AccountView.nextCursor r4 s = .ok r5 s) (h56 : AccountView.nextCursor r5 s = .ok r6 s)
    (hChk0 : checkRec r0 progId GovRealm.size GOV_REALM_MAGIC s = .ok () s)
    (hChk1 : checkSized r1 progId VoteEscrow.size s = .ok () s)
    (hNd2 : AccountView.requireNonDup r2 GErr.aliased s = .ok () s)
    (hNd3 : AccountView.requireNonDup r3 GErr.aliased s = .ok () s)
    (hNd6 : AccountView.requireNonDup r6 GErr.aliased s = .ok () s)
    (hSig2 : AccountView.isSigner r2 s = .ok true s)
    (hTok : checkTokenProg r6 s = .ok () s) (hMint : checkSplMint r4 r6 s = .ok () s)
    (hReqM : GovRealm.require_mint (AccountView.dataPtr r0) (AccountView.keyPtr r4) GErr.mintMismatch s = .ok () s)
    (hReqV : GovRealm.require_escrowVault (AccountView.dataPtr r0) (AccountView.keyPtr r5)
      GErr.vaultMismatch s = .ok () s)
    (hAmt : loadU64 ix.ptr 1 s = .ok amount s) (hPos : decide (amount > 0) = true)
    (hDec : loadU8 (AccountView.dataPtr r4) 44 s = .ok dec s)
    (hMag : VoteEscrow.get_magic (AccountView.dataPtr r1) s = .ok 0 s)
    (hHeld : VoteEscrow.get_amount (AccountView.dataPtr r1) s = .ok held0 s)
    (hEqR : VoteEscrow.eq_realm (AccountView.dataPtr r1) (AccountView.keyPtr r0) s = .ok bR s)
    (hEqO : VoteEscrow.eq_owner (AccountView.dataPtr r1) (AccountView.keyPtr r2) s = .ok bO s)
    (hSig1 : AccountView.isSigner r1 s = .ok true s) (hAdd : checkedAdd64 0 amount s = .ok amount s)
    (hPda : derivePda TAG_GOV_ESCROW (AccountView.keyPtr r0) (AccountView.keyPtr r0) 0 progId s = .ok buf sPda)
    (hChkV : checkSplAccount r5 r6 (AccountView.keyPtr r4) (buf + 72) sPda = .ok () sPda)
    (hW1 : VoteEscrow.set_magic (AccountView.dataPtr r1) GOV_ESCROW_MAGIC sPda = .ok () s1)
    (hW2 : VoteEscrow.copy_realm (AccountView.dataPtr r1) (AccountView.keyPtr r0) s1 = .ok () s2)
    (hW3 : VoteEscrow.copy_owner (AccountView.dataPtr r1) (AccountView.keyPtr r2) s2 = .ok () s3)
    (hW4 : VoteEscrow.set_unlockSlot (AccountView.dataPtr r1) 0 s3 = .ok () s4)
    (hSetA : VoteEscrow.set_amount (AccountView.dataPtr r1) amount s4 = .ok () mid) :
    lockPrefix input s = .ok (r6, r3, r4, r5, r2, amount, dec) mid := by
  unfold lockPrefix
  apply bind_step hParse
  apply req_step hN
  apply bind_step h01
  apply bind_step h12
  apply bind_step h23
  apply bind_step h34
  apply bind_step h45
  apply bind_step h56
  apply bind_step hChk0
  apply bind_step hChk1
  apply bind_step hNd2
  apply bind_step hNd3
  apply bind_step hNd6
  apply bind_step hSig2
  apply req_step rfl
  apply bind_step hTok
  apply bind_step hMint
  apply bind_step hReqM
  apply bind_step hReqV
  apply bind_step hAmt
  apply req_step hPos
  apply bind_step hDec
  apply bind_step hMag
  apply bind_step hHeld
  apply bind_step hEqR
  apply bind_step hEqO
  apply req_step rfl
  simp only [beq_self_eq_true, ↓reduceIte]
  apply bind_step hSig1
  apply req_step rfl
  apply req_step (by simp)
  apply req_step (by simp)
  apply bind_step hAdd
  apply bind_step hPda
  apply bind_step hChkV
  apply bind_step hW1
  apply bind_step hW2
  apply bind_step hW3
  apply bind_step hW4
  apply bind_step hSetA
  rfl

/-- Constructive fresh `lockPrefix` (`magic = 0 → GOV_ESCROW_MAGIC`) on any valid 7-slot bundle. -/
theorem freshLockPrefix_of_bundle {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {amount : UInt64}
    (b : TxSlotBundle c metas sg ix cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hIxLen : ix.size = 9) (hIxAmt : byteArrayReadU64 ix 1 = amount)
    (hk0 : b.key i0 = cfg.realmKey) (hk1 : b.key i1 = escrowKey) (hk2 : b.key i2 = ownerKey)
    (_hk3 : b.key i3 = ownerTokKey) (hk4 : b.key i4 = cfg.mintKey) (hk5 : b.key i5 = cfg.vaultKey)
    (hk6 : b.key i6 = splTokenProgId)
    (hSig2 : ownerKey ∈ sg) (hSig1 : escrowKey ∈ sg)
    (hWrt1 : metaIsWritable metas escrowKey = true)
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c)
    (hEOwn : (c.acctOrEmpty escrowKey).owner = cfg.govProg)
    (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hEFresh : (escrowRecord c escrowKey).magic = 0)
    (hPos : 0 < amount.toNat) :
    ∃ mid,
      lockPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 6, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2, amount, cfg.decimals) mid ∧
      LockMidMeta b.sPre mid ∧
      MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + 0) VoteEscrow.size) ∧
      VoteEscrow.read mid (b.dataPtr 1) =
        { magic := GOV_ESCROW_MAGIC, realm := cfg.realmKey, owner := ownerKey,
          amount := amount, unlockSlot := 0 } := by
  have hNext := (nextCursor_chain_ok b).1
  have hAcct0 : b.acct i0 = c.acctOrEmpty cfg.realmKey := congrArg c.acctOrEmpty hk0
  have hAcct1 : b.acct i1 = c.acctOrEmpty escrowKey := congrArg c.acctOrEmpty hk1
  have hAcct4 : b.acct i4 = c.acctOrEmpty cfg.mintKey := congrArg c.acctOrEmpty hk4
  have hAcct5 : b.acct i5 = c.acctOrEmpty cfg.vaultKey := congrArg c.acctOrEmpty hk5
  have hSz0 : (b.acct i0).data.size = GovRealm.size.toNat := hAcct0.symm ▸ hR.realmSize
  have hSz1 : (b.acct i1).data.size = VoteEscrow.size.toNat := hAcct1.symm ▸ hESz
  have hSz4 : (b.acct i4).data.size = 82 := hAcct4.symm ▸ hR.mintSize
  have hSz5 : (b.acct i5).data.size = 165 := hAcct5.symm ▸ hR.vaultSize
  have hChk0 := checkRec_bundle b (i := i0) (nd i0) (hAcct0.symm ▸ hR.realmOwner) hSz0 (by decide)
    (hAcct0.symm ▸ hR.realmMagic)
  have hChk1 := checkSized_bundle b (i := i1) (nd i1) (hk1.symm ▸ hWrt1) (hAcct1.symm ▸ hEOwn) hSz1
  have hTok := checkTokenProg_bundle b (i := i6) (nd i6) hk6
  have hMint := checkSplMint_bundle b (mIdx := i4) (tIdx := i6) (nd i4) (nd i6)
    (hk6.symm ▸ hAcct4.symm ▸ hR.mintOwner) hSz4
    (hAcct4.symm ▸ hR.mintInit) (hAcct4.symm ▸ hR.mintNoFreeze)
  have hReqMint : GovRealm.require_mint (b.dataPtr 0) (AccountView.keyPtr (b.slotPtr 4))
      GErr.mintMismatch b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((bundle_readDataPubkey b (nd i0) (off := GovRealm.mintOff.toNat) (by
      rw [hSz0]
      decide)).trans (hAcct0.symm ▸ hR.realmMint)).trans ((slotHeader b (nd i4)).key.trans hk4).symm)
  have hReqVault : GovRealm.require_escrowVault (b.dataPtr 0) (AccountView.keyPtr (b.slotPtr 5))
      GErr.vaultMismatch b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((bundle_readDataPubkey b (nd i0) (off := GovRealm.escrowVaultOff.toNat) (by
      rw [hSz0]
      decide)).trans (hAcct0.symm ▸ hR.realmVault)).trans ((slotHeader b (nd i5)).key.trans hk5).symm)
  have hAmt : b.sPre.readU64 ((ixSlice b).ptr + 1) = amount := by
    have h1N : (1 : UInt64).toNat = 1 := rfl
    exact (readIxWord b (off := 1) (by omega)).trans hIxAmt
  have hDec : b.sPre.readU8 (b.dataPtr 4 + 44) = cfg.decimals :=
    (bundle_readDataU8 b (nd i4) (off := 44) (by omega)).trans (hAcct4.symm ▸ hR.mintDecimals)
  have hMagic : b.sPre.readU32 (b.dataPtr 1 + VoteEscrow.magicOff) = 0 := by
    have hR0 : byteArrayReadU32 (c.acctOrEmpty escrowKey).data 0 = 0 := by
      simpa [escrowRecord, VoteEscrow.readBytes, VoteEscrow.magicOff] using hEFresh
    exact (bundle_readDataU32 b (nd i1) (off := 0) (by
      rw [hSz1]
      decide)).trans (hAcct1.symm ▸ hR0)
  have hSig2Ok : AccountView.isSigner (b.slotPtr 2) b.sPre = .ok true b.sPre := by
    have hs := (slotHeader b (nd i2)).isSigner
    rw [hk2, List.contains_iff_mem.mpr hSig2] at hs
    exact hs
  have hSig1Ok : AccountView.isSigner (b.slotPtr 1) b.sPre = .ok true b.sPre := by
    have hs := (slotHeader b (nd i1)).isSigner
    rw [hk1, List.contains_iff_mem.mpr hSig1] at hs
    exact hs
  have hAdd0 : checkedAdd64 0 amount b.sPre = .ok amount b.sPre := by
    have h0N : (0 : UInt64).toNat = 0 := rfl
    have h := checkedAdd64_ok (a := (0 : UInt64)) (b := amount) (s := b.sPre) (by
      have := amount.toNat_lt
      omega)
    rw [UInt64.zero_add] at h
    exact h
  have hK0B := keyPtr_bounds b (i := 0) (nd 0)
  have hK2B := keyPtr_bounds b (i := 2) (nd 2)
  have hK0Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat := hK0B.1
  have hK0Hi : (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := hK0B.2
  have hK2Lo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 2)).toNat := hK2B.1
  have hK2Hi : (AccountView.keyPtr (b.slotPtr 2)).toNat + 32 < 2 ^ 64 := hK2B.2
  have hPIdB := progIdPtr_bounds b
  have hK0Pk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey :=
    (slotHeader b (i := 0) (nd 0)).key.trans hk0
  have hK2Pk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = ownerKey :=
    (slotHeader b (i := 2) (nd 2)).key.trans hk2
  have hPIdPk : readPubkey b.sPre b.progIdPtr = cfg.govProg :=
    serializeTx_progId_eq c metas sg ix cfg.govProg b.hB
  have hPdaEq : tryFindPda (u32ToLeBytes TAG_GOV_ESCROW ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) (0 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes cfg.escAuthKey, cfg.bump) := by
    rw [show (0 : UInt64).toNat = 0 from rfl,
      show memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 0 = [] from rfl,
      List.append_nil, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hK0Pk, hPIdPk]
    exact hWf.canonicalPda
  obtain ⟨hSpPre, hCpiPre, hAllocPre, hBasePre, hLinkPre⟩ := bundle_sPre_meta b
  obtain ⟨sPda, hPdaExec, hPdaOut, hPdaSp, -, hPdaCpi, hPdaAlloc, hPdaCaller, hPdaPriv, hPdaBase, hPdaLink, hPdaFr⟩ :=
    derivePda_ok (s := b.sPre) (tag := TAG_GOV_ESCROW)
      (k1 := AccountView.keyPtr (b.slotPtr 0)) (k2 := AccountView.keyPtr (b.slotPtr 0))
      (k2Len := 0) (progId := b.progIdPtr) (expected := cfg.escAuthKey) (bump := cfg.bump)
      (hSpPre ▸ (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide))
      (hSpPre ▸ Nat.le_refl _)
      (hSpPre ▸ (show STACK_MEM_HI.toNat % 8 = 0 from by decide))
      hK0B.1 hK0B.2 (Or.inl rfl) (by
        have h0N : (0 : UInt64).toNat = 0 := rfl
        omega) (by decide) hPIdB.1 hPIdB.2 hPdaEq
  have hChkV : checkSplAccount (b.slotPtr 5) (b.slotPtr 6) (AccountView.keyPtr (b.slotPtr 4))
      (b.sPre.stackSp - 104 + 72) sPda = .ok () sPda :=
    checkSplAccount_on_pda b (vIdx := i5) (tIdx := i6) (mIdx := i4) (nd i5) (nd i6) (nd i4)
      hPdaFr (by
        rw [hk6, hAcct5]
        exact hR.vaultOwner) hSz5
      (by
        rw [hk4, hAcct5]
        exact hR.vaultMint) (hAcct5.symm ▸ hR.vaultInit)
      (hAcct5.symm ▸ hR.vaultAuth) (hAcct5.symm ▸ hR.vaultNoDelegate)
      (hAcct5.symm ▸ hR.vaultNoClose) hPdaOut
  have hSp1 : SpanValid (b.dataPtr 1) VoteEscrow.size := dataPtr_spanValid b (nd i1) (by omega)
  have hDisj10 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.keyPtr (b.slotPtr 0)) 32 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_subspan (b := b) (i := i0) (off := ABI.accKeyOffset) (w := 32) (nd i0)
        (Nat.le_trans (m := 88) (by decide) (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))))
      (by decide) (nd i1) (nd i0)
  have hDisj12 : spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.keyPtr (b.slotPtr 2)) 32 :=
    slots_disjoint (slot_data_span (b := b) (i := i1) (nd i1) (w := VoteEscrow.size) (by omega))
      (slot_subspan (b := b) (i := i2) (off := ABI.accKeyOffset) (w := 32) (nd i2)
        (Nat.le_trans (m := 88) (by decide) (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))))
      (by decide) (nd i1) (nd i2)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hk0Pda : readPubkey sPda (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey :=
    (readPubkey_eq_of_mem_agree (by omega) fun x hx => hPdaFr x fun hBad => hBad.elim
      (fun hLt => by
        unfold inSpanNat at hx
        omega) False.elim).trans hK0Pk
  have hk2Pda : readPubkey sPda (AccountView.keyPtr (b.slotPtr 2)) = ownerKey :=
    (readPubkey_eq_of_mem_agree (by omega) fun x hx => hPdaFr x fun hBad => hBad.elim
      (fun hLt => by
        unfold inSpanNat at hx
        omega) False.elim).trans hK2Pk
  obtain ⟨s1, s2, s3, s4, mid, hW1, hW2, hW3, hW4, hSetAmt,
      hMSp, hMCpi, hMAlloc, hMCaller, hMPriv, hMBase, hMLink, hMFr, hMEsc⟩ :=
    freshLock_writes_exec hSp1 hDisj10 hDisj12 (by omega) (by omega) (by omega) (by omega)
      hk0Pda hk2Pda hPdaFr
  have hMeta : LockMidMeta b.sPre mid :=
    ⟨hMSp.trans (hPdaSp.trans (congrArg (· - 104) hSpPre)),
     hMCpi.trans (hPdaCpi.trans hCpiPre),
     hMAlloc.trans (hPdaAlloc.trans hAllocPre),
     hMCaller.trans hPdaCaller, hMPriv.trans hPdaPriv,
     hMBase.trans (hPdaBase.trans hBasePre),
     hMLink.trans (hPdaLink.trans hLinkPre)⟩
  refine ⟨mid, ?_, hMeta, by simpa [u64_add_0] using hMFr, hMEsc⟩
  have hN : (UInt64.ofNat metas.length >= 7 && (ixSlice b).len >= 9) = true := by
    have hMax : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    have hML : (UInt64.ofNat metas.length).toNat = metas.length := by
      have := b.hB.1
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h7N : (7 : UInt64).toNat = 7 := rfl
    have h7 : (7 : UInt64) ≤ UInt64.ofNat metas.length :=
      UInt64.le_iff_toNat_le.mpr (by
        have := b.hLen
        omega)
    simp [ixSlice, hIxLen, h7]
  have hGt : decide (amount > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hPos)
  obtain ⟨held0, hHeld0⟩ : ∃ v, VoteEscrow.get_amount (b.dataPtr 1) b.sPre = .ok v b.sPre := ⟨_, rfl⟩
  obtain ⟨bR, hEqR⟩ : ∃ v, VoteEscrow.eq_realm (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
      b.sPre = .ok v b.sPre := ⟨_, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨bO, hEqO⟩ : ∃ v, VoteEscrow.eq_owner (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 2))
      b.sPre = .ok v b.sPre := ⟨_, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩
  exact lockPrefix_step_core (parseIxOnly_ok b) hN (hNext 0 (by decide)) (hNext 1 (by decide))
    (hNext 2 (by decide)) (hNext 3 (by decide)) (hNext 4 (by decide)) (hNext 5 (by decide))
    hChk0 hChk1 (requireNonDup_bundle b (nd i2) GErr.aliased)
    (requireNonDup_bundle b (nd i3) GErr.aliased) (requireNonDup_bundle b (nd i6) GErr.aliased)
    hSig2Ok hTok hMint hReqMint hReqVault
    (congrArg (SvmStep.ok · b.sPre) hAmt) hGt
    (congrArg (SvmStep.ok · b.sPre) hDec)
    (congrArg (SvmStep.ok · b.sPre) hMagic) hHeld0 hEqR hEqO hSig1Ok hAdd0 hPdaExec hChkV
    hW1 hW2 hW3 hW4 hSetAmt

end Percolator.Verify.TypedGovFreshLockRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFreshLockRun."
