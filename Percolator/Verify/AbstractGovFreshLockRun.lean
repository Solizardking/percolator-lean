import Percolator.Verify.AbstractGovFreshLockPrefix

/-!
# Constructive Fresh `LockVoteCoins` Prefix (`magic = 0 → GOV_ESCROW_MAGIC`)

Proves constructive execution of `GovernanceModule.lockPrefix` on a fresh escrow (`magic = 0`)
for any valid 7-slot bundle, producing `LockMidMeta`, memory frame, and initialized `VoteEscrow`.
-/

namespace Percolator.Verify.AbstractGovFreshLockRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.FrameAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.AbstractGovFreshLockPrefix

/-- Additional source-account preconditions on `ownerTokKey` for voter-signed SPL `TransferChecked`. -/
structure GovLockSourceLive (cfg : GovRealmCfg) (ownerKey ownerTokKey : Pubkey) (c : Chain) : Prop where
  destLive : GovDestTokenLive cfg ownerTokKey c
  ownerAuth : byteArrayReadPubkey (c.acctOrEmpty ownerTokKey).data 32 = ownerKey
  noDelegate : byteArrayReadU32 (c.acctOrEmpty ownerTokKey).data 72 = 0

/-- Constructive fresh `lockPrefix` (`magic = 0 → GOV_ESCROW_MAGIC`) on any valid 7-slot bundle. -/
theorem freshLockPrefix_of_bundle {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {amount : UInt64}
    (b : TxSlotBundle c metas sg ix cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hIxLen : ix.size = 9) (hIxAmt : byteArrayReadU64 ix 1 = amount)
    (hk0 : b.key 0 = cfg.realmKey) (hk1 : b.key 1 = escrowKey) (hk2 : b.key 2 = ownerKey)
    (_hk3 : b.key 3 = ownerTokKey) (hk4 : b.key 4 = cfg.mintKey) (hk5 : b.key 5 = cfg.vaultKey)
    (hk6 : b.key 6 = splTokenProgId)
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
  have hAcct0 : b.acct 0 = c.acctOrEmpty cfg.realmKey := congrArg c.acctOrEmpty hk0
  have hAcct1 : b.acct 1 = c.acctOrEmpty escrowKey := congrArg c.acctOrEmpty hk1
  have hAcct4 : b.acct 4 = c.acctOrEmpty cfg.mintKey := congrArg c.acctOrEmpty hk4
  have hAcct5 : b.acct 5 = c.acctOrEmpty cfg.vaultKey := congrArg c.acctOrEmpty hk5
  have hSz0 : (b.acct 0).data.size = GovRealm.size.toNat := hAcct0.symm ▸ hR.realmSize
  have hSz1 : (b.acct 1).data.size = VoteEscrow.size.toNat := hAcct1.symm ▸ hESz
  have hSz4 : (b.acct 4).data.size = 82 := hAcct4.symm ▸ hR.mintSize
  have hSz5 : (b.acct 5).data.size = 165 := hAcct5.symm ▸ hR.vaultSize
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have h1N : (1 : UInt64).toNat = 1 := rfl
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSig : ∀ {i : Fin 7}, b.key i ∈ sg → AccountView.isSigner (b.slotPtr i.val) b.sPre = .ok true b.sPre :=
    fun {i} h => by
      have hs := (slotHeader b (nd i)).isSigner
      rwa [List.contains_iff_mem.mpr h] at hs
  have hAdd0 : checkedAdd64 0 amount b.sPre = .ok amount b.sPre := by
    simpa using checkedAdd64_ok (a := 0) (b := amount) (s := b.sPre) (by simpa using amount.toNat_lt)
  have hK0B := keyPtr_bounds b (nd 0)
  have hK2B := keyPtr_bounds b (nd 2)
  have hPIdB := progIdPtr_bounds b
  have hK0Pk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey :=
    (slotHeader b (nd 0)).key.trans hk0
  have hPdaEq : tryFindPda (u32ToLeBytes TAG_GOV_ESCROW ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) (0 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes cfg.escAuthKey, cfg.bump) := by
    rw [h0N, show memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 0 = [] from rfl,
      List.append_nil, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hK0Pk,
      show readPubkey b.sPre b.progIdPtr = cfg.govProg from serializeTx_progId_eq c metas sg ix cfg.govProg b.hB]
    exact hWf.canonicalPda
  obtain ⟨sPda, hPdaExec, hPdaOut, hPdaSp, -, hPdaCpi, hPdaAlloc, hPdaCaller, hPdaPriv, hPdaBase, hPdaLink, hPdaFr⟩ :=
    derivePda_ok (s := b.sPre) (k2 := AccountView.keyPtr (b.slotPtr 0)) (k2Len := 0)
      (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide) (Nat.le_refl _)
      (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
      hK0B.1 hK0B.2 (Or.inl rfl) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) hK0B.2) (by decide) hPIdB.1 hPIdB.2 hPdaEq
  have hDj : ∀ i : Fin 7, 1 ≠ i →
      spansDisjoint (b.dataPtr 1) VoteEscrow.size (AccountView.keyPtr (b.slotPtr i.val)) 32 := fun i hne =>
    slots_disjoint (slot_data_span (b := b) (i := 1) (nd 1) (w := VoteEscrow.size) (by omega))
      (slot_subspan (b := b) (i := i) (off := ABI.accKeyOffset) (w := 32) (nd i)
        (Nat.le_trans (m := 88) (by decide) (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))))
      hne (nd 1) (nd i)
  obtain ⟨s1, s2, s3, s4, mid, hW1, hW2, hW3, hW4, hSetAmt,
      hMSp, hMCpi, hMAlloc, hMCaller, hMPriv, hMBase, hMLink, hMFr, hMEsc⟩ :=
    freshLock_writes_exec (amt := amount) (dataPtr_spanValid b (nd 1) hSz1) (hDj 0 (by decide))
      (hDj 2 (by decide)) (Nat.le_trans hSt hK0B.1) (Nat.le_of_lt hK0B.2) (Nat.le_trans hSt hK2B.1)
      (Nat.le_of_lt hK2B.2) hK0Pk
      ((slotHeader b (nd 2)).key.trans hk2) hPdaFr
  refine ⟨mid, ?_, ⟨hMSp.trans hPdaSp, hMCpi.trans hPdaCpi, hMAlloc.trans hPdaAlloc,
    hMCaller.trans hPdaCaller, hMPriv.trans hPdaPriv, hMBase.trans hPdaBase, hMLink.trans hPdaLink⟩,
    by simpa [u64_add_0] using hMFr, hMEsc⟩
  have hN : (UInt64.ofNat metas.length >= 7 && (ixSlice b).len >= 9) = true := by
    have h7 : (7 : UInt64) ≤ UInt64.ofNat metas.length := UInt64.le_iff_toNat_le.mpr (by
      have := b.hB.1
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact b.hLen)
    simp [ixSlice, hIxLen, h7]
  have hMagic : b.sPre.readU32 (b.dataPtr 1 + VoteEscrow.magicOff) = 0 := by
    have hR0 : byteArrayReadU32 (c.acctOrEmpty escrowKey).data 0 = 0 := by
      simpa [escrowRecord, VoteEscrow.readBytes, VoteEscrow.magicOff] using hEFresh
    exact (bundle_readDataU32 b (nd 1) (off := 0) (by
      rw [hSz1]
      decide)).trans (hAcct1.symm ▸ hR0)
  have hChkV : checkSplAccount (b.slotPtr 5) (b.slotPtr 6) (AccountView.keyPtr (b.slotPtr 4))
      (b.sPre.stackSp - 104 + 72) sPda = .ok () sPda :=
    checkSplAccount_on_pda b (vIdx := 5) (tIdx := 6) (mIdx := 4) (nd 5) (nd 6) (nd 4)
      hPdaFr (hk6.symm ▸ hAcct5.symm ▸ hR.vaultOwner) hSz5
      (hk4.symm ▸ hAcct5.symm ▸ hR.vaultMint)
      (hAcct5.symm ▸ hR.vaultInit) (hAcct5.symm ▸ hR.vaultAuth) (hAcct5.symm ▸ hR.vaultNoDelegate)
      (hAcct5.symm ▸ hR.vaultNoClose) hPdaOut
  unfold lockPrefix
  apply bind_step (parseIxOnly_ok b)
  apply req_step hN
  apply bind_step (hNext 0 (by decide))
  apply bind_step (hNext 1 (by decide))
  apply bind_step (hNext 2 (by decide))
  apply bind_step (hNext 3 (by decide))
  apply bind_step (hNext 4 (by decide))
  apply bind_step (hNext 5 (by decide))
  apply bind_step (checkRec_bundle b (i := 0) (nd 0) (hAcct0.symm ▸ hR.realmOwner) hSz0 (by decide)
    (hAcct0.symm ▸ hR.realmMagic))
  apply bind_step (checkSized_bundle b (i := 1) (nd 1) (hk1.symm ▸ hWrt1) (hAcct1.symm ▸ hEOwn) hSz1)
  apply bind_step (requireNonDup_bundle b (nd 2) GErr.aliased)
  apply bind_step (requireNonDup_bundle b (nd 3) GErr.aliased)
  apply bind_step (requireNonDup_bundle b (nd 6) GErr.aliased)
  apply bind_step (hSig (i := 2) (hk2 ▸ hSig2))
  apply req_step rfl
  apply bind_step (checkTokenProg_bundle b (i := 6) (nd 6) hk6)
  apply bind_step (checkSplMint_bundle b (mIdx := 4) (tIdx := 6) (nd 4) (nd 6)
    (hk6.symm ▸ hAcct4.symm ▸ hR.mintOwner) hSz4 (hAcct4.symm ▸ hR.mintInit) (hAcct4.symm ▸ hR.mintNoFreeze))
  apply bind_step (requirePubkey_ok (((bundle_readDataPubkey b (nd 0) (off := GovRealm.mintOff.toNat) (by
    rw [hSz0]
    decide)).trans (hAcct0.symm ▸ hR.realmMint)).trans ((slotHeader b (nd 4)).key.trans hk4).symm))
  apply bind_step (requirePubkey_ok (((bundle_readDataPubkey b (nd 0) (off := GovRealm.escrowVaultOff.toNat) (by
    rw [hSz0]
    decide)).trans (hAcct0.symm ▸ hR.realmVault)).trans ((slotHeader b (nd 5)).key.trans hk5).symm))
  apply bind_step (show loadU64 (ixSlice b).ptr 1 b.sPre = .ok amount b.sPre from
    congrArg (SvmStep.ok · b.sPre) ((readIxWord b (off := 1) (by omega)).trans hIxAmt))
  apply req_step (decide_eq_true (show (0 : UInt64) < amount from UInt64.lt_iff_toNat_lt.mpr hPos))
  apply bind_step (show loadU8 (b.dataPtr 4) 44 b.sPre = .ok cfg.decimals b.sPre from congrArg (SvmStep.ok · b.sPre)
    ((bundle_readDataU8 b (nd 4) (off := 44) (by omega)).trans (hAcct4.symm ▸ hR.mintDecimals)))
  apply bind_step (show VoteEscrow.get_magic (b.dataPtr 1) b.sPre = .ok 0 b.sPre from
    congrArg (SvmStep.ok · b.sPre) hMagic)
  apply bind_step (rfl : VoteEscrow.get_amount (b.dataPtr 1) b.sPre = .ok _ b.sPre)
  apply bind_step ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩)
  apply bind_step ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩)
  apply req_step rfl
  simp only [beq_self_eq_true, ↓reduceIte]
  apply bind_step (hSig (i := 1) (hk1 ▸ hSig1))
  apply req_step rfl
  apply req_step (by simp)
  apply req_step (by simp)
  apply bind_step hAdd0
  apply bind_step hPdaExec
  apply bind_step hChkV
  apply bind_step hW1
  apply bind_step hW2
  apply bind_step hW3
  apply bind_step hW4
  apply bind_step hSetAmt
  rfl

end Percolator.Verify.AbstractGovFreshLockRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovFreshLockRun."
