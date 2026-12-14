import Percolator.Verify.TypedGovUnlockPrims

/-!
# Constructive `unlockPrefix` Execution

Proves that on the canonical 8-account `UnlockVoteCoins` bundle (`unlockBundle`), compiled
`GovernanceModule.unlockPrefix` succeeds with exact escrow debit `amount`, preserves all
non-escrow account memory and runtime CPI fields, and produces the exact updated `VoteEscrow`.
-/

namespace Percolator.Verify.TypedGovUnlockPrefix

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims

/-- Runtime fields of `s0` preserved across `getClockSlot` and `VoteEscrow.set_amount`. -/
structure UnlockMidMeta (s0 mid : SvmState) : Prop where
  stackSp : mid.stackSp = STACK_MEM_HI - 40
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  txDataAllocated : mid.txDataAllocated = 0
  callerProgramId : mid.callerProgramId = s0.callerProgramId
  callerSlotPrivileges : mid.callerSlotPrivileges = s0.callerSlotPrivileges
  cpiBaselineMem : mid.cpiBaselineMem = none
  linkedCalleeProgs : mid.linkedCalleeProgs = []

private theorem unlockPrefix_of_bundle {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) cfg.govProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hSlot : (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat) :
    ∃ mid,
      unlockPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
          amount, cfg.decimals, AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid ∧
      UnlockMidMeta b.sPre mid ∧
      MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) ∧
      VoteEscrow.read mid (b.dataPtr 1) =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } := by
  have hNext := (nextCursor_chain_ok b).1
  have hRealmRec : GovRealm.read b.sPre (b.dataPtr 0) =
      GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data :=
    readStruct b (i := 0) (nd 0) (svm_codec GovRealm) (by
      have h0 : (b.acct 0).data.size = GovRealm.size.toNat := hR.realmSize
      change GovRealm.size.toNat ≤ (b.acct 0).data.size
      omega)
  have hEscRec : VoteEscrow.read b.sPre (b.dataPtr 1) = escrowRecord c escrowKey :=
    readStruct b (i := 1) (nd 1) (svm_codec VoteEscrow) (by
      have h1 : (b.acct 1).data.size = VoteEscrow.size.toNat := hE.size
      change VoteEscrow.size.toNat ≤ (b.acct 1).data.size
      omega)
  have hSig2 : AccountView.isSigner (b.slotPtr 2) b.sPre = .ok true b.sPre := by
    have h := (slotHeader b (i := 2) (nd 2)).isSigner
    rw [show b.key 2 = ownerKey from rfl] at h
    simpa using h
  have hWrt1 : AccountView.isWritable (b.slotPtr 1) b.sPre = .ok true b.sPre := by
    have hw : metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey) escrowKey = true := by
      unfold metaIsWritable unlockMetas mkMetas
      simp
    have h := (slotHeader b (i := 1) (nd 1)).isWritable
    rw [show b.key 1 = escrowKey from rfl, hw] at h
    exact h
  have hNeV : pubkeyEq (AccountView.keyPtr (b.slotPtr 5))
      (AccountView.keyPtr (b.slotPtr 3)) b.sPre = .ok false b.sPre := by
    have hk5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = cfg.vaultKey :=
      (slotHeader b (i := 5) (nd 5)).key
    have hk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = ownerTokKey :=
      (slotHeader b (i := 3) (nd 3)).key
    exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by
      rw [hk5, hk3]
      exact (decide_eq_false (Ne.symm hD.neVault)).symm, rfl⟩
  have hIxAmt : b.sPre.readU64 ((ixSlice b).ptr + 1) = amount := by
    simpa [unlockIx] using readIxWord b (off := 1) (by
      rw [unlockIx_size]
      decide)
  have hDec : b.sPre.readU8 (b.dataPtr 4 + 44) = cfg.decimals :=
    (bundle_readDataU8 b (i := 4) (nd 4) (off := 44) (by
      change 44 < (c.acctOrEmpty cfg.mintKey).data.size
      rw [hR.mintSize]
      decide)).trans hR.mintDecimals
  have hBump : b.sPre.readU8 (b.dataPtr 0 + GovRealm.escAuthBumpOff) = cfg.bump := by
    simpa [GovRealm.read, SvmState.readU8] using
      (congrArg GovRealm.escAuthBump hRealmRec).trans hR.realmBump
  obtain ⟨sClk, hClk, hClkSp, hClkH, hClkTx, hClkCp, hClkPr, hClkBs, hClkLk, hClkFr⟩ :=
    getClockSlot_meta b.sPre rfl
  have hSubOk : checkedSub64 (escrowAmount c escrowKey) amount GErr.insufficient sClk =
      .ok (escrowAmount c escrowKey - amount) sClk := by
    have hLeU : amount ≤ escrowAmount c escrowKey := UInt64.le_iff_toNat_le.mpr hLe
    unfold checkedSub64
    simp [Functor.map, SolanaM.require, SolanaM.bind, SolanaM.pure, hLeU]
  let mid := sClk.writeU64 (b.dataPtr 1 + VoteEscrow.amountOff) (escrowAmount c escrowKey - amount)
  have hSpan1 : SpanValid (b.dataPtr 1) VoteEscrow.size := by
    have hv := (b.slot_spanValid (i := 1) (nd 1)).1
    have hSz1 : (b.acct 1).data.size = VoteEscrow.size.toNat := hE.size
    simpa [hSz1] using hv
  have hRun : unlockPrefix ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
        amount, cfg.decimals, AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid := by
    unfold unlockPrefix
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [unlockMetas_length, ixSlice, unlockIx_size])
    apply bind_step (hNext 0 (by decide))
    apply bind_step (hNext 1 (by decide))
    apply bind_step (hNext 2 (by decide))
    apply bind_step (hNext 3 (by decide))
    apply bind_step (hNext 4 (by decide))
    apply bind_step (hNext 5 (by decide))
    apply bind_step (hNext 6 (by decide))
    apply bind_step (checkRec_bundle b (i := 0) (nd 0) hR.realmOwner hR.realmSize (by decide) hR.realmMagic)
    apply bind_step (checkRec_bundle b (i := 1) (nd 1) hE.ownerProg hE.size (by decide) hE.magic)
    apply bind_step (requireNonDup_bundle b (i := 2) (nd 2) GErr.aliased)
    apply bind_step (requireNonDup_bundle b (i := 4) (nd 4) GErr.aliased)
    apply bind_step (requireNonDup_bundle b (i := 5) (nd 5) GErr.aliased)
    apply bind_step (requireNonDup_bundle b (i := 6) (nd 6) GErr.aliased)
    apply bind_step (requireNonDup_bundle b (i := 7) (nd 7) GErr.aliased)
    apply bind_step hSig2
    apply req_step rfl
    apply bind_step hWrt1
    apply req_step rfl
    apply bind_step (checkTokenProg_bundle b (i := 7) (nd 7) rfl)
    apply bind_step (requirePubkey_ok (by
      have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey :=
        (slotHeader b (i := 0) (nd 0)).key
      simpa [VoteEscrow.read, TxSlotBundle.dataPtr] using
        (congrArg VoteEscrow.realm hEscRec).trans (hE.realm.trans hk.symm)))
    apply bind_step (requirePubkey_ok (by
      have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = ownerKey :=
        (slotHeader b (i := 2) (nd 2)).key
      simpa [VoteEscrow.read, TxSlotBundle.dataPtr] using
        (congrArg VoteEscrow.owner hEscRec).trans (hE.owner.trans hk.symm)))
    apply bind_step (requirePubkey_ok (by
      have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = cfg.mintKey :=
        (slotHeader b (i := 4) (nd 4)).key
      simpa [GovRealm.read, TxSlotBundle.dataPtr] using
        (congrArg GovRealm.mint hRealmRec).trans (hR.realmMint.trans hk.symm)))
    apply bind_step (requirePubkey_ok (by
      have hk : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = cfg.vaultKey :=
        (slotHeader b (i := 5) (nd 5)).key
      simpa [GovRealm.read, TxSlotBundle.dataPtr] using
        (congrArg GovRealm.escrowVault hRealmRec).trans (hR.realmVault.trans hk.symm)))
    apply bind_step hNeV
    apply req_step rfl
    apply bind_step (checkUserSplAccount_bundle b (i := 3) (tokIdx := 7) (mintIdx := 4)
      (nd 3) (nd 7) (nd 4) hD.ownerProg hD.size hD.mint hD.initialized)
    apply bind_step (show loadU64 (ixSlice b).ptr 1 b.sPre = .ok amount b.sPre from
      congrArg (SvmStep.ok · b.sPre) hIxAmt)
    apply req_step (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < amount.toNat from hPos)))
    apply bind_step (show VoteEscrow.get_unlockSlot (b.dataPtr 1) b.sPre =
      .ok (escrowUnlockSlot c escrowKey) b.sPre from
        congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.unlockSlot hEscRec))
    apply bind_step (show VoteEscrow.get_amount (b.dataPtr 1) b.sPre =
      .ok (escrowAmount c escrowKey) b.sPre from
        congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.amount hEscRec))
    apply bind_step (show GovRealm.get_escAuthBump (b.dataPtr 0) b.sPre =
      .ok cfg.bump b.sPre from congrArg (SvmStep.ok · b.sPre) hBump)
    apply bind_step (show loadU8 (b.dataPtr 4) 44 b.sPre = .ok cfg.decimals b.sPre from
      congrArg (SvmStep.ok · b.sPre) hDec)
    apply bind_step hClk
    apply req_step (decide_eq_true (UInt64.le_iff_toNat_le.mpr hSlot))
    apply bind_step hSubOk
    apply bind_step (rfl : VoteEscrow.set_amount (b.dataPtr 1) (escrowAmount c escrowKey - amount) sClk = .ok () mid)
    rfl
  have hSetWr : MemStackOr sClk mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) := by
    intro x hx
    have h72 : VoteEscrow.amountOff.toNat = 72 := rfl
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    have hAdd : (b.dataPtr 1 + VoteEscrow.amountOff).toNat = (b.dataPtr 1).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have := hSpan1.2
        omega)
    have hFit : (b.dataPtr 1 + VoteEscrow.amountOff).toNat + 8 ≤ 2 ^ 64 := by
      have := hSpan1.2
      omega
    exact mem_writeU64_outside_span sClk _ x _ hFit fun hin => hx (Or.inr hin)
  have hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) :=
    (hClkFr.weaken fun _ h => False.elim h).trans_same hSetWr
  have hReadClk : VoteEscrow.read sClk (b.dataPtr 1) = VoteEscrow.read b.sPre (b.dataPtr 1) :=
    VoteEscrow.read_eq_of_mem_agree hSpan1 fun x hx =>
      (hClkFr x fun hOr => hOr.elim (fun hLt => by
        have hLo := hSpan1.1
        unfold inSpan at hx
        omega) id).symm
  have hReadMid : VoteEscrow.read mid (b.dataPtr 1) =
      { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } := by
    have hStep := VoteEscrow.set_amount_read (b.dataPtr 1) (escrowAmount c escrowKey - amount) hSpan1
      (show VoteEscrow.set_amount (b.dataPtr 1) (escrowAmount c escrowKey - amount) sClk = .ok () mid from rfl)
    rw [hStep, hReadClk, hEscRec]
  exact ⟨mid, hRun, ⟨hClkSp, hClkH, hClkTx, hClkCp, hClkPr, hClkBs, hClkLk⟩, hFr, hReadMid⟩

/-- Constructive execution of compiled `GovernanceModule.unlockPrefix` on `unlockBundle`. -/
theorem unlockPrefix_succeeds {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} {amount : UInt64}
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hSlot : (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat) :
    let b := unlockBundle hR hE hD hDist hSz amount
    ∃ mid,
      unlockPrefix ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
          amount, cfg.decimals, AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid ∧
      UnlockMidMeta b.sPre mid ∧
      MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) ∧
      VoteEscrow.read mid (b.dataPtr 1) =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } :=
  unlockPrefix_of_bundle (unlockBundle hR hE hD hDist hSz amount)
    (unlockBundle_nonDup hR hE hD hDist hSz amount) hR hE hD hPos hLe hSlot

end Percolator.Verify.TypedGovUnlockPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockPrefix."
