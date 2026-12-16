import Percolator.Verify.AbstractGovUnlockPrims
import Percolator.Verify.AbstractGovUnlockCpiPre

/-!
# Constructive `unlockPrefix` Execution

Proves that on the canonical 8-account `UnlockVoteCoins` bundle (`unlockBundle`), compiled
`GovernanceModule.unlockPrefix` succeeds with exact escrow debit `amount`, preserves all
non-escrow account memory and runtime CPI fields, and produces the exact updated `VoteEscrow`
(read back through the backward `AbstractGovUnlockCpiPre.unlockPrefix_facts` on the forward run).
-/

namespace Percolator.Verify.AbstractGovUnlockPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims

/-- Runtime fields of `s0` preserved across `getClockSlot` and `VoteEscrow.set_amount`. -/
structure UnlockMidMeta (s0 mid : SvmState) : Prop where
  stackSp : mid.stackSp = STACK_MEM_HI - 40
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  txDataAllocated : mid.txDataAllocated = 0
  callerProgramId : mid.callerProgramId = s0.callerProgramId
  callerSlotPrivileges : mid.callerSlotPrivileges = s0.callerSlotPrivileges
  cpiBaselineMem : mid.cpiBaselineMem = none
  linkedCalleeProgs : mid.linkedCalleeProgs = []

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
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } := by
  have nd := unlockBundle_nonDup hR hE hD hDist hSz amount
  generalize unlockBundle hR hE hD hDist hSz amount = b at nd ⊢
  intro _
  have hNext := (nextCursor_chain_ok b).1
  have hRealmRec : GovRealm.read b.sPre (b.dataPtr 0) =
      GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data :=
    readStruct b (i := 0) (nd 0) (svm_codec GovRealm) (Nat.le_of_eq hR.realmSize.symm)
  have hEscRec : VoteEscrow.read b.sPre (b.dataPtr 1) = escrowRecord c escrowKey :=
    readStruct b (i := 1) (nd 1) (svm_codec VoteEscrow) (Nat.le_of_eq hE.size.symm)
  have hKey : ∀ (i : Nat) (h : i < 8), readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) = b.key ⟨i, h⟩ :=
    fun i h => (slotHeader b (nd ⟨i, h⟩)).key
  have hSig2 : AccountView.isSigner (b.slotPtr 2) b.sPre = .ok true b.sPre := by
    have h := (slotHeader b (i := 2) (nd 2)).isSigner
    rw [show b.key 2 = ownerKey from rfl] at h
    simpa using h
  have hWrt1 : AccountView.isWritable (b.slotPtr 1) b.sPre = .ok true b.sPre := by
    have h := (slotHeader b (i := 1) (nd 1)).isWritable
    rw [show b.key 1 = escrowKey from rfl, show metaIsWritable (unlockMetas cfg escrowKey ownerKey ownerTokKey)
      escrowKey = true by simp [metaIsWritable, unlockMetas, mkMetas]] at h
    exact h
  have hNeV : pubkeyEq (AccountView.keyPtr (b.slotPtr 5))
      (AccountView.keyPtr (b.slotPtr 3)) b.sPre = .ok false b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by
      rw [hKey 5 (by decide), hKey 3 (by decide)]
      exact (decide_eq_false (Ne.symm hD.neVault)).symm, rfl⟩
  have hIxAmt : b.sPre.readU64 ((ixSlice b).ptr + 1) = amount := by
    simpa [unlockIx] using readIxWord b (off := 1) (by
      rw [unlockIx_size]
      decide)
  have hDec : b.sPre.readU8 (b.dataPtr 4 + 44) = cfg.decimals :=
    (bundle_readDataU8 b (i := 4) (nd 4) (off := 44)
      (Nat.lt_of_lt_of_eq (by decide : 44 < 82) hR.mintSize.symm)).trans hR.mintDecimals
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
    simpa [show (b.acct 1).data.size = VoteEscrow.size.toNat from hE.size] using (b.slot_spanValid (i := 1) (nd 1)).1
  have hRun : unlockPrefix ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
        amount, cfg.decimals, AccountView.keyPtr (b.slotPtr 0), cfg.bump) mid := by
    unfold unlockPrefix
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [unlockMetas_length, ixSlice, unlockIx_size])
    iterate 7 refine bind_step (hNext _ (by decide)) ?_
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
      simpa [VoteEscrow.read, TxSlotBundle.dataPtr] using
        (congrArg VoteEscrow.realm hEscRec).trans (hE.realm.trans (hKey 0 (by decide)).symm)))
    apply bind_step (requirePubkey_ok (by
      simpa [VoteEscrow.read, TxSlotBundle.dataPtr] using
        (congrArg VoteEscrow.owner hEscRec).trans (hE.owner.trans (hKey 2 (by decide)).symm)))
    apply bind_step (requirePubkey_ok (by
      simpa [GovRealm.read, TxSlotBundle.dataPtr] using
        (congrArg GovRealm.mint hRealmRec).trans (hR.realmMint.trans (hKey 4 (by decide)).symm)))
    apply bind_step (requirePubkey_ok (by
      simpa [GovRealm.read, TxSlotBundle.dataPtr] using
        (congrArg GovRealm.escrowVault hRealmRec).trans (hR.realmVault.trans (hKey 5 (by decide)).symm)))
    apply bind_step hNeV
    apply req_step rfl
    apply bind_step (checkUserSplAccount_bundle b (i := 3) (tokIdx := 7) (mintIdx := 4)
      (nd 3) (nd 7) (nd 4) hD.ownerProg hD.size hD.mint hD.initialized)
    refine bind_step (congrArg (SvmStep.ok · b.sPre) hIxAmt) ?_
    apply req_step (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < amount.toNat from hPos)))
    refine bind_step (congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.unlockSlot hEscRec)) ?_
    refine bind_step (congrArg (SvmStep.ok · b.sPre) (congrArg VoteEscrow.amount hEscRec)) ?_
    refine bind_step (congrArg (SvmStep.ok · b.sPre) hBump) ?_
    refine bind_step (congrArg (SvmStep.ok · b.sPre) hDec) ?_
    apply bind_step hClk
    apply req_step (decide_eq_true (UInt64.le_iff_toNat_le.mpr hSlot))
    apply bind_step hSubOk
    apply bind_step (rfl : VoteEscrow.set_amount (b.dataPtr 1) (escrowAmount c escrowKey - amount) sClk = .ok () mid)
    rfl
  have hSetWr : MemStackOr sClk mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) :=
    WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by
      have h72 : VoteEscrow.amountOff.toNat = 72 := rfl
      have h88 : VoteEscrow.size.toNat = 88 := rfl
      have := hSpan1.2
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8) :=
    (hClkFr.weaken fun _ h => False.elim h).trans_same hSetWr
  obtain ⟨_, amt, _, _, -, -, -, -, -, -, -, -, hArgs, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEsc⟩ :=
    AbstractGovUnlockCpiPre.unlockPrefix_facts hR b.hB hRun
  obtain rfl : amount = amt := congrArg (·.2.2.2.2.2.1) hArgs
  exact ⟨mid, hRun, ⟨hClkSp, hClkH, hClkTx, hClkCp, hClkPr, hClkBs, hClkLk⟩, hFr, hEsc⟩

end Percolator.Verify.AbstractGovUnlockPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockPrefix."
