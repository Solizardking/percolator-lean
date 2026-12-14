import Percolator.Verify.TypedInsDelayedExitWitnessHyps
import LeanSVM.Verify.Hygiene

/-!
# Concrete Op 5 (`CancelWithdraw`) Hypotheses on `fChain0Cancel` (Issue #148)

Proves `InsCancelHyps` and dispatch premises on `fChain0Cancel` algebraically via
`ChainLiveness.serializeTx_slot_*` (zero `decide +kernel` on `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitWitnessCancel

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsCancelExists
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitWitnessHyps

theorem acc_requireNonDup_ok {s : SvmState} {p err : UInt64}
    (h : s.readU8 p = ABI.nonDupMarker) :
    AccountView.requireNonDup p err s = .ok () s := by
  unfold AccountView.requireNonDup
  simp only [rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, h, beq_self_eq_true, ↓reduceIte]
  rfl

theorem find_wAcct_neg {k own t : Pubkey} {d : ByteArray} {xs : List ChainAcct}
    (h : (k == t) = false) :
    (wAcct k own d :: xs).find? (fun a => a.key == t) = xs.find? (fun a => a.key == t) := by
  simp only [List.find?_cons, wAcct, h]

theorem find_wAcct_pos {k own : Pubkey} {d : ByteArray} {xs : List ChainAcct} :
    (wAcct k own d :: xs).find? (fun a => a.key == k) = some (wAcct k own d) := by
  simp only [List.find?_cons, wAcct, beq_self_eq_true]

private theorem fRecAOldQ_fields :
    fRecAOldQData.size = 136 ∧
    byteArrayReadU32 fRecAOldQData InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey fRecAOldQData InsRecOff.owner.toNat = fOwnerA ∧
    byteArrayReadU64 fRecAOldQData InsRecOff.exitCapPayout.toNat = 400 := by
  decide +kernel

/-- Algebraic `InsCancelHyps` + dispatch premises on `fChain0Cancel`. -/
theorem fChain0Cancel_cancelHyps :
    let sC := serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg defaultCpiHandler
    let specs := txAccSpecs fChain0Cancel fMetasC fSgC
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 1⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 1
    InsCancelHyps sC ACC_MEM_LO (v 0) (v 1) ixS pid ∧
    Input.parseIxOnly ACC_MEM_LO sC = .ok (2, v 0, ixS, pid) sC ∧
    decide (ixS.len ≥ 1) = true ∧
    sC.readU8 (ixS.ptr + 0) = 5 ∧
    sC.readU64 (AccountView.dataPtr (v 0) + InsRecOff.exitCapPayout) = 400 := by
  let sC := serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg defaultCpiHandler
  have hV := serializeTxWithCpi_valid_input_of_bounds fChain0Cancel fMetasC fSgC fIxC fModProg
    defaultCpiHandler boundsC
  have hCh := DispatchAuto.AccountCursorChain.of_valid hV
  have hNd : ∀ (k : Nat) (hk : k < 2), ((txAccSpecs fChain0Cancel fMetasC fSgC)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
    fun k hk => txAccSpecs_nd_of_nodup (metas := fMetasC) (by decide +kernel) k hk
  have hA0 : fChain0Cancel.accts fRecA = some (wAcct fRecA fModProg fRecAOldQData) := by
    unfold fChain0Cancel fChainOf fAcctsOf
    dsimp only
    repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  have hRecF := fRecAOldQ_fields
  have hParse2 : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts sC =
      .ok (accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 0,
        accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 1,
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) + 8, 1⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) + 8 + 1) sC := by
    have hP2 := hV.parse2_valid (by
      rw [txAccSpecs_length]
      decide)
    have hN0 : AccountView.requireNonDup (accPtr ACC_MEM_LO
        (txAccSpecs fChain0Cancel fMetasC fSgC) 0) PErr.aliasedAccounts sC = .ok () sC :=
      acc_requireNonDup_ok (serializeTx_slot_nonDup fChain0Cancel fMetasC fSgC fIxC fModProg
        boundsC (j := 0) (by decide) (hNd 0 (by decide)))
    have hN1 : AccountView.requireNonDup (accPtr ACC_MEM_LO
        (txAccSpecs fChain0Cancel fMetasC fSgC) 1) PErr.aliasedAccounts sC = .ok () sC :=
      acc_requireNonDup_ok (serializeTx_slot_nonDup fChain0Cancel fMetasC fSgC fIxC fModProg
        boundsC (j := 1) (by decide) (hNd 1 (by decide)))
    dsimp only [sC] at hN0 hN1 ⊢
    simp only [Input.parseStrict2, Bind.bind, SolanaM.bind, hP2, hN0, hN1]
    rfl
  have hPid : readPubkey sC (afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) +
      8 + 1) = fModProg := serializeTx_progId_eq fChain0Cancel fMetasC fSgC fIxC fModProg boundsC
  have hOwn0 : accOwner sC (accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 0) =
      fModProg := by
    have h := serializeTx_slot_accOwner fChain0Cancel fMetasC fSgC fIxC fModProg boundsC
      (j := 0) (by decide) (hNd 0 (by decide))
    change accOwner (serializeTx fChain0Cancel fMetasC fSgC fIxC fModProg) _ = _
    rw [h]
    change (fChain0Cancel.acctOrEmpty fRecA).owner = fModProg
    rw [wd_acctOrEmpty hA0]
    rfl
  have hLen0 : sC.readU64 (accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 0 +
      ABI.accDataLenOffset) = InsRecOff.size := by
    have h := serializeTx_slot_accDataLen fChain0Cancel fMetasC fSgC fIxC fModProg boundsC
      (j := 0) (by decide) (hNd 0 (by decide))
    change (serializeTx fChain0Cancel fMetasC fSgC fIxC fModProg).readU64 _ = _
    rw [h]
    change UInt64.ofNat (fChain0Cancel.acctOrEmpty fRecA).data.size = 136
    rw [wd_acctOrEmpty hA0]
    exact congrArg UInt64.ofNat hRecF.1
  have hK1 : accKey sC (accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 1) = fOwnerA :=
    serializeTx_slot_accKey fChain0Cancel fMetasC fSgC fIxC fModProg boundsC (j := 1) (by decide)
      (hNd 1 (by decide))
  have hIn0 := slot_inAccMem_and_len (progId := fModProg) boundsC (j := 0) (by decide)
    (hNd 0 (by decide)) (by
    change (fChain0Cancel.acctOrEmpty fRecA).data.size ≤ 10485760
    rw [wd_acctOrEmpty hA0]
    change fRecAOldQData.size ≤ 10485760
    omega)
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) 0)
    hIn0.1.2
  have hRSz : (wAcct fRecA fModProg fRecAOldQData).data.size = 136 := hRecF.1
  have hOp5 : sC.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs fChain0Cancel fMetasC fSgC) + 8 + 0) =
      5 :=
    ix_readU8_of_memEq (c := fChain0Cancel) (metas := fMetasC) (sg := fSgC) (ix := fIxC)
      (progId := fModProg) (s := sC) boundsC rfl (off := 0) (by decide)
  refine ⟨
    { parsed := hParse2
      wRec := bne_iff_ne.mpr ((serializeTx_slot_accIsWritable fChain0Cancel fMetasC fSgC fIxC
        fModProg boundsC (j := 0) (by decide) (hNd 0 (by decide))).mpr (by decide +kernel))
      signer := bne_iff_ne.mpr ((serializeTx_slot_accIsSigner fChain0Cancel fMetasC fSgC fIxC
        fModProg boundsC (j := 1) (by decide) (hNd 1 (by decide))).mpr (by simp [fMetasC, fSgC]))
      ownRec := by
        change decide (accOwner sC _ = readPubkey sC _) = true
        rw [hOwn0, hPid]
        decide
      lenRec := by
        rw [hLen0]
        rfl
      magic := by
        have h : sC.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs fChain0Cancel fMetasC fSgC) 0) + InsRecOff.magic) = MAGIC_INS_RECPT :=
          (serializeTx_slot_readU32_at fChain0Cancel fMetasC fSgC fIxC fModProg boundsC
            (j := 0) (by decide) (hNd 0 (by decide)) hA0 InsRecOff.magic
            (hRSz.symm ▸ by decide)).trans hRecF.2.1
        change (sC.readU32 _ == _) = true
        rw [h]
        rfl
      ownKey := by
        have h : readPubkey sC (AccountView.dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs fChain0Cancel fMetasC fSgC) 0) + InsRecOff.owner) = fOwnerA :=
          (serializeTx_slot_readPubkey_at fChain0Cancel fMetasC fSgC fIxC fModProg boundsC
            (j := 0) (by decide) (hNd 0 (by decide)) hA0 InsRecOff.owner
            (hRSz.symm ▸ by decide)).trans hRecF.2.2.1
        change decide (readPubkey sC _ = accKey sC _) = true
        rw [h, hK1]
        decide
      layRec := by
        have hL := hIn0.2.1
        change (AccountView.dataPtr _).toNat + (sC.readU64 _).toNat + _ < 2 ^ 64 at hL
        rw [hLen0] at hL
        have h136 : InsRecOff.size.toNat = 136 := rfl
        have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        have hLo := hIn0.1.1
        exact ⟨by omega, by omega⟩
      room := ⟨by decide, by decide⟩, align := by decide },
    hCh.parse, by decide, hOp5,
    (serializeTx_slot_readU64_at fChain0Cancel fMetasC fSgC fIxC fModProg boundsC (j := 0)
      (by decide) (hNd 0 (by decide)) hA0 InsRecOff.exitCapPayout
      (hRSz.symm ▸ by decide)).trans hRecF.2.2.2⟩

theorem fRecAPrep_fields {rA : ByteArray} (hR : rA = fRecA0Data ∨ rA = fRecACancData) :
    rA.size = 136 ∧
    byteArrayReadU32 rA InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey rA InsRecOff.pool.toNat = fInsPool ∧
    byteArrayReadPubkey rA InsRecOff.owner.toNat = fOwnerA ∧
    byteArrayReadU64 rA InsRecOff.shares.toNat = 400 ∧
    byteArrayReadU64 rA InsRecOff.pendingWithdrawShares.toNat = 0 := by
  rcases hR with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem fIxR_fields :
    fIxR.size = 9 ∧ byteArrayRead fIxR 0 = 4 ∧ byteArrayReadU64 fIxR 1 = 400 := by
  decide +kernel

theorem req_slot_meta {c : Chain} (hB : AgaveTxBounds c fMetasR fSgR fIxR)
    (k : Nat) (hk : k < 4) {a : ChainAcct}
    (hA : c.accts (fMetasR[k]'hk).key = some a) :
    let sR := serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler
    let p := accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) k
    accOwner sR p = a.owner ∧ sR.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat a.data.size := by
  have hNd := txAccSpecs_nd_of_nodup (c := c) (metas := fMetasR) (sg := fSgR) (by decide +kernel) k hk
  refine ⟨?_, ?_⟩
  · have h := serializeTx_slot_accOwner c fMetasR fSgR fIxR fModProg hB hk hNd
    change accOwner (serializeTx c fMetasR fSgR fIxR fModProg) _ = _
    rw [h, wd_acctOrEmpty hA]
  · have h := serializeTx_slot_accDataLen c fMetasR fSgR fIxR fModProg hB hk hNd
    change (serializeTx c fMetasR fSgR fIxR fModProg).readU64 _ = _
    rw [h, wd_acctOrEmpty hA]

theorem req_parse4 {c : Chain} (hB : AgaveTxBounds c fMetasR fSgR fIxR) :
    let sR := serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler
    let specs := txAccSpecs c fMetasR fSgR
    Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts sR =
      .ok (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1,
        accPtr ACC_MEM_LO specs 2, accPtr ACC_MEM_LO specs 3,
        ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩,
        afterAccsPtr ACC_MEM_LO specs + 8 + 9) sR := by
  have hV := serializeTxWithCpi_valid_input_of_bounds c fMetasR fSgR fIxR fModProg
    defaultCpiHandler hB
  have hP4 := hV.parse4_valid (by
    rw [txAccSpecs_length]
    decide)
  have hN : ∀ (k : Nat) (hk : k < 4), AccountView.requireNonDup
      (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) k) PErr.aliasedAccounts
      (serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler) =
      .ok () (serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler) := fun k hk =>
    acc_requireNonDup_ok (serializeTx_slot_nonDup c fMetasR fSgR fIxR fModProg hB hk
      (txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) k hk))
  simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, hP4, hN 0 (by decide), hN 1 (by decide),
    hN 2 (by decide), hN 3 (by decide)]
  rfl

theorem req_readU64 {c : Chain} (hB : AgaveTxBounds c fMetasR fSgR fIxR)
    (k : Nat) (hk : k < 4) {a : ChainAcct} (hA : c.accts (fMetasR[k]'hk).key = some a)
    (off : UInt64) (hOff : off.toNat + 8 ≤ a.data.size) :
    (serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) k) + off) =
      byteArrayReadU64 a.data off.toNat :=
  serializeTx_slot_readU64_at c fMetasR fSgR fIxR fModProg hB hk
    (txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) k hk) hA off hOff

theorem req_readU32 {c : Chain} (hB : AgaveTxBounds c fMetasR fSgR fIxR)
    (k : Nat) (hk : k < 4) {a : ChainAcct} (hA : c.accts (fMetasR[k]'hk).key = some a)
    (off : UInt64) (hOff : off.toNat + 4 ≤ a.data.size) :
    (serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) k) + off) =
      byteArrayReadU32 a.data off.toNat :=
  serializeTx_slot_readU32_at c fMetasR fSgR fIxR fModProg hB hk
    (txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) k hk) hA off hOff

theorem req_readPk {c : Chain} (hB : AgaveTxBounds c fMetasR fSgR fIxR)
    (k : Nat) (hk : k < 4) {a : ChainAcct} (hA : c.accts (fMetasR[k]'hk).key = some a)
    (off : UInt64) (hOff : off.toNat + 32 ≤ a.data.size) :
    readPubkey (serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) k) + off) =
      byteArrayReadPubkey a.data off.toNat :=
  serializeTx_slot_readPubkey_at c fMetasR fSgR fIxR fModProg hB hk
    (txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) k hk) hA off hOff

#print axioms fChain0Cancel_cancelHyps

end Percolator.Verify.TypedInsDelayedExitWitnessCancel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitWitnessCancel."
