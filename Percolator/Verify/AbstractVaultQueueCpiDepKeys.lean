import Percolator.Verify.AbstractVaultQueueCpiDepNav
import Percolator.Verify.AbstractVaultQueueNiReadback
import LeanSVM.Verify.Hygiene

/-!
Key-pinning, `ValidSerializedInput`, and handler-entry helpers for compiled
`PercolatorVault.dispatch` Op 2 (`DepositVault`) on `serializeTxWithLinkedCpi`.
-/

namespace Percolator.Verify.AbstractVaultQueueCpiDepKeys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.AbstractVaultQueueNiReadback

theorem validInput_linkedCpi {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (bounds : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked)
      ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
  LinkedCpiAuto.serializeTxWithLinkedCpi_valid_input_of_bounds c metas sg ix progId hCpi linked bounds

theorem dep_dispatch_to_handler {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 2)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post) :
    handleDepositVault ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post := by
  have hV := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := progId) bounds
  have hRd := ChainLiveness.serializeTx_ix_readU8 c metas sg ix progId bounds 0 hIx
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hRd
  exact vault_dispatch_deposit_run hV.parseIxOnly_valid hRd run

theorem dep_handler_perc_eq {input : Ptr} {s t : SvmState}
    {a : DepositAccounts} (adm : DepositAdmission a input s)
    (run : handleDepositVault input s = .ok () t) :
    readPubkey s (AccountView.keyPtr a.percProg) = readPubkey s (a.vault.dataPtr + PvOff.percProg) := by
  unfold handleDepositVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  cases (SvmStep.ok.inj (adm.parsed.symm.trans hparse)).1
  cases (SvmStep.ok.inj (adm.next0.symm.trans hcursor)).1
  cases (SvmStep.ok.inj (adm.next1.symm.trans hcursor_1)).1
  cases (SvmStep.ok.inj (adm.next2.symm.trans hcursor_2)).1
  cases (SvmStep.ok.inj (adm.next3.symm.trans hcursor_3)).1
  cases (SvmStep.ok.inj (adm.next4.symm.trans hcursor_4)).1
  cases (SvmStep.ok.inj (adm.next5.symm.trans hcursor_5)).1
  cases (SvmStep.ok.inj (adm.next6.symm.trans hcursor_6)).1
  cases (SvmStep.ok.inj (adm.next7.symm.trans hcursor_7)).1
  cases (SvmStep.ok.inj (adm.next8.symm.trans hcursor_8)).1
  assumption

theorem dep_prefix_pfl_eq {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400)
    (hSpPflK : SpanValid (AccountView.keyPtr a.vaultPfl) 32)
    (hSpV : SpanValid a.vault.dataPtr PvOff.size)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    readPubkey s (AccountView.keyPtr a.vaultPfl) =
      readPubkey s (a.vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold depositPrefix at run
  obtain ⟨opt, u, hOpt, run⟩ := (bind_ok_iff ..).mp run
  have hP1 : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [hP1 s opt u hOpt] at run
  obtain ⟨sl, u1, hClk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨cnt, u2, hCnt, _⟩ := (bind_ok_iff ..).mp run
  unfold pvDepositMktCount at hCnt
  svm_symexec hCnt 4
  have hEqU1 : readPubkey u1 (AccountView.keyPtr a.vaultPfl) =
      readPubkey u1 (a.vault.dataPtr + PvOff.vaultPortfolio) := hreq
  have hLo := room.1
  have hClkMem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u1.mem x = s.mem x := fun x hx =>
    (DoStep.do_getSlot_ok (by omega) room.2
      (AbstractVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)).2.2.2.1 x (Nat.not_lt.mpr hx)
  have hEqPk {p : Ptr} (hAb : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey u1 p = readPubkey s p :=
    readPubkey_eq_of_memEqRange hNW (fun x hx => by
      unfold inSpan at hx
      exact hClkMem x (by omega))
  have hVP := hSpV.subspan (off := PvOff.vaultPortfolio) (subSz := 32) (by decide)
  have h1 := hEqPk hSpPflK.1 (Nat.le_of_lt hSpPflK.2)
  have h2 := hEqPk hVP.1 (Nat.le_of_lt hVP.2)
  exact h1.symm.trans (hEqU1.trans h2)

theorem slot0_readPubkey_pre {progId vaultKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {n : Nat} (b : TxSlotBundle c metas sg ix progId n) (hn : 0 < n)
    (hNd0 : b.nonDup ⟨0, hn⟩ = true) (hK0 : b.key ⟨0, hn⟩ = vaultKey)
    (hSz0 : (b.acct ⟨0, hn⟩).data.size = PvOff.size.toNat)
    (off : UInt64) (hFit : off.toNat + 32 ≤ PvOff.size.toNat) :
    readPubkey (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) (b.dataPtr 0 + off) =
      byteArrayReadPubkey (c.acctOrEmpty vaultKey).data off.toNat := by
  let s0 := serializeTxWithLinkedCpi c metas sg ix progId hCpi linked
  have hW (k : Nat) (hk : k < 4) :
      s0.readU64 (b.dataPtr 0 + off + UInt64.ofNat (8 * k)) =
        byteArrayReadU64 (c.acctOrEmpty vaultKey).data (off.toNat + 8 * k) := by
    have hS := serializeTx_slot_readU64 c metas sg ix progId b.hB
      (Nat.lt_of_lt_of_le hn b.hLen) (b.hNonDup ⟨0, hn⟩ hNd0) (off.toNat + 8 * k)
      (by change off.toNat + 8 * k + 8 ≤ (b.acct ⟨0, hn⟩).data.size
          rw [hSz0]
          omega)
    have hOffEq : b.dataPtr 0 + off + UInt64.ofNat (8 * k) =
        b.dataPtr 0 + UInt64.ofNat (off.toNat + 8 * k) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [hOffEq]
    have hRdEq : s0.readU64 (b.dataPtr 0 + UInt64.ofNat (off.toNat + 8 * k)) =
        (serializeTx c metas sg ix progId).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
            UInt64.ofNat (off.toNat + 8 * k)) := rfl
    rw [hRdEq, hS]
    have hM0 : (metas[0]'(Nat.lt_of_lt_of_le hn b.hLen)).key = vaultKey := hK0
    rw [hM0]
  unfold readPubkey byteArrayReadPubkey
  have h0 := hW 0 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  exact congr (congr (congr (congrArg Pubkey.mk h0) (hW 1 (by decide))) (hW 2 (by decide))) (hW 3 (by decide))

#print axioms validInput_linkedCpi
#print axioms dep_dispatch_to_handler
#print axioms dep_handler_perc_eq
#print axioms dep_prefix_pfl_eq
#print axioms slot0_readPubkey_pre

end Percolator.Verify.AbstractVaultQueueCpiDepKeys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiDepKeys."
