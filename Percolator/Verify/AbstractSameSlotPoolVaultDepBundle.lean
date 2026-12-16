import Percolator.Verify.AbstractSameSlotPoolVaultDepHelper

/-!
Bundle construction and admission-derived account/span metadata for
`PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDepBundle

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

theorem dep_pricing_linked {vData : Ptr} {amount total nav minted newTotal : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPricing at run
  svm_symexec +split run
  · subst t
    rfl
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl

structure DepPreBundle {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (a : DepositAccounts)
    (b : TxSlotBundle c metas signers ix progId 10) : Prop where
  nd : ∀ i, b.nonDup i = true
  epool : a.vault = b.slotPtr 0
  erec : a.receipt = b.slotPtr 1
  eowner : a.depositor = b.slotPtr 2
  etoken : a.depositorTok = b.slotPtr 3
  edex : a.dex = b.slotPtr 4
  epfl : a.vaultPfl = b.slotPtr 5
  emint : a.mint = b.slotPtr 6
  evault : a.dexVault = b.slotPtr 7
  etokProg : a.tokProg = b.slotPtr 8
  ecore : a.percProg = b.slotPtr 9
  eprog : a.progId = b.progIdPtr
  nNat : a.n.toNat = (txAccSpecs c metas signers).length
  poolOwned : (b.acct 0).owner = progId
  recOwned : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  wrPool : TxCommitFrame.WritableSlot b 0
  wrRec : TxCommitFrame.WritableSlot b 1
  poolSpan : SpanValid a.vault.dataPtr PvOff.size
  recSpan : SpanValid a.receipt.dataPtr PvRecOff.size
  sep : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  pKey : SpanValid a.vault.keyPtr 32
  oKey : SpanValid a.depositor.keyPtr 32
  pkSep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32
  okSep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32

theorem dep_pre_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (adm : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepPreBundle a b := by
  obtain ⟨b, nd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpid⟩ := deposit_bundle bounds adm
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have hn : a.n = UInt64.ofNat (txAccSpecs c metas signers).length :=
    (congrArg Prod.fst (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans adm.parsed)).1).symm
  have hmem : (serializeTxWithCpi c metas signers ix progId hCpi).mem = b.sPre.mem := rfl
  have hdr (i : Fin 10) : AccMemUnchanged b.sPre
      (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr i.val) 88 :=
    fun _ _ => rfl
  have hprog := progId_read_of_mem b (by decide) (nd 0) hmem
  have hlen0 : (b.acct 0).data.size = PvOff.size.toNat :=
    slot_size_eq_of_hdr b (nd 0) (hdr 0) (by simpa only [Fin.val_zero, h0] using adm.poolLength)
  have hlen1 : (b.acct 1).data.size = PvRecOff.size.toNat :=
    slot_size_eq_of_hdr b (nd 1) (hdr 1) (by simpa only [Fin.val_one, h1] using adm.recLength)
  obtain ⟨ps, rs, sep, pk, ok, pks, oks⟩ := deposit_bundle_layout b nd h0 h1 h2
    (Nat.le_of_eq hlen0.symm) (Nat.le_of_eq hlen1.symm)
  exact ⟨b, nd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpid,
    by rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64],
    slot_owner_of_hdr b (nd 0) (hdr 0) (Eq.trans (by
      simpa only [Fin.val_zero, h0, hpid] using adm.poolOwned) hprog),
    slot_owner_of_hdr b (nd 1) (hdr 1) (Eq.trans (by
      simpa only [Fin.val_one, h1, hpid] using adm.recOwned) hprog),
    hlen0, hlen1,
    slot_writable_of_mem b (nd 0) hmem (by simpa only [Fin.val_zero, h0] using adm.wp),
    slot_writable_of_mem b (nd 1) hmem (by simpa only [Fin.val_one, h1] using adm.wr),
    ps, rs, sep, pk, ok, pks, oks⟩

theorem dep_frame_dirty {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {staged : SvmState}
    {b : TxSlotBundle c metas signers ix progId 10} (nd : ∀ i, b.nonDup i = true)
    (ps : (b.acct 0).data.size = PvOff.size.toNat) (rs : (b.acct 1).data.size = PvRecOff.size.toNat)
    (fr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x)) :
    MemStackOr b.sPre staged (b.inDirtyDataSlots [0, 1]) :=
  fr.weaken fun x hx => hx.elim
    (fun h0 => AccountFrameAuto.inDirtyDataSlots_of_field b (i := 0) (off := 0) (size := PvOff.size)
      (by decide) (nd 0) (Nat.le_of_eq ps.symm) x (by rwa [u64_add_0]))
    (fun h1 => AccountFrameAuto.inDirtyDataSlots_of_field b (i := 1) (off := 0) (size := PvRecOff.size)
      (by decide) (nd 1) (Nat.le_of_eq rs.symm) x (by rwa [u64_add_0]))

end Percolator.Verify.AbstractSameSlotPoolVaultDepBundle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDepBundle."
