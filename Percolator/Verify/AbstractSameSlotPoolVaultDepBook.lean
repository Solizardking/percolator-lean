import Percolator.Verify.AbstractSameSlotPoolVaultDepBundle

/-!
Bookkeeping stage (`initial → staged`) for `PercolatorVault` Op 2 (`DepositVault`)
in Issue #138: proves the pre-CPI frame, pool timing preservation, and receipt clock
field readbacks on `staged`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDepBook

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolTrace Percolator.Verify.AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg Percolator.Verify.AbstractSameSlotPoolVaultDepHelper
open Percolator.Verify.AbstractSameSlotPoolVaultDepBundle
structure DepStaged (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (a : DepositAccounts) (accs : Ptr)
    (staged : SvmState) (b : TxSlotBundle c metas signers ix p.program 10) : Prop where
  pre : DepPreBundle a b
  frame : MemStackOr b.sPre staged
    (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x)
  room : MathSpecs.StackRoom staged 1209
  cfg : DepCfg (serializeTxWithCpi c metas signers ix p.program hCpi) staged
  table : staged.readU64 (accs + 0) = a.dex ∧ staged.readU64 (accs + 8) = a.vaultPfl ∧
    staged.readU64 (accs + 16) = a.depositor ∧ staged.readU64 (accs + 24) = a.depositorTok ∧
    staged.readU64 (accs + 32) = a.mint ∧ staged.readU64 (accs + 40) = a.dexVault ∧
    staged.readU64 (accs + 48) = a.tokProg
  outFrame : AgaveAuto.AccountFrame c (commitTx c metas signers staged)
    (fun k => k = b.key 0 ∨ k = b.key 1)
  tim : timing p (commitTx c metas signers staged) = timing p c
  recLast : staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot) = c.slot
  recPend : staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
    (if (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
      else (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
        (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
  recUnl : staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) =
    (if (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) == 0 then 0
      else (serializeTxWithCpi c metas signers ix p.program hCpi).readU64
        (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot))
  recExist : (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
      (b.dataPtr 1 + PvRecOff.magic) ≠ 0 →
    staged.readU32 (b.dataPtr 1 + PvRecOff.magic) =
      (serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (b.dataPtr 1 + PvRecOff.magic) ∧
    readPubkey staged (b.dataPtr 1 + PvRecOff.vault) =
      readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
        (b.dataPtr 1 + PvRecOff.vault) ∧
    readPubkey staged (b.dataPtr 1 + PvRecOff.owner) =
      readPubkey (serializeTxWithCpi c metas signers ix p.program hCpi)
        (b.dataPtr 1 + PvRecOff.owner)

theorem dep_bookkeeping_same_slot {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {amount minOut slot nav minted total accs : UInt64}
    {initialized preState priced written staged : SvmState}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (adm : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi))
    (init : depositInit a
      ((serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (a.receipt.dataPtr + PvRecOff.magic))
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () initialized)
    (pre : depositPrefix a amount initialized = .ok (minOut, slot, nav) preState)
    (price : depositPricing a.vault.dataPtr amount
      (preState.readU64 (a.vault.dataPtr + PvOff.totalShares)) nav preState =
      .ok (minted, total) priced)
    (write : pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr
      ((serializeTxWithCpi c metas signers ix p.program hCpi).readU32
        (a.receipt.dataPtr + PvRecOff.magic) != 0)
      slot amount minted total priced = .ok () written)
    (table : depTable a written = .ok accs staged) :
    ∃ b : TxSlotBundle c metas signers ix p.program 10,
      DepStaged p c metas signers ix hCpi a accs staged b := by
  obtain ⟨b, pb⟩ := dep_pre_bundle bounds adm
  generalize hInitEq : serializeTxWithCpi c metas signers ix p.program hCpi = initial at *
  have hmem : initial.mem = b.sPre.mem :=
    hInitEq ▸ serializeTxWithCpi_mem c metas signers ix p.program hCpi
  have hsp : initial.stackSp = STACK_MEM_HI := hInitEq ▸ rfl
  have hslot : initial.slot = c.slot := hInitEq ▸ rfl
  have hInit := dep_init_extra pb.poolSpan pb.recSpan pb.sep pb.pKey pb.oKey pb.pkSep pb.okSep init
  have hLo : 3673 ≤ initialized.stackSp.toNat ∧ initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hInit.2.1, hsp]
    decide
  have hRoomI : MathSpecs.StackRoom initialized 2400 := ⟨by omega, hLo.2⟩
  have hPre := dep_prefix_spec hRoomI (by rw [pb.nNat, txAccSpecs_length]
                                          exact bounds.1) adm.count pre
  have hRoomP : MathSpecs.StackRoom preState 8 :=
    ⟨by have := hPre.2.2.1.1
        omega,
     Nat.le_trans hPre.2.2.1.2 hLo.2⟩
  have hPrice := deposit_pricing_spec hRoomP price
  have hApply := dep_apply_extra pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) write
  have hApplyF := deposit_apply_fields pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) write
  have hRoomW : MathSpecs.StackRoom written 56 := by
    rw [MathSpecs.StackRoom, hApply.2.1]
    have h1 := hPrice.1.1
    have h2 := hPre.2.2.1.1
    exact ⟨by omega, Nat.le_trans hPrice.1.2 hRoomP.2⟩
  have hTab := dep_table_spec hRoomW table
  have hRoomS : MathSpecs.StackRoom staged 1209 := by
    have h1 := hTab.2.1.1
    have h2 := hPrice.1.1
    have h3 := hPre.2.2.1.1
    have h4 : written.stackSp.toNat = priced.stackSp.toNat := congrArg UInt64.toNat hApply.2.1
    exact ⟨by omega, Nat.le_trans hTab.2.1.2 hRoomW.2⟩
  have hFrInit : MemStackOr initial staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) := by
    have f1 : MemStackOr initial initialized
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hInit.1.weaken (fun _ hx => Or.inr (by simpa only [pb.erec, TxSlotBundle.dataPtr] using hx))
    have f4 : MemStackOr priced written
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hApply.1.weaken (fun _ hx => by
        rw [pb.epool, pb.erec] at hx
        exact hx.symm)
    exact ((((f1.then_stack (hPre.2.1.to_memStackOr hRoomI.2)).then_stack
      (hPrice.2.1.to_memStackOr hRoomP.2)).trans f4).then_stack
      (hTab.1.to_memStackOr hRoomW.2)).weaken (fun _ h => h.elim id id)
  have hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
    fun x hx => (hFrInit x hx).trans (congrFun hmem x)
  have hCfg : DepCfg initial staged :=
    ⟨hTab.2.2.1.1.trans (hApply.2.2.1.1.trans (hPrice.2.2.1.trans
      (hPre.2.2.2.1.trans hInit.2.2.2.1.1))),
     hTab.2.2.1.2.trans (hApply.2.2.1.2.trans ((dep_pricing_linked hRoomP price).trans
      (hPre.2.2.2.2.trans hInit.2.2.2.1.2)))⟩
  have hClTab : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged staged written q n :=
    fun hsp => (hTab.1.accMemUnchanged (Nat.le_trans hRoomW.2 hsp.1) (fun _ _ h => h)).symm
  have hClPP : ∀ {q n : Ptr}, SpanValid q n → AccMemUnchanged priced initialized q n := fun hsp =>
    ((hPre.2.1.accMemUnchanged (Nat.le_trans hRoomI.2 hsp.1) (fun _ _ h => h)).trans
      (hPrice.2.1.accMemUnchanged (Nat.le_trans hRoomP.2 hsp.1) (fun _ _ h => h))).symm
  have hFrDirty := dep_frame_dirty pb.nd pb.poolSize pb.recSize hFr
  have hOut : AgaveAuto.AccountFrame c (commitTx c metas signers staged)
      (fun k => k = b.key 0 ∨ k = b.key 1) :=
    deposit_pre_commit_frame (pb.nd 0) (pb.nd 1) (Nat.le_of_eq pb.poolSize.symm)
      (Nat.le_of_eq pb.recSize.symm) hmem hFrInit
  have hTim : timing p (commitTx c metas signers staged) = timing p c := by
    by_cases hk0 : p.key = b.key 0
    · have hrb := (TxCommitFrame.readback_of_header pb.wrPool
        (b.hdr_unchanged_of_inDirtyDataSlots hFrDirty (pb.nd 0))).1
      have hPool (off : UInt64) (hf : off.toNat + 8 ≤ 304)
          (keep : written.readU64 (a.vault.dataPtr + off) = priced.readU64 (a.vault.dataPtr + off)) :
          byteArrayReadU64 ((commitTx c metas signers staged).acctOrEmpty (b.key 0)).data off.toNat =
            byteArrayReadU64 (b.acct 0).data off.toNat := by
        rw [slot_post_readU64 b (pb.nd 0) hrb (fun _ _ => rfl) off (pb.poolSize.symm ▸ hf),
          ← slot_pre_readU64 b (pb.nd 0) hmem off (pb.poolSize.symm ▸ hf), TxSlotBundle.dataPtr,
          Fin.val_zero, ← pb.epool]
        exact ((hClTab pb.poolSpan).readU64 pb.poolSpan hf).trans (keep.trans
          (((hClPP pb.poolSpan).readU64 pb.poolSpan hf).trans
          ((hInit.1.accMemUnchanged pb.poolSpan (fun _ hx => not_inSpan_of_spansDisjoint
            (spansDisjoint_symm pb.sep) hx)).readU64 pb.poolSpan hf).symm))
      unfold timing
      simp only [hk, hk0]
      rw [hPool _ (by decide) hApply.2.2.2.1, hPool _ (by decide) hApply.2.2.2.2.1]
      rfl
    · by_cases hk1 : p.key = b.key 1
      · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
        obtain ⟨v, hv, _, hvsz, _⟩ := hInv.vaultLive
        have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
          change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
          rw [← hk1, Chain.acctOrEmpty, hv]
          exact hvsz
        exact absurd (hsz.symm.trans pb.recSize) (by decide)
      · exact timing_eq_of_frame hOut (fun hc => hc.elim hk0 hk1)
  have hRecLast := ((hClTab pb.recSpan).readU64 pb.recSpan (by decide)).trans
    (hApply.2.2.2.2.2.2.2.1.trans (hPre.1.trans (hInit.2.2.1.trans hslot)))
  have hRecPend := ((hClTab pb.recSpan).readU64 pb.recSpan (by decide)).trans
    (hApply.2.2.2.2.2.1.trans
    (((hClPP pb.recSpan).readU64 pb.recSpan (by decide)).trans hInit.2.2.2.2.1))
  have hRecUnl := ((hClTab pb.recSpan).readU64 pb.recSpan (by decide)).trans
    (hApply.2.2.2.2.2.2.1.trans
    (((hClPP pb.recSpan).readU64 pb.recSpan (by decide)).trans hInit.2.2.2.2.2.1))
  have hRecExist : initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) ≠ 0 →
      staged.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
        initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
      readPubkey staged (a.receipt.dataPtr + PvRecOff.vault) =
        readPubkey initial (a.receipt.dataPtr + PvRecOff.vault) ∧
      readPubkey staged (a.receipt.dataPtr + PvRecOff.owner) =
        readPubkey initial (a.receipt.dataPtr + PvRecOff.owner) := by
    intro hne
    rw [← hInit.2.2.2.2.2.2 hne]
    exact ⟨((hClTab pb.recSpan).readU32 pb.recSpan (by decide)).trans
        (hApplyF.2.2.2.2.2.1.trans ((hClPP pb.recSpan).readU32 pb.recSpan (by decide))),
      ((hClTab pb.recSpan).readPubkey pb.recSpan (by decide)).trans
        (hApplyF.2.2.2.2.2.2.trans ((hClPP pb.recSpan).readPubkey pb.recSpan (by decide))),
      ((hClTab pb.recSpan).readPubkey pb.recSpan (by decide)).trans
        (hApply.2.2.2.2.2.2.2.2.trans ((hClPP pb.recSpan).readPubkey pb.recSpan (by decide)))⟩
  rw [pb.erec] at hRecLast hRecPend hRecUnl hRecExist
  subst hInitEq
  exact ⟨b, pb, hFr, hRoomS, hCfg, hTab.2.2.2, hOut, hTim, hRecLast, hRecPend, hRecUnl, hRecExist⟩

end Percolator.Verify.AbstractSameSlotPoolVaultDepBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDepBook."
