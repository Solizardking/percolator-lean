import Percolator.Verify.AbstractShareLedgerVaultDepositE
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
private theorem deposit_slots_metadata {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {a : DepositAccounts} {initial : SvmState} (b : TxSlotBundle c metas signers ix progId 10)
    (slots : DepositSlots b a) (initialMem : initial.mem = b.sPre.mem)
    (admission : DepositAdmission a ACC_MEM_LO initial) (pid : readPubkey initial a.progId = progId) :
    (b.acct 0).owner = progId ∧ (b.acct 1).owner = progId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      TxCommitFrame.WritableSlot b 0 ∧ TxCommitFrame.WritableSlot b 1 := by
  have hdr (i : Fin 10) := deposit_serial_header b i (slots.nd i) initialMem
  have sizeNat (i : Fin 10) := deposit_size_nat b i (slots.nd i)
  have h0Len := (hdr 0).2.2
  have h1Len := (hdr 1).2.2
  simp only [Fin.val_zero] at h0Len
  simp only [Fin.val_one] at h1Len
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨slots.nd i, (b.slot_info (slots.nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  exact ⟨(hdr 0).2.1.symm.trans ((slots.pool ▸ admission.poolOwned).trans pid),
    (hdr 1).2.1.symm.trans ((slots.receipt ▸ admission.recOwned).trans pid),
    (sizeNat 0).symm.trans (congrArg UInt64.toNat (h0Len ▸ slots.pool ▸ admission.poolLength)),
    (sizeNat 1).symm.trans (congrArg UInt64.toNat (h1Len ▸ slots.receipt ▸ admission.recLength)),
    writable 0 (slots.pool ▸ admission.wp), writable 1 (slots.receipt ▸ admission.wr)⟩
theorem deposit_serial_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {initial : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (admission : DepositAdmission a ACC_MEM_LO initial) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepositBundleFacts b a := by
  obtain ⟨b, slots⟩ := deposit_bundle bounds (initialEq ▸ admission)
  have initialMem : initial.mem = b.sPre.mem := initialEq ▸ rfl
  have pid : readPubkey initial a.progId = progId := by
    rw [slots.program, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = progId
    exact serializeTx_progId_eq c metas signers ix progId bounds
  have countBound : a.n.toNat ≤ 255 := by
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
    have parsed := initialEq ▸ admission.parsed
    have eq := congrArg Prod.fst (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans parsed)).1
    dsimp only at eq
    rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
    exact bounds.1
  obtain ⟨poolOwner, recOwner, poolSize, recSize, wp, wr⟩ := deposit_slots_metadata b slots initialMem admission pid
  exact ⟨b, slots, poolOwner, recOwner, poolSize, recSize, countBound, wp, wr⟩
theorem deposit_pre_data_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) {initial : SvmState}
    (nd : b.nonDup i = true) (mem : initial.mem = b.sPre.mem) :
    (b.acct i).data = readByteArray initial (b.dataPtr i.val) (b.acct i).data.size := by
  apply byteArray_ext_of_read_eq (readByteArray_size ..).symm
  intro off fit
  rw [byteArrayRead_readByteArray _ _ _ _ fit]
  exact ((b.slot_info nd).2.2.2.2.2.2.2.2.2 off fit).symm.trans (congrFun mem.symm _)
theorem deposit_post_data_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) {staged t : SvmState}
    (nd : b.nonDup i = true) (post : TxCommitFrame.SlotReadback b t i)
    (bytes : AccMemUnchanged staged t (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    ((commitTx c metas signers t).acctOrEmpty (b.key i)).data =
      readByteArray staged (b.dataPtr i.val) (b.acct i).data.size := by
  rw [post.data_eq]
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro off fit
  rw [readByteArray_size] at fit
  rw [byteArrayRead_readByteArray _ _ _ _ fit, byteArrayRead_readByteArray _ _ _ _ fit]
  have sizeNat := deposit_size_nat b i nd
  have off64 : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
    have := (b.slot_info nd).2.1
    change off < 2 ^ 64
    omega)
  apply (bytes _ ?_).symm
  rw [inSpan, sizeNat, u64_add_toNat_noWrap (by
    have := post.span_valid.2
    omega), off64]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left fit _⟩
theorem deposit_cpi_bridge {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {b : TxSlotBundle c metas signers ix progId 10} (bundle : DepositBundleFacts b a)
    {initial written staged t : SvmState} {minted total amount accs : UInt64}
    (bounds : AgaveTxBounds c metas signers ix) (_env : CpiAgaveStrict progId hCpi)
    (initialMem : initial.mem = (serializeTx c metas signers ix progId).mem)
    (initialEnv : CpiAgaveStrict progId initial.cpiHandler) (initialLinked : initial.linkedCalleeProgs = [])
    (room : MathSpecs.StackRoom initial 4000) (fields : DepositFields a initial staged minted total)
    (step : MathSpecs.StackStep initial staged 2464) (cfg : DepositCfg initial staged)
    (tableRoom : MathSpecs.StackRoom written 56) (tableRun : depositTable a written = .ok accs staged)
    (cpi : cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t) :
    (TxCommitFrame.SlotReadback b t 0 ∧ AccMemUnchanged staged t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size)) ∧
    (TxCommitFrame.SlotReadback b t 1 ∧ AccMemUnchanged staged t (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size)) ∧
    (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId pool (commitTx c metas signers t) k ↔ VaultRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have sl := bundle.slots
  have poolFits := Nat.le_of_eq bundle.poolSize.symm
  have recFits := Nat.le_of_eq bundle.recSize.symm
  have dirtyInitial : MemStackOr initial staged (b.inDirtyDataSlots [0, 1]) := by
    apply fields.frame.weaken
    intro x hit
    rw [sl.pool, sl.receipt] at hit
    rcases hit with hit | hit
    · exact ⟨0, by simp, sl.nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans poolFits (Nat.le_add_right _ _)) _)⟩
    · exact ⟨1, by simp, sl.nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩
  have headers (i : Fin 10) (_ : b.nonDup i = true) : AccMemUnchanged b.sPre staged (b.slotPtr i.val) 88 :=
    b.hdr_unchanged_of_inDirtyDataSlots (fun x out => (dirtyInitial x out).trans (congrFun initialMem x)) (sl.nd i)
  have mapped : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, sl.nd 4, sl.dex⟩
    · exact ⟨5, sl.nd 5, sl.pfl⟩
    · exact ⟨2, sl.nd 2, sl.owner⟩
    · exact ⟨3, sl.nd 3, sl.token⟩
    · exact ⟨6, sl.nd 6, sl.mint⟩
    · exact ⟨7, sl.nd 7, sl.vault⟩
    · exact ⟨8, sl.nd 8, sl.tokProg⟩
  have mems v (member : v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg]) :
      inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v member
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  have stagedRoom : MathSpecs.StackRoom staged 1209 :=
    ⟨by
        have := step.1
        have := room.1
        omega, Nat.le_trans step.2 room.2⟩
  have table := (deposit_table_spec tableRoom tableRun).2.2.2
  have nz : (1208 : UInt64) < staged.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := stagedRoom.1
    change 1208 < staged.stackSp.toNat
    omega)
  let entries := Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries
    a.dex a.vaultPfl a.depositor a.depositorTok a.mint a.dexVault a.tokProg
  let L : CpiBufLayout := ⟨staged.stackSp - 1208, staged.stackSp - 1208 + 40, staged.stackSp - 1208 + 280, entries,
    [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg], 0, 0⟩
  obtain ⟨u, wire, signed, _, wireCfg, op, frame⟩ := deposit_cpi_decode (stagedRoom.mono (by decide)) nz mems table cpi
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, wireCfg.2.2, cfg.2, initialLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have programWindow : AccWindow a.percProg := by
    rw [sl.core]
    exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (sl.nd 9)).mono (by
      change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have envU : CpiAgaveStrict progId u.cpiHandler := wire.handler ▸ cfg.1 ▸ initialEnv
  have foreign : accKey staged a.percProg ≠ progId := by
    have noSelf := envU.noSelf u.mem _ (CpiInvokeAuto.proposal _ u) signed.success
    have key := wire.programKey_window programWindow stagedRoom.2
    change readPubkey { mem := u.mem } _ = accKey staged a.percProg at key
    change readPubkey { mem := u.mem } _ ≠ progId at noSelf
    rwa [key] at noSelf
  have ownedRb (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) (oj : (b.acct j).owner = progId) :=
    cpi_noncallee_readback b j wire frame stagedRoom.2 wj headers mapped programWindow (by
      rw [(b.slot_hdr_info_of_unchanged wj.1 (headers j wj.1)).2.1, oj]
      exact Ne.symm foreign) direct
  have preMem : MemStackOr initial staged (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x) := by
    simpa only [sl.pool, sl.receipt, TxSlotBundle.dataPtr] using fields.frame
  have preFrame := deposit_pre_commit_frame (sl.nd 0) (sl.nd 1) poolFits recFits initialMem preMem
  have cpiFrame := wire.frameSlots signed b stagedRoom.2 (dirty := List.range 10) (fun v member _ _ => by
    obtain ⟨i, canon, eq⟩ := mapped v member
    exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, eq ▸ (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds initialMem (preMem.trans cpiFrame)
    apply AgaveAuto.SlotsAvoid.union
    · have avoid := deposit_pre_slots_avoid b (sl.nd 0) (sl.nd 1) poolFits recFits
      exact fun j hj canon clean x hit dirty =>
        avoid j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  refine ⟨ownedRb 0 bundle.wp bundle.poolOwner, ownedRb 1 bundle.wr bundle.recOwner,
    cpi_other_accounts (layout := vaultReceiptLayout) b 0 1 (by decide) sl.nd headers preFrame outside ?_⟩
  intro j writable
  by_cases owned : (b.acct j).owner = progId
  · exact Or.inl (ownedRb j writable owned)
  by_cases notCallee : accOwner staged (b.slotPtr j.val) ≠ accKey staged a.percProg
  · exact Or.inl (cpi_noncallee_readback b j wire frame stagedRoom.2 writable headers mapped
      programWindow notCallee direct)
  by_cases allowed : ∃ p, expectedCpiInfo staged p (b.slotPtr j.val) ∈ (L.call.inv u).infos ∧
      cpiMetaAllowsWrite u.mem (L.call.inv u) (expectedCpiInfo staged p (b.slotPtr j.val)) = true
  · obtain ⟨p, member, wrj⟩ := allowed
    have mem : inAccMem (b.slotPtr j.val) 88 := (WireAuto.CpiBufAuto.inAccMem_slot writable.1).mono (by omega)
    have calleeOwned := wire.owned_of_accOwner stagedRoom.2 (AccWindow.of_inAccMem mem)
      programWindow (Classical.not_not.mp notCallee)
    have header : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := fun x hx => by
      have lower := (b.slot_info writable.1).1
      have st : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := stagedRoom.2
      have hge : (b.slotPtr j.val).toNat ≤ x.toNat := hx.1
      exact (headers j writable.1 x hx).trans (wire.above x (by omega)).symm
    refine Or.inr ⟨owned, fun ⟨a', lookup, assigned, _, magic, _⟩ => ?_⟩
    have zero := deposit_cpi_commit_zero b j writable.1 header envU signed.run
      (vault_deposit_cpi_default_rejects wire.dataLen op) member wrj calleeOwned rfl rfl rfl
      (b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.2.1 owned lookup assigned
    change byteArrayReadU32 a'.data 0 = MAGIC_PVREC at magic
    rw [zero] at magic
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
  · exact Or.inl (cpi_readonly_readback b j wire signed stagedRoom.2 writable headers mapped
      (fun p member wrj => allowed ⟨p, member, wrj⟩))
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
