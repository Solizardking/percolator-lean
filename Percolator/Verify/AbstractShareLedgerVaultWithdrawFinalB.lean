import Percolator.Verify.AbstractShareLedgerVaultWithdrawFinalA
namespace Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open LeanSVM.Verify.TxCommitFrame
/-- A positive payout preserves any ledger already holding on the pre-CPI committed state. -/
theorem withdraw_payment_effects {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {u t : SvmState}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat) (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i) (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (frame : MemStackOr b.sPre u (withdrawFootprint b)) (positive : payout > 0)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    (∀ {vault : Pubkey} {keys : List Pubkey} {dead : Nat},
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers u) →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t)) ∧
    (∀ key acc, (commitTx c metas signers u).accts key = some acc → acc.owner = progId →
      ∃ acc', (commitTx c metas signers t).accts key = some acc' ∧ TakeoverAccountEq acc acc') := by
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  let idx (j : Fin 11) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have slot (j : Fin 11) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have capacity : L.Capacity u := by
    intro i
    rw [entryLengths i]
    exact Nat.le_add_right _ _
  obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, handlerStage, linkedStage⟩ :=
    withdraw_pos_payout_execution positive (by omega) hi run
  have low := stack.1
  have high := stack.2
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, staged.readU64 (accs + k) = L.slotPtr i := by
    intro k member
    have hit : staged.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
          (fun off => staged.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.cons.injEq, and_true] at bindings
    obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := bindings
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq
    · exact ⟨idx 4, eq.trans dex⟩
    · exact ⟨idx 5, eq.trans pfl⟩
    · exact ⟨idx 6, eq.trans auth⟩
    · exact ⟨idx 3, eq.trans dest⟩
    · exact ⟨idx 7, eq.trans mint⟩
    · exact ⟨idx 8, eq.trans dv⟩
    · exact ⟨idx 9, eq.trans tok⟩
  have capStage := originalSlot_capacity_of_stack_frame prep capacity
  have lengths (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
      (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
    have before := takeover_stack_readback i Pubkey.zero false capacity prep
    have size := congrArg ByteArray.size before.2
    simp only [readChainAcctFromSlot_size] at size
    change (staged.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = _ at size
    have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
      change L.slotPtr i + ABI.accLamportsOffset + 8 = _
      rw [u64_add_assoc]
      rfl
    rw [addr, size]
    have entry : (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := entryLengths i
    rw [addr] at entry
    exact entry
  obtain ⟨buf, called, wire, ok, scratch, opcode, _⟩ := withdraw_cpi_decode_trail
    (by omega) (by omega) slots trailing trailLength (takeover_trail_path_stack prep trailPath)
    trailSlots lengths transfer
  let call : CpiCallArgs := ⟨buf, buf + 280, 7 + nm, buf + 1136 + 56, 1⟩
  have cfg := withdraw_transfer_config a.percProg mk accs payout a.vault.keyPtr nm bump staged () t transfer
  have callCfg := takeover_call_config ok.run
  have noLinked : called.linkedCalleeProgs = [] := by
    rw [← callCfg.2.1, cfg.2]
    exact linkedStage.trans unlinked
  have direct : cpiModeOf called (call.inv called) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have stageHandler : staged.cpiHandler = hCpi := handlerStage.trans handler
  have callEnv : CpiAgaveTxStrict progId L called.cpiHandler := by
    rw [scratch.handler, stageHandler]
    exact env
  have step : OriginalSlotCall L call called t := by
    apply originalSlot_call_of_wire wire _ ok direct callEnv.2
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have scratchFrame : MemStackOr staged called (fun _ => False) := by
    intro x outside
    apply scratch.agreeAccMem (by omega)
    exact Nat.le_of_not_gt (fun low => outside (Or.inl low))
  have reject : defaultCpiHandler called.mem (call.inv called) = (1, called.mem) := by
    have table := pointers
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at table
    have dexEqS := table.1
    have pfl := table.2.1
    have dexBinding : a.dex = b.slotPtr 4 := by
      simp only [List.cons.injEq, and_true] at bindings
      exact bindings.2.2.2.2.1
    have pflBinding : a.vaultPfl = b.slotPtr 5 := by
      simp only [List.cons.injEq, and_true] at bindings
      exact bindings.2.2.2.2.2.1
    have infoLength : (expectedCpiInfo staged (buf + 280 + 56) a.vaultPfl).dataLen ≠ 165 := by
      intro equal
      have nat := congrArg UInt64.toNat equal
      have hdr := (withdraw_pre_cpi_facts b nd frame).1 5
      have before := takeover_stack_readback (idx 5) Pubkey.zero false capacity prep
      have same := congrArg ByteArray.size before.2
      simp only [readChainAcctFromSlot_size] at same
      change (staged.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
        (u.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat at same
      apply pflSize
      change (staged.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat = 165 at nat
      rw [pflBinding, same] at nat
      exact hdr.2.symm.trans nat
    have hKeySlot (i : Fin 11) (hne1 : i ≠ 1) (hne2 : i ≠ 2) :
        accKey called (b.slotPtr i.val) = b.key i := by
      have hiInfo := b.slot_info (nd i)
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have kOff : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
        rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
          rw [h8]
          omega), h8]
      have allFrame := frame.trans (prep.trans_same scratchFrame)
      have rd := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val))
        (s1 := called) (s2 := b.sPre) (by omega) fun x hx => by
          apply allFrame x
          intro bad
          rcases bad with hLo | (hFoot | hFalse)
          · have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            unfold inSpan at hx
            omega
          · have h32 : (32 : UInt64).toNat = 32 := rfl
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hIn88 : inSpan (b.slotPtr i.val) 88 x := by
              unfold inSpan at hx ⊢
              omega
            unfold withdrawFootprint at hFoot
            rcases hFoot with hDirty | hLam1 | hLam2
            · rcases hDirty with ⟨j, _, nj, hData⟩
              have hjInfo := b.slot_info nj
              have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
                dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
              change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at hData
              unfold inSpanNat at hData
              rw [dp] at hData
              unfold inSpan at hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              by_cases eqj : j = i
              · subst j
                omega
              · have disj := slotDisjoint eqj nj (nd i)
                unfold SlotDisjoint at disj
                change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
                omega
            · have disj := slotDisjoint hne1.symm (nd 1) (nd i)
              unfold SlotDisjoint at disj
              have h1Info := b.slot_info (nd 1)
              have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have h8' : (8 : UInt64).toNat = 8 := rfl
              change inSpan (b.slotPtr (1 : Fin 11).val + ABI.accLamportsOffset) 8 x at hLam1
              have lOff : (b.slotPtr (1 : Fin 11).val + ABI.accLamportsOffset).toNat =
                  (b.slotPtr (1 : Fin 11).val).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by
                  rw [h72]
                  omega), h72]
              unfold inSpan at hLam1 hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
              omega
            · have disj := slotDisjoint hne2.symm (nd 2) (nd i)
              unfold SlotDisjoint at disj
              have h2Info := b.slot_info (nd 2)
              have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have h8' : (8 : UInt64).toNat = 8 := rfl
              change inSpan (b.slotPtr (2 : Fin 11).val + ABI.accLamportsOffset) 8 x at hLam2
              have lOff : (b.slotPtr (2 : Fin 11).val + ABI.accLamportsOffset).toNat =
                  (b.slotPtr (2 : Fin 11).val).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by
                  rw [h72]
                  omega), h72]
              unfold inSpan at hLam2 hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
              omega
          · cases hFalse
      exact rd.trans hiInfo.2.2.2.1
    have hNe45 : memEq32 called.mem (AccountView.keyPtr a.dex) (AccountView.keyPtr a.vaultPfl) = false := by
      rw [Bool.eq_false_iff]
      intro hEq
      have hpk := (memEq32_iff_readPubkey called _ _).mp hEq
      change accKey called a.dex = accKey called a.vaultPfl at hpk
      rw [dexBinding, pflBinding] at hpk
      change accKey called (b.slotPtr (4 : Fin 11).val) = accKey called (b.slotPtr (5 : Fin 11).val) at hpk
      rw [hKeySlot 4 (by decide) (by decide), hKeySlot 5 (by decide) (by decide)] at hpk
      exact b.key_ne (by decide : (4 : Fin 11) ≠ 5) (nd 4) (nd 5) hpk
    apply withdraw_default_rejects_portfolio wire.dataLen opcode
    intro dex' pfl' rest' hRes
    unfold resolveDefaultCpiInfos at hRes
    split at hRes
    · cases hRes
    · have hInfos := wire.infos
      change (call.inv called).infos = expectedCpiInfosList staged (buf + 280)
        ([staged.readU64 (accs + 0), staged.readU64 (accs + 8), staged.readU64 (accs + 16),
          staged.readU64 (accs + 24), staged.readU64 (accs + 32), staged.readU64 (accs + 40),
          staged.readU64 (accs + 48)] ++ trails) at hInfos
      have hMetas := wire.metas
      change decodeCpiMetas called.mem (call.inv called).metasPtr (call.inv called).metasLen.toNat =
        expectedCpiMetasList
          ([(staged.readU64 (accs + 0), 1, 0), (staged.readU64 (accs + 8), 1, 0),
            (staged.readU64 (accs + 16), 0, 1), (staged.readU64 (accs + 24), 1, 0),
            (staged.readU64 (accs + 32), 0, 0), (staged.readU64 (accs + 40), 1, 0),
            (staged.readU64 (accs + 48), 0, 0)] ++ trails.map (fun a => (a, 0, 0))) at hMetas
      rw [hMetas, hInfos, dexEqS, pfl] at hRes
      dsimp only [List.cons_append] at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr =
          AccountView.keyPtr a.dex from rfl, memEq32_self] at hRes
      dsimp only at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr =
          AccountView.keyPtr a.dex from rfl, hNe45] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280 + 56) a.vaultPfl).keyPtr =
          AccountView.keyPtr a.vaultPfl from rfl, memEq32_self] at hRes
      dsimp only at hRes
      generalize resolveCpiMetaInfos _ _ _ = resTl at hRes
      cases resTl with
      | none => cases hRes
      | some tl =>
        have hm := (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1
        rw [← hm]
        exact infoLength
  exact ⟨fun ledger => withdraw_call_commit_preserves b.hB callEnv.1 step capacity
    (prep.trans_same scratchFrame) reject ledger,
    withdraw_call_commit_owned b.hB callEnv.1 step capacity (prep.trans_same scratchFrame)⟩
/-- The single checked Core invocation of a paying withdrawal preserves the ledger written before it. -/
theorem withdraw_payment_preserves_shared {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat) (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i) (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (ledger : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers u))
    (frame : MemStackOr b.sPre u (withdrawFootprint b)) (positive : payout > 0)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) :=
  ⟨keys, (withdraw_payment_effects b nd bindings handler unlinked room hi trailing trailLength trailPath
    trailSlots entryLengths pflSize env frame positive run).1 ledger⟩
end Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal."
