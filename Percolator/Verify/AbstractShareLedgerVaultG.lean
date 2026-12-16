import Percolator.Verify.AbstractShareLedgerVaultF
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps CpiInvokeAuto
open LeanSVM.CPI LeanSVM.Verify.DoStep
private theorem vault_info_byte_in_slot {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {info : CpiAccountInfo}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr} (nd : b.nonDup j = true) (high : STACK_MEM_HI.toNat ≤ x.toNat)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hit : cpiAccountWritableByte mem inv info x) :
    inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
  have sz := (b.slot_info nd).2.1
  have hdrEnd : (b.slotPtr j.val).toNat + 88 < 2 ^ 64 := by
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have op : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
    FrameAuto.ownerPtr_noWrap hdrEnd
  have lp : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 72 < 2 ^ 64
      omega)
  have len : (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
    rw [u64_add_assoc]
    exact FrameAuto.dataLenOffset_noWrap hdrEnd
  have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := FrameAuto.dataPtr_noWrap hdrEnd
  have size : info.dataLen.toNat = (b.acct j).data.size :=
    dataLen ▸ UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      omega)
  dsimp only [cpiAccountWritableByte] at hit
  rw [lamportsPtr, dataPtr, ownerPtr] at hit
  have : (8 : UInt64).toNat = 8 := rfl
  have : (32 : UInt64).toNat = 32 := rfl
  have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hit with h | ⟨_, h | small | h | ⟨_, h⟩⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · have : (info.infoPtr + 16).toNat ≤ x.toNat ∧ x.toNat < (info.infoPtr + 16).toNat + 8 := small
    exact False.elim (by omega)
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
private theorem vault_cpi_mem_frame {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    {W : Ptr → Prop} (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (safe : ∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨ W x) → ∀ info ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) info = true → ¬ cpiAccountWritableByte s.mem (call.inv s) info x) :
    MemStackOr s t W := by
  obtain ⟨_, _, _, _, callback, _⟩ := sysInvokeSignedC_ok0_elim
    call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s t run
  have canonical := vault_one_byte_cpi_external env short callback
  exact fun x hx => vault_cpi_mem_eq_of_safe env run canonical.2 canonical.1 (safe x hx)
private theorem vault_init_cpi_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 8) (nd : ∀ i, b.nonDup i = true)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {a : ChainAcct} {keys : List Pubkey} {dead : Nat}
    (old : c.accts (b.key 0) = some a) (size : a.data.size = PvOff.size.toNat)
    (zero : byteArrayReadU32 a.data 0 = 0) (writable : metaIsWritable metas (b.key 0) = true)
    (prep : MemStackOr b.sPre s (b.inDirtyDataSlots [0])) (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiInitPvPortfolio (b.slotPtr 6) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have hdr (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots prep (nd i))
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_init_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 2)) (bundle_accWindow b (nd 3)) (bundle_accWindow b (nd 4))) run
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have fullPrep : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) :=
    (prep.trans (fun x out => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => out (Or.inl h))))).weaken
      fun _ hit => hit.elim id False.elim
  have hdrU (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd i))
  let info (j : Fin 8) := expectedCpiInfo s (if j = 2 then call.infosPtr else call.infosPtr + 56) (b.slotPtr j.val)
  have cover : ∀ other ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) other = true →
      ∃ j : Fin 8, j ∈ [2, 3] ∧ other = info j := fun other member wr => by
    rw [wire.infos] at member
    simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact (vault_3acc_writable_absurd wire
        (Or.inr (by rw [(hdrU 2).1, (hdrU 4).1]
                    exact b.key_ne (by decide) (nd 2) (nd 4)))
        (Or.inr (by rw [(hdrU 3).1, (hdrU 4).1]
                    exact b.key_ne (by decide) (nd 3) (nd 4))) (Or.inl rfl) wr).elim
  have infoSmall (j : Fin 8) (member : j ∈ [2, 3]) : ((info j).infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have endBound := wire.infosEnd
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at endBound
    have second : (buf + 88 + 56).toNat = (buf + 88).toNat + 56 := by rw [u64_add_toNat_noWrap (by omega), h56]
    rcases (by simpa using member : j = 2 ∨ j = 3) with rfl | rfl
    · rw [show (info 2).infoPtr = buf + 88 from rfl, u64_add_toNat_noWrap (by omega), h16]
      omega
    · rw [show (info 3).infoPtr = buf + 88 + 56 from rfl, u64_add_toNat_noWrap (by omega), second, h16]
      omega
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  let dirty : List (Fin 8) := [2, 3].filter fun j =>
    cpiMetaAllowsWrite u.mem (call.inv u) (info j) && memEq32 u.mem (info j).ownerPtr (call.inv u).progKeyPtr
  let D : Pubkey → Prop := fun k => k = b.key 0 ∨ ∃ j ∈ dirty, k = b.key j
  let W := fun x => b.inDirtySlots (0 :: dirty.map Fin.val) x ∨
    inSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 3 + ABI.accLamportsOffset) 8 x
  have callFrame : MemStackOr u t W :=
    vault_cpi_mem_frame envU ok.run wire.dataLen fun x outside other member wr hit => by
      obtain ⟨j, memberJ, rfl⟩ := cover other member wr
      rcases hit with lam | ⟨owned, rest⟩
      · exact outside (Or.inr (Or.inr (by rcases (by simpa using memberJ : j = 2 ∨ j = 3) with rfl | rfl
                                          · exact Or.inl lam
                                          · exact Or.inr lam)))
      · have dj : j ∈ dirty := List.mem_filter.mpr ⟨memberJ, Bool.and_eq_true_iff.mpr ⟨wr, owned⟩⟩
        exact outside (Or.inr (Or.inl ⟨j, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, dj, rfl⟩), nd j,
          vault_info_byte_in_slot b j (nd j) (Nat.le_of_not_gt fun h => outside (Or.inl h))
            (infoSmall j memberJ) rfl rfl rfl (hdr j).2.2.1 (Or.inr ⟨owned, rest⟩)⟩))
  have allFrame : MemStackOr b.sPre t W := (fullPrep.trans callFrame).weaken fun _ hit => hit.elim
    (fun localWrite =>
      let ⟨j, m, nj, ins⟩ := b.inDirtyDataSlots_sub_inDirtySlots localWrite
      Or.inl ⟨j, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp m)), nj, ins⟩) id
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) D :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl allFrame
      ((AgaveAuto.SlotsAvoid.of_dirtySlots fun j member => by
        rcases List.mem_cons.mp member with eq | tail
        · exact Or.inl (congrArg b.key (Fin.ext eq))
        · obtain ⟨i, memberI, eq⟩ := List.mem_map.mp tail
          exact Or.inr ⟨i, memberI, congrArg b.key (Fin.ext eq.symm)⟩).union
        ((TypedSimpleWire.lamports_avoid b (nd 2)).union (TypedSimpleWire.lamports_avoid b (nd 3))))
  have foreign (j : Fin 8) (member : j ∈ dirty) : (b.acct j).owner ≠ progId := fun eq => by
    have ownEq := (memEq32_iff_memReadPubkey ..).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).2
    change accOwner u (b.slotPtr j.val) = readPubkey u (call.inv u).progKeyPtr at ownEq
    rw [(hdrU j).2.1] at ownEq
    exact envU.noSelf _ _ _ ok.success (ownEq.symm.trans eq)
  have oldNotMagic {r : ChainAcct} (hr : c.accts (b.key 0) = some r) {m : UInt32} (hm : (0 : UInt32) ≠ m)
      (hmag : byteArrayReadU32 r.data 0 = m) : False := by
    cases Option.some.inj (old.symm.trans hr)
    exact hm (zero.symm.trans hmag)
  have notForeign {j : Fin 8} (member : j ∈ dirty) {r : ChainAcct} (hr : c.accts (b.key j) = some r)
      (ow : r.owner = progId) : False := foreign j member (by
    change (c.acctOrEmpty (b.key j)).owner = progId
    rwa [AgaveAuto.acctOrEmpty_eq_of_lookup hr])
  have ro0 := (cpi_readonly_readback b 0 wire ok hi ⟨nd 0, writable⟩
    (fun i hi => b.hdr_unchanged_of_inDirtyDataSlots prep hi)
    (mem3 (fun a => ∃ i : Fin 8, b.nonDup i = true ∧ a = b.slotPtr i.val) ⟨2, nd 2, rfl⟩ ⟨3, nd 3, rfl⟩ ⟨4, nd 4, rfl⟩)
    (fun p mem => by
      rw [wire.infos] at mem
      have slotNe (j : Fin 8) (ne : (0 : Fin 8) ≠ j) (q : Ptr)
          (eq : expectedCpiInfo s p (b.slotPtr 0) = expectedCpiInfo s q (b.slotPtr j.val)) : False := by
        have keyEq : AccountView.keyPtr (b.slotPtr 0) = AccountView.keyPtr (b.slotPtr j.val) :=
          congrArg CpiAccountInfo.keyPtr eq
        have h01 : readPubkey s (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := (hdr 0).1
        rw [keyEq] at h01
        exact b.key_ne ne (nd 0) (nd j) (h01.symm.trans (hdr j).1)
      simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with eq | eq | eq
      · exact (slotNe 2 (by decide) _ eq).elim
      · exact (slotNe 3 (by decide) _ eq).elim
      · exact (slotNe 4 (by decide) _ eq).elim)).1
  refine vault_excluded_ledger accounts ?_ ?_ ?_ inv
  · rintro (eq | ⟨j, member, eq⟩)
    · obtain ⟨_, hr, _, _, magic⟩ := inv.vaultLive
      exact oldNotMagic (eq ▸ hr) (by decide) magic
    · obtain ⟨_, hr, owner, _, _⟩ := inv.vaultLive
      exact notForeign member (eq ▸ hr) owner
  · rintro k (rfl | ⟨j, member, rfl⟩)
    · exact fun ⟨_, hr, _, _, magic, _⟩ => oldNotMagic hr (by decide) magic
    · exact fun ⟨_, hr, owner, _, _, _⟩ => notForeign member hr owner
  · rintro k (rfl | ⟨j, member, rfl⟩)
    · rintro ⟨_, hr, _, rs, _, _⟩
      cases Option.some.inj (ro0.lookup.symm.trans hr)
      rw [ro0.data_eq, readByteArray_size, TypedSimpleWire.acct_eq b old, size] at rs
      exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
    · obtain ⟨memberJ, flags⟩ := List.mem_filter.mp member
      obtain ⟨wr, owned⟩ := Bool.and_eq_true_iff.mp flags
      have canonical := vault_one_byte_cpi_external envU wire.dataLen ok.success
      rintro ⟨_, hr, owner, _, magic, _⟩
      have assigned := external_cpi_commit_zero_shared b j envU ok canonical.2 canonical.1 (nd j)
        (by rw [wire.infos]
            rcases (by simpa using memberJ : j = 2 ∨ j = 3) with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self)
        wr owned rfl rfl rfl (hdr j).2.2.1 (b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd j))
        (foreign j member) hr owner
      rw [assigned] at magic
      exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
private theorem vault_init_handler_commit_preserves {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleInitVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  obtain ⟨fresh, _, dex, pfl, auth, _, core, _, _, pid, _, u,
    parsed, writable, owner, length, zero, count, fill, cpi⟩ := vault_init_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix caller hCpi bounds
  obtain ⟨_, scount, hfresh, _, hdex, hpfl, hauth, _, hcore, _, _, hpid, nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ :=
    valid.parseStrict8_ok parsed
  let b : TxSlotBundle c metas signers ix caller 8 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using scount
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3
      | ⟨4, _⟩ => nd4 | ⟨5, _⟩ => nd5 | ⟨6, _⟩ => nd6 | ⟨7, _⟩ => nd7
      | ⟨_ + 8, h⟩ => absurd h (by omega) }
  have h0 : fresh = b.slotPtr 0 := hfresh
  have h2 : dex = b.slotPtr 2 := hdex
  have h3 : pfl = b.slotPtr 3 := hpfl
  have h4 : auth = b.slotPtr 4 := hauth
  have h6 : core = b.slotPtr 6 := hcore
  have hpid' : pid = b.progIdPtr := hpid
  rw [h0] at writable owner length zero fill cpi
  rw [hpid'] at owner
  rw [h2, h3, h6] at fill cpi
  rw [h4] at cpi
  have own : accOwner b.sPre (b.slotPtr 0) = caller :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr 0)).symm.trans owner).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans b.lift_progId)
  have len : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using length
  have magic : b.sPre.readU32 (b.dataPtr 0) = 0 := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr, u64_add_0] using zero
  obtain ⟨a, old, _, size, initialZero, accValid⟩ :=
    b.unpack_owned_magic_slot (rfl : b.nonDup 0 = true) (by decide) own len magic
  obtain ⟨frame, stack, handler⟩ := vault_init_fill_frame accValid count fill
  have dataFrame : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) :=
    frame.weaken fun _ => TypedSimpleWire.in_slot_dirty rfl (by simp) old size
  exact vault_init_cpi_commit_preserves b (fun _ => rfl) old size initialZero
    ((b.slot_info rfl).2.2.2.2.2.2.2.2.1.mp writable) dataFrame (handler ▸ env)
    (by rw [stack]
        change 337 ≤ STACK_MEM_HI.toNat
        decide) (stack ▸ Nat.le_refl _) cpi inv
/-- Opcode 0 frames every existing vault ledger with the same keys and exact dead shares. -/
theorem vault_compiled_init_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_init_run
    fun _ run => vault_init_handler_commit_preserves bounds env run inv
/-- All vault opcodes except deposit, withdraw, takeover and the Op 9 settle preserve the exact ledger with the
    same keys. Op 9 burns shares like a withdrawal and is proved in `AbstractShareLedgerVaultTrace` (Issue #198). -/
theorem vault_compiled_nontrading_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (opcode : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 4 ∧
      byteArrayRead ix 0 ≠ 9)) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  have nonempty : 0 < ix.size := by omega
  have allowed := opcode.resolve_left short
  by_cases init : byteArrayRead ix 0 = 0
  · exact vault_compiled_init_preserves bounds env nonempty init inv
  by_cases matcher : byteArrayRead ix 0 = 1
  · exact vault_compiled_set_matcher_preserves bounds env nonempty matcher inv
  by_cases request : byteArrayRead ix 0 = 5
  · exact vault_compiled_request_preserves bounds nonempty request inv
  by_cases cancel : byteArrayRead ix 0 = 6
  · exact vault_compiled_cancel_preserves bounds nonempty cancel inv
  by_cases ammRequest : byteArrayRead ix 0 = 7
  · exact vault_compiled_amm_exit_request_preserves bounds env nonempty ammRequest inv
  by_cases ammCancel : byteArrayRead ix 0 = 8
  · exact vault_compiled_amm_exit_cancel_preserves bounds env nonempty ammCancel inv
  have hne (k : Nat) (hk : (UInt8.ofNat k).toNat = k) (h : byteArrayRead ix 0 ≠ UInt8.ofNat k) :
      (byteArrayRead ix 0).toNat ≠ k := fun eq => h (UInt8.toNat_inj.mp (eq.trans hk.symm))
  have := hne 0 rfl init
  have := hne 1 rfl matcher
  have := hne 2 rfl allowed.1
  have := hne 3 rfl allowed.2.1
  have := hne 4 rfl allowed.2.2.1
  have := hne 9 rfl allowed.2.2.2
  have := hne 5 rfl request
  have := hne 6 rfl cancel
  have := hne 7 rfl ammRequest
  have := hne 8 rfl ammCancel
  rw [vault_compiled_invalid_eq bounds (Or.inr (by omega))]
  exact inv
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
