import Percolator.Verify.AbstractShareLedgerVaultD
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps CpiInvokeAuto
theorem vault_3acc_pda_wire {matcher a0 a1 a2 : AccountView}
    {w0 s0 w1 s1 w2 s2 : UInt8} {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [a0, a1, a2], AccWindow a)
    (run : (do
      let buf ← stackAlloc 336
      let metas := buf + 40
      let infos := buf + 88
      let data := buf + 256
      let sbuf := buf + 264
      storeU8 data 0 op
      CPI.writeMeta metas a0 w0 s0
      CPI.writeMeta (metas + 16) a1 w1 s1
      CPI.writeMeta (metas + 32) a2 w2 s2
      CPI.writeAccountInfo infos a0
      CPI.writeAccountInfo (infos + 56) a1
      CPI.writeAccountInfo (infos + 112) a2
      CPI.writeInstruction buf matcher.keyPtr metas 3 data 1
      let signersArr ← writePvPdaSeeds sbuf vk bump
      let rc ← sysInvokeSignedC buf infos 3 signersArr 1
      SolanaM.require (rc == 0) rc) s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)] [a0, a1, a2] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  svm_symexec run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have bg : CpiScratchBudget s 336 buf :=
    ⟨⟨Nat.le_trans (by decide) room, hi⟩,
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) room), hbuf⟩
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 88,
    [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)], [a0, a1, a2], buf + 264 + 56, 1⟩
  have fit : L.Fits buf s.stackSp := CpiBufLayout.Fits.of_metasFirst
    (buf := buf) (entries := L.entries) (views := L.views) (groups := buf + 264 + 56) (count := 1)
    (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 3 + 56 * 3 ≤ s.stackSp.toNat
      have := bg.fit (k := 0) (w := 256) (by decide)
      rw [u64_add_0] at this
      omega) hi (by simp [L]) (by simp [L])
  have sc1 : CpiScratchFrame buf s.stackSp s s₁ :=
    hs₁ ▸ (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ :
      CpiScratchFrame buf s.stackSp s (SymExec.withStackSp s buf))
  have hStoreBound : buf.toNat ≤ (buf + 256 + 0).toNat ∧ (buf + 256 + 0).toNat + 1 ≤ s.stackSp.toNat := by
    simpa only [u64_add_0] using bg.fit (k := 256) (w := 1) (by decide)
  have sc2 : CpiScratchFrame buf s.stackSp s s₂ :=
    sc1.step_storeU8 hStoreBound (by
      rw [hs₂]
      rfl)
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2 hwriteAccountInfo_1 hwriteAccountInfo_2
  obtain ⟨wire, _, sc9, _⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 256) (kM := 40) (kI := 88)
    matcher ⟨buf + 256, 1⟩ fit sc2 windows rfl rfl rfl rfl rfl (by simp) (by simp)
    (by simp only [L, List.length_cons, List.length_nil]
        decide) (by simp only [L, List.length_cons, List.length_nil]
                    decide)
    (by simp only [L, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
        exact ⟨(), s₃, hwriteMeta, (), s₄, hwriteMeta_1, (), s₅, hwriteMeta_2, True.intro, rfl⟩)
    (by simp only [L, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
        exact ⟨(), s₆, hwriteAccountInfo, (), s₇, hwriteAccountInfo_1, (), s₈, hwriteAccountInfo_2, True.intro, rfl⟩)
    hwriteInstruction
  have hdr9 := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metas9 : MetasReady s₉ L.metasPtr L.entries := ⟨Nat.le_trans fit.metasBounds.2 hi, by
    have eq := wire.metas
    change decodeCpiMetas s₉.mem (s₉.readU64 (buf + 8)) (s₉.readU64 (buf + 16)).toNat = _ at eq
    rwa [hdr9.2.2.1, hdr9.2.2.2.1] at eq⟩
  obtain ⟨_, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 264) TAG_PV_AUTH vk bump s₉ u seed
      (Nat.le_of_lt (bg.lim (k := 264) (w := 72) (by decide))) seeds
  subst seed
  have sameMem : u.cpiTrace = s₉.cpiTrace ∧ u.callerSlotPrivileges = s₉.callerSlotPrivileges := by
    cases seeds
    exact ⟨rfl, rfl⟩
  have scU := sc9.stepSpan (p := buf + 264) (w := 72) (bg.fit (k := 264) (w := 72) (by decide))
    spEq handlerEq callerEq allocEq slotEq sameMem.1 sameMem.2 outside
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU
    (metas9.preserve outside fun _ hx => bg.disjNat (k1 := 40) (w1 := 16 * 3) (k2 := 264) (w2 := 72)
      (by decide) (by decide) (by decide) hx)
    (InfosReady.preserve ⟨wire.infosEnd, wire.infos⟩ outside fun _ hx =>
      bg.disjNat (k1 := 88) (w1 := 56 * 3) (k2 := 264) (w2 := 72) (by decide) (by decide) (by decide) hx)
    (hdr9.preserve outside fun _ hx => bg.disjNat (k1 := 0) (w1 := 40) (k2 := 264) (w2 := 72)
      (by decide) (by decide) (by decide) (by simpa only [u64_add_0] using hx)), signedCall_of_checked tail, scU⟩
theorem vault_3acc_writable_absurd {s u : SvmState} {call : CpiCallArgs}
    {prog a0 a1 a2 target : AccountView} {slice : LeanSVM.ByteSlice} {w0 s0 w1 s1 w2 s2 : UInt8}
    (wire : CpiInvokeSpec s u call prog slice [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)] [a0, a1, a2])
    (h0 : w0 = 0 ∨ accKey u a0 ≠ accKey u target) (h1 : w1 = 0 ∨ accKey u a1 ≠ accKey u target)
    (h2 : w2 = 0 ∨ accKey u a2 ≠ accKey u target)
    {p : Ptr} (writable : cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p target) = true) :
    False := by
  unfold cpiMetaAllowsWrite at writable
  split at writable
  · cases writable
  · rw [wire.metas] at writable
    simp only [expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil,
      Bool.or_false, expectedCpiInfo] at writable
    have check (a : AccountView) (w sg : UInt8) (hw : w = 0 ∨ accKey u a ≠ accKey u target) :
        ((w != 0) && memEq32 u.mem target.keyPtr a.keyPtr) = false := by
      rcases hw with rfl | hne
      · rfl
      · exact Bool.and_eq_false_iff.mpr (Or.inr
          (Bool.eq_false_iff.mpr fun eq => hne ((memEq32_iff_memReadPubkey ..).mp eq).symm))
    rw [check a0 w0 s0 h0, check a1 w1 s1 h1, check a2 w2 s2 h2] at writable
    cases writable
theorem vault_3acc_first_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher a0 a1 a2 : AccountView} {slice : LeanSVM.ByteSlice} {s1 s2 : UInt8}
    (wire : CpiInvokeSpec s u call matcher slice [(a0, 1, 0), (a1, 0, s1), (a2, 0, s2)] [a0, a1, a2])
    (k1 : accKey u a1 ≠ accKey u a0) (k2 : accKey u a2 ≠ accKey u a0) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr a0 := fun info member writable => by
  rw [wire.infos] at member
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rfl
  · exact (vault_3acc_writable_absurd wire (Or.inr k1.symm) (Or.inl rfl) (Or.inl rfl) writable).elim
  · exact (vault_3acc_writable_absurd wire (Or.inr k2.symm) (Or.inl rfl) (Or.inl rfl) writable).elim
theorem bundle_accWindow {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} (nd : b.nonDup i = true) : AccWindow (b.slotPtr i.val) :=
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (b.slot_info nd).1, by
    have := (b.slot_info nd).2.1
    omega⟩
theorem vault_3acc_first_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (iProg i0 i1 i2 : Fin n)
    {s u t : SvmState} {buf : Ptr} {s1 s2 : UInt8} {keys : List Pubkey} {dead : Nat} (ne1 : i1 ≠ i0) (ne2 : i2 ≠ i0)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr i0.val) = accKey s (b.slotPtr iProg.val))
    (wire : CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ (b.slotPtr iProg.val) ⟨buf + 256, 1⟩
      [(b.slotPtr i0.val, 1, 0), (b.slotPtr i1.val, 0, s1), (b.slotPtr i2.val, 0, s2)]
      [b.slotPtr i0.val, b.slotPtr i1.val, b.slotPtr i2.val])
    (ok : SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t) (scratch : CpiScratchFrame buf s.stackSp s u)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have hdr (i : Fin n) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans (fun x out => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => out (Or.inl h))))).weaken
      (fun _ h => h.elim id id)
  have hdrU (i : Fin n) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  obtain ⟨info, found, rights⟩ := resolveMeta ok.privileges (by
    change (decodeCpiMetas u.mem _ _)[0]? = some (expectedCpiMeta (b.slotPtr i0.val) 1 0)
    rw [wire.metas]
    rfl)
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 = resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
    [b.slotPtr i0.val, b.slotPtr i1.val, b.slotPtr i2.val]) (accKey u (b.slotPtr i0.val)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  obtain rfl := Option.some.inj (found.symm.trans resolved)
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct i0).owner ≠ progId := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (bundle_accWindow b (nd iProg)) hi
    change readPubkey u _ ≠ progId at external
    rw [memReadPubkey_eq_readPubkey, (hdr iProg).1] at target
    rw [← (hdr i0).2.1, owned, (hdr iProg).1]
    exact target ▸ external
  have scratchBound : (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have bound := wire.infosEnd
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16 : (16 : UInt64).toNat = 16 := rfl
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
    rw [u64_add_toNat_noWrap (by omega), h16]
    omega
  exact vault_one_byte_cpi_commit_frame b i0 (nd i0) fullPrep envU ok.run wire.dataLen
    rights.member (rights.writeAllowed rfl) (wire.owned_of_accOwner hi (bundle_accWindow b (nd i0))
      (bundle_accWindow b (nd iProg)) owned)
    (vault_3acc_first_only_writable wire
      (by rw [(hdrU i1).1, (hdrU i0).1]
          exact b.key_ne ne1 (nd i1) (nd i0))
      (by rw [(hdrU i2).1, (hdrU i0).1]
          exact b.key_ne ne2 (nd i2) (nd i0)))
    scratchBound rfl rfl rfl (hdr i0).2.2.1 foreign inv
/-- The shared AMM-exit helper has a one-byte wire and an entirely stack-only preamble. -/
theorem vault_amm_exit_wire {matcher amm pfl auth : AccountView} {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiVaultAmmExit matcher amm pfl auth vk bump op s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧ CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run
/-- The AMM-exit wire gives writable access only to its first account-info record. -/
theorem vault_amm_exit_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice} (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm :=
  vault_3acc_first_only_writable wire pflKey authKey
/-- The shared AMM-exit CPI helper preserves the exact ledger after any stack-only handler prefix. -/
theorem vault_amm_exit_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 5)
    {s t : SvmState} {vk : Ptr} {bump op : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 4) = accKey s (b.slotPtr 3))
    (run : cpiVaultAmmExit (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 1) (b.slotPtr 2) vk bump op s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_amm_exit_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 4)) (bundle_accWindow b (nd 1)) (bundle_accWindow b (nd 2))) run
  exact vault_3acc_first_commit_preserves b 3 4 1 2 (by decide) (by decide) nd prep env hi owned
    wire ok scratch inv
theorem vault_amm_exit_5slots {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {v0 v1 v2 v3 v4 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {s1 t : SvmState} {keys : List Pubkey} {dead : Nat} {op : UInt8} {vk : Ptr} {bump : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller s1.cpiHandler)
    (hparse : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) =
      .ok (n, v0, slice, pid) (serializeTxWithCpi c metas signers ix caller hCpi))
    (chain : CursorChain (serializeTxWithCpi c metas signers ix caller hCpi) [v0, v1, v2, v3, v4])
    (hcount : (5 : UInt64) ≤ n) (markers : ∀ a ∈ [v0, v1, v2, v3, v4],
      (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker)
    (hown : readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.ownerPtr v4) =
      readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.keyPtr v3))
    (prep : MemStackOr (serializeTxWithCpi c metas signers ix caller hCpi) s1 (fun _ => False))
    (room : 337 ≤ s1.stackSp.toNat) (hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiVaultAmmExit v3 v4 v1 v2 vk bump op s1 = .ok () t) (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  obtain ⟨b, nd, slots, _⟩ := bundle_of_cursors [v0, v1, v2, v3, v4] (by simp) bounds hparse rfl chain
    (UInt64.le_iff_toNat_le.mp hcount) markers
  have h1 : v1 = b.slotPtr 1 := slots 1
  have h2 : v2 = b.slotPtr 2 := slots 2
  have h3 : v3 = b.slotPtr 3 := slots 3
  have h4 : v4 = b.slotPtr 4 := slots 4
  rw [h3, h4] at hown
  rw [h1, h2, h3, h4] at run
  have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  simp only [serializeTxWithCpi_readPubkey] at hown
  have owned : accOwner s1 (b.slotPtr 4) = accKey s1 (b.slotPtr 3) :=
    (hdr 4).2.1.trans ((b.slot_info (nd 4)).2.2.2.2.1.symm.trans
      (hown.trans ((b.slot_info (nd 3)).2.2.2.1.trans (hdr 3).1.symm)))
  exact vault_amm_exit_commit_preserves b nd prep env room hi owned run inv
private theorem vault_amm_exit_5slots_mulDiv {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {v0 v1 v2 v3 v4 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {a b d q : UInt64} {s0 s1 t : SvmState} {keys : List Pubkey} {dead : Nat} {op : UInt8} {vk : Ptr} {bump : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (hparse : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) =
      .ok (n, v0, slice, pid) (serializeTxWithCpi c metas signers ix caller hCpi))
    (chain : CursorChain (serializeTxWithCpi c metas signers ix caller hCpi) [v0, v1, v2, v3, v4])
    (hcount : (5 : UInt64) ≤ n) (markers : ∀ x ∈ [v0, v1, v2, v3, v4],
      (serializeTxWithCpi c metas signers ix caller hCpi).readU8 x = ABI.nonDupMarker)
    (hown : readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.ownerPtr v4) =
      readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.keyPtr v3))
    (hmul : Math.mulDiv64 a b d s0 = .ok q s1)
    (hframe : SymExec.SymFrame (fun _ => False) (serializeTxWithCpi c metas signers ix caller hCpi) s1)
    (hstack : MathSpecs.StackStep (serializeTxWithCpi c metas signers ix caller hCpi) s1 8)
    (hmeta : s0.cpiHandler = hCpi) (run : cpiVaultAmmExit v3 v4 v1 v2 vk bump op s1 = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have lo : 345 ≤ STACK_MEM_HI.toNat := by decide
  have stackLower : STACK_MEM_HI.toNat - 8 ≤ s1.stackSp.toNat := hstack.1
  exact vault_amm_exit_5slots bounds
    ((MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmul).2.2.2.2.2.2.2 ▸ hmeta ▸ env)
    hparse chain hcount markers hown (hframe.to_memStackOr (Nat.le_refl _)) (by omega) hstack.2 run inv
private theorem vault_amm_exit_request_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleRequestVaultAmmExit ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix caller hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  exact vault_amm_exit_5slots_mulDiv bounds env hparse ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, trivial⟩
    hreq (mem5 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5) (hreq_15.trans hreq_9.symm)
    hmulDiv hframe hstack rfl run inv
/-- Successful opcode 7 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_request_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleRequestVaultAmmExit ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
  vault_amm_exit_request_impl bounds env run inv
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
