import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
One-byte CPI commit helpers and pure handler splits for `PercolatorVault`
Op 1 (`SetVaultMatcher`), Op 7 (`RequestVaultAmmExit`), and Op 8 (`CancelVaultAmmExit`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultCpi

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace TypedShareLedgerOps TypedShareLedgerVault TypedShareLedgerVaultOps
open Percolator.Verify.TypedSameSlotPoolTypes TypedSameSlotPoolTrace TypedSameSlotPoolVaultPres

def matcherCpi (percProg vaultPfl vaultAuthPda mc : AccountView)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  storeU8 (buf + 256) 0 IxOp.setPortfolioMatcher
  writeMeta (buf + 40) vaultPfl 1 0
  writeMeta (buf + 40 + 16) vaultAuthPda 0 1
  writeMeta (buf + 40 + 32) mc 0 0
  writeAccountInfo (buf + 88) vaultPfl
  writeAccountInfo (buf + 88 + 56) vaultAuthPda
  writeAccountInfo (buf + 88 + 112) mc
  writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 3 (buf + 256) 1
  let signersArr ← writePvPdaSeeds (buf + 264) vk bump
  let rc ← sysInvokeSignedC buf (buf + 88) 3 signersArr 1
  SolanaM.require (rc == 0) rc

private theorem accWindow_of_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {prog : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix prog n)
    {i : Fin n} (nd : b.nonDup i = true) : AccWindow (b.slotPtr i.val) := by
  have h := b.slot_info nd
  have h2 := h.2.1
  exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1, by omega⟩

private theorem one_byte_3acct_cpi_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix p.program n) (j0 j1 j2 jProg : Fin n)
    {s u t : SvmState} {buf : Ptr} {entries : List MetaEntry} (hk : p.kind = .vault)
    (inv : PoolLedger p c) (nd : ∀ i, b.nonDup i = true)
    (prep : MemStackOr b.sPre s (fun _ => False)) (env : CpiAgaveStrict p.program s.cpiHandler)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr j0.val) = accKey s (b.slotPtr jProg.val)) (hNe1 : j1 ≠ j0) (hNe2 : j2 ≠ j0)
    (wire : CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ (b.slotPtr jProg.val)
      ⟨buf + 256, 1⟩ entries [b.slotPtr j0.val, b.slotPtr j1.val, b.slotPtr j2.val])
    (ok : SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t)
    (scratch : CpiScratchFrame buf s.stackSp s u)
    (hMeta0 : (expectedCpiMetasList entries)[0]? = some (expectedCpiMeta (b.slotPtr j0.val) 1 0))
    (hOnly : accKey u (b.slotPtr j1.val) ≠ accKey u (b.slotPtr j0.val) →
      accKey u (b.slotPtr j2.val) ≠ accKey u (b.slotPtr j0.val) →
      ∀ other ∈ ((⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ : CpiCallArgs).inv u).infos,
        cpiMetaAllowsWrite u.mem ((⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ : CpiCallArgs).inv u)
          other = true → other = expectedCpiInfo s (buf + 88) (b.slotPtr j0.val)) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have hdr (i : Fin n) (s' : SvmState) (hp : MemStackOr b.sPre s' (fun _ => False)) :=
    b.slot_hdr_info_of_unchanged (nd i)
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (hp.weaken fun _ h => h.elim) (nd i))
  have callPrep : MemStackOr s u (fun _ => False) := fun x outside =>
    wire.above x (by have := Nat.le_of_not_gt (fun h => outside (Or.inl h))
                     omega)
  have fullPrep : MemStackOr b.sPre u (fun _ => False) := (prep.trans callPrep).weaken (fun _ h => h.elim id id)
  obtain ⟨info, found, hr⟩ := resolveMeta ok.privileges (wire.metas ▸ hMeta0)
  have resolved := wire.metaInfo 0
  rw [hMeta0] at resolved
  change cpiMetaInfo u.mem _ 0 = resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
    [b.slotPtr j0.val, b.slotPtr j1.val, b.slotPtr j2.val]) (accKey u (b.slotPtr j0.val)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  have same : info = expectedCpiInfo s (buf + 88) (b.slotPtr j0.val) := Option.some.inj (found.symm.trans resolved)
  subst info
  have envU : CpiAgaveStrict p.program u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct j0).owner ≠ p.program := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (accWindow_of_slot b (nd jProg)) hi
    rw [memReadPubkey_eq_readPubkey] at target
    change readPubkey u _ ≠ p.program at external
    rw [target, (hdr jProg s prep).1] at external
    rwa [← (hdr j0 s prep).2.1, owned, (hdr jProg s prep).1]
  have bound := wire.infosEnd
  change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
  have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hadd := u64_add_toNat_noWrap (a := buf + 88) (b := 16) (by omega)
  exact vault_same_slot_of_one_byte_cpi b j0 hk inv (nd j0) fullPrep envU ok.run wire.dataLen
    hr.member (hr.writeAllowed rfl) (wire.owned_of_accOwner hi (accWindow_of_slot b (nd j0))
      (accWindow_of_slot b (nd jProg)) owned)
    (hOnly ((hdr j1 u fullPrep).1.symm ▸ (hdr j0 u fullPrep).1.symm ▸ b.key_ne hNe1 (nd j1) (nd j0))
      ((hdr j2 u fullPrep).1.symm ▸ (hdr j0 u fullPrep).1.symm ▸ b.key_ne hNe2 (nd j2) (nd j0)))
    (by
      change (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [hadd]
      omega) rfl rfl rfl (hdr j0 s prep).2.2.1 foreign

theorem amm_exit_commit_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix p.program 5)
    {s t : SvmState} {vk : Ptr} {bump op : UInt8} (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler) (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (owned : accOwner s (b.slotPtr 4) = accKey s (b.slotPtr 3))
    (run : cpiVaultAmmExit (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 1) (b.slotPtr 2) vk bump op s = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have window (i : Fin 5) := accWindow_of_slot b (nd i)
  obtain ⟨_, _, wire, ok, scratch⟩ := vault_amm_exit_wire room hi (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals first | exact window 4 | exact window 1 | exact window 2) run
  exact one_byte_3acct_cpi_same_slot b 4 1 2 3 hk inv nd prep env hi owned (by decide) (by decide)
    wire ok scratch rfl (fun h1 h2 => vault_amm_exit_only_writable wire h1 h2)

theorem matcher_commit_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix p.program 6)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler) (room : 337 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (owned : accOwner s (b.slotPtr 2) = accKey s (b.slotPtr 4))
    (run : matcherCpi (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 5) vk bump s = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have window (i : Fin 6) := accWindow_of_slot b (nd i)
  obtain ⟨_, _, wire, ok, scratch⟩ := vault_matcher_wire room hi (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals first | exact window 2 | exact window 3 | exact window 5) run
  exact one_byte_3acct_cpi_same_slot b 2 3 5 4 hk inv nd prep env hi owned (by decide) (by decide)
    wire ok scratch rfl (fun h1 h2 => vault_matcher_only_writable wire h1 h2)

private theorem subset_pure (vData markets : Ptr) (count i n : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets count i n) := by
  induction i using checkSubsetMarketsLoop.induct (mcCount := n) with
  | case1 i hi ih =>
      rw [checkSubsetMarketsLoop, dite_eq_left hi]
      exact .bind (.loadU64 _ _) fun _ =>
        .bind (Percolator.Verify.TypedVaultAmmRewards.pure_checkPvMarketAllowedLoop _ _ _ _) fun _ => ih
  | case2 i hi => exact (checkSubsetMarketsLoop.eq_1 .. ▸ dite_eq_right hi) ▸ .pure _

private theorem no_custom_pure (d : Ptr) (i n : UInt64) : PureM (checkAmmNoCustomFeedLoop d i n) := by
  induction i using checkAmmNoCustomFeedLoop.induct d n with
  | case1 i hi ih =>
      rw [checkAmmNoCustomFeedLoop, dite_eq_left hi]
      exact .bind (.loadU8 _ _) fun _ => .bind (.loadU64 _ _) fun _ =>
        .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
  | case2 i hi => exact (checkAmmNoCustomFeedLoop.eq_1 .. ▸ dite_eq_right hi) ▸ .pure _

theorem matcher_split {input : Ptr} {s t : SvmState} (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (v payer pfl auth perc mc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok payer s ∧ payer.nextCursor s = .ok pfl s ∧
      pfl.nextCursor s = .ok auth s ∧ auth.nextCursor s = .ok perc s ∧
      perc.nextCursor s = .ok mc s ∧ 6 ≤ n.toNat ∧
      (∀ a ∈ [v, payer, pfl, auth, perc, mc], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s pfl = accKey s perc ∧
      matcherCpi perc pfl auth mc v.keyPtr (s.readU8 (v.dataPtr + PvOff.pdaBump)) s = .ok () t := by
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (subset_pure _ _ _ _ _) ..).mp run
  obtain ⟨⟨⟩, _, run⟩ := (do_bind_pure_ok_iff (no_custom_pure _ _ _) ..).mp run
  svm_peel_ext_all run
  refine ⟨n, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, progId, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, UInt64.le_iff_toNat_le.mp hreq,
    fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                   rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
                   all_goals assumption, hreq_14, by simpa only [matcherCpi] using run⟩

theorem amm_exit_split_req {input : Ptr} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (run : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (v pfl auth mp amm : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (bump : UInt8) (u : SvmState),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧
      auth.nextCursor s = .ok mp s ∧ mp.nextCursor s = .ok amm s ∧
      5 ≤ n.toNat ∧ (∀ a ∈ [v, pfl, auth, mp, amm], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s amm = accKey s mp ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 8 ∧ u.cpiHandler = s.cpiHandler ∧
      cpiVaultAmmExit mp amm pfl auth v.keyPtr bump 3 u = .ok () t := by
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
  refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, s₁, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq,
    fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                   rcases ha with rfl | rfl | rfl | rfl | rfl
                   all_goals assumption, hreq_15.trans hreq_9.symm, hframe, hstack, mdMeta.2.2.2.2.2.2.2, run⟩

private theorem step_pvClock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (PercolatorVault.getClockSlot >>= f) s = .ok r t) :
    ∃ u, PercolatorVault.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ u.cpiHandler = s.cpiHandler ∧ f s.slot u = .ok r t := by
  obtain ⟨slotOut, u, hPv, next⟩ := (bind_ok_iff ..).mp run
  have hL : LeanSVM.getClockSlot s = .ok slotOut u := by
    simpa only [PercolatorVault.getClockSlot, LeanSVM.getClockSlot, LeanSVM.getClock,
      bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hPv
  obtain ⟨u', hL', hFr, hSt, hNext⟩ := AgaveAuto.step_getClockSlot room ((bind_ok_iff ..).mpr ⟨slotOut, u, hL, next⟩)
  cases hL.symm.trans hL'
  have hHdl : u.cpiHandler = s.cpiHandler := by
    unfold PercolatorVault.getClockSlot at hPv
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff] at hPv
    rcases hPv with ⟨_, _, ⟨_, rfl⟩, _, _, hclk, _, _, ⟨_, rfl⟩, _, rfl⟩
    unfold sysGetClock at hclk
    split at hclk
    · cases hclk
      rfl
    · split at hclk
      · cases hclk
      · cases hclk
        rfl
  exact ⟨u, hPv, hFr, hSt, hHdl, hNext⟩

theorem amm_exit_split_can {input : Ptr} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (run : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (v pfl auth mp amm : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (bump : UInt8) (u : SvmState),
      Input.parseIxOnly input s = .ok (n, v, ix, pid) s ∧
      v.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧
      auth.nextCursor s = .ok mp s ∧ mp.nextCursor s = .ok amm s ∧
      5 ≤ n.toNat ∧ (∀ a ∈ [v, pfl, auth, mp, amm], s.readU8 a = ABI.nonDupMarker) ∧
      accOwner s amm = accKey s mp ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 48 ∧ u.cpiHandler = s.cpiHandler ∧
      cpiVaultAmmExit mp amm pfl auth v.keyPtr bump 4 u = .ok () t := by
  have room8 : 8 ≤ s.stackSp.toNat := by omega
  unfold handleCancelVaultAmmExit at run
  svm_symexec +split run using [checkPvVault, PercolatorVault.requireNonDup]
  · refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, s, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq,
      fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                     rcases ha with rfl | rfl | rfl | rfl | rfl
                     all_goals assumption, hreq_15.trans hreq_9.symm, .refl _ _, .refl _ _, rfl, run⟩
  · have mdMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
    have hsp1 : 41 ≤ s₁.stackSp.toNat := by
      have h1 := hstack.1
      omega
    obtain ⟨uClk, _, hFrameClk, hStepClk, hHdlClk, run⟩ := step_pvClock hsp1 run
    svm_symexec run
    refine ⟨n, vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, _, progId, _, uClk, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq,
      fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                     rcases ha with rfl | rfl | rfl | rfl | rfl
                     all_goals assumption,
      hreq_15.trans hreq_9.symm, (hframe.trans hFrameClk).weaken (fun _ h => h.elim id id),
      hstack.trans hStepClk, hHdlClk.trans mdMeta.2.2.2.2.2.2.2, run⟩

end Percolator.Verify.AbstractSameSlotPoolVaultCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultCpi."
