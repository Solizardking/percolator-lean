import Percolator.Verify.TypedSameSlotPoolVaultWdPre
import Percolator.Verify.TypedSameSlotPoolVaultWdCpi
import Percolator.Verify.TypedVaultQueueCpiDepFrame
import Percolator.Verify.TypedVaultQueueCpiDepKeys
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import Percolator.Verify.TypedVaultQueueNiWithdrawAux
import LeanSVM.Verify.Hygiene

/-!
Dispatch routing, pinned `percProg`/`vaultPfl` key checks, and `WithdrawEntry` memory transfer
for `PercolatorVault.dispatch` Op 3 (`WithdrawVault`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdKeys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedShareLedgerVaultTrace Percolator.Verify.TypedSameSlotPoolVaultWdCpi
open Percolator.Verify.TypedVaultQueueCpiDepFrame Percolator.Verify.TypedVaultQueueCpiDepKeys
open Percolator.Verify.TypedVaultQueueCpiCommitAux

theorem wd_dispatch_to_handler {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 3)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post) :
    handleWithdrawVault ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post := by
  have hV := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := progId) bounds
  have hRd := ChainLiveness.serializeTx_ix_readU8 c metas sg ix progId bounds 0 hIx
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hRd
  exact vault_dispatch_withdraw_run hV.parseIxOnly_valid hRd run

theorem wd_entry_perc_eq {input : Ptr} {s t : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (entry : WithdrawEntry input s a) (run : handleWithdrawVault input s = .ok () t) :
    accKey s a.percProg = readPubkey s (a.vault.dataPtr + PvOff.percProg) := by
  rw [Percolator.Verify.TypedVaultWithdrawExists.handle_split] at run
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  have hp := (SvmStep.ok.inj (hparse.symm.trans entry.parsed)).1
  cases (congrArg (fun x => x.2.1) hp : vault = a.vault)
  cases (SvmStep.ok.inj (hcursor.symm.trans entry.cursor0)).1
  cases (SvmStep.ok.inj (hcursor_1.symm.trans entry.cursor1)).1
  cases (SvmStep.ok.inj (hcursor_2.symm.trans entry.cursor2)).1
  cases (SvmStep.ok.inj (hcursor_3.symm.trans entry.cursor3)).1
  cases (SvmStep.ok.inj (hcursor_4.symm.trans entry.cursor4)).1
  cases (SvmStep.ok.inj (hcursor_5.symm.trans entry.cursor5)).1
  cases (SvmStep.ok.inj (hcursor_6.symm.trans entry.cursor6)).1
  cases (SvmStep.ok.inj (hcursor_7.symm.trans entry.cursor7)).1
  cases (SvmStep.ok.inj (hcursor_8.symm.trans entry.cursor8)).1
  cases (SvmStep.ok.inj (hcursor_9.symm.trans entry.cursor9)).1
  assumption

theorem loadFreshPvNav_pfl_key {vData mCtx slot totCap navDep : UInt64}
    {pfl perc : AccountView} {mode : UInt8} {s t : SvmState}
    (run : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok (totCap, navDep) t) :
    accKey s pfl = readPubkey s (vData + PvOff.vaultPortfolio) ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size := by
  unfold loadFreshPvNav at run
  svm_symexec run 10
  exact ⟨hreq, hreq_2⟩

def wdEntry_of_mem {input : Ptr} {s1 s2 : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} (hMem : s1.mem = s2.mem)
    (e : WithdrawEntry input s1 a)
    (hParse : Input.parseIxOnly input s2 = .ok (e.count, a.vault, e.slice, e.program) s2) :
    WithdrawEntry input s2 a := by
  have hU8 (p : Ptr) : s1.readU8 p = s2.readU8 p := by simp only [SvmState.readU8, hMem]
  have hU32 (p : Ptr) : s1.readU32 p = s2.readU32 p := by simp only [SvmState.readU32, hMem]
  have hU64 (p : Ptr) : s1.readU64 p = s2.readU64 p := by simp only [SvmState.readU64, SvmState.readU32, hMem]
  have hPk (p : Ptr) : readPubkey s1 p = readPubkey s2 p := by simp only [readPubkey, hU64]
  have hNC (v next : AccountView) (h : AccountView.nextCursor v s1 = .ok next s1) :
      AccountView.nextCursor v s2 = .ok next s2 := nextCursor_of_mem hMem.symm h
  exact ⟨e.count, e.slice, e.program, hParse, e.enough,
    hNC _ _ e.cursor0, hNC _ _ e.cursor1, hNC _ _ e.cursor2, hNC _ _ e.cursor3, hNC _ _ e.cursor4,
    hNC _ _ e.cursor5, hNC _ _ e.cursor6, hNC _ _ e.cursor7, hNC _ _ e.cursor8, hNC _ _ e.cursor9,
    fun v hv => (hU8 v).symm.trans (e.markers v hv),
    by rw [← hU8]
       exact e.vaultWritable,
    by rw [← hU8]
       exact e.receiptWritable,
    by rw [← hU8]
       exact e.ownerWritable,
    by simp only [accOwner, ← hPk]
       exact e.vaultOwner,
    (hU64 _).symm.trans e.vaultSize,
    (hU32 _).symm.trans e.vaultMagic,
    by simp only [accOwner, ← hPk]
       exact e.receiptOwner,
    (hU64 _).symm.trans e.receiptSize,
    (hU32 _).symm.trans e.receiptMagic,
    by simp only [accKey, ← hPk]
       exact e.receiptVault⟩

theorem linked_readPubkey_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (p : Ptr) :
    readPubkey (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked) p =
      readPubkey (serializeTxWithCpi c metas sg ix pid hCpi) p := rfl

theorem linked_readU64_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (p : Ptr) :
    (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked).readU64 p =
      (serializeTx c metas sg ix pid).readU64 p := rfl

theorem linked_mem_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked).mem =
      (serializeTxWithCpi c metas sg ix pid hCpi).mem := rfl

theorem wdEntry_of_mem_count {input : Ptr} {s1 s2 : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} (hMem : s1.mem = s2.mem)
    (e : WithdrawEntry input s1 a)
    (hParse : Input.parseIxOnly input s2 = .ok (e.count, a.vault, e.slice, e.program) s2) :
    (wdEntry_of_mem hMem e hParse).count = e.count ∧
    (wdEntry_of_mem hMem e hParse).slice = e.slice := ⟨rfl, rfl⟩

theorem wd_al_v0_r1_read {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas sg ix progId 11}
    {aligned : SvmState}
    (hV0Span : SpanValid (b.dataPtr 0) PvOff.size)
    (hR1Span : SpanValid (b.dataPtr 1) PvRecOff.size)
    (hDisj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size)
    (hAlFr0 : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8)) :
    (∀ off : UInt64, off.toNat + 8 ≤ 296 →
      aligned.readU64 (b.dataPtr 0 + off) = b.sPre.readU64 (b.dataPtr 0 + off)) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
      aligned.readU64 (b.dataPtr 1 + off) = b.sPre.readU64 (b.dataPtr 1 + off)) := by
  have h2 := hV0Span.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
  have hRecSz : PvRecOff.size.toNat = 152 := rfl
  refine ⟨fun off hFit => hAlFr0.readU64_outside hV0Span (by change off.toNat + 8 ≤ 304
                                                             omega) (fun x hx hw => by
      have h1 := hV0Span.field_noWrap (by change off.toNat + 8 ≤ 304
                                          omega)
      unfold inSpan at hx hw
      rw [h1.1] at hx
      rw [h2.1] at hw
      change _ + off.toNat ≤ _ ∧ _ < _ + off.toNat + 8 at hx
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
      omega),
    fun off hFit => hAlFr0.readU64_outside hR1Span hFit (fun x hx hw => by
      have h1 := hR1Span.field_noWrap hFit
      unfold inSpan at hx hw
      unfold spansDisjoint at hDisj
      rw [h1.1] at hx
      rw [h2.1] at hw
      change _ + off.toNat ≤ _ ∧ _ < _ + off.toNat + 8 at hx
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
      change _ + 304 ≤ _ ∨ _ + 152 ≤ _ at hDisj
      omega)⟩

theorem wd_zero_pfl_unchanged {vaultProgId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {uB2 : SvmState}
    (b : TxSlotBundle c metas sg ix vaultProgId 11) (hNd : ∀ i : Fin 11, b.nonDup i = true)
    (hK5 : b.key 5 = vaultPfl) (hLive : isLiveVaultPfl percProgId c vaultPfl)
    (hFr : MemStackOr b.sPre uB2 (withdrawFootprint b)) :
    (commitTx c metas sg uB2).accts vaultPfl = c.accts vaultPfl := by
  obtain ⟨a, ha, _, _, _⟩ := hLive
  have hSuf := withdraw_suffix_frame b hNd hFr
  rw [commitTx_acct_unchanged_of_mem_agree c metas sg ix vaultProgId uB2 vaultPfl a b.hB ha]
  · exact ha.symm
  · intro j hj hKeyJ hNdJ p x hx
    have h5Lt : 5 < metas.length := Nat.lt_of_lt_of_le (5 : Fin 11).isLt b.hLen
    have hEq5 : j = 5 := txAccSpecs_nonDup_unique c metas sg hj h5Lt hNdJ
      (b.hNonDup 5 (hNd 5)) (hKeyJ.trans hK5.symm)
    subst hEq5
    have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
    have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (hNd 5)).2.1
    have h40 : (b.slotPtr 5 + 40).toNat = (b.slotPtr 5).toNat + 40 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 40 < 2 ^ 64
                               omega)
    change (b.slotPtr 5 + 40).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 5 + 40).toNat + (48 + a.data.size) at hx
    rw [h40] at hx
    exact hSuf x (by omega)

theorem wd_slot0_commit {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {uB2 post : SvmState} {burn : UInt64}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId 11) (hNd : ∀ i, b.nonDup i = true)
    (hWr0 : WritableSlot b 0) (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hK0 : b.key 0 = cfg.vaultKey) (hLive : VaultLiveBound cfg c)
    (hBurnLe : burn.toNat ≤ vaultTotalShares c cfg.vaultKey)
    (hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burn.toNat)
    (hS0240 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 240)
    (hTot2 : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn)
    (hSlot0Post : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + PvOff.size.toNat + 10240 → post.mem x = uB2.mem x) :
    let c' := commitTx c metas sg post
    isLiveVault cfg.vaultProgId c' cfg.vaultKey ∧
    VaultConfigPinned cfg c' ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - burn.toNat ∧
    0 < vaultTotalShares c' cfg.vaultKey := by
  have hHi0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 := (b.slot_info (hNd 0)).2.1
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hPvSz : PvOff.size.toNat = 304 := rfl
  have hPerc8 : PvOff.percProg.toNat = 8 := rfl
  have hVPfl72 : PvOff.vaultPortfolio.toNat = 72 := rfl
  have hTot152 : PvOff.totalShares.toNat = 152 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h240 : (240 : UInt64).toNat = 240 := rfl
  have hS0Range (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ PvOff.size.toNat) :
      ∀ x : Ptr, inSpan (b.dataPtr 0 + off) (UInt64.ofNat w) x → post.mem x = uB2.mem x := fun x hx => by
    have hAdd : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hW64 : (UInt64.ofNat w).toNat = w :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : w ≤ 304) (by decide))
    unfold inSpan at hx
    rw [hAdd, hW64] at hx
    exact hSlot0Post x (by omega) (by omega)
  have hPost240 : AccMemUnchanged b.sPre post (b.slotPtr 0) 240 := fun x hx => by
    unfold inSpan at hx
    exact (hS0240 x hx).trans (hSlot0Post x hx.1 (by omega)).symm
  have hHdr92 : AccMemUnchanged b.sPre post (b.slotPtr 0) 92 := fun x hx => by
    have h92 : (92 : UInt64).toNat = 92 := rfl
    unfold inSpan at hx
    exact hPost240 x (by unfold inSpan
                         omega)
  obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hWr0 hK0 hLive.1.1 hHdr92
  have hV := slotReadback_isLiveVault hRb0 hK0 hLive.1.1 hMag0
  have hPin : VaultConfigPinned cfg (commitTx c metas sg post) :=
    vaultConfigPinned_of_slot0_readback b (by decide) hRb0 hK0 hLive.1.1 hLive.2.2
      (readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by change _ + 8 < 2 ^ 64
                                                                    omega)]
                                       omega) (fun x hx => by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hA : (b.dataPtr 0 + PvOff.percProg).toNat = (b.dataPtr 0).toNat + 8 :=
          u64_add_toNat_noWrap (by change _ + 8 < 2 ^ 64
                                   omega)
        unfold inSpan at hx
        rw [hA] at hx
        exact (hPost240 x (by unfold inSpan
                              omega)).symm))
      (readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by change _ + 72 < 2 ^ 64
                                                                    omega)]
                                       omega) (fun x hx => by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hA : (b.dataPtr 0 + PvOff.vaultPortfolio).toNat = (b.dataPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (by change _ + 72 < 2 ^ 64
                                   omega)
        unfold inSpan at hx
        rw [hA] at hx
        exact (hPost240 x (by unfold inSpan
                              omega)).symm))
  have hTotPre : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey := by
    have h := bundle_pre_vaultTotalShares_linked (hCpi := defaultCpiHandler) (linked := []) b 0 (hNd 0) hK0 hLive.1.1
    rw [linked_readU64_eq] at h
    exact h
  have hTotEq : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey =
      vaultTotalShares c cfg.vaultKey - burn.toNat := by
    have hRd : post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
        b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn :=
      (readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by change _ + 152 < 2 ^ 64
                                                                 omega)]
                                    omega)
        (hS0Range PvOff.totalShares 8 (by decide))).trans hTot2
    have hV2 : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey =
        (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hV.2
    rw [hV2, hRd, u64_sub_toNat_noWrap (by omega), hTotPre]
  have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
  exact ⟨hV.1, hPin, hTotEq, by omega⟩

#print axioms wd_dispatch_to_handler
#print axioms wd_entry_perc_eq
#print axioms loadFreshPvNav_pfl_key

end Percolator.Verify.TypedVaultQueueCpiWdKeys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdKeys."
