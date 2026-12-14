import Percolator.Verify.TypedVaultLpHistory
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Vault config-pinning and NAV readback helpers for `CompiledVaultLiveQueueStep` (Issue #152).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLivePin

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpCoreFrame
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiCommitAux

theorem vaultConfigPinned_of_acct_data_eq {cfg : VaultLpConfig} {c c' : Chain}
    {a a' : ChainAcct} (hPin : VaultConfigPinned cfg c)
    (hPre : c.accts cfg.vaultKey = some a) (hPost : c'.accts cfg.vaultKey = some a')
    (hData : a'.data = a.data) : VaultConfigPinned cfg c' := by
  have hDEq : (c'.acctOrEmpty cfg.vaultKey).data = (c.acctOrEmpty cfg.vaultKey).data := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre, AgaveAuto.acctOrEmpty_eq_of_lookup hPost, hData]
  exact ⟨hDEq ▸ hPin.1, hDEq ▸ hPin.2⟩

theorem vaultConfigPinned_of_accts_eq {cfg : VaultLpConfig} {c c' : Chain}
    (hPin : VaultConfigPinned cfg c) (hEq : c'.accts cfg.vaultKey = c.accts cfg.vaultKey) :
    VaultConfigPinned cfg c' := by
  have hDEq : (c'.acctOrEmpty cfg.vaultKey).data = (c.acctOrEmpty cfg.vaultKey).data := by
    unfold Chain.acctOrEmpty
    rw [hEq]
  exact ⟨hDEq ▸ hPin.1, hDEq ▸ hPin.2⟩

theorem vaultCapNav_eq_of_acct_data_eq {k : Pubkey} {c c' : Chain} {a a' : ChainAcct}
    (hPre : c.accts k = some a) (hPost : c'.accts k = some a') (hData : a'.data = a.data) :
    vaultCapNav c' k = vaultCapNav c k := by
  unfold vaultCapNav
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre, AgaveAuto.acctOrEmpty_eq_of_lookup hPost, hData]

theorem vaultCapNav_eq_of_matcherBind {k : Pubkey} {c c' : Chain} {pre after : ChainAcct}
    {newCtx : Pubkey} (hPre : c.accts k = some pre) (hPost : c'.accts k = some after)
    (hBind : MatcherBindDelta pre after newCtx) : vaultCapNav c' k = vaultCapNav c k := by
  have hCap : (pflOf after).capital = (pflOf pre).capital := by
    rw [hBind.2.2.1]
  have hLock : (pflOf after).totalLockedMm = (pflOf pre).totalLockedMm := by
    rw [hBind.2.2.1]
  unfold vaultCapNav
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre, AgaveAuto.acctOrEmpty_eq_of_lookup hPost]
  change (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat =
    (pflOf pre).capital.toNat + (pflOf pre).totalLockedMm.toNat
  rw [hCap, hLock]

theorem vaultConfigPinned_of_slot0_unchanged {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId n) (hn : 0 < n)
    (hK0 : b.key ⟨0, hn⟩ = cfg.vaultKey) (hw0 : WritableSlot b ⟨0, hn⟩)
    (hHdr : AccMemUnchanged b.sPre t (b.slotPtr 0) 88)
    (hData104 : AccMemUnchanged b.sPre t (b.dataPtr 0) 104)
    (hLive : VaultLiveBound cfg c) :
    VaultConfigPinned cfg (commitTx c metas sg t) := by
  obtain ⟨va, hva, _, hSz, _⟩ := hLive.1.1
  have hAcct0 : b.acct ⟨0, hn⟩ = va := by
    simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have hInfo := b.slot_info hw0.1
  dsimp only at hInfo
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hRb0 : SlotReadback b t ⟨0, hn⟩ := (TxCommitFrame.readback_of_header hw0 hHdr).1
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hRdRange : ∀ (off : UInt64), off.toNat + 32 ≤ 104 →
      readPubkey t (b.dataPtr 0 + off) = readPubkey b.sPre (b.dataPtr 0 + off) := by
    intro off hOff
    have hSz0 : (b.acct ⟨0, hn⟩).data.size = PvOff.size.toNat := hAcct0 ▸ hSz
    have h304 : PvOff.size.toNat = 304 := by decide
    have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 0) (b := off) (by omega)
    apply readPubkey_eq_of_memEqRange (by omega)
    intro x hx
    unfold inSpan at hx
    rw [hAdd] at hx
    exact (hData104 x ⟨by omega, by omega⟩).symm
  exact vaultConfigPinned_of_slot0_readback b hn hRb0 hK0 hLive.1.1 hLive.2.2
    (hRdRange PvOff.percProg (by decide)) (hRdRange PvOff.vaultPortfolio (by decide))

private theorem queue_slot0_unchanged_of_memStackOr {c : Chain} {progId : Pubkey}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} {t : SvmState} (b : TxSlotBundle c metas sg ix progId n) (hn : 1 < n)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true) (nd1 : b.nonDup ⟨1, hn⟩ = true)
    (hSz0 : (b.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct ⟨1, hn⟩).data.size = PvRecOff.size.toNat)
    (hFr : MemStackOr (serializeTxWithCpi c metas sg ix progId hCpi) t
      (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
        inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    AccMemUnchanged b.sPre t (b.slotPtr 0) 88 ∧ AccMemUnchanged b.sPre t (b.dataPtr 0) 104 := by
  have hI0 := b.slot_info nd0
  have hI1 := b.slot_info nd1
  dsimp only at hI0 hI1
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hDisj : SlotDisjoint b ⟨0, by omega⟩ ⟨1, hn⟩ :=
    slotDisjoint (b := b) (i := ⟨0, by omega⟩) (j := ⟨1, hn⟩) (fun h => by cases h) nd0 nd1
  unfold SlotDisjoint at hDisj
  dsimp only at hDisj
  have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h304 : PvOff.size.toNat = 304 := by decide
  have h152 : PvRecOff.size.toNat = 152 := by decide
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hPend : (b.dataPtr 0 + PvOff.totalPendingShares).toNat = (b.slotPtr 0).toNat + 88 + 296 := by
    rw [u64_add_toNat_noWrap (by
      change (b.dataPtr 0).toNat + 296 < 2 ^ 64
      omega), hDP0]
    rfl
  have hRPend : (b.dataPtr 1 + PvRecOff.pendingWithdrawShares).toNat =
      (b.slotPtr 1).toNat + 88 + PvRecOff.pendingWithdrawShares.toNat := by
    rw [u64_add_toNat_noWrap (by
      have : PvRecOff.pendingWithdrawShares.toNat ≤ 152 := by decide
      omega), hDP1]
  have hROff : PvRecOff.pendingWithdrawShares.toNat + 64 ≤ PvRecOff.size.toNat := by decide
  have hClean : ∀ (x : Ptr), (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + 104 → b.sPre.mem x = t.mem x := by
    intro x hxLo hxHi
    have hMem := hFr x (by
      rintro (hSt | hV | hR)
      · omega
      · unfold inSpan at hV
        rw [hPend] at hV
        omega
      · unfold inSpan at hR
        rw [hRPend] at hR
        rcases hDisj with h01 | h10
        · omega
        · omega)
    have hEq : t.mem x = b.sPre.mem x := by
      simpa only [TxSlotBundle.sPre, serializeTxWithCpi_mem] using hMem
    exact hEq.symm
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold inSpan at hx
    exact hClean x hx.1 (by omega)
  · unfold inSpan at hx
    exact hClean x (by omega) (by omega)

theorem queue_pin_of_slots {cfg : VaultLpConfig} {c : Chain} {n : Nat}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (b : TxSlotBundle c metas sg ix cfg.vaultProgId (n + 3))
    (nd : ∀ i, b.nonDup i = true) (hLive : VaultLiveBound cfg c)
    (vowned : accOwner (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) (b.slotPtr 0) =
      readPubkey (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) b.progIdPtr)
    (vlen : (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).readU64
      (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size)
    (vmagic : (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).readU32
      (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT)
    (rowned : accOwner (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) (b.slotPtr 1) =
      readPubkey (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) b.progIdPtr)
    (rlen : (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).readU64
      (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size)
    (rmagic : (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).readU32
      (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (hEffect : SpanValid (b.dataPtr 0) PvOff.size → SpanValid (b.dataPtr 1) PvRecOff.size →
      spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size →
      STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat →
      (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).readU8
        (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      MemStackOr (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) t
        (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
          inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    VaultConfigPinned cfg (commitTx c metas sg t) := by
  have hOwn0 : accOwner b.sPre (b.slotPtr 0) = cfg.vaultProgId := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at vowned
    exact vowned.trans b.lift_progId
  have hOwn1 : accOwner b.sPre (b.slotPtr 1) = cfg.vaultProgId := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at rowned
    exact rowned.trans b.lift_progId
  have vl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen
  have rl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen
  have vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvOff.magic, u64_add_0] using vmagic
  have rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvRecOff.magic, u64_add_0] using rmagic
  obtain ⟨va0, vold, _, vs, _, vspan⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) hOwn0 vl vm
  obtain ⟨ra1, rold, _, rs, _, rspan⟩ := b.unpack_owned_magic_slot (nd 1) (by decide) hOwn1 rl rm
  have vacct : b.acct 0 = va0 := AgaveAuto.acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra1 := AgaveAuto.acctOrEmpty_eq_of_lookup rold
  have h0Ne1 : (0 : Fin (n + 3)) ≠ 1 := by
    intro h
    have hVal : (0 : Fin (n + 3)).val = (1 : Fin (n + 3)).val := congrArg Fin.val h
    have h1 : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (Nat.lt_add_left n (by decide))
    rw [Fin.val_zero, h1] at hVal
    exact Nat.zero_ne_one hVal
  have hDisj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data h0Ne1 (nd 0) (nd 1)
      (by simp only [vacct, vs, Nat.le_refl]) (by simp only [racct, rs, Nat.le_refl])
  have hHdrHi : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have hI := b.slot_info (nd 0)
    simp only [Fin.val_zero] at hI
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hWrOff : ABI.accIsWritableOffset.toNat = 2 := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨hWr, hFr⟩ := hEffect vspan rspan hDisj hHdrHi
  by_cases hK0 : b.key 0 = cfg.vaultKey
  · have hw0 : WritableSlot b 0 := ⟨nd 0, (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp (by
      change (serializeTx c metas sg ix cfg.vaultProgId).mem _ ≠ 0 at hWr
      exact hWr)⟩
    obtain ⟨hHdr, hD104⟩ := queue_slot0_unchanged_of_memStackOr b (by omega) (nd 0) (nd 1)
      (vacct.symm ▸ vs) (racct.symm ▸ rs) hFr
    exact vaultConfigPinned_of_slot0_unchanged b (by omega) hK0 hw0 hHdr hD104 hLive
  · have hDFr : MemStackOr (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) t
        (b.inDirtyDataSlots [0, 1]) := by
      apply hFr.weaken
      intro x hx
      rcases hx with hv | hr
      · refine ⟨0, by simp, nd 0, ?_⟩
        have hIn := vspan.inSpan_sub (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat) hv
        change inSpanNat (b.dataPtr 0) ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat) x
        rw [vacct, vs]
        exact ⟨hIn.1, by
          have hU := hIn.2
          change x.toNat < (b.dataPtr 0).toNat + 304 at hU
          change x.toNat < (b.dataPtr 0).toNat + (304 + 10240)
          omega⟩
      · refine ⟨1, by simp, nd 1, ?_⟩
        have hIn := rspan.inSpan_sub
          (by decide : PvRecOff.pendingWithdrawShares.toNat + 64 ≤ PvRecOff.size.toNat) hr
        change inSpanNat (b.dataPtr 1) ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat) x
        rw [racct, rs]
        exact ⟨hIn.1, by
          have hU := hIn.2
          change x.toNat < (b.dataPtr 1).toNat + 152 at hU
          change x.toNat < (b.dataPtr 1).toNat + (152 + 10240)
          omega⟩
    have hAFr : AgaveAuto.AccountFrame c (commitTx c metas sg t)
        (fun k => k = b.key 0 ∨ k = b.key 1) := by
      apply AgaveAuto.accountFrame_of_avoid b.hB rfl hDFr
      apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with eq | eq
      · exact Or.inl (congrArg b.key (Fin.ext eq))
      · exact Or.inr (congrArg b.key (Fin.ext eq))
    obtain ⟨va, hva, _, hVSz, _⟩ := hLive.1.1
    have hNe : ¬ (cfg.vaultKey = b.key 0 ∨ cfg.vaultKey = b.key 1) := by
      rintro (h0 | h1)
      · exact hK0 h0.symm
      · have hSame := Option.some.inj ((h1 ▸ hva).symm.trans rold)
        have hSzEq := (congrArg (fun x : ChainAcct => x.data.size) hSame).trans rs
        exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) (hVSz.symm.trans hSzEq)
    obtain ⟨va', hva', _, hData', _⟩ := hAFr.present cfg.vaultKey va hNe hva
    exact vaultConfigPinned_of_acct_data_eq hLive.2.2 hva hva' hData'

#print axioms vaultConfigPinned_of_slot0_unchanged
#print axioms queue_pin_of_slots

end Percolator.Verify.TypedVaultQueueLivePin

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLivePin."
