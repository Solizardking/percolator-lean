import Percolator.Verify.AbstractShareLedgerVaultOpsB
namespace Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
namespace OriginalSlotLayout
variable {ι : Type} {L : OriginalSlotLayout ι}
/-- Geometry alone isolates builtin data, owner, lamport, and scratch writes from length cells. -/
theorem builtin_header_safe {inv : CpiInvocation} (binding : ∀ info ∈ inv.infos, ∃ i, L.Binds info i) :
    ∀ info ∈ inv.infos, HeaderSafe L info.dataPtr 10240 ∧ HeaderSafe L info.ownerPtr 32 ∧
      HeaderSafe L info.lamportsPtr 8 ∧ HeaderSafe L (info.infoPtr + 16) 8 := by
  intro info member
  obtain ⟨i, binds⟩ := binding info member
  refine ⟨?_, ?_, ?_, headerSafe_stack binds.2.2.2.2⟩
  · rw [binds.2.2.2.1]
    exact headerSafe_field i (off := ABI.accDataOffset) (by
      unfold capacity
      change 88 + 10240 ≤ _
      omega)
      (Or.inr (by decide))
  · rw [binds.2.1]
    exact headerSafe_field i (off := ABI.accOwnerOffset) (by
      unfold capacity
      change 40 + 32 ≤ _
      omega)
      (Or.inl (by decide))
  · rw [binds.2.2.1]
    exact headerSafe_field i (off := ABI.accLamportsOffset) (by
      unfold capacity
      change 72 + 8 ≤ _
      omega)
      (Or.inl (by decide))
end OriginalSlotLayout
open Lean Elab Tactic Meta in
elab "vault_capacity_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``OriginalSlotLayout.Capacity then
    let state ← withReducible <| whnf target.getAppArgs.back!
    let mem := state.getAppArgs[0]!
    if mem.isAppOf ``memWriteU64 then
      evalTactic (← `(tactic| first
        | with_reducible apply $(mkIdent `allocateSafe):ident
        | with_reducible apply OriginalSlotLayout.capacity_write64))
    else if mem.isAppOf ``memWriteU32 then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_write32))
    else if mem.isAppOf ``memWriteU8 then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_write8))
    else if mem.isAppOf ``memCopyBytes then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_copy))
    else if mem.isAppOf ``memZeroBytes then
      evalTactic (← `(tactic| with_reducible apply OriginalSlotLayout.capacity_zero))
    else
      evalTactic (← `(tactic| with_reducible assumption))
  else if target.isAppOf ``OriginalSlotLayout.HeaderSafe then
    evalTactic (← `(tactic| try simp only [u64_add_assoc]))
    evalTactic (← `(tactic| first
      | with_reducible apply $(mkIdent `safeLam):ident
      | with_reducible apply $(mkIdent `safeCopy):ident
      | with_reducible apply $(mkIdent `safeInfo):ident
      | with_reducible apply $(mkIdent `dataSafe):ident
      | with_reducible apply $(mkIdent `dataHead):ident))
  else
    evalTactic (← `(tactic| first
      | with_reducible assumption
      | decide
      | omega
      | simp_all only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
      | (simp_all [UInt64.le_iff_toNat_le, MAX_PERMITTED_DATA_INCREASE]
         try omega)))
private def builtinSplTransfer (mem : Ptr → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo) (srcIdx dstIdx authIdx : Nat) (amt : UInt64) : UInt64 × (UInt64 → UInt8) :=
  let validAccs :=
    cpiCalleeIsWritable mem inv srcIdx src &&
    cpiCalleeIsWritable mem inv dstIdx dst &&
    cpiCalleeIsSigner mem inv authIdx auth &&
    memEq32 mem src.ownerPtr inv.progKeyPtr &&
    memEq32 mem dst.ownerPtr inv.progKeyPtr &&
    (src.dataLen == 165) &&
    (dst.dataLen == 165) &&
    mem (src.dataPtr + 108) == 1 &&
    mem (dst.dataPtr + 108) == 1 &&
    memEq32 mem src.dataPtr dst.dataPtr
  if !validAccs then (1, mem)
  else
    let srcIsNative := memReadU32 mem (src.dataPtr + 109) != 0
    let dstIsNative := memReadU32 mem (dst.dataPtr + 109) != 0
    if srcIsNative != dstIsNative then (1, mem)
    else
      let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
      let delOpt := memReadU32 mem (src.dataPtr + 72)
      let delAmt := memReadU64 mem (src.dataPtr + 121)
      let isDelegate := delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
      if !(if delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr then
        decide (delAmt ≥ amt) else isOwner) then (1, mem)
      else
        let srcAmt := memReadU64 mem (src.dataPtr + 64)
        if srcAmt < amt then (1, mem)
        else if memEq32 mem src.keyPtr dst.keyPtr then
          -- Self-transfer: validate privileges/frozen/balance and return Ok WITHOUT decrementing delegate!
          (0, mem)
        else
          let m0 :=
            if isDelegate then
              let newDel := delAmt - amt
              let md := memWriteU64 mem (src.dataPtr + 121) newDel
              -- When delegate allowance hits 0, clear delegate_option (+72..76) only per pack_coption_key
              if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
            else mem
          let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
          let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
          if dstAmt + amt < dstAmt then (1, mem)
          else
            let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
            if srcIsNative then
              -- Native wSOL transfer: also move `amt` lamports from `src` to `dst`
              let srcLam := memReadU64 m2 src.lamportsPtr
              let dstLam := memReadU64 m2 dst.lamportsPtr
              if srcLam < amt || dstLam + amt < dstLam then (1, mem)
              else
                let m3 := memWriteU64 m2 src.lamportsPtr (srcLam - amt)
                (0, memWriteU64 m3 dst.lamportsPtr (dstLam + amt))
            else (0, m2)
set_option backward.split false in
private theorem builtin_transfer_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {mem : Ptr → UInt8} {inv : CpiInvocation} (safeLam : ∀ info ∈ inv.infos, L.HeaderSafe info.lamportsPtr 8)
    (dataSafe : ∀ info ∈ inv.infos, ∀ (off : Ptr) (width : Nat),
      off.toNat + width ≤ 10240 → 0 < width → L.HeaderSafe (info.dataPtr + off) width)
    (cap : L.Capacity { mem := mem })
    (src dst auth : CpiAccountInfo) (si di ai : Nat) (amt : UInt64) (out : Ptr → UInt8)
    (srcMem : src ∈ inv.infos) (dstMem : dst ∈ inv.infos)
    (success : builtinSplTransfer mem inv src dst auth si di ai amt = (0, out)) :
    L.Capacity { mem := out } := by
  dsimp only [builtinSplTransfer] at success
  repeat' with_reducible split at success
  all_goals try cases success
  all_goals try with_reducible exact cap
  all_goals repeat' vault_capacity_step
  all_goals vault_capacity_step
private theorem resolved_info_mem {mem : Ptr → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveDefaultCpiInfos mem inv = some resolved) :
    ∀ info ∈ resolved, info ∈ inv.infos := by
  have hAux : ∀ (ms : List CpiAccountMeta) (rs : List CpiAccountInfo),
      resolveCpiMetaInfos mem inv.infos ms = some rs → ∀ info ∈ rs, info ∈ inv.infos := by
    intro ms
    induction ms with
    | nil =>
      intro rs h info hi
      cases h
      cases hi
    | cons m ms ih =>
      intro rs h info hi
      unfold resolveCpiMetaInfos at h
      cases hf : inv.infos.find? (fun a => memEq32 mem a.keyPtr m.pubkeyPtr) with
      | none =>
        rw [hf] at h
        cases h
      | some a =>
        rw [hf] at h
        cases ht : resolveCpiMetaInfos mem inv.infos ms with
        | none =>
          rw [ht] at h
          cases h
        | some rest =>
          rw [ht] at h
          cases h
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact List.mem_of_find?_eq_some hf
          · exact ih rest ht info hmem
  unfold resolveDefaultCpiInfos at hRes
  split at hRes
  · cases hRes
  · exact hAux _ resolved hRes
set_option backward.split false in
/-- Builtin callbacks preserve capacities under the original non-overlapping slot layout. -/
theorem defaultCpiHandler_txReallocBounded {ι : Type} (L : OriginalSlotLayout ι) :
    CpiTxReallocBounded L defaultCpiHandler := by
  intro mem inv post run binding before
  unfold defaultCpiHandler at run
  split at run
  · cases run
  · rename_i resolved hRes
    have bindingR : ∀ info ∈ resolved, ∃ i, L.Binds info i := fun info m => binding info (resolved_info_mem hRes info m)
    have safe := OriginalSlotLayout.builtin_header_safe (inv := { inv with infos := resolved }) bindingR
    have dataSafe (info : CpiAccountInfo) (member : info ∈ resolved) (off : Ptr) (width : Nat)
        (fit : off.toNat + width ≤ 10240) (positive : 0 < width) :
        L.HeaderSafe (info.dataPtr + off) width := (safe info member).1.sub fit positive
    have dataHead (info : CpiAccountInfo) (member : info ∈ resolved) (width : Nat)
        (fit : width ≤ 10240) : L.HeaderSafe info.dataPtr width := by
      obtain ⟨nowrap, apart⟩ := (safe info member).1
      refine ⟨by omega, ?_⟩
      intro i x hx
      apply apart i x
      unfold inSpanNat at hx ⊢
      omega
    have allocateSafe (info : CpiAccountInfo) (member : info ∈ resolved) (value : Ptr)
        (fit : value.toNat ≤ 10240) (m : Ptr → UInt8) (cap : L.Capacity { mem := m }) :
        L.Capacity { mem := memWriteU64 m (info.lamportsPtr + 8) value } := by
      obtain ⟨i, binds⟩ := bindingR info member
      rw [binds.2.2.1]
      exact OriginalSlotLayout.capacity_length64 fit cap
    have safeCopy (info : CpiAccountInfo) (member : info ∈ resolved) : L.HeaderSafe info.ownerPtr 32 :=
      (safe info member).2.1
    have safeLam (info : CpiAccountInfo) (member : info ∈ resolved) : L.HeaderSafe info.lamportsPtr 8 :=
      (safe info member).2.2.1
    have safeInfo (info : CpiAccountInfo) (member : info ∈ resolved) : L.HeaderSafe (info.infoPtr + 16) 8 :=
      (safe info member).2.2.2
    have cap : L.Capacity { mem := mem } := before
    suffices all : L.Capacity { mem := post } by
      intro info member i binds
      exact all i
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk at run
    have transfer (src dst auth : CpiAccountInfo) (si di ai : Nat) (amt : UInt64) (out : Ptr → UInt8)
        (srcMem : src ∈ resolved) (dstMem : dst ∈ resolved)
        (success : execSplTransfer src dst auth si di ai amt = (0, out)) : L.Capacity { mem := out } :=
      builtin_transfer_capacity (inv := { inv with infos := resolved })
        safeLam dataSafe cap src dst auth si di ai amt out srcMem dstMem success
    clear_value execSplTransfer
    repeat' first
    | dsimp only at run
    | with_reducible split at run
    all_goals
      first
      | exact transfer _ _ _ _ _ _ _ _ (by simp_all)
          (by simp_all) run
      | skip
    all_goals try cases run
    all_goals try with_reducible exact cap
    all_goals repeat' vault_capacity_step
/-- Rejecting self invocation retains a callback's capacity-preservation property. -/
theorem rejectSelfCpi_txReallocBounded {ι : Type} {L : OriginalSlotLayout ι} {h : VerifyCpiHandler}
    (progId : Pubkey) (bound : CpiTxReallocBounded L h) :
    CpiTxReallocBounded L (rejectSelfCpi progId h) := by
  intro mem inv post run layout before
  unfold rejectSelfCpi at run
  split at run
  · exact False.elim ((by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1)
  · exact bound mem inv post run layout before
/-- External identity calls preserve capacities whenever the canonical callback does. -/
theorem externalIdentityCpi_txReallocBounded {ι : Type} (L : OriginalSlotLayout ι) :
    CpiTxReallocBounded L externalIdentityCpi := by
  intro mem inv post run layout before
  unfold externalIdentityCpi at run
  split at run
  · exact defaultCpiHandler_txReallocBounded L mem inv post run layout before
  · have same := (Prod.mk.inj run).2
    subst post
    intro info member i binds
    exact before i
/-- The nine-byte collateral-deposit payload is rejected by both built-in programs. -/
theorem vault_deposit_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.depositCollateral) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.depositCollateral, length]
        cases resolved with
        | nil => rfl
        | cons tgt rest =>
          cases rest with
          | nil => rfl
          | cons auth tail => simp -zeta [lenOk, length]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl
end Percolator.Verify.AbstractShareLedgerVaultOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultOps."
