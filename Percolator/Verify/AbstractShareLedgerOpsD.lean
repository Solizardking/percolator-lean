import Percolator.Verify.AbstractShareLedgerOpsC
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
private theorem ins_sys_cpi_core {progId : Pubkey} {system pool : AccountView}
    {mk cd dl : Ptr} (buf : Ptr) {bump : UInt8} {tag dLen : UInt64} (frameSz seedOff : UInt64)
    {opCode : UInt32} {poolSz : UInt64} {s s₄ t : SvmState} (policy : CpiPolicyAgave progId s.cpiHandler)
    (poolMem : SpanValid pool poolSz) (poolSzGe : 88 ≤ poolSz.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (prep4 : MemStackOr s s₄ (fun _ => False)) (sp4 : s₄.stackSp = buf)
    (hc4 : s₄.cpiHandler = s.cpiHandler) (bufHi : buf.toNat + frameSz.toNat ≤ STACK_MEM_HI.toNat)
    (seedFit : 124 ≤ seedOff.toNat ∧ seedOff.toNat + 176 ≤ frameSz.toNat) (op4 : s₄.readU32 (buf + 112) = opCode)
    (run : (do
      CPI.writeMeta (buf + 40) pool 1 1
      CPI.writeAccountInfo (buf + 56) pool
      CPI.writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) dLen
      InsuranceModule.writeInsPoolPdaSeedsD (buf + seedOff) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 56) 1 (buf + seedOff + 80) 1
      SolanaM.require (rc == 0) rc) s₄ = .ok () t) : ∃ (s₈ : SvmState) (proposed : Ptr → UInt8),
      let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + seedOff + 80) 1
        s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
      MemStackOr s s₈ (fun _ => False) ∧
      isSystemProgInv s₈.mem inv ∧
      memReadU32 s₈.mem inv.dataPtr = opCode ∧
      memReadU64 s₈.mem (inv.dataPtr + 4) = s₄.readU64 (buf + 112 + 4) ∧
      inv.dataLen = dLen ∧
      resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) pool] ∧
      defaultCpiHandler s₈.mem inv = (0, proposed) ∧
      (∀ x, t.mem x = if cpiAddrWritable s₈.mem proposed inv x (cpiModeOf s₈ inv) = true
        then proposed x else s₈.mem x) ∧
      t.stackSp = buf ∧ t.cpiHandler = s.cpiHandler := by
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨⟨⟩, s₅, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₆, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₇, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₈, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, mk5, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ := writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, mp7, ml7, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s₅.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s₆.mem s₅.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s₇.mem s₆.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s₇.stackSp = buf := by rw [sp7, sp6, sp5, sp4]
  obtain ⟨sf8, st8, hc8⟩ := ins_seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s₈.mem s₇.mem (inSpanNat (buf + seedOff) 176) := sf8
  have fr4 : memEqOutside s₄.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => prep4 x (fun h => h.elim (Nat.not_lt_of_ge (Nat.le_of_not_lt hx)) id)
  have prep : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := poolSz.toNat) ⟨poolMem.1, poolMem.2⟩ poolSzGe)
    (fun x hx => (by svm_frame_close : memEqOutside s₅.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s₈) h6 (by svm_frame_arith) (by svm_frame_close) orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + seedOff + 80) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
  have dataPtr : inv.dataPtr = buf + 112 :=
    (show s₈.readU64 (buf + 24) = s₇.readU64 (buf + 24) by svm_frame_close).trans dp7
  have systemKey : readPubkey s₈ system.keyPtr = systemProgId :=
    (prep.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId
  have invProgKey : readPubkey s₈ inv.progKeyPtr = systemProgId := by
    have pkEq : s₈.readU64 buf = system.keyPtr := (show s₈.readU64 buf = s₇.readU64 buf by svm_frame_close).trans pk7
    simpa only [inv, decodeCpiInvocation, memReadU64_eq_readU64, pkEq] using systemKey
  have systemInv : isSystemProgInv s₈.mem inv := (isSystemProgInv_iff_readPubkey s₈ inv).mpr invProgKey
  have handler : s₈.cpiHandler = s.cpiHandler := by rw [hc8, hc7, hc6, hc5, hc4]
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have hMLen : inv.metasLen = 1 := (show s₈.readU64 (buf + 16) = s₇.readU64 (buf + 16) by svm_frame_close).trans ml7
  have hMPtrEq : inv.metasPtr = buf + 40 :=
    (show s₈.readU64 (buf + 8) = s₇.readU64 (buf + 8) by svm_frame_close).trans mp7
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    have h40 : (buf + 40).toNat = buf.toNat + 40 := by svm_frame_arith
    have hz : (0 : UInt64).toNat = 0 := rfl
    intro h0
    have := congrArg UInt64.toNat (hMPtrEq.symm.trans h0)
    omega
  have hMeta0Key : memReadU64 s₈.mem inv.metasPtr = pool.keyPtr := by
    rw [hMPtrEq, memReadU64_eq_readU64]
    exact (show s₈.readU64 (buf + 40) = s₅.readU64 (buf + 40) by svm_frame_close).trans mk5
  have hResolved : resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) pool] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv (expectedCpiInfo s (buf + 56) pool) [] infos
      hMLen hMPtrNe0 (hMeta0Key.symm ▸ (memEq32_iff_readPubkey s₈ _ _).mpr rfl)
  refine ⟨s₈, proposed, prep, systemInv, ?_, ?_,
    (show s₈.readU64 (buf + 32) = s₇.readU64 (buf + 32) by svm_frame_close).trans dl7,
    hResolved, (policy.1 _ _ (Or.inr systemInv)).symm.trans (handler ▸ callback), writeback, ?_,
    metadata.2.2.2.2.2.2.2.2.trans handler⟩
  · rw [dataPtr, memReadU32_eq_readU32]
    exact (by svm_frame_close : s₈.readU32 (buf + 112) = s₄.readU32 (buf + 112)).trans op4
  · rw [dataPtr, memReadU64_eq_readU64]
    svm_frame_close
  · have sp8 : s₈.stackSp = s₇.stackSp :=
      UInt64.toNat_inj.mp (Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1))
    rw [metadata.1, sp8, sp7Eq]
private theorem writeback_memStackOr {s8 t : SvmState} {proposed : Ptr → UInt8}
    {inv : CpiInvocation} {W W' : Ptr → Prop}
    (writeback : ∀ x, t.mem x = if cpiAddrWritable s8.mem proposed inv x (cpiModeOf s8 inv) = true
      then proposed x else s8.mem x)
    (proposalFrame : memEqOutside proposed s8.mem W') (hSub : ∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨ W x) → ¬ W' x) :
    MemStackOr s8 t W := fun x hx => by
  rw [writeback x]
  split
  · exact proposalFrame x (hSub x hx)
  · rfl
private theorem bufHi_sub {p stk k : Ptr} (hk : k.toNat ≤ stk.toNat)
    (hi : stk.toNat ≤ STACK_MEM_HI.toNat) (hp : p = stk - k) :
    p.toNat + k.toNat ≤ STACK_MEM_HI.toNat := by
  rw [hp, u64_sub_toNat_noWrap hk]
  omega
theorem ins_allocate_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 312) (poolMem : SpanValid pool 256) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size mk cd delay bump tag s = .ok () t) :
    MemStackOr s t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) ∧ t.stackSp = s.stackSp - 312 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolHi : pool.toNat + 256 < 2 ^ 64 := poolMem.2
  unfold InsuranceModule.systemAllocateInsPoolSigned at run
  svm_symexec run 4
  have sp4 : s₄.stackSp = buf := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  have hc4 : s₄.cpiHandler = s.cpiHandler := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  simp only [u64_add_0] at hs₃
  have op4 : s₄.readU32 (buf + 112) = 8 := by svm_frame_close
  have space4 : s₄.readU64 (buf + 112 + 4) = InsPoolOff.size := by svm_frame_close
  obtain ⟨s8, proposed, prep, systemInv, op, space, dataLen, infos, canonical, writeback, spEq, hcEq⟩ :=
    ins_sys_cpi_core buf 312 128 policy poolMem (by decide) sysMem sysId (by svm_pres_close) sp4 hc4
      (bufHi_sub (by exact room.1) room.2 hbuf) ⟨by decide, by decide⟩ op4 run
  rw [space4] at space
  obtain ⟨_, _, _, _, _, _, _, proposalFrame⟩ := defaultCpiHandler_systemAllocate_frame_ok
    s8.mem proposed _ _ [] systemInv (by
      rw [dataLen]
      decide) op infos
    (by
      change (buf + 56 + 16).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      change (pool + 72 + 8).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      rw [space]
      have pd := dataPtr_toNat_of_lt (a := pool) (by omega)
      change (AccountView.dataPtr pool).toNat + 168 ≤ 2 ^ 64
      rw [pd]
      omega)
    canonical
  simp only [u64_add_assoc, UInt64.reduceAdd] at space proposalFrame
  simp only [space, expectedCpiInfo] at proposalFrame
  have cpiFrame := writeback_memStackOr
    (W := fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨ inSpan pool.dataPtr InsPoolOff.size x)
    writeback proposalFrame fun x hx => by
      rintro (scratch | length | data)
      · have low : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hx (Or.inl h))
        have ptr : (buf + 72).toNat = buf.toNat + 72 := by svm_frame_arith
        unfold inSpan at scratch
        simp only [u64_add_assoc, UInt64.reduceAdd] at scratch
        rw [ptr] at scratch
        change _ ∧ x.toNat < buf.toNat + 72 + 8 at scratch
        omega
      · exact hx (Or.inr (Or.inl (by
          simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using length)))
      · exact hx (Or.inr (Or.inr data))
  exact ⟨MemStackOr.stack_then prep cpiFrame, spEq.trans hbuf, hcEq⟩
theorem ins_assign_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd newOwner : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 336) (poolMem : SpanValid pool 88) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAssignInsPoolSigned system pool newOwner mk cd delay bump tag s = .ok () t) :
    MemStackOr s t (inSpan pool.ownerPtr 32) ∧ t.stackSp = s.stackSp - 336 ∧ t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold InsuranceModule.systemAssignInsPoolSigned at run
  svm_symexec run 4
  have sp4 : s₄.stackSp = buf := by
    rw [PeelFrameAuto.pubkeyCopy_stackSp hcopy, hs₃, hs₂, hs₁]
    rfl
  have hc4 : s₄.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at hcopy
    simp only [Bind.bind, SolanaM.bind] at hcopy
    cases hcopy
    rw [hs₃, hs₂, hs₁]
    rfl
  simp only [u64_add_0] at hs₃
  have op4 : s₄.readU32 (buf + 112) = 1 := by svm_frame_close
  obtain ⟨s8, proposed, prep, systemInv, op, _, dataLen, infos, canonical, writeback, spEq, hcEq⟩ :=
    ins_sys_cpi_core buf 336 152 policy poolMem (by decide) sysMem sysId (by svm_pres_close) sp4 hc4
      (bufHi_sub (by exact room.1) room.2 hbuf) ⟨by decide, by decide⟩ op4 run
  have assigned := defaultCpiHandler_systemAssign_exact_ok s8.mem proposed _ _ [] systemInv
    (by
      rw [dataLen]
      decide) op infos canonical
  have proposalFrame : memEqOutside proposed s8.mem (inSpanNat pool.ownerPtr 32) := by
    rcases assigned with same | changed
    · rw [same.2]
      exact fun _ _ => rfl
    · exact changed.2.2.2.2
        (poolMem.field_noWrap (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 88)).2.1
  exact ⟨MemStackOr.stack_then prep
    (writeback_memStackOr writeback proposalFrame fun _ hx hit => hx (Or.inr hit)), spEq.trans hbuf, hcEq⟩
theorem optional_u64 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (run : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, SvmPeel.bind_loadU64_ok run⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩
theorem optional_u8 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt8 → SolanaM β} {r : β}
    (run : (if cond then loadU8 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, SvmPeel.bind_loadU8_ok run⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩
def ins_fill (pool market dex mint core : AccountView) (bump kind : UInt8)
    (cooldown delay marketId : UInt64) : SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cooldown
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots delay
  storeU64 data InsPoolOff.marketId marketId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0
theorem ins_fill_frame {pool market dex mint core : AccountView} {bump kind : UInt8}
    {cooldown delay marketId : UInt64} {s t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size)
    (run : ins_fill pool market dex mint core bump kind cooldown delay marketId s = .ok () t) :
    MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧
      t.readU32 (pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold ins_fill at run
  svm_symexec run
  exact ⟨by svm_pres_close, by svm_pres_close⟩
theorem strict7_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool payer market dex mint core system : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix) (parsed : Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok
        (pool, payer, market, dex, mint, core, system, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) : ∃ b : TxSlotBundle c metas signers ix progId 7,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ payer = b.slotPtr 1 ∧ system = b.slotPtr 6 := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ := valid.parseStrict7_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 7 count
    (fun i => match i with
      | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3
      | ⟨4, _⟩ => nd4 | ⟨5, _⟩ => nd5 | ⟨6, _⟩ => nd6)
  exact ⟨b, nd, rfl, rfl, rfl⟩
theorem init_key_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 7) (nd : ∀ i, b.nonDup i = true)
    {s u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) :
    accKey u (b.slotPtr 6) = accKey s (b.slotPtr 6) := by
  have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
  have valid := (b.slot_spanValid (nd 6)).2
  have sz := (b.slot_info (nd 6)).2.1
  exact (kept.readPubkey valid (off := ABI.accKeyOffset) (by
    change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)).symm
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."
