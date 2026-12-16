import Percolator.Verify.AbstractShareLedgerInsDepositC
namespace Percolator.Verify.AbstractShareLedgerInsDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)
private theorem deposit_success_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' (commitTx c metas signers t) ∧ (dead = 0 ∨ dead' = dead) ∧
      insPendingSum (commitTx c metas signers t) keys' = insPendingSum c keys ∧
      InsDepositDeadWitness progId pool c metas signers ix hCpi dead dead' := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix progId).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 674 := by
    rw [← initialEq]
    exact ⟨by
      change 674 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict progId initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  obtain ⟨a, admission, kind, _, nav, navState, minted, newTotal, priced, initialized,
    accs, written, final, peek, _, _, navRun, receiptOwner, receiptLength, pricing, _, init, writes,
    cpi, logged⟩ := ins_deposit_split run
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admissionTx
  have navSpec := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navMem := navSpec.2.1.to_memStackOr room.2
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have navHeader (i : Fin 10) : AccMemUnchanged b.sPre navState (b.slotPtr i.val) 88 := by
    apply (initialHeader i).trans
    have slot := b.slot_info (nd i)
    exact navMem.accMemUnchanged ⟨Nat.le_trans (by decide) slot.1, by
      change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
      have := slot.2.1
      omega⟩ (fun _ _ hit => hit)
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (navHeader i)
  have sizeNat (i : Fin 10) : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      have := (b.slot_info (nd i)).2.1
      omega)
  have programSpan : SpanValid b.progIdPtr 32 := by
    have bound := b.disj_progId (nd 0)
    have lower := (b.slot_info (nd 0)).1
    have stackLow : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, bound.2⟩
  have programNav : readPubkey navState a.program = progId := by
    rw [eprogram]
    have same := (navMem.accMemUnchanged programSpan (fun _ _ hit => hit)).readPubkey
      (off := 0) programSpan (by decide)
    simp only [u64_add_0] at same
    have prog : readPubkey initial b.progIdPtr = progId := by
      rw [← initialEq]
      change readPubkey b.sPre b.progIdPtr = progId
      exact serializeTx_progId_eq c metas signers ix progId bounds
    exact same.symm.trans prog
  have poolOwner : (b.acct 0).owner = progId := by
    have owner := admission.poolOwner
    have preOwner : accOwner initial a.pool = (b.acct 0).owner := by
      rw [epool]
      exact (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).2.1
    have pid : readPubkey initial a.program = progId := by
      rw [eprogram, ← initialEq]
      change readPubkey b.sPre b.progIdPtr = progId
      exact serializeTx_progId_eq c metas signers ix progId bounds
    exact preOwner.symm.trans (owner.trans pid)
  have recOwner : (b.acct 1).owner = progId := by
    rw [erec] at receiptOwner
    exact (hdr 1).2.1.symm.trans (receiptOwner.trans programNav)
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have bound := UInt64.le_iff_toNat_le.mp admission.poolSize
    rw [epool] at bound
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).2.2.1
    rw [head, sizeNat] at bound
    exact bound
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have head : navState.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2.1
    rw [erec, head] at receiptLength
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat receiptLength)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  obtain ⟨fields, equation⟩ := deposit_pre_cpi_fields b nd epool erec eowner poolSize recFits
    (room.mono (by decide)) navRun pricing init writes
  have layout := deposit_bundle_layout b nd epool erec eowner poolSize recFits
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have priceRoom : MathSpecs.StackRoom navState 8 := by
    have step := navSpec.1
    have lower := step.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans step.2 room.2⟩
  have priceSpec := ins_deposit_pricing priceRoom pricing
  have before := navSpec.2.1.trans_false_left priceSpec.2.1
  have pricedRoom : 97 ≤ priced.stackSp.toNat := by
    have lowerNav := navSpec.1.1
    have lowerPrice := priceSpec.1.1
    have enough := room.1
    omega
  have pricedHi := Nat.le_trans priceSpec.1.2 (Nat.le_trans navSpec.1.2 room.2)
  have initSpec := ins_deposit_initialize_frame layout.poolSpan layout.receiptSpan layout.separate
    layout.poolKey layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init
  have initializedRoom : MathSpecs.StackRoom initialized 97 := by
    change 97 ≤ initialized.stackSp.toNat ∧ initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [initSpec.2.1]
    exact ⟨pricedRoom, pricedHi⟩
  obtain ⟨writeLinked, table, poolMagic⟩ := deposit_writes_table
    layout.poolSpan layout.receiptSpan layout.separate initializedRoom writes
  have unlinked : written.linkedCalleeProgs = [] :=
    writeLinked.trans ((deposit_init_linked init).trans ((deposit_price_linked priceRoom.1 pricing).trans
        ((deposit_nav_linked (by
          have := room.1
          omega) navRun).trans initialLinked)))
  have headers (i : Fin 10) (_ : b.nonDup i = true) :
      AccMemUnchanged b.sPre written (b.slotPtr i.val) 88 := by
    have dirtyInitial : MemStackOr initial written (b.inDirtyDataSlots [0, 1]) := by
      apply fields.frame.weaken
      intro x hit
      rw [epool, erec] at hit
      rcases hit with hit | hit
      · exact ⟨0, by simp, nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
          (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
      · exact ⟨1, by simp, nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
          (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩
    have dirty : MemStackOr b.sPre written (b.inDirtyDataSlots [0, 1]) :=
      fun x out => (dirtyInitial x out).trans (congrFun initialMem x)
    exact b.hdr_unchanged_of_inDirtyDataSlots dirty (nd i)
  have mapped : ∀ v ∈ [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram],
      ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, nd 3, edex⟩
    · exact ⟨4, nd 4, emarket⟩
    · exact ⟨2, nd 2, eowner⟩
    · exact ⟨5, nd 5, etoken⟩
    · exact ⟨6, nd 6, emint⟩
    · exact ⟨7, nd 7, evault⟩
    · exact ⟨8, nd 8, etokProg⟩
  have mems v (member : v ∈ [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]) :
      inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v member
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  have writtenRoom : MathSpecs.StackRoom written 561 := by
    have lower := fields.step.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans fields.step.2 room.2⟩
  have nz : (560 : UInt64) < written.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := writtenRoom.1
    change 560 < written.stackSp.toNat
    omega)
  obtain ⟨u, wire, signed, _, cfg, op, frame⟩ := deposit_cpi_decode (writtenRoom.mono (by decide)) nz mems table cpi
  let L := metasFirstLayout (written.stackSp - 560)
    (withdrawEntries a.dex a.market a.owner a.token a.mint a.vault a.tokenProgram)
    [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram] 0 0
  have opcode : u.mem (L.call.inv u).dataPtr = 8 ∨ u.mem (L.call.inv u).dataPtr = 24 := by
    rw [op]
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, cfg.2.2, unlinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have programWindow : AccWindow a.core := by
    rw [ecore]
    exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
      change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have marketSize : MktOff.size ≤ written.readU64 (a.market + ABI.accDataLenOffset) := by
    have checked := deposit_market_checked admission.parsed peek run
    have old : initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (initialHeader 4)).2.2.1
    have new : written.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
    rw [emarket, old] at checked
    rwa [emarket, new]
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  have wp : TxCommitFrame.WritableSlot b 0 := writable 0 (epool ▸ admission.poolWritable)
  have wr : TxCommitFrame.WritableSlot b 1 := writable 1 (erec ▸ admission.receiptWritable)
  have mintNot82 := resolveDefaultCpiInfos_ins_market_size b (iDex := 3) (iMkt := 4)
    (by decide) (nd 3) (nd 4) wire writtenRoom.2 (headers 3 (nd 3)) (headers 4 (nd 4))
    (e0 := (1, 0)) (e1 := (1, 0))
    (eTail := [(a.owner, 0, 1), (a.token, 1, 0), (a.mint, 0, 0), (a.vault, 1, 0), (a.tokenProgram, 0, 0)])
    (vTail := [a.owner, a.token, a.mint, a.vault, a.tokenProgram])
    (by
      simp only [withdrawEntries, edex, emarket]
      rfl)
    (by
      simp only [edex, emarket]
      rfl) (emarket ▸ marketSize)
  obtain ⟨readback, facts⟩ := deposit_post_cpi_commit (pool := pool) b wire frame writtenRoom.2
    headers mapped programWindow direct (wire.handler ▸ fields.handler ▸ initialEnv) signed wire.dataLen
    opcode mintNot82 wp wr poolOwner recOwner poolSize recFits
  have preFrame := ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem
    (show MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) from by simpa only [epool, erec, TxSlotBundle.dataPtr] using fields.frame)
  have cpiFrame := wire.frameSlots signed b writtenRoom.2 (dirty := List.range 10) (by
    intro v member _ _
    obtain ⟨i, canon, eq⟩ := mapped v member
    exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
      rw [eq]
      exact (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers final)
      (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds (pid := progId) (s := initial) initialMem (fields.frame.trans cpiFrame)
    apply AgaveAuto.SlotsAvoid.union
    · have avoid := ins_deposit_pre_slots_avoid b (nd 0) (nd 1) poolSize recFits
      intro j hj canon clean x hit dirty
      apply avoid j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit
      simpa only [epool, erec, TxSlotBundle.dataPtr] using dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  obtain ⟨identity, owned⟩ := deposit_other_accounts b nd headers preFrame outside
    (fun j writable => deposit_slot_effects b j wire signed frame writtenRoom.2 writable
      headers mapped programWindow direct facts)
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  have committed := deposit_commit_mem c metas signers loggedMem
  rw [committed]
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).1
  obtain ⟨ks, d, ledger, fixed, queue, exactDead⟩ := deposit_ledger_finish inv initialMem admission b nd epool erec
    navMem (fun span => before.to_memStackOr room.2 |>.accMemUnchanged span (fun _ _ hit => hit))
    poolOwner recOwner poolSize recSize fields equation layout initSpec.1 (deposit_old_fields init) poolMagic wp wr
    readback facts identity owned
  refine ⟨ks, d, ledger, fixed, queue, ?_⟩
  by_cases tracked : b.key 0 = pool
  · by_cases first : insTotalShares c pool = 0
    · refine Or.inr ⟨a, kind, nav, navState, ?_⟩
      dsimp only
      rw [initialEq]
      refine ⟨admission, peek, navRun, ?_, first, ?_⟩
      · exact keyPool.trans tracked
      · simpa only [tracked, ite_true, deadAfterDeposit, first, ite_true] using exactDead
    · apply Or.inl
      simpa only [tracked, ite_true, deadAfterDeposit, first, ite_false] using exactDead
  · apply Or.inl
    simpa only [tracked, ite_false] using exactDead
/-- Compiled opcode 1 preserves the complete insurance ledger and aggregate queue.
The bootstrap witness records the actual pre-deposit NAV and exact reserved shares. -/
theorem ins_compiled_deposit_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧ (dead = 0 ∨ dead' = dead) ∧
      insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys' =
        insPendingSum c keys ∧ InsDepositDeadWitness progId pool c metas signers ix hCpi dead dead' := by
  cases handler : InsuranceModule.handleDeposit ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post =>
    rw [ins_compiled_deposit_revert bounds nonempty opcode handler]
    exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
  | ok result post =>
    cases result
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases dispatched : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error state => exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
    | ok result state =>
      cases result
      have selected := ins_dispatch_deposit_run parsed read dispatched
      rw [handler] at selected
      cases selected
      exact deposit_success_preserves bounds env handler inv
end Percolator.Verify.AbstractShareLedgerInsDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsDeposit."
